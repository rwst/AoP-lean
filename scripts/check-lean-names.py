#!/usr/bin/env python3
# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Check that every `\\lean{...}` citation in the LaTeX documents names something that exists.

The documents cite Lean declarations, modules and files with `\\lean{...}`. When a declaration
is renamed or a file is moved, a citation goes stale silently. This script finds such citations.

A name is often cited by its suffix only (`exists_hamiltonian` for
`UnitaryEntropy.exists_hamiltonian`), so a citation resolves when it is a dot-separated suffix of
a declaration or module name, or a namespace or module prefix (`ForMathlib`,
`UnitaryEntropy.FurtherResults`). Other forms:

* `Foo.*` resolves like `Foo`; any other `*` is a glob over the last component of names
  (`eventually_*`), and a citation starting with `_` stands for a name ending in it
  (`_of_mixture`);
* a citation with a space is a Lean expression, and its head constant is checked
  (`CompleteSpace E`, `[CompleteSpace E]`);
* `\\lean{a}\\allowbreak\\lean{b}`, a name broken for typesetting, is the citation `ab`;
* a citation with a `/` or a file extension is a path. It resolves relative to the citing
  document's directory, or as a `/`-separated suffix of a path in this repository or in a package
  under `.lake/packages`, with or without `.lean`.

A dotted name that is not in the data pass still resolves when a package has a module file of that
name, or when the last component is declared (by a regular expression over the sources) in a
module the data pass does not reach, such as a physlib module that nothing here imports. Such
citations, like those of Mathlib names, count as outside this project and are listed with
`--external`. For an unresolved name the report suggests declarations with the same last
component.

Names come from a data pass: `lake env lean --run` runs a generated program that starts from
every built module of this project (comparator lanes excluded), follows the imports, and writes
the declaration and module names it finds, including those of Mathlib, physlib and TauCeti, to
`.lake/lean-names/`. It reads the `.olean` files one by one instead of importing them, so two
modules that declare the same name do not stop it. The pass is repeated only when a build
product is newer than the dump.

Usage, from the repository root, after `lake build`:

    python3 scripts/check-lean-names.py                 # every .tex file under briefs/
    python3 scripts/check-lean-names.py FILE.tex ...    # the given files only
    python3 scripts/check-lean-names.py --external ...  # also list citations that resolve only
                                                        #   outside this project
    python3 scripts/check-lean-names.py --refresh ...   # redo the data pass

The exit status is 1 when a citation does not resolve, so the script can serve as a CI step.
"""
import fnmatch
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join(ROOT, ".lake", "build", "lib", "lean")
DATA = os.path.join(ROOT, ".lake", "lean-names")
DECLS = os.path.join(DATA, "decls.txt")
MODULES = os.path.join(DATA, "modules.txt")

HEADER = """/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
"""

# Walks the import graph from the modules listed in the file given as first argument and reads
# each module's `.olean` (for a module of the module system the private part, which lists every
# constant) without building an environment: two modules declaring the same name can then both be
# read. Writes one line `<module> <declaration>` per constant, private names in their user form,
# and one line per module.
METAPROGRAM = r'''
import Lean
open Lean

partial def visit (seen : IO.Ref NameSet) (decls mods : IO.FS.Handle) (m : Name) : IO Unit := do
  if (← seen.get).contains m then return
  seen.modify (·.insert m)
  let base ← findOLean m
  let priv := base.addExtension "private"
  let parts ← if ← priv.pathExists then
      readModuleDataParts #[base, base.addExtension "server", priv]
    else
      pure #[← readModuleData base]
  let some (data, _) := parts.back? | throw <| IO.userError s!"cannot read {base}"
  mods.putStrLn m.toString
  for n in data.constNames do
    decls.putStrLn s!"{m} {privateToUserName n}"
  for i in data.imports do
    visit seen decls mods i.module

def main (args : List String) : IO Unit := do
  let [roots, declsOut, modsOut] := args | throw <| IO.userError "usage: ROOTS DECLS MODULES"
  initSearchPath (← findSysroot)
  let seen ← IO.mkRef ({} : NameSet)
  let decls ← IO.FS.Handle.mk declsOut .write
  let mods ← IO.FS.Handle.mk modsOut .write
  for l in (← IO.FS.lines roots) do
    if !l.isEmpty then visit seen decls mods l.toName
'''


def src_dirs():
    """The source directories of this project's libraries, comparator lanes excluded."""
    dirs = {"."}
    for line in open(os.path.join(ROOT, "lakefile.toml")):
        m = re.match(r'^srcDir = "([^"]+)"', line)
        if m and not m.group(1).endswith("/comparator"):
            dirs.add(m.group(1))
    return dirs


def project_modules():
    """Every module of this project that has a source file and a build product."""
    mods = set()
    for d in src_dirs():
        base = os.path.join(ROOT, d)
        for path in glob.glob(os.path.join(base, "**", "*.lean"), recursive=True):
            rel = os.path.relpath(path, base)
            if rel.startswith((".lake", "briefs" + os.sep)) or "comparator" in rel.split(os.sep):
                continue
            mod = rel[:-len(".lean")].replace(os.sep, ".")
            if os.path.exists(os.path.join(BUILD, mod.replace(".", os.sep) + ".olean")):
                mods.add(mod)
    return sorted(mods)


def stale(mods):
    if not (os.path.exists(DECLS) and os.path.exists(MODULES)):
        return True
    t = min(os.path.getmtime(DECLS), os.path.getmtime(MODULES))
    return any(os.path.getmtime(os.path.join(BUILD, m.replace(".", os.sep) + ".olean")) > t
               for m in mods)


def run_data_pass(mods):
    os.makedirs(DATA, exist_ok=True)
    prog = os.path.join(DATA, "DumpLeanNames.lean")
    roots = os.path.join(DATA, "roots.txt")
    with open(prog, "w") as f:
        f.write(HEADER + METAPROGRAM)
    with open(roots, "w") as f:
        f.write("\n".join(mods) + "\n")
    print(f"check-lean-names: data pass from {len(mods)} modules", file=sys.stderr)
    subprocess.run(["lake", "env", "lean", "--run", prog, roots, DECLS, MODULES], cwd=ROOT,
                   check=True)


class Names:
    """Declaration and module names, and the namespaces and module prefixes they define, with
    their dot-separated suffixes, each mapped to whether some name with it is in this project."""

    def __init__(self, project):
        self.suffix, self.prefix, self.last = {}, {}, {}
        for line in open(DECLS):
            mod, _, name = line.rstrip("\n").partition(" ")
            self.add(name, mod in project)
        self.modules = set()
        for line in open(MODULES):
            mod = line.strip()
            self.modules.add(mod)
            self.add(mod, mod in project)

    def add(self, name, own):
        parts = name.split(".")
        for i in range(len(parts)):
            s = ".".join(parts[i:])
            self.suffix[s] = self.suffix.get(s, False) or own
        self.last.setdefault(parts[-1], []).append(name)
        for j in range(1, len(parts)):
            for i in range(j):
                s = ".".join(parts[i:j])
                self.prefix[s] = self.prefix.get(s, False) or own

    def resolve(self, name):
        """None if `name` does not resolve; otherwise whether it resolves inside the project."""
        if name in self.suffix:
            return self.suffix[name]
        return self.prefix.get(name)

    def glob(self, pattern):
        if pattern.endswith(".*") and "*" not in pattern[:-2]:
            return self.resolve(pattern[:-2])
        rx = re.compile(r"(^|\.)" + fnmatch.translate(pattern))
        hits = [own for s, own in self.suffix.items() if "." not in s and rx.match(s)]
        return any(hits) if hits else None

    def did_you_mean(self, name):
        return sorted(set(self.last.get(name.split(".")[-1], [])))[:3]


SKIP = {".lake", ".git"}
DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)?(?:(?:private|protected|noncomputable|partial|"
    r"unsafe|nonrec|public|meta|scoped)[ \t]+)*(?:theorem|lemma|def|abbrev|instance|structure|"
    r"class|inductive|opaque|axiom|irreducible_def)[ \t]+([^\s(:{\[]+)", re.M)


class Files:
    """The files and directories of this repository and of the packages in `.lake/packages`,
    with their `/`-separated suffixes, each mapped to whether it is in this repository."""

    def __init__(self):
        self.suffix, self.sources = {}, []
        bases = [(ROOT, True)] + [(d, False) for d in
                                  sorted(glob.glob(os.path.join(ROOT, ".lake", "packages", "*")))]
        for base, own in bases:
            for dirpath, dirnames, filenames in os.walk(base):
                dirnames[:] = [d for d in dirnames if d not in SKIP]
                rel = os.path.relpath(dirpath, base)
                for f in filenames + dirnames:
                    r = f if rel == "." else os.path.join(rel, f)
                    parts = r.split(os.sep)
                    for i in range(len(parts)):
                        s = "/".join(parts[i:])
                        self.suffix[s] = self.suffix.get(s, False) or own
                    if f.endswith(".lean") and f in filenames:
                        self.sources.append((os.path.join(dirpath, f), r, own))
        self._decls = None

    def resolve(self, path):
        p = path.rstrip("/")
        for q in (p, p + ".lean"):
            if q in self.suffix:
                return self.suffix[q]
        return None

    def unbuilt_decls(self, modules):
        """Names declared in the sources of modules outside the data pass, by their last
        component: physlib, Mathlib and TauCeti modules that nothing here imports."""
        if self._decls is None:
            self._decls = {}
            for path, rel, own in self.sources:
                parts = rel[:-len(".lean")].split(os.sep)
                if any(".".join(parts[i:]) in modules for i in range(len(parts))):
                    continue
                try:
                    text = open(path, encoding="utf-8").read()
                except (OSError, UnicodeDecodeError):
                    continue
                for m in DECL_RE.finditer(text):
                    last = m.group(1).split(".")[-1]
                    self._decls[last] = self._decls.get(last, False) or own
        return self._decls


CITE = re.compile(r"\\lean\{([^{}#]*)\}((?:\s*\\allowbreak\s*\\lean\{[^{}#]*\})*)")
PART = re.compile(r"\\lean\{([^{}#]*)\}")
HEAD = re.compile(r"[^\s\[\](){}]+")
EXTS = (".lean", ".tex", ".pdf", ".md", ".txt", ".json", ".toml", ".py", ".sh", ".yaml", ".yml")


def classify(cite, texdir, names, files):
    """(own, why): own is True or False when `cite` resolves, inside the project or not."""
    if " " not in cite and ("/" in cite or cite.endswith(EXTS)):
        if os.path.exists(os.path.join(texdir, cite)):
            return True, ""
        own = files.resolve(cite)
        return own, "no such file or directory"
    key = cite
    if " " in cite or cite.startswith("["):
        head = HEAD.search(cite)
        if head is None:
            return True, ""
        key = head.group(0)
    if key.startswith("_"):
        key = "*" + key
    own = names.glob(key) if "*" in key else names.resolve(key)
    if own is None and "*" not in key:
        own = files.resolve(key.replace(".", "/") + ".lean")
        if own is None:
            own = files.unbuilt_decls(names.modules).get(key.split(".")[-1])
    if own is not None:
        return own, ""
    hint = names.did_you_mean(key)
    why = "no such declaration or module"
    if hint:
        why += "; did you mean " + ", ".join(hint)
    return None, why


def main(argv):
    external = "--external" in argv
    refresh = "--refresh" in argv
    files = [a for a in argv if not a.startswith("--")]
    if not files:
        files = sorted(glob.glob(os.path.join(ROOT, "briefs", "**", "*.tex"), recursive=True))
    mods = project_modules()
    if refresh or stale(mods):
        run_data_pass(mods)
    names = Names(set(mods))
    tree = Files()

    bad, ext, total = [], [], 0
    for tex in files:
        texdir = os.path.dirname(os.path.abspath(tex))
        text = open(tex, encoding="utf-8").read()
        for m in CITE.finditer(text):
            cite = m.group(1) + "".join(PART.findall(m.group(2)))
            cite = " ".join(cite.split())
            if not cite:
                continue
            total += 1
            where = f"{os.path.relpath(tex)}:{text.count(chr(10), 0, m.start()) + 1}"
            own, why = classify(cite, texdir, names, tree)
            if own is None:
                bad.append((where, cite, why))
            elif not own:
                ext.append((where, cite))

    for where, cite, why in bad:
        print(f"{where}: \\lean{{{cite}}}: {why}")
    if external:
        for where, cite in ext:
            print(f"{where}: \\lean{{{cite}}}: resolves only outside this project")
    print(f"check-lean-names: {total} citations in {len(files)} files, {len(bad)} unresolved, "
          f"{len(ext)} outside this project", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
