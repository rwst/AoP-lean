#!/usr/bin/env python3
# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Turn plain Lean files of a dependency into Lean modules.

Our files are Lean modules, and a module can import only modules. A package that is written as
plain files, such as the one on axiomatic quantum field theory (`lean4` in `lakefile.toml`), has
to be converted before we can import it. A plain file of ours could import it, but not together
with TauCeti and physlib: the two declare a few of the same names, and only the module system
keeps these apart.

For a module `M` of the package under the source directory `SRC`,

    scripts/lean-to-module.py SRC M

rewrites `M` and every file of the package that it imports, directly or not: the file gets the
header `module`, its imports become `public import`, and one `@[expose] public section` follows
them. Files that are modules already are left alone. The script prints the files it changed.

What it cannot do, and what the build then reports:

* a module does not see a Mathlib file that reaches it only through a private import
  (`Unknown identifier`): add the import;
* a private declaration cannot occur in a statement or in an exposed definition: drop `private`;
* a proof by `rfl`, `congr` or `change` cannot unfold a definition that Mathlib does not expose:
  give the step that was implicit.
"""
import os
import re
import sys


def path(src, mod):
    return os.path.join(src, *mod.split('.')) + '.lean'


def closure(src, root):
    seen, stack = set(), [root]
    while stack:
        mod = stack.pop()
        if mod in seen or not os.path.exists(path(src, mod)):
            continue
        seen.add(mod)
        with open(path(src, mod)) as f:
            for line in f:
                m = re.match(r'(?:public\s+)?import\s+([\w.]+)', line)
                if m:
                    stack.append(m.group(1))
    return sorted(seen)


def convert(file):
    with open(file) as f:
        lines = f.read().split('\n')
    if any(line.strip() == 'module' for line in lines[:5]):
        return False
    last = -1
    for i, line in enumerate(lines):
        if re.match(r'import\s', line):
            lines[i] = 'public ' + line
            last = i
        elif line.strip() and not line.startswith('--'):
            break
    if last < 0:
        sys.exit(f'{file}: no import found at the top')
    lines = ['module', ''] + lines[:last + 1] + ['', '@[expose] public section'] + lines[last + 1:]
    with open(file, 'w') as f:
        f.write('\n'.join(lines))
    return True


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, root = sys.argv[1:]
    if not os.path.exists(path(src, root)):
        sys.exit(f'no file {path(src, root)}')
    for mod in closure(src, root):
        if convert(path(src, mod)):
            print(path(src, mod))


if __name__ == '__main__':
    main()
