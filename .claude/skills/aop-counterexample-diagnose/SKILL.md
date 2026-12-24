---
name: aop-counterexample-diagnose
description: Turn a failure into something the book "Assumptions of Physics" can use. When a conjecture of the book turns out false, a desired property breaks in some model, a proof needs a hypothesis nobody stated, or Lean forces an extra assumption, this finds the smallest counterexample, lists every minimal way to repair the statement, and says what the failure shows about the axioms. Use whenever the answer to a book question is "no" or "only if…", before reporting that answer, and before starting any follow-up note about a counterexample or about an object built to produce one.
argument-hint: "<the statement that fails, or the note it is in>"
---
<!-- (C) 2026 Ralf Stephan, in collaboration with Antigravity and Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Diagnosing a failure for *Assumptions of Physics*

A counterexample matters to the book for what it reveals: an assumption that is missing, a
conjecture that asked for too much, or two things that were believed tied and are in fact
independent. Reported as a bare "no" with a clever construction, it hides exactly that. The
structural point ends up in a remark at the end of an example, and the next note studies the
construction instead of the point.

## Steps

1. **Pin down what fails.** State the failed statement in the book's words and symbols, with its
   hypotheses and where it stands in the book (label or section title). If the failure showed up
   as a hypothesis that Lean or a careful proof demanded, the statement without that hypothesis is
   the one under examination: look for a case where the hypothesis fails and the conclusion with
   it.

2. **Check that the example is legitimate.** List the chapter's axioms and give a one-line reason
   why the example satisfies each. Most false counterexamples die here. Then say what the example
   describes physically: which preparations, which measurements.

3. **Make it small.** Look for the failure in the book's standard cases, simplest first: finite
   classical or finite quantum; discrete classical; continuous classical on $[0,1]$ or
   $\mathbb{R}$; quantum on a separable Hilbert space; the Schwartz-space setting of the quantum
   chapter. Use a purpose-built space only if you can say in two lines why none of these can show
   the failure. Then strip the example: try to remove each feature in turn. A removal that keeps
   the failure simplifies the example; one that destroys it tells you what the failure needs.

4. **Name the mechanism.** One sentence of the form "the statement fails because … can change
   while … stays fixed". If you cannot write it, the example is not understood yet.

5. **List the repairs.** Find every distinct minimal change that makes the statement true:
   strengthening an axiom, adding structure, restricting the class of spaces, weakening the
   conclusion. For each, say what it means physically and what else it changes: does every
   standard case still qualify, and do the chapter's other axioms and results survive?

6. **Read off what the failure shows.** One of:
   - **Independent pieces.** Two repairs of different kinds each work alone. Then the statement
     bundled two things that can be varied separately. This is the headline. Say what the two
     things are.
   - **Missing axiom.** All standard cases satisfy the statement, and the example is excluded by
     a condition with a physical reason, such as something that can be measured or prepared. That
     condition is a candidate axiom.
   - **Conjecture too strong.** A standard case already violates the statement. Say which weaker
     statement survives.
   - **Artifact.** The failure depends on a convention or on how something was formalized, not on
     the physics. Say which.

7. **Do not chase the example.** The properties of a purpose-built example are not questions of
   the book. Stop here. A follow-up note on such an example is worth writing only once the authors
   have taken up the object, and it is the user's decision in any case.

## Verification

The example carries the whole argument, so check it: exact arithmetic in the note's check script
for a finite computation, Lean where limits, topology or measure enter (see `aop-lean-gate`; a
minimal counterexample is the kind of statement that may be formalized before the authors have
decided anything). State in the diagnosis what was checked and how.

## Output

One page of GitHub Markdown, `book-problems/<ID>/<ID>-diagnosis.md` (use `<NOTE>-op<N>-diagnosis.md`
for a follow-up note), starting with the repository's three-line CC0 header in an HTML comment
(as at the top of this skill, with the current year and "in collaboration with Claude Code").
Math goes in `$…$` with plain LaTeX. GitHub knows none of the book's macros, and its Markdown pass damages some LaTeX: write
`\mathsf{e}`, `\mathcal{E}`, `\lbrace`, `\rbrace` for braces, `\lt`, `\gt` for the order signs, and
`\lvert x\rvert` for `|x|`, which would otherwise split a table cell.

```markdown
# <What fails>: diagnosis

**Insight.** <One sentence in the form the book's lessons take: what the failure shows to be
separate, missing or too strong.>

## The example
At most twenty lines and four symbols that are not the book's. First what it is physically, then
the mathematics, then the mechanism in one sentence.

## Repairs
| Repair | Physical assumption it expresses | What else it changes |
|---|---|---|

## What this shows
Independent pieces, missing axiom, conjecture too strong, or artifact, with the reason. What stays
open. What was checked and how.
```

If the failed statement belongs to a note that is being written, the note's "answer in brief"
opens with the insight and the verdict, and the note contains the repairs table. The diagnosis
file is also what the issue summary (`aop-lesson-writer`) is built from. If the insight holds up
with the authors, it is a candidate for the chapter's "Lessons learned".
