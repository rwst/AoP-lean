---
name: aop-problem-note
description: Work out a sharp question from the book "Assumptions of Physics" as a self-contained LaTeX note with an exact-arithmetic check script in book-problems/. A sharp question is a stated conjecture, an equivalence, a derivation or a calculation inside definitions the book already has. Use when the user asks to work out, solve, settle, prove, derive or check a book open problem or chapter conjecture (IDs like CM5, QM3, ESC4, labels like rp-cm-…), to write a follow-up note on an open item (<ID>-opN), or after a problem map has singled out a sharp sub-question. If the question cannot be stated without first choosing a definition or an axiom, use aop-problem-explore instead.
argument-hint: "<open-problem label or note ID>"
---
<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Working out a sharp question of *Assumptions of Physics*

The output is a note `book-problems/<ID>/<ID>.tex` that derives the answer inside the book's own
framework, a script `<ID>-check.py` that verifies its formulas in exact arithmetic, and a one-page
summary for the issue. The note is read by the book's authors, who need to see how the result
works physically, in their notation. A correct answer in foreign notation, or one quoted from the
literature, does not close a problem for them.

## Before starting

**Is the question sharp?** Write down the exact statement to be proved or computed, using only
definitions the book already has. If that requires choosing a definition first, or several
incompatible statements would each count as the answer, stop and use `aop-problem-explore`: a note
built on a definition the authors have not chosen answers a question nobody has asked.

**Is it a follow-up?** Work on open item N of an existing note goes into a new file
`<NOTE>-op<N>.tex` with its own `<NOTE>-op<N>-check.py`, in the parent's directory. The parent
note and its script are not edited. If the result changes statements of the parent or of sibling
notes, say so in a paragraph "Consequences for the companion notes" and leave those files alone
until asked. Before starting, check what the follow-up is about. If it studies an object that an
earlier note introduced and the authors have not accepted (see "Decisions taken" in
`<ID>-map.md`, if there is one), tell the user in one line that it deepens a branch the authors
may not take, and go on only if they want that.

**Read.** The open problem and the sections it refers to, in the book's LaTeX source (repository
`assumptionsofphysics/book`, normally cloned at `../book`; read the branch the authors are working
on with `git show <branch>:<file>`). Note the formalism, symbols, sign conventions and labels.
Read one existing note in `book-problems/` for the LaTeX header, the theorem environments and the
`\lbl`, `\chk` macros, and copy them, including the repository's CC0 header with the current year.

## What the note must do

1. **Derive in the book's framework.** Use the book's objects and vocabulary (state counting,
   conjugate variables, the Hamiltonian constraint, ensembles, mixtures, statistical quantities).
   Derive the results with proofs in the note. Cite the literature, with equation or page numbers,
   to credit a theorem that is used or to compare a derived result, not in place of a derivation.
   Leave out tangents that do not serve the derivation. Avoid outside jargon where the book has
   its own word for the same thing.
2. **Keep the book's conventions.** Same symbols, signature and index conventions as the chapter.
   Never rename a book symbol. Keep $c$, $\hbar$ and other constants explicit. If the statement of
   the open problem disagrees with the main text on a convention, say so and resolve it.
3. **Give every object a meaning.** What it is physically, and its units where it has any.
4. **Make statements readable on first pass.** Each definition and theorem starts with one or two
   plain sentences saying what it means. A statement uses at most four symbols that are not the
   book's. Technical constants, cut-offs and auxiliary functions belong in the proof. A theorem
   that needs more is several results: split it into named steps that each mean something.
5. **Say what is new** relative to what the book already has, and keep exact results apart from
   approximate or conditional ones and from what stays open.

## Structure

- **Abstract.** What is derived, what is new, what is exact and what approximate.
- **Section 1, The problem and the answer.** The problem as the book states it, then a numbered
  "The answer in brief" that answers every sub-question with pointers into the note. Close with
  the sentence that every formula marked *(checked)* is verified by `<ID>-check.py`.
- **Section 2, Notation.** A conventions paragraph and a table mapping every symbol to the book's.
  - For reverse-physics chapters (`rp_*`): columns *symbol, physical meaning, SI units*.
  - For physical-mathematics chapters (`pm_*`), where units rarely apply: columns *symbol,
    meaning, the book's symbol or "new"*, and a second table listing for each main result the
    axioms and assumptions it uses and the standard cases it covers (finite, discrete classical,
    continuous classical, quantum).
- **Main sections.** From the exact, free or kinematic structure to the full case. Wherever an
  approximation or a modelling choice enters, list it as a numbered assumption.
- **Meaning and checks.** The physical meaning of each new term. Limiting cases that recover what
  the book already has, and for `rp_*` problems order-of-magnitude estimates of neglected terms. A
  test of whether the book's principles still hold, with any tension stated.
- **Final section, What is settled and what is not.** (a) Exact results. (b) Approximate or
  conditional results. (c) Numbered open items, each marked as sharp (could be worked out) or as
  depending on a decision of the authors. The follow-up files are named after these numbers.

Do not end with proposed edits to the book or with new terminology for it. Book text is a
separate step (`aop-lesson-writer`), taken once the authors have seen the result.

## Verification

- `<ID>-check.py`: SymPy with exact rational or symbolic arithmetic, a fixed seed, no
  floating-point tolerances. It asserts every nontrivial identity, bracket, transformation,
  constraint and equation of motion in the note. Run it and keep its output next to the note.
- Mark a result *(checked)* in the note only if the script asserts it.
- Compile the note twice with `pdflatex -interaction=nonstopmode` in its directory. No errors, no
  unresolved references.
- Whether Lean is the right check, and for which statements, is decided with `aop-lean-gate`.

## If the answer is "no" or "only if"

Run `aop-counterexample-diagnose` before finishing. What the failure shows about the axioms leads
"The answer in brief"; the counterexample comes second.

## Hand over

Write the issue summary `<ID>-summary.md` with `aop-lesson-writer`. A PDF alone does not get read
in an issue. Report to the user what was shown, what the script checks, and what is open. Posting
is the user's step.
