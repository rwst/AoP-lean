---
name: aop-lean-gate
description: Decide whether, when and what to formalize in Lean 4 for a note on an open problem of the book "Assumptions of Physics", and whether a SymPy check script is enough. Use before starting or extending any Lean formalization tied to book-problems/ (the EnsembleSpace, QuantumEnsembles, FreeField and similar libraries), whenever the user says formalize, "put it in Lean" or "check it in Lean" about a book-problem note, when a formalization is about to follow a note into its follow-up notes, and when asking which statements of a note deserve Lean. Not for the formalization of the technical briefs in briefs/.
argument-hint: "<note ID or statement>"
---
<!-- (C) 2026 Ralf Stephan, in collaboration with Antigravity and Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# When and what to formalize for a book-problem note

Lean certifies that statements follow from definitions. It says nothing on whether the
definitions are the ones the book needs. A long verified development about a construction makes
the construction look settled, and it pulls the next note and the next formalization towards the
same object. So the amount of Lean follows how settled the *framing* is, not how provable the
statements are.

## Sort the statements

For each statement that is a candidate for Lean, ask: **would it still matter if the authors
rejected every construction the note introduces?**

**Yes: framing-independent.** These may be formalized at any time.

- Statements about objects the book already defines, including its stated conjectures.
- The standard cases as models: that the discrete classical, continuous classical or quantum
  ensemble space satisfies the axioms. These are reused by everything else.
- No-go results: something holds, or cannot hold, for every way of resolving the choices that are
  still open.
- Witnesses: a concrete model satisfies the axioms and has, or lacks, a property. This includes
  the minimal counterexamples of `aop-counterexample-diagnose` and the cases that show two pieces
  of a problem map to be independent.

**No: it is about an object a note introduced** (a new notion, a construction, a candidate axiom)
or about properties of such an object. Formalize it only once the authors have taken up the
object. Evidence for that, in this order: an entry under "Decisions taken" in
`book-problems/<ID>/<ID>-map.md`; the object appearing in the book's source on the authors'
branch; the user saying so.

Three situations follow.

| Situation | Lean |
|---|---|
| Open-ended problem with no problem map, or a map the authors have not answered | Framing-independent statements only. Define no new notion in Lean. If there is no map, `aop-problem-explore` comes first. |
| Sharp question inside the book's definitions (a conjecture, an equivalence) | The full chain, if the rule in the next section points to Lean. |
| Object accepted by the authors | The full chain: the definition, its theorems, the standard cases, with exact hypotheses. |

If the user asks for a formalization that is not cleared by this, do not refuse and do not
silently comply. Say in two lines which statements are framing-independent and which depend on an
object the authors have not accepted, and ask whether to formalize all of it or only the first
kind. The user decides. The same check applies before a formalization follows a note into a
follow-up of a follow-up: look at the status of the object at the root of the chain.

Lean that already exists for an object not yet accepted stays where it is. It is evidence, and its
framing-independent parts can be cited in a problem map.

## Lean or a script

Once a statement is cleared:

- **Lean 4** for infinite-dimensional analysis, topology, measure theory, functional analysis,
  axiomatic derivations, inequalities and variational statements, and impossibility or
  counterexample proofs. A script can only test truncations there, and informal proofs hide gaps
  in continuity, convergence, domains, integrability and null sets.
- **Exact-arithmetic SymPy (`*-check.py`) and no Lean** for finite-dimensional tensor and
  coordinate algebra, Poisson brackets, identities of differential forms, first-order
  perturbation theory and closed-form examples. The script already checks the calculation, and
  Lean would add index bookkeeping with little chance of finding an error.
- **Counterexamples:** explore and tune with SymPy, then certify in Lean.
- Come back to Lean for an algebraic note if an axiomatic question in it gets solved later.

## Scope when formalizing

1. **The new core and the counterexamples first.** Do not stop for large textbook prerequisites
   that Mathlib lacks. Take a standard theorem as an explicit hypothesis and formalize what the
   note builds on it.
2. **Reuse what the repository has.** Look in `ForMathlib/`, `ForPhyslib/`, `briefs/` and the
   existing book-problem libraries before defining anything.
3. **Every hypothesis Lean forces is a finding.** An extra regularity, positivity, integrability,
   connectedness or domain condition means the informal statement was false or unproved without
   it. Put it into the note, and run `aop-counterexample-diagnose` on it: is there a case where
   the hypothesis fails and the conclusion with it?
4. **Keep the record.** The note's directory holds a `formalization-log.tex` that maps each
   statement of the note to its Lean name, lists where the formal version differs from the note,
   and lists what is not formalized. Results are recorded only if `#print axioms` shows nothing
   beyond the three standard axioms. Logs stay out of issue summaries: there, one line says what
   is checked and where (`aop-lesson-writer`).
