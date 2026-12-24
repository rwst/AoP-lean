---
name: aop-problem-explore
description: Map an open problem of the book "Assumptions of Physics" before anyone tries to solve it. Finds the separate questions bundled in the problem, what the book's axioms already decide, and the decisions left to the authors, and writes a short problem map with no solution and no Lean. Use this first whenever a book open problem asks for a notion, definition, axiom, characterization or generalization ("we need a notion of…", "we should understand whether…"), when the user says explore, map, delineate, frame or "understand the problem", when starting a pm-* open problem that has no map yet, or when a note keeps producing follow-up notes. Not for sharp conjectures or calculations (aop-problem-note).
argument-hint: "<open-problem label or note ID, e.g. pm-es-quantitySpectrum>"
---
<!-- (C) 2026 Ralf Stephan, in collaboration with Antigravity and Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Mapping an open problem of *Assumptions of Physics*

The job is to make the problem clear, not to solve it. The output is a short **problem map**: the
separate questions bundled in the open problem, what the book's axioms already decide about each,
and the decisions only the authors can take. The map recommends no definition, construction or
axiom, contains no long proof, and no Lean is written.

Why this comes first. The open problems that ask for a *notion* are not waiting for a clever
construction. The authors can usually see that some construction exists. What they cannot see at a
glance is which parts of the question are independent of each other, which are already settled by
the axioms, and whether an axiom is missing. A note that picks one construction and proves theorems
about it answers a question nobody has asked yet, hides the distinctions inside its proofs, and
invites follow-up notes about its own construction. A problem that is well delineated may rightly
stay open. That is a good result, not a failure.

## First: is the question open-ended or sharp?

Try to write down, before doing any work and using only definitions the book already has, the
exact statement that would be proved or computed.

- You can (a stated conjecture, an equivalence between defined notions, a derivation, a
  calculation): the question is sharp. Use `aop-problem-note`.
- You cannot without first choosing a definition, or several incompatible statements would each
  count as "the answer": the question is open-ended. Continue here.

Many problems are mixed. Map first. The last section of the map lists the sharp sub-questions that
can be worked out afterwards.

## Read before thinking

1. **The problem in the book.** The LaTeX source is the repository `assumptionsofphysics/book`; a
   clone normally sits next to this repository (`../book`). Read from the branch the authors are
   working on, with `git show <branch>:<file>`, not from whatever happens to be checked out. If
   the user did not name the branch, fetch and take the remote branch on which the chapter changed
   last, and state branch and commit in the map. Chapter files run to thousands of lines, so
   search: `grep -n 'openproblem'` finds the problem
   (`\openproblem{title}{label}{category}{tags}{video}{text}`), and the text after it, up to the
   next `\openproblem` or `\section`, belongs to it and often holds partial attempts and
   conjectures. Much of what the book says about a problem stands elsewhere, so also search the
   chapter for `\ref{<label>}`, for `draftcomment` and commented-out remarks, and for the key
   words of the problem text. Then read every definition the problem uses (follow the `\ref`s),
   the chapter's axioms, its review of the standard cases, and the section "Lessons learned". Note
   the book's symbol for everything you will mention. Chapter-local macros are defined at the top
   of the chapter file.
2. **The lessons as a model.** Each lesson in "Lessons learned" is one `insight` sentence, often
   of the form "A does not determine B" or "A and B are distinct requirements", with one minimal
   example and a paragraph on why one might have expected otherwise. A problem map is a set of
   candidate lessons of this kind for the problem at hand, plus the open decisions. Read two or
   three lessons to get the register.
3. **What this repository already has.** `grep -rl '<label>' book-problems/` finds earlier notes,
   and the Lean libraries may hold checked results. Use them as evidence for or against a claim of
   the map, and cite the statement. Do not let a construction from an earlier note set the frame.
   The map has to make sense to a reader who rejects that construction.
4. **The fields the authors name.** The tags of the problem name the mathematical fields the
   authors expect to matter. For each field, ask how its standard theory splits the notion into
   separately adjustable parameters. A mature theory has often done the factoring already.
   Translate its distinctions into the book's language and give the standard term once, in
   parentheses, so it can be looked up. If you cannot look a source up, say so and mark what you
   cite from memory.

## Finding the pieces

Work this out in scratch notes. Only the result goes into the map.

**Unbundle.** State the notion the problem asks for in one sentence and mark every place where
something is chosen or assumed. Choices hide in: which objects are admitted and which are left
out; what is given and what is derived; how things are compared, combined or approximated; what is
brought in from outside (a reference point, coordinates, a representation, an embedding into
something larger); whether the result is required to exist, to be unique, or to be closed under
some operation; which cases the notion has to cover. Each marked place is a candidate piece. Do
the same for what the problem takes as given. A structure that the problem mentions as already
there is usually itself built from choices, and if the notion asked for depends on it, those
choices are pieces as well.

**Vary one, hold the rest.** Two pieces are independent when one can be changed while the other
stays the same. Show it with two concrete cases that agree on one piece and differ on the other.
If no such pair can be found, either the two are one piece or something ties them together. Find
the reason: a tie that follows from the axioms is itself a result. Pieces need not stand side by
side. Often one can only be asked once another is answered. Then say so, put them in that order,
and show that the later one is still free for each answer to the earlier one.

**Find where they coincide.** When two pieces have always been treated as one, it is usually
because they coincide in the familiar cases. Say in which standard cases they coincide and what
makes them coincide there, and name the simplest standard case in which they come apart. This
tells the authors why the question was hard to see. It is often the most useful paragraph of the
map.

**Ask what the axioms already decide.** For each piece, and for each combination of options: is it
forced by the chapter's axioms and what has been derived from them, excluded by them, or free?
State forced and excluded combinations with a reason of two or three lines. They hold whatever is
chosen later.

**Ask what an answer must look like.** That some construction with the desired property exists is
rarely the question. The useful question is *exactly when* the property holds, in terms of the
structure the book already has. Necessary conditions matter most: a necessary condition that the
axioms do not provide is a candidate for a missing axiom. Ask also what the notion must not depend
on. If it has to make sense for every admissible choice of something, then no particular choice
can be the answer, however well it behaves.

**Factor the candidates.** If you find yourself listing candidate constructions side by side, do
not leave them as a list. Ask what is varied from one candidate to the next. The independent
choices that generate the list are pieces, and usually better ones than the entries of the list:
with them the authors can see candidates nobody has written down yet.

**Ask what can be measured.** The book justifies structure by what can be verified experimentally:
open sets are verifiable statements, so a quantity that can be measured must be continuous. For
each object the problem involves, say whether it corresponds to a procedure or a verifiable
statement (then the structure must reflect it), is a mathematical convenience (then it must not be
forced on the physics), or is undecided (then that is a question for the authors).

**Which cases to use.** Take examples from the cases the book itself works with, simplest first:
finite classical and finite quantum; discrete classical; continuous classical; quantum on a
separable Hilbert space; the Schwartz-space setting of the quantum chapter. The chapter's review of
standard cases and its examples section are the reference, and an example the book works out
counts as the book's own. Check in the book whether a standard case, with the structure it is
usually given, satisfies all the axioms; if it does not, say so where you use it. Build a
purpose-made example only when no standard case separates two pieces, mark it as purpose-made
where it first appears, and say in one line (the appendix will do) why no standard case would
serve. Keep in mind that the simplest cases are the ones most likely to hide a distinction.

**Argue little.** The evidence for a map is, in this order: what the book states, what standard
theory states, and only then what you argue yourself. An argument of your own that needs more than
five lines does not belong in a map. State the claim, mark it *(not checked)*, and list it among
the sharp sub-questions, where it can be worked out and verified properly. A map that rests on
more than about three newly argued claims has become a note without the checks a note gets.

**Attack the map.** Before writing, try to break each claim. For each claimed independence, look
for a hidden tie under the book's axioms. For each claimed obstruction, look for a case that
evades it. For each piece, ask whether it splits again. If the problem honestly does not split,
say so: a forced factorization is worse than none.

## The problem map

Write `book-problems/<ID>/<ID>-map.md`, where `<ID>` is the note ID of the problem (`ES2`, `CM6`,
…). A directory whose notes cite the label gives the ID; otherwise use the ID the user gave, or
ask for one. If the request joins two questions, write one map when they share pieces, and say
which piece belongs to which question. Begin the file with the repository's three-line CC0 header
in an HTML comment (copy it from the top of this skill, with the current year and "in
collaboration with Claude Code").

The file is GitHub Markdown, written so that it can be pasted into the problem's issue. Math goes
in `$…$` and `$$…$$` with plain LaTeX only, since GitHub knows none of the book's macros: write
`\mathsf{e}`, `\mathcal{E}`. GitHub's Markdown pass also damages some LaTeX, so write `\lbrace`,
`\rbrace` for braces, `\lt`, `\gt` for the order signs, and `\lvert x\rvert` for `|x|`,
which would otherwise split a table cell.

Use this structure:

```markdown
# <Title of the open problem>: problem map

Open problem `<label>` of *Assumptions of Physics* (book source: branch `<branch>`, commit
`<hash>`). This is a map of the problem. It proposes no solution.

## What the book wants to understand
At most three sentences, in the book's physical language (preparations, mixtures, verifiable
statements, variability). Not "what is to be proved".

## The pieces
1. **<Name>.** <The question this piece asks, in one sentence.> <One sentence: why it is separate
   from the others.>
2. …
(Two to five pieces, or the statement that the problem does not split.)

## Where the pieces coincide and where they come apart
| Case | <piece 1> | <piece 2> | <piece 3> |
|---|---|---|---|
| <standard case> | <option> | <option> | <option> |
Then two to four sentences: the cases in which pieces coincide and why, and for each piece the two
rows that differ only in it.

## What the axioms already decide
- **Forced:** … (reason, two or three lines)
- **Excluded:** …
- **Free:** …

## What an answer would have to look like
The problem restated as separate questions of the form "exactly when …?". What the notion must not
depend on. Conditions that are necessary and not provided by the axioms. Known constructions that
deliver the property, each with the piece it silently fixes. Options are listed side by side with
what each would give and cost; none is recommended.

## What can be measured
| Object | Procedure or verifiable statement? | Consequence |
|---|---|---|
(Three to five rows. If every row would read "undecided", drop the table and put the questions
under the decisions.)

## Decisions for the authors
Three to five questions that mathematics alone cannot settle, each answerable in a sentence.
Then: what is worth leaving open until they are answered, and which sub-questions are already
sharp enough to be worked out.

## Appendix: checks (skip on first reading)
Only what a claim above needs: a short calculation, an example, a citation.
```

Limits, with the reason for each:

- **About 900 words of running text from "What the book wants to understand" to "Decisions for
  the authors",** not counting headings, tables and status marks, **and at most 500 words of
  appendix.** The map is read in the issue, in a few minutes. These are targets: cut once, and do
  not spend further passes on a draft that is within a fifth of them. A draft far above them is
  proving instead of mapping.
- **"The pieces" must work alone.** A reader who stops after that section has the message.
- **Tables stay small.** At most six rows, one option per cell, and at most one table beyond those
  of the template. A cell that needs "(a) …, (b) …" is two rows, or a piece that is not yet
  cleanly separated. The paragraph under a table says what the table shows and nothing else.
- **The book's symbols, and in the main part at most six that are not in the book,** each
  explained where it first appears. Index letters and bound variables do not count. Every new
  symbol is something the reader has to hold in mind.
- **No argument longer than three lines in the main part, or five in the appendix.** A reason, not
  a proof.
- **Every claim carries its status,** in italics after the claim: *(book, `<label>` or section
  title)*, *(standard, with a citation)*, *(standard, cited from memory)*, *(argued here)* for a
  reason given on the spot, *(argued, appendix n)*, *(checked, script or Lean file)* or *(not
  checked)*. For a table, give the sources in the appendix, one line per row. Definitions need
  none. Cite the book by label or section title, since its numbering changes between versions.
  An unmarked guess reads as a fact, and one wrong fact costs the map its credibility.

## Check before finishing

Rewrite the map if any of these holds:

1. It recommends one definition, construction or axiom, or proposes edits to the book.
2. Two things that can be varied independently are presented as one, or a list of candidates
   stands where the choices that generate it should be pieces. Or the reverse: a claimed
   independence has neither two cases that witness it nor the mark *(not checked)*.
3. An example outside the standard cases appears without the line saying why no standard case
   would do, or the map rests on more than about three claims that only you have argued.
4. The first screen describes the map ("this note analyses…") instead of stating the pieces.
5. A limit above is missed by a wide margin.

## Then stop

Do not go on to proofs, a LaTeX note or Lean for the option you find most promising. Report to the
user: the path of the map, the pieces in one line each, the decisions for the authors, and the
sub-questions that are sharp. Posting the map to the issue is the user's step.

When the authors have answered, record it in the map under a heading `## Decisions taken`: date,
what was decided, in their words where possible. Later work reads this section to see what has
been cleared. A sharp question goes to `aop-problem-note`, a failed statement to
`aop-counterexample-diagnose`, a confirmed insight to `aop-lesson-writer`, and any Lean to
`aop-lean-gate`.
