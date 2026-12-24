---
name: aop-lesson-writer
description: Write up results for the authors of the book "Assumptions of Physics" so that they can be taken in at a glance. Two outputs. (1) A one-page issue summary in GitHub Markdown that goes with a note, a Lean result or a set of earlier notes. (2) Book-native LaTeX for a branch of the book, either a "Lessons learned" subsection (insight plus one minimal example) or definitions and propositions in the chapter's own environments and notation. Use whenever something is about to be posted to a book issue or pull request, when the user asks for a summary, synthesis, reply, lesson, insight or book text, when a note is said to be too long or to have too many symbols, and at the end of every aop-problem-note run.
argument-hint: "<note ID or result> [summary | lesson | book text]"
---
<!-- (C) 2026 Ralf Stephan, in collaboration with Antigravity and Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Writing for the authors of *Assumptions of Physics*

The readers are the book's authors. They read an issue in minutes, between other things, and they
think in the book's notation. A fifteen-page note attached to an issue is skimmed, and whatever is
not on its first screen is not seen. So every result reaches them in two layers: a one-page
summary they read, and the note, script and Lean files behind it that they consult when they want
to check something. Text meant for the book itself is a third thing, written only for what the
authors have confirmed.

## Part 1: the issue summary

Write `book-problems/<ID>/<ID>-summary.md` (for a follow-up note `<NOTE>-op<N>-summary.md`), at
most one page: about 400 words and one table. Start the file with the repository's three-line CC0
header in an HTML comment (as at the top of this skill, with the current year and "in
collaboration with Claude Code").

```markdown
# <Title>: summary

1. <Headline statement.>
2. <Headline statement.>
(Two to four.)

<One table or map: cases against properties, pieces against options, or a chain of equivalences.>

**Checked.** <One or two lines: what the exact-arithmetic script asserts, which statements are in
Lean and in which file, and what is not checked.>

**For the authors.** <What needs their decision or confirmation, as questions.>

**Behind this.** <The note, the script, the Lean files, by path.>
```

How to write it:

- **Headlines are results, not a table of contents.** "The entropy is not determined by the convex
  structure", not "Section 3 studies the relation between entropy and convex structure". Lead
  with the statement that changes what the authors can do next. If the result is a failure, lead
  with what the failure shows (see `aop-counterexample-diagnose`).
- **Answer in the authors' frame.** If they have framed the problem themselves, in the issue
  thread or in the book, organize the summary by their distinctions and place each result under
  the distinction it bears on, including the results that bear on none. Do not ask them to
  translate from the note's frame into theirs. The same holds when summarizing several earlier
  notes at once.
- **Name results by content.** "Three orthogonal ensembles are enough for the entropy to be
  unique", with "(Theorem N of the note)" after it. A bare theorem number sends the reader into
  the PDF.
- **The book's symbols only,** and at most three of the note's own, each explained in passing. If
  the summary needs more, the headline is not yet understood well enough to be stated plainly.
- **Say what is not known.** A summary that hides the open part costs more trust than it gains.
- **GitHub math.** `$…$` and `$$…$$` with plain LaTeX. GitHub knows none of the book's macros, and
  its Markdown pass damages some LaTeX: write `\mathsf{e}`, `\mathcal{E}`, `\lbrace`, `\rbrace`
  for braces, `\lt`, `\gt` for the order signs, and `\lvert x\rvert` for `|x|`, which would
  otherwise split a table cell.

Posting is the user's step. Give them the path of the summary and of the PDF to attach.

## Part 2: text for the book

Write book text only for what the authors have confirmed: a decision recorded under "Decisions
taken" in the problem's `<ID>-map.md`, a request in the issue, or the user saying so. For anything
else, offer the insight in the issue summary and let them pick it up.

**Read the target first.** The source is the repository `assumptionsofphysics/book`, normally
cloned at `../book`. Fetch, and read the chapter on the branch the authors are working on. Use the
chapter's own macros (defined at the top of the chapter file, for example `\ens`, `\Ens` in the
ensemble chapter), its symbols and its label prefix (`pm-es-…`, `rp-cm-…`). Never rename a book
symbol. Read the neighbouring text so that the new text continues it.

**A lesson** goes into the chapter's section "Lessons learned", which collects what earlier
attempts taught. Its form:

```latex
\subsection{<Short title>}\label{<prefix>-lesson<CamelCaseName>}

\begin{insight}
	<One sentence. Typically: A does not determine B, or A and B are distinct requirements.>
\end{insight}

<A short paragraph: why one might expect otherwise, and where the expectation comes from, for
instance the standard cases in which the two things coincide.>

\begin{example}[<Title>]
	<One minimal example in a standard case, with almost no notation of its own, worked through to
	the point where the two things come apart.>
\end{example}

<A closing paragraph: what additional choice or condition is therefore needed, or what remains an
open question.>
```

Keep it between 250 and 500 words. One insight per lesson; a second insight is a second lesson.

**Main text** follows the chapter's rhythm: the physical motivation in prose, then a `mathSection`
holding the formal statement (`axiom`, `defn`, `prop`, `thrm`, `coro`, `conj`) with a
`justification` for an axiom or definition (why physics requires it) or a `proof`, then a check
that the standard cases satisfy it. Other environments in use: `lemma`, `remark`, `rationale`,
`example[Title]`.

**Statements** start with one or two plain sentences on what they mean physically. A statement
uses at most four symbols the chapter does not already have. Constants, cut-offs and auxiliary
functions stay inside proofs. A statement that needs more is several statements.

**Mechanics.** Work in the book clone on a branch off the authors' working branch, named like the
existing ones (`resolve/<topic>` for an open problem, `fix/<topic>` for a slip), with commit
messages in the book's style (`EnsembleSpaces: <what was added>`). Compile the chapter through its
`art_<chapter>.tex` wrapper and fix errors and unresolved references. Pushing and opening the pull
request are the user's steps.
