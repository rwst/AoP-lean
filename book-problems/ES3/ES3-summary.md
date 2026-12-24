<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Convex integrals of ensembles: summary

Read against `pm-es-lessonAffineUniformConvergence` (`371e69d`), the note does this:

1. **It answers the problem for one choice of the lesson's first two questions, not in general.**
   It lets every affine quantity with values in $[0,1]$ count, and all of them converge at once:
   the mixing distance of #39 is exactly that closeness (ES4-op1, Proposition 6). For this choice
   every selection $p$ has a convex integral in the completion. It does not depend on the
   partitions or on the representatives, and every bounded statistical quantity takes its average
   on it (Theorem 5). Limits in the topology of the ensemble space are identified with it only
   if those quantities are all continuous (Theorem 5(c)).
2. **Whether the integral is an ensemble is the lesson's third question, and the entropy decides
   it.** In the discrete classical and the quantum case the integral is an ensemble exactly when
   its entropy is finite (Theorem 14). This can fail for a countable selection among procedures
   that converge to one ensemble (Example 16), so an ensemble space is not closed under integrals
   even over compact sets.
3. **Once the entropy has to be continuous as well, the limit depends on which procedure stands
   for a cell.** The cells can shrink while the entropy of the approximations diverges
   (Example 15). The mechanism is the one that rules out local convexity there (ES1, Theorem 18).
4. **Unbounded quantities are outside the note.** The book's box with $i$ particles at probability
   $6/(\pi^2 i^2)$ has an integral in the note's sense although its mean number is infinite
   (Remark 19).

| Question of the lesson | What the note assumes | What it shows | Checked by |
|---|---|---|---|
| Which quantities are continuous | The bounded affine ones, all of them | Their averages are reproduced (Theorem 5(e)) | Lean |
| Which families converge together | All bounded ones at once | The integral exists and is independent of partitions and representatives (Theorem 5(a), (b)) | Lean |
| Is the space complete | Nothing: it works in the completion | An ensemble exactly when the entropy is finite, in the discrete classical and quantum cases (Theorem 14, Example 16) | Script |
| Outside the lesson: the entropy is continuous | The coarsest such topology | Small cells are not enough (Example 15); partitions weighted by entropy suffice (Theorem 14(c)) | Script |

**Checked.** Sections 3 and 4 of the note (Theorem 5, Lemma 8, Theorem 9) are in Lean. Section 5
(Theorem 14, Examples 15 and 16) is verified by the exact-arithmetic script only and uses cited
inputs; it is not in Lean.

**For the authors.** "Resolves" in the title of this issue claims too much, and the note's
closing suggestion for the book assumed that the mixing distance would be adopted: please
disregard it. What is specific to integrals, beyond the lesson, is in the problem map
(`ES3-map.md`). Its two main questions: Is drawing the procedure at random from a continuum a
preparation, or a way of describing ensembles obtained otherwise? Must the output be insensitive
to which procedure stands for a small cell?

**Behind this.** `book-problems/ES3/ES3.tex` (the PDF attached above), `ES3-check.py`,
`EnsembleSpace/ConvexIntegral.lean`, `EnsembleSpace/EntropyDilution.lean`, and the map
`book-problems/ES3/ES3-map.md`, all in `rwst/AoP-lean`.
