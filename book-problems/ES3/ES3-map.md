<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# Convex integrals of ensembles: problem map

Open problem `pm-es-ConvexIntegralProblem` of *Assumptions of Physics* (book source: branch `3.x`,
commit `371e69d`). This is a map of the problem. It proposes no solution. It takes the lesson
`pm-es-lessonAffineUniformConvergence` as given and is limited to what integrals add to it.

## What the book wants to understand

A device can draw the procedure it runs at random from a continuum: the book's equal mixture of
the whole sphere of a qubit, or the uniform distribution on $[0,1]$ as a mixture of all point
distributions. The book asks whether the output of such a device is the limit of the outputs of
coarser devices, which group the settings into countably many cells $A_i$ and run one procedure
$\mathsf{a}_i$ per cell. It asks what "finer" must mean for the limit not to depend on the cells
or on the procedures chosen in them.

## The pieces

1. **What the integral has to reproduce.** For which statistical quantities $F$ must
   $F(\int \mathsf{e}\,dp) = \int F\,dp$ hold? This is the lesson's first question (which
   quantities are continuous). It decides which selections $p$ can have an integral at all.
2. **How the coarse devices approach it.** One quantity at a time, or a family of quantities at
   once? This is the lesson's second question. It also fixes what a fine partition is: one on
   whose cells the family varies little. "Finer" is therefore not a separate choice.
3. **Whether the limit is an ensemble.** This is the lesson's third question (completeness), with
   one addition: the entropy is continuous but not affine, so it is not reproduced on average and
   can diverge.
4. **Whether drawing from a continuum is a preparation.** This is new with integrals, and it is
   physical. It decides whether closure under integrals is a requirement on ensemble spaces or a
   convenience of description.

The integral adds no mathematical choice to the three of the lesson. It adds piece 4, and ties
between the three choices that are listed under "What the axioms already decide".

## Where the pieces coincide and where they come apart

| | Selection | 1 Quantities | 2 Approach | 3 Space | Integral |
|---|---|---|---|---|---|
| A | A point of $[0,1]$ drawn uniformly | averages of continuous functions | one at a time | compact | the uniform distribution |
| B | The same | every bounded quantity | all at once | complete | not posed |
| C | $i$ particles with probability $6/(\pi^2 i^2)$ | bounded | all at once | finite entropy | exists |
| D | The same | bounded, and the number | all at once | finite entropy | none |
| E | Procedures converging to one ensemble | bounded | all at once | all countable distributions | a distribution |
| F | The same | bounded | all at once | finite entropy | not an ensemble |

In the finite-dimensional standard cases the space is compact, every quantity is bounded and so is
the entropy. All readings then give the same integral and it is always an ensemble, which is why
the book could speak of the equal mixture of the whole sphere without a definition. C and D differ
only in piece 1, E and F only in piece 3. A and B change pieces 1 and 2 together; that the two can
be changed separately is the content of the lesson. A is the setting of the book's sentence that
the uniform distribution is a convex integral of point distributions. In B, the setting of the
lesson's example, that sentence fails (appendix 2).

## What the axioms already decide

- **Forced.** (a) A measure has no order. If the integral over a countable selection is to be the
  infinite mixture, the mixture cannot depend on the order of its terms. If a selection may also
  be conditioned on a set of settings, its submixtures exist *(argued here)*. These are the two
  properties the book leaves undecided *(book, "Finite and infinite mixtures")*. (b) If closeness
  is given by seminorms, two coarse devices with cells of size $\epsilon$ and $\epsilon'$ differ
  by at most $\epsilon+\epsilon'$, whatever procedures they run *(argued, appendix 1; for all
  bounded quantities at once: checked, ES3 Theorem 5(a), `EnsembleSpace/ConvexIntegral.lean`)*. The
  limit is then independent of cells and procedures, and its existence is a matter of
  completeness and of the finite averages of piece 1.
- **Excluded.** (a) In infinite dimension, for a topology that makes the entropy continuous and
  is no finer than the one given by all bounded quantities at once together with the entropy:
  small convex neighbourhoods *(checked, ES1 Theorem 18(a), `EnsembleSpace/NonLocallyConvex.lean`;
  it assumes the entropy bounded below)*. The independence from the procedures goes with them
  in the discrete classical case: the cells can shrink while the entropy of the coarse outputs
  diverges *(checked, ES3 Example 15, `ES3-check.py`; not in Lean)*. (b) Closure under integrals over compact sets, which Choquet
  theory has: row F *(checked, ES3 Example 16, script; not in Lean)*. (c) An integral for a
  selection over which a continuous quantity has no finite average: row D *(book, "Finite and
  infinite mixtures"; argued here: the quantity would take the limit of the partial averages)*.
- **Free.** Piece 4. Which quantities beyond the bounded ones are continuous. Whether the output
  must be insensitive to the procedures chosen in the cells.

## What an answer would have to look like

- *Exactly which selections have an ensemble that reproduces every average?* Necessary: every
  continuous quantity has a finite average over the selection, and the result has finite entropy,
  which is at least the average entropy *(ES3 Proposition 11; standard cases, with a cited
  input)*. The axioms provide neither.
- *Exactly when do the coarse devices converge to it, whatever procedures they run?* Seminorms
  and completeness suffice (above). Whether seminorms are necessary is *(not checked)*.

The notion must not depend on the sequence of partitions or on the representatives *(book)*, on
an enumeration, or on a particular distance: by the lesson, "fine" has to come from the families
of quantities that converge together. The constructions at hand each fix the pieces silently:

| Construction | What it fixes |
|---|---|
| Resultant *(book, "Connection to Choquet theory")* | Continuous quantities, one at a time; existence by compactness |
| Limit for the mixing distance *(ES3 Theorem 5, Lean)* | All bounded quantities at once; exists in the completion; blind to the entropy and to unbounded quantities |
| Limit in the coarsest topology with $S$ continuous *(ES3 Theorem 14, script)* | Adds the entropy; small cells are not enough, partitions weighted by entropy suffice |

## What can be measured

| Object | Procedure or verifiable statement? | Consequence |
|---|---|---|
| Drawing the setting from a continuum | A procedure if the selector is a device; a description if it only re-expresses an ensemble | Decision 1 |
| Coarse device, one procedure per cell | A procedure: a real selector has finite resolution | Its output should approach the ideal one: decision 2 |
| Average of $F$ over the selection | Verifiable: $F$ measured on the output | A selection with an infinite average is not a preparation |
| Order of the settings | None exists on a continuum | Decision 4 |

## Decisions for the authors

1. Is drawing the procedure at random from a continuum a preparation, so that its output must be
   an ensemble, or a way of describing ensembles obtained otherwise?
2. Must the output be insensitive to the resolution of the selector, that is, to which procedure
   stands for a small cell? In the coarsest topology that makes the entropy continuous it is not.
3. Which averages must the integral reproduce beyond the bounded ones (number, energy, moments)?
   Each one removes selections, and in rows A and B the choice decides whether the uniform
   distribution is a mixture of points at all.
4. Should the integral over a countable selection be the infinite mixture, and may a selection
   be conditioned on a set of settings? Then order cannot matter and submixtures exist, which
   settles the two properties left open for infinite mixtures.

Worth leaving open until then: the definition of the integral, the notion of refinement, and
closure under integrals as a requirement.

Sharp enough to work out now, all *(not checked)*:

- If the limit is independent of the procedures for every selection and every sequence of fine
  partitions, does the space have small convex neighbourhoods?
- Under the three axioms, can a convergent infinite mixture depend on the order of its terms?
  ES4 Theorem 15 covers one case.
- Do two admissible topologies on the same ensemble space, one finer than the other, have the
  same Borel sets, so that "selection" does not depend on pieces 1 and 2?
- For Schwartz ensembles with the polynomials in $q$ and $p$ as quantities: does a selection have
  an integral exactly when all its averages are finite?
- The continuous classical space, where the entropy is unbounded below (ES3 Remark 19).

The open items 2 to 4 of the ES3 note (partitions weighted by entropy) matter only if decision 2
is answered with no.

## Appendix: checks (skip on first reading)

1. **Seminorms make the procedures irrelevant.** Let $q$ be a seminorm on differences of
   ensembles, continuous for the topology, and let two partitions have cells of $q$-diameter at
   most $\epsilon$ and $\epsilon'$, with representatives $\mathsf{a}_i$, $\mathsf{a}'_j$. Put
   $r_{ij} = p(A_i \cap A'_j)$. For $r_{ij} \gt 0$ the two cells share an ensemble, so
   $q(\mathsf{a}_i - \mathsf{a}'_j) \le \epsilon + \epsilon'$. Hence
   $q(\sum_i p(A_i)\mathsf{a}_i - \sum_j p(A'_j)\mathsf{a}'_j) \le \sum_{ij} r_{ij}\,
   q(\mathsf{a}_i - \mathsf{a}'_j) \le \epsilon + \epsilon'$. The second step uses that $q$ of a
   mixture is at most the mixture of the $q$'s. That is convexity, and it is what fails in ES3
   Example 15.
2. **Rows A and B.** Let $\mathcal{E}$ be all probability measures on $[0,1]$ and $\mathsf{e}_x$
   the point distribution at $x$. In A the topology is that of the averages of continuous
   functions; $x \mapsto \mathsf{e}_x$ is continuous, $\mathcal{E}$ is compact, and the resultant
   of the uniform selection is the uniform distribution *(book, "Connection to Choquet theory")*.
   In B the closeness is total variation, in the form of the lesson: the supremum of
   $\lvert F(P) - F(Q)\rvert$ over affine $F$ with values in $[0,1]$. Point distributions are at
   distance 1 from each other, so no countable partition has small cells of positive probability,
   and $\mathcal{E}$ is not second countable. Moreover the weight of the part of a distribution
   that is not concentrated on points is an affine quantity with values in $[0,1]$, hence
   continuous. It is 0 on every $\mathsf{e}_x$ and 1 on the uniform distribution, so no averaging
   over point distributions reproduces it *(argued here)*.
3. **Sources of the rows.** A, B: appendix 2. C, D: *(book, "Finite and infinite mixtures")*;
   the mixture has finite entropy and infinite mean number (ES3 Remark 19). E, F: *(checked,
   ES3 Example 16, script)*: $\mathsf{f}_n = (1-\varepsilon_n)\delta_0 + \varepsilon_n\delta_n$
   converge to $\delta_0$, and a countable selection among them has an integral of infinite
   entropy. Finite dimension: *(checked, ES3 Proposition 18(a), script)*.
4. **Fine partitions exist.** An ensemble space is second countable *(book, `pm-es-axiomEnsemble`)*,
   so every cover by small open sets has a countable subcover, which can be made disjoint
   *(standard)*. For the mixing distance, which need not be continuous, this is ES3 Lemma 1 under
   a separability assumption *(checked, Lean)*.
5. **Branch.** Read from `origin/3.x` at `371e69d`. Literature was not consulted for this map.
