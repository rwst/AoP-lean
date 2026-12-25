<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# The hydrogen atom as an ensemble space: problem map

A quantum vector space is defined by its observables *(book, `mr-fa-quantumVectorSpaceDefinition`,
branch `master`, commit `dce43a3`)*. For position and momentum it is the Schwartz space
$\mathcal{S}(\mathbb{R}^3)$. This map asks which space belongs to the hydrogen atom. It compares
four answers and recommends none. The proofs are in the document `hydrogen.tex` next to this file.
Its Chapters 1 to 4 have been reviewed. *(Updated 25 December 2026.)*

## What we want to understand

Which preparations of a hydrogen atom are there? We ask that they include the bound states, that
the time evolution turns preparations into preparations, and that each has finite entropy. For the
Schwartz space this fails: the ground state is not in it, because its mean of $P^6$ is infinite
*(QM3-op3, open item 2)*.

## Four insights

1. **With a point nucleus, the Hamiltonian and the position cannot both act on a space that contains
   the bound states.** The same holds for the Hamiltonian and the momentum. *(proved, Theorem 2.2;
   for all three together: Roberts 1966, Theorem 2)*
2. **The conflict needs both a point nucleus and all powers of the energy.** Give up either one,
   and one space serves the atom for every charge, with and without external fields. *(proved,
   Theorems 4.3 and 4.7)*
3. **Finite entropy needs only a finite mean energy and a finite mean square distance.** The higher
   powers of the energy add no control of the entropy. They fix the shape of the state at the
   nucleus. *(proved, Theorem 3.7)*
4. **With a point nucleus and all powers of the energy, the space of states depends on the forces.**
   Another nuclear charge or a uniform electric field needs another space. *(proved,
   Proposition 4.9)*

## The pieces

1. **Nucleus.** Is it a point, or does it have a finite size $\varepsilon$, so that the potential
   is smooth?
2. **Powers.** Must every power of the energy have a finite mean, or only the first few?
3. **Size.** What limits how large the atom can be: nothing, the distance $r$ from the nucleus, or
   the level $n$?
4. **States.** Do unbound states belong to the atom, or only the bound ones?

| Route | 1 Nucleus | 2 Powers | 3 Size | 4 States |
|---|---|---|---|---|
| 0. Energy alone | point | all | nothing | all |
| 1. Point nucleus, all powers | point | all | distance | all |
| 2. Nucleus of finite size | finite | all | distance | all |
| 3. Finitely many powers | point | up to $H^2$, $r^4$ | distance | all |
| 4. Bound states only | point | all | level | bound |

Route 1 differs from Route 2 only in the nucleus, from Route 3 only in the powers, and from Route 0
only in the size. Route 0 shows why piece 3 is needed: the bound states are infinitely many
independent states of bounded energy, so the entropy can be infinite. The states of Route 1 that
are bound differ from Route 1 only in piece 4. They include the space of Route 4 *(proved,
Proposition 3.11)*. Whether there are more is open. A free particle does not show the
conflict: without a nucleus, all powers of energy and distance give the Schwartz space again, and
position, momentum and energy act on it.

## What each route gives and costs

| | 1. Point, all powers | 2. Finite size | 3. Finitely many powers | 4. Bound only |
|---|---|---|---|---|
| Fits the book's definition | yes, with infinitely many defining observables | yes, it is $\mathcal{S}(\mathbb{R}^3)$ | no | yes, with the level as the only observable |
| Evolution stays in the space | yes | yes | yes | yes |
| Finite entropy | yes | yes | yes | yes |
| Position and momentum act | no, their means are finite | yes | no, their mean squares are finite | no |
| Another charge or a uniform field | another space | same space | same space | another space |
| Mean of $P^6$ | infinite if the density at the nucleus is not zero | finite, grows like $1/\varepsilon$ | can be infinite | as in Route 1 |

What stands in for position in Route 1 is a position that is blind at the nucleus, for example
$\tilde X_i = x_i\,e^{-a^2/2r^2}$ with the Bohr radius $a$. It agrees with $x_i$ far away, and all its
derivatives vanish at the nucleus. Route 2 comes back to the point nucleus as
$\varepsilon \to 0$: at each time the evolutions converge, with an error of at most the order
$\sqrt{\varepsilon}$, uniformly on ensembles with bounded mean of $H^2$. The high moments of the
momentum do not converge. Sources of the entries are in the appendix.

## Which power of the energy does what

Each row adds a requirement to the rows above. The mean of $r^2$ is finite throughout.

| Finite mean of | What it gives | What it demands at the nucleus |
|---|---|---|
| $H$ | finite entropy; the means of position and momentum obey Ehrenfest's equations | nothing |
| $H^2$ | the limit $\varepsilon \to 0$ is uniform | nothing, and the condition is the same for every charge. This is the last power for which it is |
| $H^3$ | | Kato's cusp: for states without angular momentum, slope over value is $-1/a$. A Gaussian fails, and so does the ground state of another charge |
| $H^4$, $H^5$ | | more conditions, which are the same with and without a smooth bounded field |
| $H^6$ | | a uniform field now matters: the ground state without the field fails |
| all powers | the book's definition can be met | half of the shape of the state is fixed, and it depends on the charge |

## What is already decided

- **Forced.** If the definition is kept as it stands, so that defining observables map the space to
  itself, and the Hamiltonian is one of them, then all powers of $H$ are finite, and Route 3 is out.
  If the nucleus is also a point and the ground state is in the space, a smooth function of position
  can act only if all its derivatives vanish at the nucleus *(proved, Theorem 2.13; for functions of
  $r$: Fournais et al. 2016, Theorem 5)*.
- **Excluded.** The Schwartz space for a point nucleus: its evolution leads out of it *(Radin and Simon
  1978, Theorem 3.1)*. The energy as the only observable, if the entropy must be finite (Route 0).
- **Free.** All four pieces. The definition does not ask that the evolution stays in the space, nor
  that the entropy is finite. We added both.

The atom also bears on the book's conjecture that finite expectations are preserved if and only if the
velocity is bounded *(book, chapter on quantum mechanics, "Probability on a continuum")*. Here the energy bounds the mean
square of the velocity, and the size grows at most linearly in time. Still, a finite mean of $P^6$
can become infinite. So the conjecture has to say which expectations it means.

## Decisions for the authors

1. Is the point nucleus part of the physics, or an idealization that may be replaced by a small
   nucleus whenever it causes trouble? (Route 1 or 2)
   A finite size is not always at hand: in positronium and muonium a positron or an antimuon takes
   the place of the proton, and no experiment has found a size for either *(positron: below
   $2.8\times10^{-19}$ m, Bourilkov 2000; antimuon: we know of no measurement)*. But the Schrödinger equation itself is not reliable below the reduced Compton wavelength
   of the electron, $\hbar/m_e c \approx 386$ fm, more than 400 times the radius of the proton, so the
   shape of the state at a point nucleus is a property of the model and not a tested fact about the
   atom *(numbers: Section 1.6)*.
2. Must every power of a defining observable have a finite mean? Is there a procedure that verifies a
   finite mean of $H^3$, or is this a convenience of the mathematics? (Route 1 or 3)
3. May the space of states depend on the forces? Then switching on a field changes what the
   system is.
4. Must position and momentum act on the space, or is it enough that their means are finite?
5. Is an ionized atom still a hydrogen atom? (Route 4 or the others) Route 4 is not the same as
   preparing atoms in any way and discarding the ionized ones: in general the atoms that are kept have
   an infinite mean of $r^2$, so they form no ensemble of any of the four routes *(proved, Theorem 5.10)*.

Worth leaving open until then: which space is *the* space of the atom, and whether invariance under
the evolution belongs in the definition.

Settled since the first version of this map:

- Two Hamiltonians for different charges, or that differ by a smooth field $W(r)$ with some
  non-zero derivative at the nucleus, share only states that vanish there with all derivatives *(proved, Theorem 2.17)*. So the change replaces
  every state in which the electron can be at the nucleus, not only the ground state.
- The space of Route 3 is kept by the evolution in electric fields, traps and a magnetic field
  *(known, Yajima 2015, Theorem 1.8; short proof, Theorem 4.7)*.
- Route 4 meets the definition, but in a trivial way: the level is its only defining
  observable, and nothing in the definition connects different levels *(Proposition 4.10)*.

Still open:

- whether two Hamiltonians that differ by a smooth field that is *not* a function of $r$, such as a
  uniform field, share any states besides those that vanish at the nucleus with all derivatives. That
  they do not share the ground state is proved;
- a definition that admits the space of Route 3;
- whether some finite list of defining observables that contains $H$ and closes under commutators gives
  the space of Route 1;
- which observable that connects the levels should be added in Route 4.

## Appendix: where the proofs are (skip on first reading)

Numbers are those of `hydrogen.tex`.

| Statement | Source |
|---|---|
| Insight 1 | Theorem 2.2 |
| Insight 2 | Theorems 4.2 and 4.3 (finite nucleus), 4.7 (finitely many powers) |
| Insight 3 | Theorem 3.7(1) |
| Insight 4 | Theorem 2.17, Corollary 2.15, Proposition 4.9 |
| Table of the powers | Theorems 3.7, 3.15 and 4.4, Theorem 2.7 with Example 2.8, Propositions 2.16 and 4.8 |
| Discarding the ionized atoms | Theorem 5.10 |
| The definition | Route 1, Theorem 3.5; Route 2, Theorem 4.2; Route 4, Proposition 4.10 |
| The evolution stays in the space | Route 1, Hunziker 1966, Theorem 1; Route 2, Hunziker, Theorem 2, with fields Theorem 4.3; Route 3, Ozawa 1991, Theorem 1, with fields Yajima 2015, Theorem 1.8, and Theorem 4.7; Route 4, immediate |
| Finite entropy | Theorem 3.7 for Routes 1 and 3; QM3 for Route 2; Proposition 4.10 for Route 4 |
| Limit $\varepsilon \to 0$ | Theorem 4.4; convergence for another cut-off, Dubin 1985 |
| Mean of $P^6$ | Proposition 2.4, Theorem 4.5; that it is infinite, from Radin and Simon 1978, proof of Theorem 3.1 |
| Ehrenfest's equations | Theorem 3.15; for pure states with finite means of $H^2$ and $r^2$, Friesecke and Koppen 2009, Theorem 1.3 |

A nucleus with a sharp surface is not covered: Route 2 needs a smooth potential.

**Checked by computer.** Exact computer algebra checks the formulas (scripts `hydrogen/check-01.py` to
`check-05.py`). In Lean are the algebra of the conditions at the nucleus, and what follows for ensembles,
entropy and evolution from the properties of one observable that combines energy and distance. That the
atom has these properties is proved in the document and not in Lean. Also in Lean are the Hamiltonian as a
self-adjoint operator, its ground state with the lowest energy, and the bound of the kinetic energy by the
energy. Details are in `hydrogen/formalization-log.tex`.

**References.** W. Hunziker, J. Math. Phys. 7 (1966) 300. J. E. Roberts, Comm. Math. Phys. 3 (1966)
98. C. Radin and B. Simon, J. Differential Equations 29 (1978) 289. D. A. Dubin, J. Phys. A 18 (1985) 1203.
G. Friesecke and M. Koppen, arXiv:0907.1877. T. Ozawa, Ann. Inst. H. Poincaré A 54 (1991) 43. K. Yajima,
arXiv:1508.05724 (2015). D. Bourilkov, arXiv:hep-ph/0002172 (2000). S. Fournais, J. Lampart, M. Lewin and T. Ø. Sørensen,
arXiv:1603.02219. QM3 and QM3-op3: notes in `book-problems/QM3/`.
