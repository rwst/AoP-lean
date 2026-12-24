<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# The free massive scalar field as a quantum vector space: summary

1. **The fields alone do not give finite entropy.** One particle in a mode drawn at random can have
   finite averages and infinite entropy (Proposition 4). Adding the energy does not help, because
   nothing limits where the particle is (Remark 5).
2. **Limiting the number, momenta and positions of the particles is enough.** One observable does
   it: $D$, the sum of $\ell^2\mathbf p^2/\hbar^2+\mathbf x^2/\ell^2$ over the particles, for any
   length $\ell$. The resulting space $V$ is the same for all inertial observers. All ensembles
   over it have finite entropy and form an ensemble space (Theorem 9, Corollary 11). In general, a
   field has finite entropy on all ensembles exactly when one particle of it does (Theorem 10).
3. **Finite entropy does not give eigenstates.** No field configuration has an eigenstate on $V$
   (Theorem 21). Smaller spaces have them, but each one we know gives up something else (table).
4. **The field at a point is a statistical quantity and not an observable.** Its average is finite
   on every ensemble over $V$, but every measurement with this average has infinite spread, also in
   the vacuum (Proposition 23).

| What must have finite moments | Finite entropy | (a) count condition | (b) same for all observers | (c) thermal and squeezed states of a mode |
|---|---|---|---|---|
| The energy | no | no | yes | yes |
| $D$, a sum over the particles: $V$ | yes | no | yes | yes |
| $G$, a product over the particles: $V_G$ | yes | yes | yes | no |
| $R$, a product over the modes: $V_R$ | yes | yes | no | yes |

The count condition of the note on eigenstates (`QM2.tex`) asks that the number of states up to a
value $E$ of some observable grows at most like a power of $E$.

**Checked.** Headlines 1 to 4 and columns (a) to (c) are in Lean, with two exceptions proved by hand
only: that $V_R$ depends on the observer, and which eigenstates it has. Scripts verify the formulas.

**For the authors.**

- What limits a preparation of a field: the moments of the particles' positions and momenta, as
  here, or a bounded region of space?
- Is the count condition a requirement, or a property that some systems have? The axioms on
  ensembles do not ask for it.

**Not known.**

- Whether one space can have (a), (b) and (c). Any two are compatible.
- Whether the ensembles of the fields in a bounded region have finite entropy.
- Which space belongs to mass zero, where the time evolution does not preserve $V$. Excluding
  momenta near zero is a candidate, but then fields averaged over a bounded region do not act on it.

**Behind this.** In `book-problems/QF1/`: `QF1.tex` (the numbers above), `QF1-op1.tex` (time
evolution, frames, Wightman's domain, mass zero), `QF1-check.py`, `QF1-op1-check.py`, and
`formalization-log.tex` with the names in Lean (`SchwartzEnsembles/FreeField/`).
