<!-- (C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/ -->

# The hydrogen atom as an ensemble space: problem map

A quantum vector space is defined by its observables *(book, `mr-fa-quantumVectorSpaceDefinition`,
branch `master`, commit `dce43a3`)*. For position and momentum it is the Schwartz space
$\mathcal{S}(\mathbb{R}^3)$. This map asks which space belongs to the hydrogen atom. It compares
four answers and recommends none.

## What we want to understand

Which preparations of a hydrogen atom are there? We ask that they include the bound states, that
the time evolution turns preparations into preparations, and that each has finite entropy. For the
Schwartz space this fails: the ground state is not in it, because its mean of $P^6$ is infinite
*(QM3-op3, open item 2)*.

## Four insights

1. **With a point nucleus, the Hamiltonian and the position cannot both act on a space that contains
   the bound states.** The same holds for the Hamiltonian and the momentum. *(argued, appendix 1;
   for all three together: Roberts 1966, Theorem 2)*
2. **The conflict needs both a point nucleus and all powers of the energy.** Give up either one,
   and one space serves the atom with and without external fields. *(argued, not reviewed)*
3. **Finite entropy needs only a finite mean energy and a finite mean square distance.** The higher
   powers of the energy add no control of the entropy. They fix the shape of the state at the
   nucleus. *(argued, appendix 2)*
4. **With a point nucleus and all powers of the energy, the space of states depends on the forces.**
   Another nuclear charge or a uniform electric field needs another space. *(argued, appendix 3)*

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
are bound differ from Route 1 only in piece 4. Whether they are the space of Route 4 is
*(not checked)*. A free particle does not show the
conflict: without a nucleus, all powers of energy and distance give the Schwartz space again, and
position, momentum and energy act on it.

## What each route gives and costs

| | 1. Point, all powers | 2. Finite size | 3. Finitely many powers | 4. Bound only |
|---|---|---|---|---|
| Fits the book's definition | yes, with infinitely many defining observables | yes, it is $\mathcal{S}(\mathbb{R}^3)$ | no | not examined |
| Evolution stays in the space | yes | yes | yes | yes |
| Finite entropy | yes | yes | yes | yes |
| Position and momentum act | no, their means are finite | yes | no, their mean squares are finite | no |
| Another charge or a uniform field | another space | same space | same space | another space |
| Mean of $P^6$ | infinite if the electron can be at the nucleus | finite, grows like $1/\varepsilon$ | can be infinite | as in Route 1 |

What stands in for position in Route 1 is a position that is blind at the nucleus, for example
$\tilde X_i = x_i\,e^{-a^2/2r^2}$ with the Bohr radius $a$. It agrees with $x_i$ far away, and all its
derivatives vanish at the nucleus. Route 2 comes back to the point nucleus as
$\varepsilon \to 0$: at each time the evolutions converge, with an error of at most the order
$\sqrt{\varepsilon}$, uniformly on ensembles with bounded mean of $H^2$. The high moments of the
momentum do not converge. Sources and status of the entries are in appendix 4.

## Which power of the energy does what

Each row adds a requirement to the rows above. The mean of $r^2$ is finite throughout.

| Finite mean of | What it gives | What it demands at the nucleus |
|---|---|---|
| $H$ | finite entropy; the means of position and momentum obey Ehrenfest's equations | nothing |
| $H^2$ | the limit $\varepsilon \to 0$ is uniform | nothing, and the condition is the same for every charge |
| $H^3$ | | Kato's cusp: for states without angular momentum, slope over value is $-1/a$. A Gaussian fails, and so does the ground state of another charge |
| $H^6$ | | a uniform field now matters: the ground state without the field fails |
| all powers | the book's definition can be met | half of the shape of the state is fixed, and it depends on the charge |

## What is already decided

- **Forced.** If the definition is kept as it stands, so that defining observables map the space to
  itself, and the Hamiltonian is one of them, then all powers of $H$ are finite, and Route 3 is out.
  If the nucleus is also a point and the ground state is in the space, a smooth function of position
  can act only if all its derivatives vanish at the nucleus *(argued, appendix 3; for functions of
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
   the place of the proton, and no experiment has found a size for either *(standard, cited from
   memory)*. But the Schrödinger equation itself is not reliable below the reduced Compton wavelength
   of the electron, $\hbar/m_e c \approx 386$ fm, more than 400 times the radius of the proton, so the
   shape of the state at a point nucleus is a property of the model and not a tested fact about the
   atom *(standard, cited from memory)*.
2. Must every power of a defining observable have a finite mean? Is there a procedure that verifies a
   finite mean of $H^3$, or is this a convenience of the mathematics? (Route 1 or 3)
3. May the space of states depend on the forces? Then switching on a field changes what the
   system is.
4. Must position and momentum act on the space, or is it enough that their means are finite?
5. Is an ionized atom still a hydrogen atom? (Route 4 or the others)

Worth leaving open until then: which space is *the* space of the atom, and whether invariance under
the evolution belongs in the definition.

Sharp enough to work out now, whatever is decided:

- complete proofs for the Route 1 entries that are marked as argued;
- whether the space of Route 3 is also kept by the evolution with an external field;
- whether two Hamiltonians that differ by a smooth field share any states besides those that
  vanish at the nucleus with all derivatives. Insight 4 only says that they do not share the
  ground state;
- Route 4, which nobody has examined here, and its relation to Route 1.

## Appendix: checks (skip on first reading)

Notation: $H = P^2/2m - \kappa/r$ with $\kappa = e^2/4\pi\epsilon_0$, ground state
$\psi_0 \propto e^{-r/a}$, $E_h = \kappa/a$. "Checked" means exact computer algebra. None of the
arguments has been reviewed. Complete proofs and scripts are to follow in the document on the atom.

1. **Insight 1 on the ground state.** $H\,\partial_x\psi_0$ contains $(x/r^3)\,\psi_0$, of size
   $1/r^2$, which is not square integrable. $H x\,\psi_0$ contains $\partial_x\psi_0$, so $x$ fails
   one step later *(checked)*.
2. **Insight 3.** $P^2/4m - \kappa/r$ is the atom with twice the mass, so
   $H \ge P^2/4m - E_h$. Hence $H + E_h + E_h r^2/a^2$ is at least the Hamiltonian of an oscillator,
   and finite means of $H$ and $r^2$ bound the entropy by that of an oscillator with
   finite mean energy. The same inequality bounds the mean square velocity by
   $4\,(\langle H\rangle + E_h)/m$.
3. **Insight 4 and the powers.** Write a state of angular momentum $\ell$ as
   $r^\ell(c_0 + c_1 r + \dots)$. If all powers of $H$ are finite, the energy fixes $c_1, c_3, \dots$
   from $c_0, c_2, \dots$, starting with Kato's $c_1 = -c_0/((\ell+1)a)$ *(checked for
   $\ell \le 3$ and seven conditions)*. If $g$ is smooth and some derivative of $g$ at the nucleus is not zero, $g\,\psi_0$ breaks
   these conditions: each application of $H$ raises the ratio $-a\,c_{\rm odd}/c_{\rm even}$ of its
   leading terms, which starts at 1, while Kato needs $1/(\ell+1)$ at the end *(argued; the ratios
   checked for $\ell \le 5$)*. If $H$ and $H + W$ both act, so does $W$; apply this to $g = W$. First infinite means
   *(checked)*: $H^3$ for a Gaussian and for $e^{-2r/a}$; $H^4$ for $z\,\psi_0$, hence
   $(H + Fz)^6$ for $\psi_0$ with a uniform force $F$.
4. **Sources of the route table.** *Evolution:* Route 1, Hunziker 1966, Theorem 1, and Radin and Simon
   1978, Theorem 4.1; Route 2, Hunziker, Theorem 2, for smooth bounded potentials with bounded derivatives (a nucleus with a sharp
   surface is not covered); Route 3, Radin and Simon, Theorem 2.2, who call their proof formal;
   Route 4, immediate. *Entropy:* Routes 1 and 3, item 2; Route 2, QM3; Route 4, there are $n^2$
   states of level $n$. *Definition:* Route 1 *(argued)*: products of $H$ and $\tilde X_i$ are added
   to the defining observables, since their commutators do not close. *Limit
   $\varepsilon \to 0$:* convergence for another cut-off, Dubin 1985; the
   order $\sqrt\varepsilon$ *(argued, for $-\kappa/\sqrt{r^2+\varepsilon^2}$)*. *$P^6$:* infinite if the density at the nucleus is not zero, from Radin and Simon, proof of
   Theorem 3.1; growth $1/\varepsilon$ *(numerical, down to $\varepsilon = a/100$)*. *Ehrenfest:* pure states
   with finite mean of $H^2$ and $r^2$, Friesecke and Koppen 2009, Theorem 1.3; ensembles with finite mean of $H$
   and $r^2$ *(argued)*.

**References.** W. Hunziker, J. Math. Phys. 7 (1966) 300. J. E. Roberts, Comm. Math. Phys. 3 (1966)
98. C. Radin and B. Simon, J. Differential Equations 29 (1978) 289. D. A. Dubin, J. Phys. A 18 (1985) 1203.
G. Friesecke and M. Koppen, arXiv:0907.1877. S. Fournais, J. Lampart, M. Lewin and T. Ø. Sørensen,
arXiv:1603.02219. QM3 and QM3-op3: notes in `book-problems/QM3/`.
