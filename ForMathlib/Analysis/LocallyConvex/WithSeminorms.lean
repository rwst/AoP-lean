/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Seminorm families that bound each other along a cycle

`Seminorm.IsBounded p q f` says that every seminorm `q i ∘ f` is bounded by finitely many of the
`p j`. The relation is transitive (TauCeti's `Seminorm.IsBounded.comp`), so equivalence of
seminorm families can be shown along a cycle `p → q → r → p`.

## Main results

* `WithSeminorms.congr_of_cycle`: if `p` bounds `q`, `q` bounds `r` and `r` bounds `p` (all via
  the identity), then all three families generate the same topology.
-/

@[expose] public section

namespace WithSeminorms

variable {𝕜 E ι ι' ι'' : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Three seminorm families that bound each other along a cycle generate the same topology. -/
theorem congr_of_cycle {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 E ι'}
    {r : SeminormFamily 𝕜 E ι''} [TopologicalSpace E] (hp : WithSeminorms p)
    (hpq : Seminorm.IsBounded p q LinearMap.id) (hqr : Seminorm.IsBounded q r LinearMap.id)
    (hrp : Seminorm.IsBounded r p LinearMap.id) : WithSeminorms q ∧ WithSeminorms r :=
  ⟨hp.congr hpq (hrp.comp hqr), hp.congr (hqr.comp hpq) hrp⟩

end WithSeminorms
