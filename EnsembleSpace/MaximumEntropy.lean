/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.NonLocallyConvex

/-!
# The maximum of the entropy on a compact convex set

On a compact convex set of ensembles that is not empty, exactly one ensemble has the largest
entropy. It exists because the entropy is continuous, and it is unique because the entropy is
strictly concave.

## Main results

* `EnsembleSpace.existsUnique_forall_entropy_le`.
-/

open Convexity unitInterval

public section

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {K : Set X}

/-- **The maximum of the entropy** on a compact convex set is attained by exactly one ensemble. -/
theorem existsUnique_forall_entropy_le (hK : IsCompact K) (hconv : IsMixConvex K)
    (hne : K.Nonempty) : ∃! a, a ∈ K ∧ ∀ b ∈ K, entropy b ≤ entropy a := by
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne continuous_entropy.continuousOn
  refine ⟨a, ⟨ha, hmax⟩, fun b ⟨hb, hb'⟩ => ?_⟩
  have h1 : entropy a = entropy b := le_antisymm (hb' a ha) (hmax hb)
  have h2 := entropy_mix_ge half b a
  have h3 : entropy (mix half b a) ≤ entropy a := hmax (hconv half b a hb ha)
  rw [← h1, ← add_mul, coe_add_coe_symm, one_mul] at h2
  rcases eq_of_entropy_mix_eq half b a (by
    rw [← h1, ← add_mul, coe_add_coe_symm, one_mul]
    exact le_antisymm h3 h2) with h | h | h
  · exact h
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact absurd (congrArg Subtype.val h) (by norm_num)

end EnsembleSpace
