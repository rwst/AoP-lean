/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Tactic.Linarith.Frontend

/-!
# Maps that preserve binary convex combinations are affine

Over an ordered field, a map between convex spaces that preserves every convex combination of
two points preserves every finite convex combination. The proof splits off one point of the
support and argues by induction on the size of the support.

## Main results

* `Convexity.IsAffineMap.of_convexCombPair`: a map that preserves binary convex combinations is
  affine.
-/

public section

namespace Convexity

variable {R X Y : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [ConvexSpace R X] [ConvexSpace R Y]

/-- A map between convex spaces over an ordered field that preserves binary convex combinations
preserves all finite convex combinations. -/
theorem IsAffineMap.of_convexCombPair {f : X → Y}
    (hf : ∀ (s t : R) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (x y : X),
      f (convexCombPair s t hs ht hst x y) = convexCombPair s t hs ht hst (f x) (f y)) :
    IsAffineMap R f where
  map_sConvexComb w := by
    classical
    induction hn : w.weights.support.card using Nat.strong_induction_on generalizing w with
    | _ n ih =>
    obtain ⟨a, ha⟩ := w.support_weights_nonempty
    have hsum := Finsupp.add_sum_erase' w.weights a (fun _ r ↦ r) fun _ ↦ rfl
    rw [w.total] at hsum
    have hrest : 0 ≤ (w.weights.erase a).sum fun _ r ↦ r :=
      Finset.sum_nonneg fun x _ ↦ by
        by_cases hx : x = a
        · simp [hx]
        · rw [Finsupp.erase_ne hx]; exact w.weights_nonneg x
    by_cases h1 : w.weights a = 1
    · -- `w` is the point mass at `a`
      have hzero : w.weights.erase a = 0 := by
        have h0 : ((w.weights.erase a).sum fun _ r ↦ r) = 0 := by linarith
        rw [Finsupp.sum] at h0
        ext x
        by_contra hx
        have hxs : x ∈ (w.weights.erase a).support := Finsupp.mem_support_iff.2 hx
        have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ ?_).1 h0 x hxs
        · exact hx this
        · by_cases hy : y = a
          · simp [hy]
          · rw [Finsupp.erase_ne hy]; exact w.weights_nonneg y
      have hw : w = StdSimplex.single a := by
        rw [← StdSimplex.weights_inj, StdSimplex.weights_single, ← Finsupp.single_add_erase a
          w.weights, hzero, add_zero, h1]
      subst hw
      simp [StdSimplex.map_single]
    -- split off the point `a`
    set s := w.weights a with hs_def
    have hs0 : 0 ≤ s := w.weights_nonneg a
    have ht : 0 < 1 - s := by
      have : s ≤ 1 := by linarith
      exact sub_pos.2 (lt_of_le_of_ne this h1)
    let w' : StdSimplex R X :=
      { weights := (1 - s)⁻¹ • w.weights.erase a
        nonneg := fun x ↦ by
          by_cases hx : x = a
          · simp [hx]
          · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.erase_ne hx]
            exact mul_nonneg (inv_nonneg.2 ht.le) (w.weights_nonneg x)
        total := by
          rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum]
          have : ((w.weights.erase a).sum fun _ r ↦ r) = 1 - s := by linarith
          rw [this, inv_mul_cancel₀ ht.ne'] }
    have hst : s + (1 - s) = 1 := add_sub_cancel s 1
    have hdecomp : w = convexCombPair s (1 - s) hs0 ht.le hst (StdSimplex.single a) w' := by
      rw [← StdSimplex.weights_inj, StdSimplex.weights_convexCombPair, StdSimplex.weights_single]
      simp only [w', smul_smul, mul_inv_cancel₀ ht.ne', one_smul, Finsupp.smul_single_one]
      exact (Finsupp.single_add_erase a w.weights).symm
    have hcard : w'.weights.support.card < n := by
      have hsupp : w'.weights.support = (w.weights.erase a).support :=
        Finsupp.support_smul_eq (inv_ne_zero ht.ne')
      rw [hsupp, Finsupp.support_erase, ← hn]
      exact Finset.card_erase_lt_of_mem ha
    rw [hdecomp, sConvexComb_convexCombPair, sConvexComb_single, hf, ih _ hcard w' rfl,
      (StdSimplex.isAffineMap_map R f).map_convexCombPair, StdSimplex.map_single,
      sConvexComb_convexCombPair, sConvexComb_single]

end Convexity
