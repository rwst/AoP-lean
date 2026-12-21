/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Geometry.Convex.Hull

/-!
# Convex hulls in convex spaces

## Main results

* `Convexity.mem_convexHull_iff_exists_sConvexComb`: the convex hull of `s` is the set of the convex
  combinations of elements of `s`;
* `Convexity.mem_convexHull_union_iff`: for nonempty `s` and `t` every element of the convex hull
  of `s ∪ t` is a binary convex combination of an element of the hull of `s` and one of the hull of
  `t`;
* `Convexity.convexHull_iUnion_of_directed`: the convex hull commutes with directed unions.
-/

public section

open Set

namespace Convexity

section Semiring

variable {R X : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X]

/-- The convex hull commutes with directed unions. -/
theorem convexHull_iUnion_of_directed {ι : Sort*} {s : ι → Set X} (hs : Directed (· ⊆ ·) s) :
    convexHull R (⋃ i, s i) = ⋃ i, convexHull R (s i) := by
  refine (convexHull_min (iUnion_mono fun i ↦ subset_convexHull_self) ?_).antisymm
    (iUnion_subset fun i ↦ convexHull_mono (subset_iUnion s i))
  exact .iUnion (hs.mono_comp _ fun _ _ h ↦ convexHull_mono h) fun i ↦ .convexHull

end Semiring

section Field

variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [ConvexSpace K X]
  {s t : Set X} {x : X}

/-- The convex hull of `s` is the set of the convex combinations of elements of `s`. -/
theorem mem_convexHull_iff_exists_sConvexComb :
    x ∈ convexHull K s ↔ ∃ w : StdSimplex K X, ↑w.weights.support ⊆ s ∧ w.sConvexComb = x := by
  classical
  constructor
  · intro hx
    refine convexHull_min (C := {x | ∃ w : StdSimplex K X, ↑w.weights.support ⊆ s ∧
      w.sConvexComb = x}) (fun y hy ↦ ⟨.single y, ?_, by simp⟩) ?_ hx
    · rw [StdSimplex.weights_single]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans (by simpa)
    · refine .of_convexCombPair_mem ?_
      rintro a b ha hb hab _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      refine ⟨convexCombPair a b ha hb hab v w, ?_, sConvexComb_convexCombPair ..⟩
      rw [StdSimplex.weights_convexCombPair]
      refine (Finset.coe_subset.2 Finsupp.support_add).trans ?_
      rw [Finset.coe_union, union_subset_iff]
      exact ⟨(Finset.coe_subset.2 Finsupp.support_smul).trans hv,
        (Finset.coe_subset.2 Finsupp.support_smul).trans hw⟩
  · rintro ⟨w, hw, rfl⟩
    exact IsConvexSet.convexHull.sConvexComb_mem (hw.trans subset_convexHull_self)

/-- For nonempty `s` and `t` every element of the convex hull of `s ∪ t` is a binary convex
combination of an element of the hull of `s` and an element of the hull of `t`. -/
theorem mem_convexHull_union_iff (hs : s.Nonempty) (ht : t.Nonempty) :
    x ∈ convexHull K (s ∪ t) ↔ ∃ y ∈ convexHull K s, ∃ z ∈ convexHull K t,
      ∃ (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        convexCombPair a b ha hb hab y z = x := by
  classical
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := mem_convexHull_iff_exists_sConvexComb.1 hx
    by_cases h₁ : ∃ y ∈ s, w.weights y ≠ 0
    · by_cases h₂ : ∃ y ∈ sᶜ, w.weights y ≠ 0
      · rw [← w.convexCombPair_restrict_restrict_compl s h₁ h₂, sConvexComb_convexCombPair]
        refine ⟨_, mem_convexHull_iff_exists_sConvexComb.2 ⟨_, ?_, rfl⟩, _,
          mem_convexHull_iff_exists_sConvexComb.2 ⟨_, ?_, rfl⟩, _, _, _, _, _, rfl⟩
        · intro y hy
          simp only [StdSimplex.support_weights_restrict, Finset.coe_filter, mem_ofPred_eq] at hy
          exact hy.2
        · intro y hy
          simp only [StdSimplex.support_weights_restrict, Finset.coe_filter, mem_ofPred_eq] at hy
          exact (hw hy.1).resolve_left hy.2
      · push Not at h₂
        obtain ⟨z, hz⟩ := ht
        refine ⟨_, mem_convexHull_iff_exists_sConvexComb.2 ⟨w, fun y hy ↦ ?_, rfl⟩, z,
          subset_convexHull_self hz, 1, 0, zero_le_one, le_rfl, add_zero 1, by simp⟩
        by_contra hys
        exact (Finsupp.mem_support_iff.1 hy) (h₂ y hys)
    · push Not at h₁
      obtain ⟨z, hz⟩ := hs
      refine ⟨z, subset_convexHull_self hz, _, mem_convexHull_iff_exists_sConvexComb.2
        ⟨w, fun y hy ↦ (hw hy).resolve_left fun hys ↦ (Finsupp.mem_support_iff.1 hy) (h₁ y hys),
          rfl⟩, 0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩
  · rintro ⟨y, hy, z, hz, a, b, ha, hb, hab, rfl⟩
    exact IsConvexSet.convexHull.convexCombPair_mem (convexHull_mono subset_union_left hy)
      (convexHull_mono subset_union_right hz) ha hb hab

end Field

end Convexity
