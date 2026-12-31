/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.AlgebraicInterior
public import EnsembleSpace.Simplex

import EnsembleSpace.EntropyDilution

/-!
# The boundary of a simplex

Let `Δ` be the hull of a finite set `A` of affinely independent ensembles. The points of the affine
hull have *barycentric coordinates*: `e = ∑ₐ cₐ a` with unique `cₐ`, and `∑ₐ cₐ = 1`
(`EnsembleSpace.IsAffinelyIndependent.coord`). A point is in `Δ` if its coordinates are not
negative, internal if they are positive, and external if one of them is negative. So the boundary
consists of the faces `hull (A \ {a})` (chapter *Ensemble spaces* of *Assumptions of Physics*).

## Main definitions

* `EnsembleSpace.IsAffinelyIndependent.coord hA a`: the barycentric coordinate of `a ∈ A`, as a
  linear functional on the linear extension.

## Main results

* `EnsembleSpace.IsAffinelyIndependent.algebraicBoundary_convexHull`,
  `EnsembleSpace.IsAffinelyIndependent.algebraicInterior_convexHull`,
  `EnsembleSpace.IsAffinelyIndependent.algebraicExterior_convexHull`: interior, exterior and
  boundary of a simplex;
* `EnsembleSpace.IsAffinelyIndependent.mix_mem_algebraicBoundary`: where the segment from an
  internal point to a point outside crosses the boundary;
* `EnsembleSpace.IsSimplex.isCompact`, `EnsembleSpace.IsSimplex.isCompact_algebraicBoundary`:
  simplexes and their boundaries are compact.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology

namespace EnsembleSpace

section Convex

variable {X : Type*} [ConvexSpace ℝ X] {A : Set X} {e : X}

local notation "j" => LinearExtension.of ℝ

/-- A linear combination of ensembles with nonnegative coefficients of sum one is in the hull. -/
lemma exists_mem_convexHull {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h1 : ∑ i, c i = 1) {u : ι → X} (hu : ∀ i, c i ≠ 0 → u i ∈ A) :
    ∃ x ∈ convexHull ℝ A, ∑ i, c i • j (u i) = j x := by
  have h := of_finMix c u Finset.univ (fun i _ ↦ hc i) (h1 ▸ one_pos)
  refine ⟨_, finMix_mem .convexHull (fun i _ ↦ hc i) (h1 ▸ one_pos) fun i _ hi ↦
    subset_convexHull_self (hu i hi), ?_⟩
  rw [h]
  simp [h1]

namespace IsAffinelyIndependent

/-! ### Barycentric coordinates -/

/-- The barycentric coordinate of the element `a` of an affinely independent set `A`. -/
def coord (hA : IsAffinelyIndependent A) (a : A) : LinearExtension ℝ X →ₗ[ℝ] ℝ :=
  hA.exists_isAffineBasis.choose_spec.2.toBasis.coord
    ⟨a, hA.exists_isAffineBasis.choose_spec.1 a.2⟩

variable (hA : IsAffinelyIndependent A)

lemma coord_of [DecidableEq A] (a b : A) : hA.coord a (j (b : X)) = if b = a then 1 else 0 := by
  classical
  have h := hA.exists_isAffineBasis.choose_spec
  rw [coord, ← h.2.toBasis_apply ⟨b, h.1 b.2⟩, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [Subtype.ext_iff, eq_comm]

variable [Fintype A]

lemma coord_sum (c : A → ℝ) (a : A) : hA.coord a (∑ b, c b • j (b : X)) = c a := by
  classical
  simp [map_sum, coord_of]

/-- A vector in the span of `A` is the combination of the elements of `A` with its coordinates. -/
lemma sum_coord_smul {w : LinearExtension ℝ X} (hw : w ∈ Submodule.span ℝ (j '' A)) :
    ∑ a, hA.coord a w • j (a : X) = w := by
  classical
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, hb, rfl⟩ := hw
    simp [hA.coord_of _ ⟨b, hb⟩]
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, add_smul, Finset.sum_add_distrib, hu, hv]
  | smul t u _ hu => simp only [map_smul, smul_assoc, ← Finset.smul_sum, hu]

/-- Every point of the affine hull is the affine combination of the elements of `A` with its
barycentric coordinates. -/
lemma sum_coord_smul_of (he : e ∈ affineHull A) :
    ∑ a, hA.coord a (j e) • j (a : X) = j e := hA.sum_coord_smul (mem_affineHull_iff.1 he)

lemma sum_coord (he : e ∈ affineHull A) : ∑ a, hA.coord a (j e) = 1 := by
  simpa [map_sum] using congrArg (LinearExtension.mass ℝ X) (hA.sum_coord_smul_of he)

omit [Fintype A] in
lemma coord_mix (a : A) (p : I) (x y : X) :
    hA.coord a (j (mix p x y)) = p * hA.coord a (j x) + (1 - p) * hA.coord a (j y) := by
  rw [of_mix, map_add, map_smul, map_smul, coe_symm_eq, smul_eq_mul, smul_eq_mul]

variable [IsCancellativeConvexSpace ℝ X]

/-- The hull consists of the points of the affine hull with nonnegative coordinates. -/
lemma mem_convexHull_iff :
    e ∈ convexHull ℝ A ↔ e ∈ affineHull A ∧ ∀ a, 0 ≤ hA.coord a (j e) := by
  classical
  constructor
  · refine fun he ↦ ⟨convexHull_subset_affineHull A he, fun a ↦ ?_⟩
    refine convexHull_min (C := {x | 0 ≤ hA.coord a (j x)}) (fun b hb ↦ ?_)
      (isConvexSet_iff_mix_mem.2 fun p x hx y hy ↦ ?_) he
    · change 0 ≤ hA.coord a (j b)
      rw [hA.coord_of a ⟨b, hb⟩]
      split_ifs <;> norm_num
    · change 0 ≤ hA.coord a (j (mix p x y))
      rw [coord_mix]
      exact add_nonneg (mul_nonneg p.2.1 hx) (mul_nonneg (sub_nonneg.2 p.2.2) hy)
  · rintro ⟨he, h⟩
    obtain ⟨x, hx, hxe⟩ := exists_mem_convexHull (A := A) h (hA.sum_coord he) fun a _ ↦ a.2
    rw [hA.sum_coord_smul_of he] at hxe
    rwa [LinearExtension.of_injective hxe]

/-- The face opposite to `a` consists of the points of the hull whose coordinate `a` is zero. -/
lemma mem_convexHull_sdiff_iff (a : A) :
    e ∈ convexHull ℝ (A \ {(a : X)}) ↔ e ∈ convexHull ℝ A ∧ hA.coord a (j e) = 0 := by
  classical
  constructor
  · refine fun he ↦ ⟨convexHull_mono sdiff_subset he, ?_⟩
    refine convexHull_min (C := {x | hA.coord a (j x) = 0}) (fun b hb ↦ ?_)
      (isConvexSet_iff_mix_mem.2 fun p x hx y hy ↦ ?_) he
    · have hba : (⟨b, hb.1⟩ : A) ≠ a := fun h ↦ hb.2 (congrArg Subtype.val h)
      exact (hA.coord_of a ⟨b, hb.1⟩).trans (ite_eq_right hba)
    · change hA.coord a (j (mix p x y)) = 0
      rw [coord_mix, show hA.coord a (j x) = 0 from hx, show hA.coord a (j y) = 0 from hy]
      simp
  · rintro ⟨he, h0⟩
    obtain ⟨he, h⟩ := hA.mem_convexHull_iff.1 he
    obtain ⟨x, hx, hxe⟩ := exists_mem_convexHull (A := A \ {(a : X)}) h (hA.sum_coord he)
      (u := (↑)) fun b hb ↦ ⟨b.2, fun hba ↦ hb (by rwa [Subtype.ext hba])⟩
    rw [hA.sum_coord_smul_of he] at hxe
    rwa [LinearExtension.of_injective hxe]

/-! ### Interior, exterior and boundary -/

/-- The internal points of a simplex are the points with positive coordinates. -/
theorem isInternalIn_convexHull_iff :
    IsInternalIn (convexHull ℝ A) e ↔ e ∈ affineHull A ∧ ∀ a, 0 < hA.coord a (j e) := by
  classical
  constructor
  · intro h
    obtain ⟨he, h0⟩ := hA.mem_convexHull_iff.1 h.1
    refine ⟨he, fun a ↦ lt_of_le_of_ne (h0 a) fun ha ↦ ?_⟩
    -- moving away from the vertex `a` makes its coordinate negative
    obtain ⟨ε, hε, h⟩ := h.2 a (subset_affineHull _ (subset_convexHull_self a.2))
    obtain ⟨x, hx, hxe⟩ := h (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    have hxa := (hA.mem_convexHull_iff.1 hx).2 a
    rw [← hxe, map_add, map_smul, map_smul, ← ha, hA.coord_of a a, ite_eq_left rfl] at hxa
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hxa
    linarith
  · rintro ⟨he, h⟩
    refine ⟨hA.mem_convexHull_iff.2 ⟨he, fun a ↦ (h a).le⟩, fun x hx ↦ ?_⟩
    rw [affineHull_convexHull] at hx
    have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ a, 0 < r * hA.coord a (j x) + (1 - r) * hA.coord a (j e) := by
      refine eventually_all.2 fun a ↦ ?_
      have hc : Continuous fun r : ℝ ↦ r * hA.coord a (j x) + (1 - r) * hA.coord a (j e) := by
        fun_prop
      exact hc.continuousAt.eventually_const_lt (by simpa using h a)
    obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun r hrε ↦ ?_⟩
    have hr' := hr (y := r) (by simpa using hrε)
    obtain ⟨y, hy, hye⟩ := exists_mem_convexHull (A := A) (u := (↑)) (fun a ↦ (hr' a).le)
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA.sum_coord hx,
        hA.sum_coord he]; ring) fun a _ ↦ a.2
    refine ⟨y, hy, ?_⟩
    rw [← hye]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hA.sum_coord_smul_of hx, hA.sum_coord_smul_of he]

include hA in
/-- A mixture of all elements of `A` with positive weights is an internal point of the simplex. -/
lemma isInternalIn_of_sum_eq {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) {u : ι → X}
    (hu : range u = A) (h : ∑ i, c i • j (u i) = j e) : IsInternalIn (convexHull ℝ A) e := by
  classical
  have huA (i : ι) : u i ∈ A := hu ▸ mem_range_self i
  refine hA.isInternalIn_convexHull_iff.2 ⟨mem_affineHull_iff.2 ?_, fun a ↦ ?_⟩
  · rw [← h]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u i, huA i, rfl⟩)
  · obtain ⟨i, hi⟩ : (a : X) ∈ range u := hu ▸ a.2
    rw [← h, map_sum]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [map_smul, hA.coord_of a ⟨u k, huA k⟩, smul_eq_mul]
      exact mul_nonneg (hc k).le (by split_ifs <;> norm_num)
    · rw [hi, map_smul, hA.coord_of a a, ite_eq_left rfl, smul_eq_mul, mul_one]
      exact hc i

include hA in
/-- **All points of the affine hull outside of a simplex are external.** -/
theorem algebraicExterior_convexHull :
    algebraicExterior (convexHull ℝ A) = affineHull A \ convexHull ℝ A := by
  refine Subset.antisymm ?_ fun e he ↦ ⟨by rwa [affineHull_convexHull], fun x _ ↦ ?_⟩
  · simpa using algebraicExterior_subset (convexHull ℝ A)
  obtain ⟨a, ha⟩ : ∃ a, hA.coord a (j e) < 0 := by
    by_contra! h
    exact he.2 (hA.mem_convexHull_iff.2 ⟨he.1, h⟩)
  have hev : ∀ᶠ r : ℝ in 𝓝 0, r * hA.coord a (j x) + (1 - r) * hA.coord a (j e) < 0 := by
    have hc : Continuous fun r : ℝ ↦ r * hA.coord a (j x) + (1 - r) * hA.coord a (j e) := by
      fun_prop
    exact hc.continuousAt.eventually_lt_const (by simpa using ha)
  obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun r hrε y hy hyA ↦ ?_⟩
  have h := (hA.mem_convexHull_iff.1 hyA).2 a
  rw [← hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact absurd (hr (y := r) (by simpa using hrε)) h.not_gt

lemma mem_algebraicBoundary_iff :
    e ∈ algebraicBoundary (convexHull ℝ A) ↔
      e ∈ convexHull ℝ A ∧ ∃ a, hA.coord a (j e) = 0 := by
  rw [algebraicBoundary, hA.algebraicExterior_convexHull, affineHull_convexHull]
  simp only [Set.mem_sdiff, mem_union, mem_algebraicInterior, hA.isInternalIn_convexHull_iff,
    hA.mem_convexHull_iff]
  constructor
  · rintro ⟨he, h⟩
    push Not at h
    have h0 := h.2 he
    obtain ⟨a, ha⟩ := h.1 he
    exact ⟨h0, a, ha.antisymm (h0.2 a)⟩
  · rintro ⟨⟨he, h0⟩, a, ha⟩
    refine ⟨he, ?_⟩
    rintro (h | h)
    · exact (h.2 a).ne' ha
    · exact h.2 ⟨he, h0⟩

include hA in
/-- **The boundary of a simplex** is the union of the hulls of its generators without one. -/
theorem algebraicBoundary_convexHull :
    algebraicBoundary (convexHull ℝ A) = ⋃ a ∈ A, convexHull ℝ (A \ {a}) := by
  ext e
  rw [hA.mem_algebraicBoundary_iff]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨he, a, ha⟩
    exact ⟨a, a.2, (hA.mem_convexHull_sdiff_iff a).2 ⟨he, ha⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨he, h0⟩ := (hA.mem_convexHull_sdiff_iff ⟨a, ha⟩).1 h
    exact ⟨he, _, h0⟩

include hA in
/-- **The interior of a simplex** consists of the points that are not in the boundary. -/
theorem algebraicInterior_convexHull :
    algebraicInterior (convexHull ℝ A) = convexHull ℝ A \ algebraicBoundary (convexHull ℝ A) := by
  ext e
  rw [Set.mem_sdiff, hA.mem_algebraicBoundary_iff, mem_algebraicInterior,
    hA.isInternalIn_convexHull_iff, hA.mem_convexHull_iff]
  constructor
  · exact fun ⟨he, h⟩ ↦ ⟨⟨he, fun a ↦ (h a).le⟩, fun ⟨_, a, ha⟩ ↦ (h a).ne' ha⟩
  · exact fun ⟨⟨he, h⟩, h'⟩ ↦
      ⟨he, fun a ↦ lt_of_le_of_ne (h a) fun ha ↦ h' ⟨⟨he, h⟩, a, ha.symm⟩⟩

/-! ### Crossing the boundary -/

/-- **The segment from an internal point `a = ∑ᵢ pᵢ aᵢ` to a point `b = ∑ᵢ rᵢ aᵢ` outside of the
simplex crosses the boundary** at `λ a + (1 - λ) b`, where `λ` is the largest of the numbers
`-rᵢ/(pᵢ - rᵢ)` with `rᵢ < 0`. -/
theorem mix_mem_algebraicBoundary {a b : X} (ha : a ∈ algebraicInterior (convexHull ℝ A))
    (hb : b ∈ affineHull A) {l : ℝ}
    (hl : IsGreatest {t | ∃ i, hA.coord i (j b) < 0 ∧
      t = -hA.coord i (j b) / (hA.coord i (j a) - hA.coord i (j b))} l) :
    ∃ p : I, (p : ℝ) = l ∧ 0 < l ∧ l < 1 ∧ mix p a b ∈ algebraicBoundary (convexHull ℝ A) := by
  obtain ⟨haA, ha⟩ := hA.isInternalIn_convexHull_iff.1 ha
  obtain ⟨⟨i, hi, hli⟩, hmax⟩ := hl
  have hpi := ha i
  have h0 : 0 < l := by rw [hli]; exact div_pos (by linarith) (by linarith)
  have h1 : l < 1 := by rw [hli, div_lt_one] <;> linarith
  refine ⟨⟨l, h0.le, h1.le⟩, rfl, h0, h1, hA.mem_algebraicBoundary_iff.2
    ⟨hA.mem_convexHull_iff.2 ⟨?_, fun k ↦ ?_⟩, i, ?_⟩⟩
  · exact isConvexSet_iff_mix_mem.1 (isAffineSet_affineHull A).isConvexSet _ a haA b hb
  · rw [coord_mix]
    change 0 ≤ l * _ + (1 - l) * _
    rcases le_or_gt 0 (hA.coord k (j b)) with hk | hk
    · exact add_nonneg (mul_nonneg h0.le (ha k).le) (mul_nonneg (by linarith) hk)
    · have := hmax ⟨k, hk, rfl⟩
      rw [div_le_iff₀ (by linarith [ha k])] at this
      linarith
  · rw [coord_mix]
    change l * _ + (1 - l) * _ = 0
    have : hA.coord i (j a) - hA.coord i (j b) ≠ 0 := by linarith
    rw [hli]
    field_simp
    ring

include hA in
/-- The segment from an internal point to a point of the affine hull outside of the simplex crosses
the boundary. -/
theorem exists_mix_mem_algebraicBoundary {a b : X}
    (ha : a ∈ algebraicInterior (convexHull ℝ A)) (hb : b ∈ affineHull A \ convexHull ℝ A) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ mix p a b ∈ algebraicBoundary (convexHull ℝ A) := by
  let T : Set ℝ := {t | ∃ i, hA.coord i (j b) < 0 ∧
    t = -hA.coord i (j b) / (hA.coord i (j a) - hA.coord i (j b))}
  have hT : T.Finite := (finite_range fun i ↦
    -hA.coord i (j b) / (hA.coord i (j a) - hA.coord i (j b))).subset <| by
      rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  have hne : T.Nonempty := by
    by_contra h
    refine hb.2 (hA.mem_convexHull_iff.2 ⟨hb.1, fun i ↦ ?_⟩)
    by_contra! hi
    exact h ⟨_, i, hi, rfl⟩
  obtain ⟨l, hl⟩ := exists_max_image T id hT hne
  obtain ⟨p, rfl, h0, h1, h⟩ := hA.mix_mem_algebraicBoundary ha hb.1 ⟨hl.1, fun t ht ↦ hl.2 t ht⟩
  exact ⟨p, h0, h1, h⟩

end IsAffinelyIndependent

/-- The segment from an internal point of a simplex to a point of the affine hull outside of it
crosses the boundary. -/
theorem IsSimplex.exists_mix_mem_algebraicBoundary [IsCancellativeConvexSpace ℝ X] {Δ : Set X}
    (hΔ : IsSimplex Δ) {a b : X} (ha : IsInternalIn Δ a) (hb : b ∈ affineHull Δ \ Δ) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ mix p a b ∈ algebraicBoundary Δ := by
  obtain ⟨A, hf, -, hA, rfl⟩ := hΔ
  have := hf.fintype
  rw [affineHull_convexHull] at hb
  exact hA.exists_mix_mem_algebraicBoundary ha hb

end Convex

/-! ### Compactness -/

section Topology

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {Δ : Set X}

omit [TopologicalSpace X] [EnsembleSpace X] in
lemma IsSimplex.isPolytope (h : IsSimplex Δ) : IsPolytope Δ := by
  obtain ⟨A, hf, hne, -, rfl⟩ := h
  exact ⟨A, hf, hne, rfl⟩

/-- **Simplexes are compact.** -/
theorem IsSimplex.isCompact (h : IsSimplex Δ) : IsCompact Δ := h.isPolytope.isCompact

/-- **The boundary of a simplex is compact.** -/
theorem IsSimplex.isCompact_algebraicBoundary (h : IsSimplex Δ) :
    IsCompact (algebraicBoundary Δ) := by
  obtain ⟨A, hf, -, hA, rfl⟩ := h
  have := hf.fintype
  rw [hA.algebraicBoundary_convexHull]
  exact hf.isCompact_biUnion fun a _ ↦ isCompact_convexHull hf.sdiff

end Topology

end EnsembleSpace
