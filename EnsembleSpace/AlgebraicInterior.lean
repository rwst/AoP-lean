/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.AffineBasis

/-!
# The algebraic interior, exterior and boundary of a set of ensembles

The notions are relative to the affine hull of the set `A` (chapter *Ensemble spaces* of
*Assumptions of Physics*). An ensemble `e ∈ A` is an *internal point relative to `A`* if from `e`
one can move a little within `A` towards and away from every ensemble `a` of the affine hull: the
affine combination `r a + (1 - r) e` exists and belongs to `A` for all small `r` of either sign. The
*external points* are the `e` in the affine hull, not in `A`, for which no such combination with
small `r` belongs to `A`. All other points of the affine hull are *boundary points*.

If `A` is convex, the directions in which one can move both ways from `e ∈ A` form a linear subspace
(`EnsembleSpace.directions`). So it is enough to consider the `a ∈ A`, and `e` is internal relative
to `A` if and only if every `a ∈ A` is a component of `e` with the rest in `A`
(`EnsembleSpace.isInternalIn_iff`). For the whole space this is the notion of internal point of
`EnsembleSpace.IsInternal`.

## Main definitions

* `EnsembleSpace.IsInternalIn A e`, `EnsembleSpace.IsExternalIn A e`;
* `EnsembleSpace.algebraicInterior`, `EnsembleSpace.algebraicExterior`,
  `EnsembleSpace.algebraicBoundary`.

## Main results

* `EnsembleSpace.isInternalIn_iff`, `EnsembleSpace.isInternalIn_univ_iff`;
* `EnsembleSpace.IsInternalIn.exists_forall_add_smul`: moves in a finite number of directions.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] {A B : Set X} {e : X}

local notation "j" => LinearExtension.of ℝ

/-- **An internal point relative to `A`**: for every `a` in the affine hull of `A`, the affine
combination `r a + (1 - r) e` exists and belongs to `A` for all `r ∈ (-ε, ε)`, for some `ε > 0`. -/
def IsInternalIn (A : Set X) (e : X) : Prop :=
  e ∈ A ∧ ∀ a ∈ affineHull A, ∃ ε > 0, ∀ r : ℝ, |r| < ε →
    ∃ x ∈ A, r • j a + (1 - r) • j e = j x

/-- **An external point relative to `A`**: `e` is in the affine hull but not in `A`, and for every
`a` in the affine hull, the affine combination `r a + (1 - r) e` does not belong to `A` for
`r ∈ (-ε, ε)`, for some `ε > 0`. -/
def IsExternalIn (A : Set X) (e : X) : Prop :=
  e ∈ affineHull A \ A ∧ ∀ a ∈ affineHull A, ∃ ε > 0, ∀ r : ℝ, |r| < ε →
    ∀ x, r • j a + (1 - r) • j e = j x → x ∉ A

/-- The relative algebraic interior of `A`: the internal points. -/
def algebraicInterior (A : Set X) : Set X := {e | IsInternalIn A e}

/-- The relative algebraic exterior of `A`: the external points. -/
def algebraicExterior (A : Set X) : Set X := {e | IsExternalIn A e}

/-- The relative algebraic boundary of `A`: the points of the affine hull that are neither internal
nor external. -/
def algebraicBoundary (A : Set X) : Set X :=
  affineHull A \ (algebraicInterior A ∪ algebraicExterior A)

@[simp] lemma mem_algebraicInterior : e ∈ algebraicInterior A ↔ IsInternalIn A e := Iff.rfl

@[simp] lemma mem_algebraicExterior : e ∈ algebraicExterior A ↔ IsExternalIn A e := Iff.rfl

lemma algebraicInterior_subset (A : Set X) : algebraicInterior A ⊆ A := fun _ h ↦ h.1

lemma algebraicExterior_subset (A : Set X) : algebraicExterior A ⊆ affineHull A \ A :=
  fun _ h ↦ h.1

/-- An internal point relative to `A` is one relative to every larger set with the same affine
hull. -/
lemma IsInternalIn.mono (h : IsInternalIn A e) (hAB : A ⊆ B) (hB : affineHull A = affineHull B) :
    IsInternalIn B e :=
  ⟨hAB h.1, fun a ha ↦ (h.2 a (hB ▸ ha)).imp fun _ hε ↦
    ⟨hε.1, fun r hr ↦ (hε.2 r hr).imp fun _ hx ↦ ⟨hAB hx.1, hx.2⟩⟩⟩

/-! ### Directions -/

/-- If `e + s w` and `e` are in the convex set `A`, so are the points between them. -/
lemma exists_add_smul_of_le (hA : IsConvexSet ℝ A) (he : e ∈ A) {w : LinearExtension ℝ X} {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s) (h : ∃ x ∈ A, j e + s • w = j x) :
    ∃ x ∈ A, j e + t • w = j x := by
  obtain ⟨x, hx, hxe⟩ := h
  have hp : (toI (t / s) : ℝ) = t / s := coe_toI (by positivity) ((div_le_one hs).2 hts)
  refine ⟨mix (toI (t / s)) x e, isConvexSet_iff_mix_mem.1 hA _ _ hx _ he, ?_⟩
  rw [of_mix, coe_symm_eq, hp, ← hxe, smul_add, smul_smul, div_mul_cancel₀ t hs.ne']
  module

/-- The directions in which one can move both ways from the point `e` of the convex set `A` without
leaving `A` form a linear subspace. -/
def directions (hA : IsConvexSet ℝ A) (he : e ∈ A) : Submodule ℝ (LinearExtension ℝ X) where
  carrier := {w | ∃ ε > 0, ∀ r : ℝ, |r| ≤ ε → ∃ x ∈ A, j e + r • w = j x}
  zero_mem' := ⟨1, one_pos, fun _ _ ↦ ⟨e, he, by simp⟩⟩
  add_mem' := by
    rintro u v ⟨s, hs, hu⟩ ⟨t, ht, hv⟩
    refine ⟨min s t / 2, by positivity, fun r hr ↦ ?_⟩
    have h2 : |2 * r| ≤ min s t := by rw [abs_mul, abs_two]; linarith
    obtain ⟨x, hx, hxe⟩ := hu (2 * r) (h2.trans (min_le_left _ _))
    obtain ⟨y, hy, hye⟩ := hv (2 * r) (h2.trans (min_le_right _ _))
    refine ⟨mix (toI (1 / 2)) x y, isConvexSet_iff_mix_mem.1 hA _ _ hx _ hy, ?_⟩
    rw [of_mix, coe_symm_eq, coe_toI (by norm_num) (by norm_num), ← hxe, ← hye]
    module
  smul_mem' := by
    rintro c w ⟨s, hs, hw⟩
    refine ⟨s / (|c| + 1), by positivity, fun r hr ↦ ?_⟩
    rw [smul_smul]
    refine hw (r * c) ?_
    rw [abs_mul]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith [abs_nonneg r, abs_nonneg c]

/-- It is enough to be able to move by some amount in each of the two directions. -/
lemma mem_directions (hA : IsConvexSet ℝ A) (he : e ∈ A) {w : LinearExtension ℝ X} {s t : ℝ}
    (hs : 0 < s) (hsw : ∃ x ∈ A, j e + s • w = j x) (ht : 0 < t)
    (htw : ∃ x ∈ A, j e - t • w = j x) : w ∈ directions hA he := by
  refine ⟨min s t, by positivity, fun r hr ↦ ?_⟩
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at hr
    exact exists_add_smul_of_le hA he hs h0 (hr.trans (min_le_left _ _)) hsw
  · rw [abs_of_nonpos h0] at hr
    have := exists_add_smul_of_le hA he (w := -w) ht (neg_nonneg.2 h0)
      (hr.trans (min_le_right _ _)) (by simpa [sub_eq_add_neg] using htw)
    simpa using this

/-- If the elements of the convex set `A` are in the directions of `e`, then `e` is internal. -/
lemma isInternalIn_of_directions (hA : IsConvexSet ℝ A) (he : e ∈ A)
    (h : ∀ a ∈ A, j a - j e ∈ directions hA he) : IsInternalIn A e := by
  refine ⟨he, fun a ha ↦ ?_⟩
  have hle : vectorSpan ℝ (j '' A) ≤ directions hA he := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem _ he), Submodule.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact h b hb
  obtain ⟨ε, hε, hεa⟩ := hle ((mem_affineHull_iff_vectorSpan he).1 ha)
  refine ⟨ε, hε, fun r hr ↦ (hεa r hr.le).imp fun x hx ↦ ⟨hx.1, ?_⟩⟩
  rw [← hx.2]
  module

lemma IsInternalIn.mem_directions (hA : IsConvexSet ℝ A) (h : IsInternalIn A e)
    {w : LinearExtension ℝ X} (hw : w ∈ vectorSpan ℝ (j '' A)) : w ∈ directions hA h.1 := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem _ h.1)] at hw
  refine Submodule.span_le.2 ?_ hw
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨ε, hε, hεb⟩ := h.2 b (subset_affineHull A hb)
  refine ⟨ε / 2, by positivity, fun r hr ↦ (hεb r (by linarith)).imp fun x hx ↦ ⟨hx.1, ?_⟩⟩
  rw [← hx.2]
  change j e + r • (j b - j e) = _
  module

/-- From an internal point one can move in finitely many given directions by a common amount. -/
lemma IsInternalIn.exists_forall_add_smul (hA : IsConvexSet ℝ A) (h : IsInternalIn A e)
    {ι : Type*} [Finite ι] {w : ι → LinearExtension ℝ X}
    (hw : ∀ i, w i ∈ vectorSpan ℝ (j '' A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∃ x ∈ A, j e + ε • w i = j x := by
  have := Fintype.ofFinite ι
  choose ε hε hεw using fun i ↦ h.mem_directions hA (hw i)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ε i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
      exact ⟨ε i₀, hε i₀, hi₀⟩
  exact ⟨δ, hδ, fun i ↦ hεw i δ (by rw [abs_of_pos hδ]; exact hδε i)⟩

variable [IsCancellativeConvexSpace ℝ X]

/-- **The internal points of a convex set** `A`: every `a ∈ A` is a component of `e`, and the rest
is in `A` too. -/
theorem isInternalIn_iff (hA : IsConvexSet ℝ A) :
    IsInternalIn A e ↔ e ∈ A ∧ ∀ a ∈ A, ∃ p : I, 0 < (p : ℝ) ∧ ∃ b ∈ A, e = mix p a b := by
  constructor
  · refine fun h ↦ ⟨h.1, fun a ha ↦ ?_⟩
    obtain ⟨ε, hε, h⟩ := h.2 a (subset_affineHull A ha)
    obtain ⟨b, hb, hbe⟩ := h (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    have hp : (toI (ε / 2 / (1 + ε / 2)) : ℝ) = ε / 2 / (1 + ε / 2) :=
      coe_toI (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    refine ⟨toI (ε / 2 / (1 + ε / 2)), by rw [hp]; positivity, b, hb,
      LinearExtension.of_injective (R := ℝ) ?_⟩
    rw [of_mix, coe_symm_eq, hp, ← hbe, show 1 - ε / 2 / (1 + ε / 2) = (1 + ε / 2)⁻¹ by
      field_simp; ring]
    rw [div_eq_inv_mul, mul_smul, ← smul_add, eq_inv_smul_iff₀ (by positivity)]
    module
  · rintro ⟨he, h⟩
    refine isInternalIn_of_directions hA he fun a ha ↦ ?_
    obtain ⟨p, hp₀, b, hb, heab⟩ := h a ha
    have he' := congrArg j heab
    rw [of_mix, coe_symm_eq] at he'
    rcases p.2.2.eq_or_lt with hp₁ | hp₁
    · rw [show j a - j e = 0 by rw [he', hp₁]; module]
      exact zero_mem _
    have hp₂ : (1 - p : ℝ) ≠ 0 := by linarith
    refine EnsembleSpace.mem_directions hA he one_pos ⟨a, ha, by module⟩ (t := p / (1 - p))
      (div_pos hp₀ (by linarith)) ⟨b, hb, ?_⟩
    refine smul_right_injective _ hp₂ ?_
    dsimp only
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hp₂]
    linear_combination (norm := module) he'

/-- The internal points relative to the whole space are the internal points. -/
theorem isInternalIn_univ_iff : IsInternalIn univ e ↔ IsInternal e := by
  simp [isInternalIn_iff (IsConvexSet.univ), IsInternal]

end EnsembleSpace
