/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.LinearExtension

import EnsembleSpace.EntropyDilution

/-!
# Affine combinations of ensembles

An affine combination `∑ᵢ rᵢ eᵢ`, `∑ᵢ rᵢ = 1`, of ensembles may have negative coefficients. The
chapter *Ensemble spaces* of *Assumptions of Physics* defines it as the ensemble `a`, if it exists,
for which the terms with negative coefficients, moved to the side of `a`, give an equality of two
mixtures. In the linear extension `W` this says that `∑ᵢ rᵢ eᵢ` is the ensemble `a`, and we take
this as the definition. `EnsembleSpace.isAffineCombination_iff_of_neg` and
`EnsembleSpace.isAffineCombination_iff_of_nonneg` show that it agrees with the book's.

## Main definitions

* `EnsembleSpace.IsAffineCombination r e a`: `a` is the affine combination `∑ᵢ rᵢ eᵢ`.

## Main results

* `EnsembleSpace.IsAffineCombination.sum_eq_one`, `EnsembleSpace.IsAffineCombination.unique`;
* `EnsembleSpace.isAffineCombination_comp_equiv_iff`: the order of the terms does not matter;
* `EnsembleSpace.IsAffineCombination.solve`: if `a = ∑ᵢ rᵢ eᵢ` and `rⱼ ≠ 0`, then
  `eⱼ = 1/rⱼ a + ∑_{i ≠ j} (-rᵢ/rⱼ) eᵢ`.
-/

@[expose] public noncomputable section

open Convexity Finset

namespace EnsembleSpace

local notation "j" => LinearExtension.of ℝ

variable {X ι κ : Type*} [ConvexSpace ℝ X] [Fintype ι] [Fintype κ] {r : ι → ℝ} {e : ι → X}
  {a b : X}

/-- The ensemble `a` is the affine combination `∑ᵢ rᵢ eᵢ`. -/
def IsAffineCombination (r : ι → ℝ) (e : ι → X) (a : X) : Prop := ∑ i, r i • j (e i) = j a

/-- The coefficients of an affine combination sum to one. -/
lemma IsAffineCombination.sum_eq_one (h : IsAffineCombination r e a) : ∑ i, r i = 1 := by
  simpa using congrArg (LinearExtension.mass ℝ X) h

/-- **The order of the terms does not matter.** -/
theorem isAffineCombination_comp_equiv_iff (σ : κ ≃ ι) :
    IsAffineCombination (r ∘ σ) (e ∘ σ) a ↔ IsAffineCombination r e a := by
  rw [IsAffineCombination, IsAffineCombination, ← σ.sum_comp fun i ↦ r i • j (e i)]
  rfl

/-- **Solving for a term**: if `a = ∑ᵢ rᵢ eᵢ` and `rⱼ ≠ 0`, then
`eⱼ = 1/rⱼ a + ∑_{i ≠ j} (-rᵢ/rⱼ) eᵢ`. -/
theorem IsAffineCombination.solve [DecidableEq ι] (h : IsAffineCombination r e a) {i₀ : ι}
    (hr : r i₀ ≠ 0) :
    IsAffineCombination (Function.update (fun i ↦ -r i / r i₀) i₀ (r i₀)⁻¹)
      (Function.update e i₀ a) (e i₀) := by
  have h' := add_sum_erase univ (fun i ↦ r i • j (e i)) (mem_univ i₀)
  rw [show ∑ i, r i • j (e i) = j a from h] at h'
  have hsum : ∑ i ∈ univ.erase i₀, Function.update (fun i ↦ -r i / r i₀) i₀ (r i₀)⁻¹ i •
      j (Function.update e i₀ a i) = -(r i₀)⁻¹ • ∑ i ∈ univ.erase i₀, r i • j (e i) := by
    rw [smul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi),
      smul_smul]
    congr 1
    ring
  rw [IsAffineCombination, ← add_sum_erase _ _ (mem_univ i₀), hsum, Function.update_self,
    Function.update_self, ← h', smul_add, inv_smul_smul₀ hr]
  module

variable [IsCancellativeConvexSpace ℝ X]

/-- An affine combination is unique if it exists. -/
lemma IsAffineCombination.unique (ha : IsAffineCombination r e a)
    (hb : IsAffineCombination r e b) : a = b :=
  LinearExtension.of_injective (R := ℝ) (ha.symm.trans hb)

/-- An affine combination with nonnegative coefficients is a mixture. -/
theorem isAffineCombination_iff_of_nonneg (hr : ∀ i ∈ univ, 0 ≤ r i) (h1 : ∑ i, r i = 1) :
    IsAffineCombination r e a ↔ a = finMix r e univ hr (h1 ▸ one_pos) := by
  rw [IsAffineCombination, ← (LinearExtension.of_injective (R := ℝ) (X := X)).eq_iff, of_finMix]
  simp [h1, eq_comm]

/-- **The book's definition.** Let `∑ᵢ rᵢ = 1` with some `rᵢ < 0`, and let `s = ∑_{rᵢ < 0} |rᵢ|`, so
that `1 + s` is the sum of the positive coefficients. Then `a = ∑ᵢ rᵢ eᵢ` if and only if the mixture
`∑_{rᵢ > 0} rᵢ/(1 + s) eᵢ` is the mixture of `a`, with weight `1/(1 + s)`, and the `eᵢ` with
`rᵢ < 0`, with weights `|rᵢ|/(1 + s)`. -/
theorem isAffineCombination_iff_of_neg (h1 : ∑ i, r i = 1) (hneg : ∃ i, r i < 0) :
    ∃ (hP : 0 < ∑ i with 0 < r i, r i) (hN : 0 < ∑ i with r i < 0, -r i),
      IsAffineCombination r e a ↔
        finMix r e {i | 0 < r i} (fun _ hi ↦ (mem_filter.1 hi).2.le) hP =
          dilute (∑ i with r i < 0, -r i) a
            (finMix (fun i ↦ -r i) e {i | r i < 0}
              (fun _ hi ↦ by linarith [(mem_filter.1 hi).2]) hN) := by
  obtain ⟨i₀, hi₀⟩ := hneg
  obtain ⟨hP, hN, h⟩ := sum_smul_of_eq_finMix (t := univ) e h1 ⟨i₀, mem_univ _, hi₀⟩
  exact ⟨hP, hN, by rw [IsAffineCombination, h, smul_of_sub_smul_of_eq_of_iff hN.le]⟩

end EnsembleSpace
