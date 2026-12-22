/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Fields
public import SchwartzEnsembles.QuantumVectorSpace.InfiniteTrace

/-!
# Fields that average over infinitely many modes

A remark after Proposition 4 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`): to admit the smeared fields `Φ(f)` and `Π(f)`, which contain
infinitely many modes, does not give finite entropy either. On the states with at most `M` particles
`‖Φ(f) ψ‖ ≤ √(2ħ(M + 1)) ‖f‖ ‖ψ‖`. So for every polynomial `A` of these fields `‖A vⱼ‖` is bounded
in `j`, where `vⱼ` is the state of one particle in the mode `j`. By Lemma 1, `tr e^{-A†A} = ∞`.

The operators are taken here on the space `V` of the note. There the observable `D` gives finite
entropy; this file says that no polynomial of the fields without `D` does.

## Main results

* `norm_field_le_of_degree_le`: the bound for at most `M` particles;
* `exists_norm_apply_mode_le`: `‖A vⱼ‖` is bounded in `j`;
* `gibbsSum_fields_eq_top`: `tr e^{-A†A} = ∞` for every polynomial `A` of the smeared fields.
-/

open QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

variable (h) in
/-- The states of `V` with at most `M` particles. -/
def degreeLE (M : ℕ) : Set (FockSpace h) := {ψ | ∀ n, coeff ψ n ≠ 0 → n.degree ≤ M}

omit [IsBoundedBelow h] in
lemma degreeLE_mono {M N : ℕ} (hMN : M ≤ N) : degreeLE h M ⊆ degreeLE h N :=
  fun _ hψ n hn => (hψ n hn).trans hMN

omit [IsBoundedBelow h] in
lemma degreeLE_add {M : ℕ} {ψ φ : FockSpace h} (hψ : ψ ∈ degreeLE h M) (hφ : φ ∈ degreeLE h M) :
    ψ + φ ∈ degreeLE h M := fun n hn => by
  by_cases h0 : coeff ψ n = 0
  · exact hφ n fun h' => hn (by rw [coeff_add, h0, h', add_zero])
  · exact hψ n h0

omit [IsBoundedBelow h] in
lemma degreeLE_smul {M : ℕ} (c : ℂ) {ψ : FockSpace h} (hψ : ψ ∈ degreeLE h M) :
    c • ψ ∈ degreeLE h M := fun n hn => hψ n fun h0 => hn (by rw [coeff_smul, h0, mul_zero])

/-- `‖a(f) ψ‖ ≤ √M ‖f‖ ‖ψ‖` for at most `M` particles. -/
lemma annihilation_degreeLE (f : OneParticle h) {M : ℕ} {ψ : FockSpace h} (hψ : ψ ∈ degreeLE h M) :
    annihilation f ψ ∈ degreeLE h (M + 1) ∧
      ‖incl h (annihilation f ψ)‖ ≤ √M * ‖diagonalInclusion h f‖ * ‖incl h ψ‖ := by
  constructor
  · intro n hn
    by_contra hlt
    refine hn ?_
    rw [coeff_annihilation_eq]
    refine (tsum_congr fun j => ?_).trans tsum_zero
    have h1 : coeff ψ (n + single j 1) = 0 := by
      by_contra h0
      have h2 := hψ _ h0
      rw [map_add, degree_single] at h2
      omega
    rw [h1, mul_zero, mul_zero]
  · have h1 := tsum_annihilate_le (g := fun _ : ι => (1 : ℝ)) (fun _ => one_pos) (fun _ => 1)
      (fun _ _ => le_rfl) (coeff f) (coeff ψ)
    have h2 : ∑' m, (1 : ℝ≥0∞) * (ENNReal.ofReal (weight (fun _ : ι => (1 : ℝ)) m) *
        ‖coeff ψ m‖ₑ ^ 2) ≤ ENNReal.ofReal M * ‖incl h ψ‖ₑ ^ 2 := by
      rw [enorm_sq_eq_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun m => ?_
      rw [one_mul]
      by_cases h0 : coeff ψ m = 0
      · simp [h0]
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h3 : weight (fun _ : ι => (1 : ℝ)) m = m.degree := by
          rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
          simp
        rw [h3]
        exact_mod_cast hψ m h0
    have h3 : ‖incl h (annihilation f ψ)‖ₑ ^ 2 ≤
        ‖diagonalInclusion h f‖ₑ ^ 2 * (ENNReal.ofReal M * ‖incl h ψ‖ₑ ^ 2) := by
      rw [enorm_sq_eq_tsum, enorm_sq_eq_tsum]
      refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (h1.trans (mul_le_mul' ?_ h2))
      · rw [one_mul, ← coeff_annihilation]
        rfl
      · simp only [inv_one, ENNReal.ofReal_one, one_mul]
        exact le_rfl
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine le_of_sq_le_sq (h3.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring

/-- `‖a†(f) ψ‖ ≤ √(M + 1) ‖f‖ ‖ψ‖` for at most `M` particles. -/
lemma creation_degreeLE (f : OneParticle h) {M : ℕ} {ψ : FockSpace h} (hψ : ψ ∈ degreeLE h M) :
    creation f ψ ∈ degreeLE h (M + 1) ∧
      ‖incl h (creation f ψ)‖ ≤ √((M : ℝ) + 1) * ‖diagonalInclusion h f‖ * ‖incl h ψ‖ := by
  constructor
  · intro n hn
    by_contra hlt
    refine hn ?_
    rw [coeff_creation_eq]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : coeff ψ (n - single j 1) = 0 := by
      by_contra h0
      have h2 := hψ _ h0
      have h3 := congrArg degree (sub_single_add (mem_support_iff.1 hj))
      rw [map_add, degree_single] at h3
      omega
    rw [h1, mul_zero, mul_zero]
  · have h1 := (annihilation_degreeLE f hψ).2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_creation_sq]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith

/-- **The bound for at most `M` particles**: `‖Φ(f) ψ‖ ≤ √(2ħ(M + 1)) ‖f‖ ‖ψ‖`. -/
theorem norm_field_le_of_degree_le (hħ : 0 ≤ ħ) (f : OneParticle h) {M : ℕ} {ψ : FockSpace h}
    (hψ : ψ ∈ degreeLE h M) : field ħ f ψ ∈ degreeLE h (M + 1) ∧
      ‖incl h (field ħ f ψ)‖ ≤ √(2 * ħ * ((M : ℝ) + 1)) * ‖diagonalInclusion h f‖ * ‖incl h ψ‖ := by
  obtain ⟨h1, h2⟩ := annihilation_degreeLE f hψ
  obtain ⟨h3, h4⟩ := creation_degreeLE f hψ
  rw [field, LinearMap.smul_apply, LinearMap.add_apply]
  refine ⟨degreeLE_smul _ (degreeLE_add h1 h3), ?_⟩
  have h5 : √(2 * ħ * ((M : ℝ) + 1)) = √(ħ / 2) * (2 * √((M : ℝ) + 1)) := by
    rw [show 2 * ħ * ((M : ℝ) + 1) = ħ / 2 * (2 ^ 2 * ((M : ℝ) + 1)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have h6 : √(M : ℝ) ≤ √((M : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h7 : √(M : ℝ) * ‖diagonalInclusion h f‖ * ‖incl h ψ‖ ≤
      √((M : ℝ) + 1) * ‖diagonalInclusion h f‖ * ‖incl h ψ‖ := by gcongr
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), map_add, h5]
  calc _ ≤ √(ħ / 2) * (2 * (√((M : ℝ) + 1) * ‖diagonalInclusion h f‖ * ‖incl h ψ‖)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (Real.sqrt_nonneg _)
    _ = _ := by ring

variable (h) in
/-- The polynomials of the smeared fields `Φ(f)` and `Π(f)`, without `D`. -/
def smearedAlgebra (ħ : ℝ) : Subalgebra ℂ (Module.End ℂ (FockSpace h)) :=
  Algebra.adjoin ℂ (Set.range (field ħ) ∪ Set.range (momentum ħ))

/-- A polynomial of the smeared fields is bounded on the states with at most `M` particles. -/
lemma exists_norm_le_of_mem_smearedAlgebra (hħ : 0 ≤ ħ) {A : Module.End ℂ (FockSpace h)}
    (hA : A ∈ smearedAlgebra h ħ) (M : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ ∈ degreeLE h M,
      A ψ ∈ degreeLE h N ∧ ‖incl h (A ψ)‖ ≤ C * ‖incl h ψ‖ := by
  have hfield : ∀ (f : OneParticle h) (M : ℕ), ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ ∈ degreeLE h M,
      field ħ f ψ ∈ degreeLE h N ∧ ‖incl h (field ħ f ψ)‖ ≤ C * ‖incl h ψ‖ := fun f M =>
    ⟨M + 1, _, by positivity, fun ψ hψ => norm_field_le_of_degree_le hħ f hψ⟩
  induction hA using Algebra.adjoin_induction generalizing M with
  | mem A hA =>
    rcases hA with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact hfield f M
    · rw [momentum_eq_field]
      exact hfield _ M
  | algebraMap r =>
    refine ⟨M, ‖r‖, norm_nonneg _, fun ψ hψ => ?_⟩
    rw [Module.algebraMap_end_apply, map_smul, norm_smul]
    exact ⟨degreeLE_smul _ hψ, le_rfl⟩
  | add A B _ _ hA hB =>
    obtain ⟨N₁, C₁, hC₁, h₁⟩ := hA M
    obtain ⟨N₂, C₂, hC₂, h₂⟩ := hB M
    refine ⟨max N₁ N₂, C₁ + C₂, by positivity, fun ψ hψ => ?_⟩
    rw [LinearMap.add_apply, map_add, add_mul]
    exact ⟨degreeLE_add (degreeLE_mono (le_max_left _ _) (h₁ ψ hψ).1)
      (degreeLE_mono (le_max_right _ _) (h₂ ψ hψ).1),
      (norm_add_le _ _).trans (add_le_add (h₁ ψ hψ).2 (h₂ ψ hψ).2)⟩
  | mul A B _ _ hA hB =>
    obtain ⟨N₂, C₂, hC₂, h₂⟩ := hB M
    obtain ⟨N₁, C₁, hC₁, h₁⟩ := hA N₂
    refine ⟨N₁, C₁ * C₂, by positivity, fun ψ hψ => ?_⟩
    obtain ⟨h3, h4⟩ := h₂ ψ hψ
    rw [mul_apply_eq_comp, mul_assoc]
    exact ⟨(h₁ _ h3).1, (h₁ _ h3).2.trans (mul_le_mul_of_nonneg_left h4 hC₁)⟩

/-- **`‖A vⱼ‖` is bounded in `j`** for every polynomial `A` of the smeared fields, where `vⱼ` is the
state of one particle in the mode `j`. -/
theorem exists_norm_apply_mode_le (hħ : 0 ≤ ħ) {A : Module.End ℂ (FockSpace h)}
    (hA : A ∈ smearedAlgebra h ħ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖incl h (A (occ h (single j 1)))‖ ≤ C := by
  classical
  obtain ⟨N, C, hC, h1⟩ := exists_norm_le_of_mem_smearedAlgebra hħ hA 1
  refine ⟨C, hC, fun j => ?_⟩
  have h2 : occ h (single j 1) ∈ degreeLE h 1 := fun n hn => by
    rw [coeff_basisState] at hn
    have h3 : n = single j 1 := by_contra fun h' => hn (ite_eq_right h')
    rw [h3, degree_single]
  refine (h1 _ h2).2.trans (le_of_eq ?_)
  rw [diagonalInclusion_basisState, (diagonalBasis (ι →₀ ℕ)).orthonormal.1, mul_one]

/-- **No polynomial `A` of the smeared fields has `tr e^{-A†A} < ∞`**, if there are infinitely many
modes. So the fields that average over infinitely many modes do not replace `D`. -/
theorem gibbsSum_fields_eq_top [Infinite ι] (hħ : 0 ≤ ħ) {A : Module.End ℂ (FockSpace h)}
    (hA : A ∈ smearedAlgebra h ħ) : gibbsSum (incl h) (incl h ∘ₗ A) 1 = ⊤ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_apply_mode_le hħ hA
  refine gibbsSum_eq_top_of_orthonormal (κ := ι) zero_le_one (v := fun j => occ h (single j 1)) ?_
    (L := C ^ 2) fun j => pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
  have h1 : (fun j : ι => incl h (occ h (single j 1))) =
      diagonalBasis (ι →₀ ℕ) ∘ fun j => single j 1 :=
    funext fun j => diagonalInclusion_basisState _
  rw [h1]
  exact (diagonalBasis (ι →₀ ℕ)).orthonormal.comp _ (single_left_injective one_ne_zero)

end QuantumEnsembles.FreeField
