/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldEigenstatesWhiteNoise
public import SchwartzEnsembles.FreeField.FixedTime

/-!
# The free scalar field: field configurations

Theorem 21 (5) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for the oscillator in `ℝ³` and a mass `m ≠ 0`.

Let `y` be real numbers with `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p`, and `ev_y` the joint eigenstate of
all fields `Φⱼ` with the values `yⱼ` on the white noise space. For real `g ∈ 𝓢(ℝ³)` it is an
eigenstate of the field at a fixed time,

`ev_y(φ(g) ψ) = φ_c(g) ev_y(ψ)` with `φ_c(g) = y(ω^{-1/2} g)`.

`φ_c` is a real tempered distribution, and every real tempered distribution is obtained from exactly
one `y`, with `yⱼ = φ_c(ω^{1/2} eⱼ)`. So the joint eigenstates of the field belong to the real
tempered distributions, the configurations of the field.

## Main definitions

* `fieldAtG c m ħ g`: the field `φ(g)` at a fixed time, on the white noise space;
* `IsRealDistribution T`: the tempered distribution `T` is real on real functions.

## Main results

* `continuous_oneParticle_iff`: the continuous functionals on the one-particle states of the mode
  model are the tempered distributions;
* `isTempered_modeValue_iff`: the values `y` are those of a tempered distribution on the modes;
* `fieldEigenstate_fieldAtG`: `ev_y(φ(g) ψ) = φ_c(g) ev_y(ψ)`;
* `existsUnique_configuration`, `existsUnique_fieldEigenstate`: **Theorem 21 (5)**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### Tempered distributions in the mode model -/

/-- The mode `eⱼ` is a Hermite function of the position. -/
lemma toOneParticle_hermitePi (j : Fin 3 → ℕ) :
    toOneParticle (hermitePi j) = mode modeValue j := by
  ext α
  rw [coeff_toOneParticle, hermiteCoeff_hermitePi, coeff_basisState]

lemma hermiteWeight_le_modeValue (α : Fin 3 → ℕ) : (hermiteWeight α : ℝ) ≤ 1 + modeValue α := by
  have h2 : 0 ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rw [hermiteWeight, modeValue]
  push_cast
  linarith

lemma modeValue_le_hermiteWeight (α : Fin 3 → ℕ) : 1 + modeValue α ≤ 4 * hermiteWeight α := by
  have h2 : 0 ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rw [hermiteWeight, modeValue]
  push_cast
  linarith

/-- The weighted supremum of the Hermite coefficients is bounded by a weighted square sum. -/
lemma hermiteNorm_sq_le_powerSum (K : ℕ) (g : 𝓢₃) :
    hermiteNorm K g ^ 2 ≤ powerSum modeValue K (coeff (toOneParticle g)) := by
  rw [hermiteNorm, ENNReal.iSup_pow, powerSum]
  refine iSup_le fun α => le_trans ?_ (_root_.le_tsum (fun α => ENNReal.ofReal
    ((1 + modeValue α) ^ (2 * K)) * ‖coeff (toOneParticle g) α‖ₑ ^ 2) α)
  rw [mul_pow, ← pow_mul, mul_comm K 2, coeff_toOneParticle,
    ENNReal.ofReal_pow (by linarith [modeValue_nonneg α]), ← ENNReal.ofReal_natCast]
  gcongr
  exact hermiteWeight_le_modeValue α

/-- The weighted square sum of the Hermite coefficients is bounded by a weighted supremum. -/
lemma exists_powerSum_le_hermiteNorm (K : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢₃,
    powerSum modeValue K (coeff (toOneParticle g)) ≤ (C * hermiteNorm (K + 6) g) ^ 2 := by
  refine ⟨4 ^ K * (∑' k, invSq k) ^ 3, ENNReal.mul_ne_top (by finiteness)
    (ENNReal.pow_ne_top tsum_invSq_ne_top), fun g => ?_⟩
  have h1 : ∀ x : (Fin 3 → ℕ) → ℝ≥0∞, ∑' α, x α ^ 2 ≤ (∑' α, x α) ^ 2 := fun x => by
    rw [sq (∑' α, x α), ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun α => ?_
    rw [sq]
    exact mul_le_mul_right (le_tsum x α) _
  have h2 := tsum_weight_mul_le K fun α : Fin 3 → ℕ => hermiteCoeff α g
  rw [Fintype.card_fin, ← hermiteNorm_eq_coeffNorm] at h2
  refine le_trans (le_trans (tsum_le_tsum fun α => ?_)
    (h1 fun α => 4 ^ K * ((hermiteWeight α : ℝ≥0∞) ^ K * ‖hermiteCoeff α g‖ₑ))) ?_
  · rw [coeff_toOneParticle, ← mul_assoc, ← mul_pow, mul_pow _ ‖hermiteCoeff α g‖ₑ, ← pow_mul,
      mul_comm K 2, ENNReal.ofReal_pow (by linarith [modeValue_nonneg α])]
    gcongr
    refine (ENNReal.ofReal_le_ofReal (modeValue_le_hermiteWeight α)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  · rw [ENNReal.tsum_mul_left, mul_assoc]
    gcongr

/-- A linear functional on the one-particle states is continuous if it gives a tempered
distribution, and conversely. -/
theorem continuous_oneParticle_iff {e : OneParticle modeValue →ₗ[ℂ] ℂ} :
    (letI := diagonalTopology modeValue; Continuous e) ↔
      ∃ T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ, ∀ g, T g = e (toOneParticle g) := by
  constructor
  · intro he
    obtain ⟨k, C, hC, hk⟩ := exists_enorm_sq_le modeValue_nonneg he
    obtain ⟨C₁, hC₁, h1⟩ := exists_powerSum_le_hermiteNorm k
    obtain ⟨s, C₂, h2⟩ := exists_hermiteNorm_le_seminorm (ι := Fin 3) (k + 6)
    refine ⟨mkCLMtoNormedSpace (𝕜 := ℂ) (fun g => e (toOneParticle g))
      (fun f g => by rw [map_add, map_add]) (fun a f => by rw [map_smul, map_smul]; rfl)
      ⟨s, √C.toReal * (C₁.toReal * C₂), by positivity, fun g => ?_⟩, fun g => rfl⟩
    set P := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) g with hP
    have hP0 : 0 ≤ P := apply_nonneg _ _
    have h3 := (hk (toOneParticle g)).trans (mul_le_mul_right ((h1 g).trans
      (pow_le_pow_left' (mul_le_mul_right (h2 g) C₁) 2)) C)
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal hC₁, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine le_of_sq_le_sq (h3.trans (le_of_eq ?_)) (by positivity)
    change C.toReal * (C₁.toReal * (C₂ * P)) ^ 2 = _
    linear_combination (-(C₁.toReal * C₂ * P) ^ 2) * Real.sq_sqrt (ENNReal.toReal_nonneg (a := C))
  · rintro ⟨T, hT⟩
    obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ
      (EuclideanSpace ℝ (Fin 3)) ℂ) ((normSeminorm ℂ ℂ).comp T.toLinearMap)
      (continuous_norm.comp T.continuous)
    -- one power for all seminorms in `s`
    have h1 : ∃ (L : ℕ) (C₁ : ℝ≥0∞), C₁ ≠ ⊤ ∧ ∀ g : 𝓢₃, ENNReal.ofReal
        (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) g) ≤
          C₁ * hermiteNorm L g := by
      clear hs
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, 0, ENNReal.zero_ne_top, fun g => by simp⟩
      | insert p s hp ih =>
        obtain ⟨L, C₁, hC₁, h1⟩ := ih
        obtain ⟨C₂, hC₂, h2⟩ := exists_seminorm_le_hermiteNorm (ι := Fin 3) p.1 p.2
        set L₂ := 2 * Fintype.card (Fin 3) + p.1 + p.2
        refine ⟨max L L₂, max C₁ C₂, by simp [hC₁, hC₂], fun g => ?_⟩
        rw [Finset.sup_insert, Seminorm.sup_apply, ENNReal.ofReal_max]
        refine max_le ((h2 g).trans ?_) ((h1 g).trans ?_)
        · exact mul_le_mul' (le_max_right _ _) (hermiteNorm_mono (le_max_right _ _) g)
        · exact mul_le_mul' (le_max_left _ _) (hermiteNorm_mono (le_max_left _ _) g)
    obtain ⟨L, C₁, hC₁, h1⟩ := h1
    refine continuous_functional_of_le modeValue_nonneg (C := (C * C₁) ^ 2) (by finiteness) L
      fun x => ?_
    obtain ⟨g, rfl⟩ := bijective_toOneParticle.2 x
    have h2 : ‖T g‖ ≤ C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) g := hs g
    have h3 : ‖T g‖ₑ ≤ C * C₁ * hermiteNorm L g := by
      rw [← ofReal_norm, mul_assoc]
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right (h1 g) _
    rw [← hT]
    refine (pow_le_pow_left' h3 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right (hermiteNorm_sq_le_powerSum L g) _

/-- **The condition on the values `yⱼ`** for the oscillator in `ℝ³`: they are the values of a
tempered distribution on the modes. -/
theorem isTempered_modeValue_iff {y : (Fin 3 → ℕ) → ℝ} : IsTempered modeValue y ↔
    ∃ T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ, ∀ j, T (hermitePi j) = y j := by
  rw [isTempered_iff_exists_functional]
  constructor
  · rintro ⟨e, he, hy⟩
    obtain ⟨T, hT⟩ := continuous_oneParticle_iff.1 he
    exact ⟨T, fun j => by rw [hT, toOneParticle_hermitePi, hy]⟩
  · rintro ⟨T, hT⟩
    have h1 : ∀ g, T g = (T.toLinearMap ∘ₗ (oneParticleEquiv.symm : _ →ₗ[ℂ] _)) (toOneParticle g) :=
      fun g => by
        rw [LinearMap.comp_apply, ← oneParticleEquiv_apply]
        simp
    refine ⟨T.toLinearMap ∘ₗ (oneParticleEquiv.symm : _ →ₗ[ℂ] _),
      continuous_oneParticle_iff.2 ⟨T, h1⟩, fun j => ?_⟩
    rw [← toOneParticle_hermitePi, ← h1, hT]

/-- A tempered distribution in terms of its values on the modes: `T(g) = ∑ⱼ gⱼ T(eⱼ)`. -/
theorem hasSum_distribution (T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ) (g : 𝓢₃) :
    HasSum (fun j => coeff (toOneParticle g) j * T (hermitePi j)) (T g) := by
  have h1 : ∀ g, T g = (T.toLinearMap ∘ₗ (oneParticleEquiv.symm : _ →ₗ[ℂ] _)) (toOneParticle g) :=
    fun g => by
      rw [LinearMap.comp_apply, ← oneParticleEquiv_apply]
      simp
  have h2 := hasSum_apply_basisState modeValue_nonneg (continuous_oneParticle_iff.2 ⟨T, h1⟩)
    (toOneParticle g)
  rw [← h1] at h2
  exact h2.congr_fun fun j => by
    rw [h1 (hermitePi j), toOneParticle_hermitePi, mul_comm]

/-! ### The field at a fixed time -/

/-- **The field `φ(g) = Φ(ω^{-1/2} g)`** at a fixed time, on the white noise space. -/
def fieldAtG (c m ħ : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (WhiteNoiseSpace modeValue) :=
  fieldG ħ (toOneParticle (omegaPos c m ħ (-(1 / 2)) g))

/-- It is the restriction of the field on `V`. -/
lemma toFock_fieldAtG (g : 𝓢₃) (ψ : WhiteNoiseSpace modeValue) :
    toFock modeValue (fieldAtG c m ħ g ψ) = fieldAt c m ħ g (toFock modeValue ψ) :=
  toFock_fieldG _ ψ

/-- A tempered distribution is real if it is real on real functions. -/
def IsRealDistribution (T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ g : 𝓢₃, (∀ x, conj (g x) = g x) → conj (T g) = T g

lemma conj_hermitePi (j : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    conj (hermitePi j x) = hermitePi j x := by
  simp only [hermitePi_apply, hermitePiFun, map_prod, conj_ofReal]

/-- Real distributions that agree on the real functions are equal. -/
lemma distribution_ext {S T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ}
    (h : ∀ g : 𝓢₃, (∀ x, conj (g x) = g x) → S g = T g) : S = T := by
  refine ContinuousLinearMap.ext fun g => ?_
  rw [← (hasSum_distribution S g).tsum_eq, ← (hasSum_distribution T g).tsum_eq]
  exact tsum_congr fun j => by rw [h _ (conj_hermitePi j)]

section Mass

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)
include hc hm hħ

/-- **The field on the eigenstate `ev_y`**: `ev_y(φ(g) ψ) = y(ω^{-1/2} g) ev_y(ψ)` for real `g`. -/
theorem fieldEigenstate_fieldAtG {y : (Fin 3 → ℕ) → ℝ} (hy : IsTempered modeValue y) {g : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (ψ : WhiteNoiseSpace modeValue) :
    fieldEigenstate modeValue ħ y (fieldAtG c m ħ g ψ) =
      (∑' j, coeff (toOneParticle (omegaPos c m ħ (-(1 / 2)) g)) j * y j) *
        fieldEigenstate modeValue ħ y ψ :=
  fieldEigenstate_fieldG _ ψ hħ hy (conj_coeff_toOneParticle (conj_omegaPos hc hm hħ _ hg))

/-- The values `yⱼ` from the configuration: `yⱼ = φ_c(ω^{1/2} eⱼ)`. -/
lemma eq_of_configuration {y : (Fin 3 → ℕ) → ℝ} (hy : IsTempered modeValue y)
    {T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ}
    (hT : ∀ g : 𝓢₃, (∀ x, conj (g x) = g x) → ∀ ψ, fieldEigenstate modeValue ħ y
      (fieldAtG c m ħ g ψ) = T g * fieldEigenstate modeValue ħ y ψ) (j : Fin 3 → ℕ) :
    (y j : ℂ) = T (omegaPos c m ħ (1 / 2) (hermitePi j)) := by
  have hr := conj_omegaPos hc hm hħ (1 / 2) (conj_hermitePi j)
  have h1 := hT _ hr (basisState _ 0)
  rw [fieldEigenstate_fieldAtG hc hm hħ hy hr, fieldEigenstate_vacuum hy, mul_one, mul_one,
    omegaPos_omegaPos hc hm hħ, neg_add_cancel, omegaPos_zero, toOneParticle_hermitePi] at h1
  rw [← h1, tsum_eq_single j fun k hk => by rw [coeff_basisState]; simp [hk], coeff_basisState]
  simp

/-- **Theorem 21 (5)**: the eigenstate `ev_y` has a configuration, a unique real tempered
distribution `φ_c` with `ev_y(φ(g) ψ) = φ_c(g) ev_y(ψ)` for all real `g` and all `ψ`. -/
theorem existsUnique_configuration {y : (Fin 3 → ℕ) → ℝ} (hy : IsTempered modeValue y) :
    ∃! T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ, IsRealDistribution T ∧
      ∀ g : 𝓢₃, (∀ x, conj (g x) = g x) → ∀ ψ, fieldEigenstate modeValue ħ y
        (fieldAtG c m ħ g ψ) = T g * fieldEigenstate modeValue ħ y ψ := by
  obtain ⟨S, hS⟩ := isTempered_modeValue_iff.1 hy
  have h1 : ∀ g : 𝓢₃, (S.comp (omegaPos c m ħ (-(1 / 2)))) g =
      ∑' j, coeff (toOneParticle (omegaPos c m ħ (-(1 / 2)) g)) j * y j := fun g => by
    rw [ContinuousLinearMap.comp_apply, ← (hasSum_distribution S _).tsum_eq]
    simp only [hS]
  refine ⟨S.comp (omegaPos c m ħ (-(1 / 2))), ⟨fun g hg => ?_, fun g hg ψ => ?_⟩, fun T hT => ?_⟩
  · rw [h1, conj_tsum]
    refine tsum_congr fun j => ?_
    rw [map_mul, conj_ofReal, conj_coeff_toOneParticle (conj_omegaPos hc hm hħ _ hg)]
  · rw [fieldEigenstate_fieldAtG hc hm hħ hy hg, h1]
  · refine distribution_ext fun g hg => ?_
    have h2 := hT.2 g hg (basisState _ 0)
    rw [fieldEigenstate_fieldAtG hc hm hħ hy hg, fieldEigenstate_vacuum hy, mul_one, mul_one] at h2
    rw [← h2, h1]

/-- **Theorem 21 (5)**: every real tempered distribution `φ_c` is the configuration of exactly one
eigenstate `ev_y`. -/
theorem existsUnique_fieldEigenstate {T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ}
    (hT : IsRealDistribution T) :
    ∃! y : (Fin 3 → ℕ) → ℝ, IsTempered modeValue y ∧
      ∀ g : 𝓢₃, (∀ x, conj (g x) = g x) → ∀ ψ, fieldEigenstate modeValue ħ y
        (fieldAtG c m ħ g ψ) = T g * fieldEigenstate modeValue ħ y ψ := by
  set S := T.comp (omegaPos c m ħ (1 / 2)) with hSdef
  have hSr : ∀ j, ((S (hermitePi j)).re : ℂ) = S (hermitePi j) := fun j =>
    conj_eq_iff_re.1 (hT _ (conj_omegaPos hc hm hħ _ (conj_hermitePi j)))
  have hy : IsTempered modeValue fun j => (S (hermitePi j)).re :=
    isTempered_modeValue_iff.2 ⟨S, fun j => (hSr j).symm⟩
  refine ⟨fun j => (S (hermitePi j)).re, ⟨hy, fun g hg ψ => ?_⟩, fun y ⟨hy', h⟩ => ?_⟩
  · rw [fieldEigenstate_fieldAtG hc hm hħ hy hg]
    simp only [hSr]
    rw [(hasSum_distribution S _).tsum_eq, hSdef, ContinuousLinearMap.comp_apply,
      omegaPos_omegaPos hc hm hħ, add_neg_cancel, omegaPos_zero]
  · funext j
    have h1 := eq_of_configuration hc hm hħ hy' h j
    refine ofReal_injective ?_
    rw [h1, hSr]
    rfl

end Mass

end QuantumEnsembles.FreeField
