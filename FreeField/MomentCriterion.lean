/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.ModeMoments
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A criterion for a finite mean of `h` and of `h²`

One particle in `ℝ³`, and `h = p²/ħ² + x²` (in units of the length `ℓ`). A wave function `g` that is
the limit of Schwartz functions `Gₙ` has a finite mean of `h`, if `|pᵢ Gₙ|` and `|xᵢ Gₙ|` are at
most `A w(p)` for all `n` and all `p ≠ 0`, with

`w(p) = (1 + 1/|p|) / (1 + |p|)³`.

This function is square integrable in three dimensions, although it is not bounded at `p = 0`. For
the mean of `h²` the same is asked for `pᵢ² Gₙ` and `xᵢ² Gₙ`. The criterion is used for the massless
particle, which is the limit of particles with a small mass.

## Main definitions

* `decayWeight`: the function `w`.

## Main results

* `integrable_decayWeight_sq`: `w` is square integrable;
* `fromModes_diagonalOp`: `h = p²/ħ² + x²` on the functions of the momentum;
* `modeMean_one_ne_top_of_le`, `modeMean_two_ne_top_of_le`: the criterion.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The weight -/

/-- The function `w(p) = (1 + 1/|p|) / (1 + |p|)³`. -/
def decayWeight (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 + ‖p‖⁻¹) * ((1 + ‖p‖) ^ 3)⁻¹

lemma decayWeight_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ decayWeight p := by
  rw [decayWeight]
  positivity

lemma inv_pow_le_decayWeight (p : EuclideanSpace ℝ (Fin 3)) :
    ((1 + ‖p‖) ^ 3)⁻¹ ≤ decayWeight p :=
  le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

lemma inv_mul_inv_pow_le_decayWeight (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖⁻¹ * ((1 + ‖p‖) ^ 3)⁻¹ ≤ decayWeight p :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- **`w` is square integrable** in three dimensions. -/
lemma integrable_decayWeight_sq : Integrable fun p => decayWeight p ^ 2 := by
  refine (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (f := fun r : ℝ => ((1 + r⁻¹) * ((1 + r) ^ 3)⁻¹) ^ 2)).2 ?_
  have h1 : IntegrableOn (fun r : ℝ => (1 + ‖r‖) ^ (-(4 : ℝ))) (Set.Ioi 0) :=
    (integrable_one_add_norm (by simp)).integrableOn
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.norm_of_nonneg hr0.le, Real.rpow_neg (by positivity)]
  norm_cast
  field_simp
  rw [show 3 - 1 = 2 from rfl]
  ring

/-- A Schwartz function falls off faster than `1/(1 + |p|)ᵏ`. -/
lemma exists_norm_le_inv_pow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), W)) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, ‖f p‖ ≤ A * ((1 + ‖p‖) ^ k)⁻¹ := by
  have h := fun p => one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
    le_rfl le_rfl f p
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_, (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖) ^ k * ‖f 0‖).trans
    (h 0), fun p => by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h p⟩

lemma norm_sq_eq_integral (φ : 𝓢₃) : ‖schwartzInclusion 3 φ‖ ^ 2 = ∫ p, ‖φ p‖ ^ 2 := by
  rw [L2.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp two_ne_zero volume] with p hp
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp

lemma norm_sq_le_of_le_decayWeight {φ : 𝓢₃} {A : ℝ}
    (hφ : ∀ p, p ≠ 0 → ‖φ p‖ ≤ A * decayWeight p) :
    ‖schwartzInclusion 3 φ‖ ^ 2 ≤ A ^ 2 * ∫ p, decayWeight p ^ 2 := by
  rw [norm_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (integrable_decayWeight_sq.const_mul _) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with p hp
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hφ p hp) 2

/-! ### `h` on the functions of the momentum -/

lemma diagonalOp_toOneParticle (g : 𝓢₃) : diagonalOp modeValue (toOneParticle g) =
    toOneParticle
      (∑ i, (coordMulCLM i (coordMulCLM i g) - coordDerivCLM i (coordDerivCLM i g))) := by
  have h1 : ∑ i, (coordMulCLM i (coordMulCLM i g) - coordDerivCLM i (coordDerivCLM i g)) =
      (2 : ℂ) • oscillatorCLM g := by
    rw [oscillatorCLM, _root_.smul_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      _root_.sum_apply]
    rfl
  ext α
  rw [h1, coeff_diagonalOp, coeff_toOneParticle, coeff_toOneParticle, map_smul,
    hermiteCoeff_oscillatorCLM, modeValue_eq, smul_eq_mul]
  push_cast
  ring

/-- **`h = p²/ħ² + x²` on the functions of the momentum**, with `xᵢ = iħ ∂/∂pᵢ`. -/
theorem fromModes_diagonalOp (hħ : 0 < ħ) (f : OneParticle modeValue) :
    fromModes hħ (diagonalOp modeValue f) = oscillator 3 1 ħ (fromModes hħ f) := by
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  have h1 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hD : ∀ (i : Fin 3) (g : 𝓢₃), toMomentum hħ (coordDerivCLM i g) =
      (I * (ħ : ℂ)⁻¹) • posOpN 3 i (toMomentum hħ g) := fun i g => by
    rw [mul_smul, momentum_toMomentum hħ i g, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  rw [diagonalOp_toOneParticle, fromModes_toOneParticle, fromModes_toOneParticle, map_sum,
    oscillator, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, hD, hD, map_smul, smul_smul, ← positionOp_toMomentum, ← positionOp_toMomentum,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, sub_eq_add_neg, ← neg_smul, add_comm]
  congr 1
  · congr 1
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  · simp

/-- The mean of `h` in a state in `𝒮` is `∑ᵢ (‖pᵢ f‖²/ħ² + ‖xᵢ f‖²)`. -/
lemma modeMean_one_eq (hħ : 0 < ħ) (f : OneParticle modeValue) : modeMean 1 (coeff f) =
    ENNReal.ofReal (∑ i, ((ħ⁻¹) ^ 2 * ‖schwartzInclusion 3 (posOpN 3 i (fromModes hħ f))‖ ^ 2 +
      ‖schwartzInclusion 3 (positionOp 3 ħ i (fromModes hħ f))‖ ^ 2)) := by
  have h1 := hasSum_inner_diagonalOp f
  have h2 := inner_oscillator hħ.ne' 1 (fromModes hħ f)
  rw [← fromModes_diagonalOp, inner_fromModes] at h2
  rw [h2, ofReal_re] at h1
  have h3 : modeMean 1 (coeff f) = ENNReal.ofReal (∑' j, modeValue j * ‖coeff f j‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (modeValue_nonneg j) (sq_nonneg _))
      h1.summable, modeMean]
    refine tsum_congr fun j => ?_
    rw [pow_one, ENNReal.ofReal_mul (modeValue_nonneg j), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  rw [h3, h1.tsum_eq]
  simp only [one_div, inv_one, one_pow, one_mul]

/-- The mean of `h²` in a state in `𝒮` is `‖h f‖²`. -/
lemma modeMean_two_eq (hħ : 0 < ħ) (f : OneParticle modeValue) : modeMean 2 (coeff f) =
    ENNReal.ofReal (‖schwartzInclusion 3 (oscillator 3 1 ħ (fromModes hħ f))‖ ^ 2) := by
  rw [← fromModes_diagonalOp, norm_fromModes, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    enorm_sq_eq_tsum]
  refine tsum_congr fun j => ?_
  change _ = ‖coeff (diagonalOp modeValue f) j‖ₑ ^ 2
  rw [coeff_diagonalOp, eNorm_mul, mul_pow, ← ofReal_norm (modeValue j : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (modeValue_nonneg j), ENNReal.ofReal_pow (modeValue_nonneg j)]

/-! ### The criterion -/

/-- If Schwartz functions `Gₙ` with a common bound converge pointwise to a square integrable
function, their amplitudes in the modes converge. -/
lemma tendsto_amplitude (hħ : 0 < ħ) {G : ℕ → 𝓢₃} {u : L2 (Fin 3)} {B : ℝ}
    (hB : ∀ n p, ‖G n p‖ ≤ B) (hlim : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (u p)))
    (j : Fin 3 → ℕ) : Tendsto (fun n => coeff ((fromModes hħ).symm (G n)) j) atTop
      (𝓝 ((modesIsometry hħ).symm u j)) := by
  set E := fromModes hħ (mode modeValue j) with hE
  have h1 : ∀ v : L2 (Fin 3), (modesIsometry hħ).symm v j = ∫ p, conj (E p) * v p := fun v => by
    rw [← inner_diagonalBasis, ← diagonalInclusion_basisState (a := modeValue),
      ← (modesIsometry hħ).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      ← schwartzInclusion_fromModes, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [E.coeFn_toLp two_ne_zero volume] with p hp
    change ⟪(E.toLp 2 volume : L2 (Fin 3)) p, v p⟫_ℂ = _
    rw [hp, RCLike.inner_apply']
  have h2 : ∀ n, coeff ((fromModes hħ).symm (G n)) j = ∫ p, conj (E p) * G n p := fun n => by
    have h3 := h1 (schwartzInclusion 3 (G n))
    have h4 : (modesIsometry hħ).symm (schwartzInclusion 3 (G n)) =
        diagonalInclusion modeValue ((fromModes hħ).symm (G n)) := by
      rw [LinearIsometryEquiv.symm_apply_eq, ← schwartzInclusion_fromModes,
        LinearEquiv.apply_symm_apply]
    rw [h4] at h3
    refine h3.trans (integral_congr_ae ?_)
    filter_upwards [(G n).coeFn_toLp two_ne_zero volume] with p hp
    exact congrArg (conj (E p) * ·) hp
  simp only [h2, h1]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖E p‖ * B)
    (fun n => ((continuous_conj.comp E.continuous).mul (G n).continuous).aestronglyMeasurable)
    (E.integrable.norm.mul_const B) (fun n => .of_forall fun p => ?_) ?_
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB n p) (norm_nonneg _)
  · filter_upwards [hlim] with p hp
    exact hp.const_mul _

/-- **A criterion for a finite mean of `h`.** -/
theorem modeMean_one_ne_top_of_le (hħ : 0 < ħ) {G : ℕ → 𝓢₃} {u : L2 (Fin 3)} {A B : ℝ}
    (hB : ∀ n p, ‖G n p‖ ≤ B) (hlim : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (u p)))
    (hp : ∀ n i p, p ≠ 0 → ‖posOpN 3 i (G n) p‖ ≤ A * decayWeight p)
    (hx : ∀ n i p, p ≠ 0 → ‖positionOp 3 ħ i (G n) p‖ ≤ A * decayWeight p) :
    modeMean 1 ((modesIsometry hħ).symm u) ≠ ⊤ := by
  set J := A ^ 2 * ∫ p, decayWeight p ^ 2
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑ _ : Fin 3, ((ħ⁻¹) ^ 2 * J + J)))
    (modeMean_le_of_tendsto (l := atTop) (tendsto_amplitude hħ hB hlim) (.of_forall fun n => ?_))
  rw [modeMean_one_eq hħ, LinearEquiv.apply_symm_apply]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => ?_)
  gcongr
  · exact norm_sq_le_of_le_decayWeight (hp n i)
  · exact norm_sq_le_of_le_decayWeight (hx n i)

/-- **A criterion for a finite mean of `h²`.** -/
theorem modeMean_two_ne_top_of_le (hħ : 0 < ħ) {G : ℕ → 𝓢₃} {u : L2 (Fin 3)} {A B : ℝ}
    (hB : ∀ n p, ‖G n p‖ ≤ B) (hlim : ∀ᵐ p, Tendsto (fun n => G n p) atTop (𝓝 (u p)))
    (hp : ∀ n i p, p ≠ 0 → ‖posOpN 3 i (posOpN 3 i (G n)) p‖ ≤ A * decayWeight p)
    (hx : ∀ n i p, p ≠ 0 →
      ‖positionOp 3 ħ i (positionOp 3 ħ i (G n)) p‖ ≤ A * decayWeight p) :
    modeMean 2 ((modesIsometry hħ).symm u) ≠ ⊤ := by
  set K := ∑ _ : Fin 3, ((ħ⁻¹) ^ 2 * A + A) with hK
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K ^ 2 * ∫ p, decayWeight p ^ 2))
    (modeMean_le_of_tendsto (l := atTop) (tendsto_amplitude hħ hB hlim) (.of_forall fun n => ?_))
  rw [modeMean_two_eq hħ, LinearEquiv.apply_symm_apply]
  refine ENNReal.ofReal_le_ofReal (norm_sq_le_of_le_decayWeight fun p h0 => ?_)
  rw [oscillator, LinearMap.sum_apply, _root_.sum_apply, hK, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖(((1 / ħ) ^ 2 : ℝ) : ℂ) * posOpN 3 i (posOpN 3 i (G n)) p +
    ((((1 : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * positionOp 3 ħ i (positionOp 3 ħ i (G n)) p‖ ≤ _
  rw [inv_one, one_pow, ofReal_one, one_mul, one_div, add_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hx n i p h0))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hp n i p h0) (by positivity)

end QuantumEnsembles.FreeField
