/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.BoostLength
public import FreeField.Poincare
import ForMathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One relativistic particle: position and momentum in a moving frame

This file has the part on one particle of Proposition 9 of the note "The free massive scalar field:
time evolution and changes of frame" (`book-problems/QF1/QF1-op1.tex`). Let `u = U(0, Λ)` be a
Lorentz transformation with the rapidity `η ≥ 0`, that is `Λ⁰₀ = cosh η`, and `μ = m c`. For `f ∈ 𝓢(ℝᵈ)`

`‖x u f‖ ≤ e^η ‖x f‖ + sinh η (ħ/2|μ|) ‖f‖` and `‖p u f‖ ≤ e^η ‖p f‖ + sinh η |μ| ‖f‖`,

where the norms include the sum over the components of `x` and `p`.

**The position.** By the chain rule (Eq. (12) of the note)

`x_a u f = u' (∑_b M_ba x_b f + (iħ/2) L_a f)`, `M_ba = ∂q_b/∂p_a`, `L_a = ∂/∂p_a log (E(q)/E(p))`,

where `q` is the momentum that is turned into `p`, and `M` and `L` are taken at `p`. The transposed
matrix `M` has at most the norm `e^η`, and `|L| ≤ sinh η/|μ|`, by the file `BoostLength`.

The bounds are proved in the form `‖x u f‖² ≤ (1 + δ) e^{2η} ‖x f‖² + (1 + 1/δ) a² ‖f‖²` for all
`δ > 0`. This is an inequality between quadratic forms, and holds then for sums over many particles
too.

## Main results

* `positionOp_lorentzCLE`: the position after the transformation;
* `sum_norm_sq_positionOp_lorentzCLE_le`, `sum_norm_sq_posOpN_lorentzCLE_le`: the bounds with `δ`;
* `sqrt_sum_positionOp_lorentzCLE_le`, `sqrt_sum_posOpN_lorentzCLE_le`: the bounds above.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity Matrix
open scoped InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

variable {d : ℕ} {μ ħ η : ℝ}

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝᵈ)` of complex functions of the momentum. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin d), ℂ)

/-! ### Norms as integrals -/

private lemma integrable_norm_sq (g : 𝓢ₙ) : Integrable (fun p => ‖g p‖ ^ 2) (volume : Measure 𝓔) :=
  (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1 (g.memLp 2 two_ne_zero
      volume)

private lemma norm_sq_eq (g : 𝓢ₙ) : ‖schwartzInclusion d g‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 := by
  rw [L2.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp two_ne_zero volume] with p hp
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp

/-- A pointwise bound of sums of squares gives a bound of the norms. -/
private lemma sum_norm_sq_le_of_forall {F G : Fin d → 𝓢ₙ} {g : 𝓢ₙ} {A B : ℝ}
    (h : ∀ p, ∑ i, ‖F i p‖ ^ 2 ≤ A * ∑ i, ‖G i p‖ ^ 2 + B * ‖g p‖ ^ 2) :
    ∑ i, ‖schwartzInclusion d (F i)‖ ^ 2 ≤
      A * ∑ i, ‖schwartzInclusion d (G i)‖ ^ 2 + B * ‖schwartzInclusion d g‖ ^ 2 := by
  simp only [norm_sq_eq]
  rw [← integral_finsetSum _ fun i _ => integrable_norm_sq _,
    ← integral_finsetSum _ fun i _ => integrable_norm_sq _, ← integral_const_mul,
    ← integral_const_mul, ← integral_add
      ((integrable_finsetSum _ fun i _ => integrable_norm_sq _).const_mul _)
      ((integrable_norm_sq _).const_mul _)]
  exact integral_mono (integrable_finsetSum _ fun i _ => integrable_norm_sq _)
    (((integrable_finsetSum _ fun i _ => integrable_norm_sq _).const_mul _).add
      ((integrable_norm_sq _).const_mul _)) h

/-! ### The position after a Lorentz transformation -/

/-- The momentum `q` that `Λ` turns into `p`. -/
local notation "q_[" μ "," Λ "]" => boostMomentum μ (Λ⁻¹).1.1

/-- **The position after a Lorentz transformation**, by the chain rule:
`(x_a u f)(p) = (E(q)/E(p))^{1/2} (∑_b M_ba (x_b f)(q) + (iħ/2) L_a f(q))`, where `Λ` turns the
momentum `q` into `p`, `M_ba = ∂q_b/∂p_a` and `L_a = ∂/∂p_a log (E(q)/E(p))`. -/
theorem positionOp_lorentzCLE (hμ : μ ≠ 0) (Λ : orthochronous d) (a : Fin d) (f : 𝓢ₙ) (p : 𝓔) :
    positionOp d ħ a (lorentzCLE hμ Λ f) p =
      (√(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p) / energyMomentum μ p) : ℝ) *
        (∑ b, (boostMatrix μ (Λ⁻¹).1.1 p b a : ℂ) *
            positionOp d ħ b f (boostMomentum μ (Λ⁻¹).1.1 p) +
          I * ħ / 2 * (logJacobianGrad μ (Λ⁻¹).1.1 p a : ℝ) *
            f (boostMomentum μ (Λ⁻¹).1.1 p)) := by
  set q := boostMomentum μ (Λ⁻¹).1.1 p with hq
  have hEp := energyMomentum_pos hμ p
  have hEq := energyMomentum_pos hμ q
  set b := toEuclideanLin (boostMatrix μ (Λ⁻¹).1.1 p) (unitVec d a) with hb
  -- the derivatives along the line `p + r e_a`
  have hline : HasDerivAt (fun r : ℝ => p + r • unitVec d a) (unitVec d a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec d a)).const_add p
  have h0 : p = p + (0 : ℝ) • unitVec d a := by rw [zero_smul, add_zero]
  have hqd : HasDerivAt (fun r : ℝ => boostMomentum μ (Λ⁻¹).1.1 (p + r • unitVec d a)) b 0 :=
    (hasFDerivAt_boostMomentum hμ (Λ⁻¹).1.1 p).comp_hasDerivAt_of_eq 0 hline h0
  have hq0 : q = boostMomentum μ (Λ⁻¹).1.1 (p + (0 : ℝ) • unitVec d a) := by rw [← h0]
  have hu : ∀ v : 𝓔, ⟪v, unitVec d a⟫_ℝ = v a := fun v => by
    simp [unitVec, EuclideanSpace.inner_single_right]
  have h2 : HasDerivAt (fun r : ℝ => energyMomentum μ (p + r • unitVec d a))
      (p a / energyMomentum μ p) 0 := by
    refine ((hasFDerivAt_energyMomentum hμ p).comp_hasDerivAt_of_eq 0 hline h0).congr_deriv ?_
    change (energyMomentum μ p)⁻¹ * ⟪p, unitVec d a⟫_ℝ = _
    rw [hu, inv_mul_eq_div]
  -- `E(q)` is the first component of `Λ⁻¹ P(p)`
  have h1 : HasDerivAt
      (fun r : ℝ => energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 (p + r • unitVec d a)))
      (boostEnergyGrad μ (Λ⁻¹).1.1 p a) 0 := by
    have h3 : ∀ k : Fin d, HasDerivAt (fun r : ℝ => (p + r • unitVec d a) k)
        (unitVec d a k) 0 := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hline
    have h4 := (h2.const_mul ((Λ⁻¹).1.1 (.inl 0) (.inl 0))).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (h3 k).const_mul ((Λ⁻¹).1.1 (.inl 0) (.inr k)))
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
    · rw [boostEnergyGrad]
      congr 1
      simp [unitVec, PiLp.single_apply]
    · change energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 _) = _
      rw [energyMomentum_boostMomentum (Λ⁻¹).2, mulVec_inl_eq]
      rfl
  set κ := √(energyMomentum μ q / energyMomentum μ p) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (div_pos hEq hEp)
  have hκ2 : κ ^ 2 = energyMomentum μ q / energyMomentum μ p := Real.sq_sqrt (div_pos hEq hEp).le
  set L := logJacobianGrad μ (Λ⁻¹).1.1 p a with hL
  have h3 : HasDerivAt (fun r : ℝ => √(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1
      (p + r • unitVec d a)) / energyMomentum μ (p + r • unitVec d a))) (κ / 2 * L) 0 := by
    have h4 := (h1.fun_div h2 (by rw [← h0]; exact hEp.ne')).sqrt
      (by rw [← h0]; exact (div_pos hEq hEp).ne')
    simp only [← h0] at h4
    refine h4.congr_deriv ?_
    rw [← hq, ← hκ, div_eq_iff (by positivity)]
    have h5 : κ / 2 * L * (2 * κ) = κ ^ 2 * L := by ring
    rw [h5, hκ2, hL, logJacobianGrad, ← hq]
    field_simp
  have h4 : HasDerivAt (fun r : ℝ => lorentzCLE hμ Λ f (p + r • unitVec d a))
      (((κ / 2 * L : ℝ) : ℂ) * f q + (κ : ℂ) * fderiv ℝ f q b) 0 := by
    have h5 := h3.ofReal_comp.mul ((f.hasFDerivAt (x := q)).comp_hasDerivAt_of_eq 0 hqd hq0)
    simp only [Function.comp_apply, ← h0] at h5
    refine h5.congr_of_eventuallyEq (.of_forall fun r => ?_)
    exact lorentzCLE_apply hμ Λ f _
  have h5 := ((lorentzCLE hμ Λ f).hasFDerivAt (x := p)).comp_hasDerivAt_of_eq 0 hline h0
  have h6 : fderiv ℝ f q b =
      ∑ k, (boostMatrix μ (Λ⁻¹).1.1 p k a : ℂ) * fderiv ℝ f q (unitVec d k) := by
    have h7 : b = ∑ k, boostMatrix μ (Λ⁻¹).1.1 p k a • unitVec d k := by
      ext i
      simp [hb, unitVec, Matrix.toLpLin_apply, Finset.sum_apply, Pi.single_apply]
    rw [h7, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, real_smul]
  rw [positionOp_apply, h5.unique h4, h6]
  simp only [positionOp_apply]
  have h7 : ∑ k, (boostMatrix μ (Λ⁻¹).1.1 p k a : ℂ) * (I * ħ * fderiv ℝ f q (unitVec d k)) =
      I * ħ * ∑ k, (boostMatrix μ (Λ⁻¹).1.1 p k a : ℂ) * fderiv ℝ f q (unitVec d k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h7]
  push_cast
  ring

lemma norm_lorentzCLE_apply (hμ : μ ≠ 0) (Λ : orthochronous d) (f : 𝓢ₙ) (p : 𝓔) :
    ‖lorentzCLE hμ Λ f p‖ =
      √(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p) / energyMomentum μ p) *
        ‖f (boostMomentum μ (Λ⁻¹).1.1 p)‖ := by
  rw [lorentzCLE_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-! ### The bounds -/

/-- **The mean square position after a Lorentz transformation**, for every `δ > 0`:
`‖x u f‖² ≤ (1 + δ) e^{2η} ‖x f‖² + (1 + 1/δ) (sinh η ħ/2|μ|)² ‖f‖²`. -/
theorem sum_norm_sq_positionOp_lorentzCLE_le (hμ : μ ≠ 0) {Λ : orthochronous d} (hη : 0 ≤ η)
    (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η) {δ : ℝ} (hδ : 0 < δ) (f : 𝓢ₙ) :
    ∑ i, ‖schwartzInclusion d (positionOp d ħ i (lorentzCLE hμ Λ f))‖ ^ 2 ≤
      (1 + δ) * Real.exp η ^ 2 * ∑ i, ‖schwartzInclusion d (positionOp d ħ i f)‖ ^ 2 +
        (1 + δ⁻¹) * (Real.sinh η * (ħ / (2 * |μ|))) ^ 2 * ‖schwartzInclusion d f‖ ^ 2 := by
  have hΛ' : (Λ⁻¹).1.1 (.inl 0) (.inl 0) = Real.cosh η := (inv_inl_inl Λ.1).trans hΛ
  have h1 : ∀ i, ‖schwartzInclusion d (positionOp d ħ i f)‖ =
      ‖schwartzInclusion d (lorentzCLE hμ Λ (positionOp d ħ i f))‖ := fun i =>
    (norm_lorentzCLE hμ Λ _).symm
  simp only [h1]
  rw [← norm_lorentzCLE hμ Λ f]
  refine sum_norm_sq_le_of_forall (F := fun i => positionOp d ħ i (lorentzCLE hμ Λ f))
    (G := fun i => lorentzCLE hμ Λ (positionOp d ħ i f)) (g := lorentzCLE hμ Λ f) fun p => ?_
  simp only [positionOp_lorentzCLE, norm_lorentzCLE_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
  set q := boostMomentum μ (Λ⁻¹).1.1 p
  set κ := √(energyMomentum μ q / energyMomentum μ p)
  have h2 := sum_norm_boostMatrix_transpose_sq_le (μ := μ) hη hΛ' p fun b => positionOp d ħ b f q
  have h3 := sum_logJacobianGrad_sq_le hμ (Λ⁻¹).2 hΛ' p
  set A := fun a => ∑ b, (boostMatrix μ (Λ⁻¹).1.1 p b a : ℂ) * positionOp d ħ b f q
  set L := logJacobianGrad μ (Λ⁻¹).1.1 p
  have h4 : ∀ a, ‖A a + I * ħ / 2 * (L a : ℝ) * f q‖ ^ 2 ≤
      (1 + δ) * ‖A a‖ ^ 2 + (1 + δ⁻¹) * ((ħ / 2) ^ 2 * L a ^ 2 * ‖f q‖ ^ 2) := fun a => by
    have h5 : ‖I * ħ / 2 * (L a : ℝ) * f q‖ ^ 2 = (ħ / 2) ^ 2 * L a ^ 2 * ‖f q‖ ^ 2 := by
      simp only [norm_mul, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow,
        sq_abs, Complex.norm_ofNat, one_mul]
    rw [← h5]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (Real.add_sq_le_of_pos hδ _ _)
  have h5 : ∑ a, ‖A a + I * ħ / 2 * (L a : ℝ) * f q‖ ^ 2 ≤
      (1 + δ) * (Real.exp η ^ 2 * ∑ b, ‖positionOp d ħ b f q‖ ^ 2) +
        (1 + δ⁻¹) * ((ħ / 2) ^ 2 * (Real.sinh η / |μ|) ^ 2 * ‖f q‖ ^ 2) := by
    refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    gcongr
  refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg κ)).trans (le_of_eq ?_)
  have hμ' : |μ| ≠ 0 := abs_ne_zero.2 hμ
  field_simp

/-- **The mean square momentum after a Lorentz transformation**, for every `δ > 0`:
`‖p u f‖² ≤ (1 + δ) e^{2η} ‖p f‖² + (1 + 1/δ) (sinh η |μ|)² ‖f‖²`. -/
theorem sum_norm_sq_posOpN_lorentzCLE_le (hμ : μ ≠ 0) {Λ : orthochronous d} (hη : 0 ≤ η)
    (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η) {δ : ℝ} (hδ : 0 < δ) (f : 𝓢ₙ) :
    ∑ i, ‖schwartzInclusion d (posOpN d i (lorentzCLE hμ Λ f))‖ ^ 2 ≤
      (1 + δ) * Real.exp η ^ 2 * ∑ i, ‖schwartzInclusion d (posOpN d i f)‖ ^ 2 +
        (1 + δ⁻¹) * (Real.sinh η * |μ|) ^ 2 * ‖schwartzInclusion d f‖ ^ 2 := by
  have h1 : ∀ i, ‖schwartzInclusion d (posOpN d i f)‖ =
      ‖schwartzInclusion d (lorentzCLE hμ Λ (posOpN d i f))‖ := fun i =>
    (norm_lorentzCLE hμ Λ _).symm
  simp only [h1]
  rw [← norm_lorentzCLE hμ Λ f]
  refine sum_norm_sq_le_of_forall (F := fun i => posOpN d i (lorentzCLE hμ Λ f))
    (G := fun i => lorentzCLE hμ Λ (posOpN d i f)) (g := lorentzCLE hμ Λ f) fun p => ?_
  have h2 : boostMomentum μ Λ.1.1 (boostMomentum μ (Λ⁻¹).1.1 p) = p := (lorentzEquiv μ Λ).left_inv p
  have h3 := norm_boostMomentum_le (μ := μ) hη hΛ (boostMomentum μ (Λ⁻¹).1.1 p)
  rw [h2] at h3
  simp only [posOpN_apply, norm_lorentzCLE_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
  set q := boostMomentum μ (Λ⁻¹).1.1 p
  set κ := √(energyMomentum μ q / energyMomentum μ p)
  have h4 : ‖p‖ ^ 2 ≤ (1 + δ) * (Real.exp η * ‖q‖) ^ 2 + (1 + δ⁻¹) * (Real.sinh η * |μ|) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (Real.add_sq_le_of_pos hδ _ _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ κ ^ 2 * ‖f q‖ ^ 2)).trans
    (le_of_eq ?_)
  rw [mul_pow (Real.sinh η), sq_abs]
  ring

/-- `‖x u f‖ ≤ e^η ‖x f‖ + sinh η (ħ/2|μ|) ‖f‖`. The last term is of the order of the Compton
wavelength `ħ/mc`. -/
theorem sqrt_sum_positionOp_lorentzCLE_le (hμ : μ ≠ 0) (hħ : 0 ≤ ħ) {Λ : orthochronous d}
    (hη : 0 ≤ η) (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η) (f : 𝓢ₙ) :
    √(∑ i, ‖schwartzInclusion d (positionOp d ħ i (lorentzCLE hμ Λ f))‖ ^ 2) ≤
      Real.exp η * √(∑ i, ‖schwartzInclusion d (positionOp d ħ i f)‖ ^ 2) +
        Real.sinh η * (ħ / (2 * |μ|)) * ‖schwartzInclusion d f‖ := by
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  refine Real.sqrt_le_iff.2 ⟨by positivity, Real.le_add_sq_of_forall (by positivity) (by positivity)
    fun δ hδ => (sum_norm_sq_positionOp_lorentzCLE_le hμ hη hΛ hδ f).trans (le_of_eq ?_)⟩
  rw [mul_pow (Real.exp η), mul_pow _ ‖_‖, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_assoc, mul_assoc (1 + δ⁻¹)]

/-- `‖p u f‖ ≤ e^η ‖p f‖ + sinh η |μ| ‖f‖`, with `μ = m c`. -/
theorem sqrt_sum_posOpN_lorentzCLE_le (hμ : μ ≠ 0) {Λ : orthochronous d}
    (hη : 0 ≤ η) (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η) (f : 𝓢ₙ) :
    √(∑ i, ‖schwartzInclusion d (posOpN d i (lorentzCLE hμ Λ f))‖ ^ 2) ≤
      Real.exp η * √(∑ i, ‖schwartzInclusion d (posOpN d i f)‖ ^ 2) +
        Real.sinh η * |μ| * ‖schwartzInclusion d f‖ := by
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  refine Real.sqrt_le_iff.2 ⟨by positivity, Real.le_add_sq_of_forall (by positivity) (by positivity)
    fun δ hδ => (sum_norm_sq_posOpN_lorentzCLE_le hμ hη hΛ hδ f).trans (le_of_eq ?_)⟩
  rw [mul_pow (Real.exp η), mul_pow _ ‖_‖, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_assoc, mul_assoc (1 + δ⁻¹)]

end QuantumEnsembles.FreeField
