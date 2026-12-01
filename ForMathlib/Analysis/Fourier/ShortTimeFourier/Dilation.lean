/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Fourier.ShortTimeFourier.Wehrl

/-!
# The short-time Fourier transform with a Gaussian window of width `a`

For `a > 0` let `φ_a(x) = a^{-1/2} φ(x / a)` be the Gaussian window of width `a`, normalized in
`L²`, and `V_a ψ (x, ω) = ∫ e^{-2π i y ω} ψ(y) φ_a(x - y) dy`. With the unitary dilation
`D_a ψ (y) = √a ψ(a y)`,
`V_a ψ (x, ω) = V (D_a ψ) (x / a, a ω)`,
and `(x, ω) ↦ (x / a, a ω)` preserves area. So the bound, continuity, the `q`-marginal and Lieb's
inequality carry over from the window `φ = φ_1`. The Fourier transform of `M_ω T_x φ_a` is
`M_{-x} T_ω φ_{1/a}` up to a phase, which gives the Fourier-side formula
`V_a ψ (x, ω) = e^{-2π i x ω} V_{1/a} ψ̂ (ω, -x)` and the `p`-marginal
`∫ |V_a ψ (x, ω)|² dx = ∫ |ψ̂(ξ)|² φ_{1/a}(ω - ξ)² dξ`.

Squeezed coherent states are the case of general `a`: a Husimi function with position width
`a² / (4π)` and momentum width `1 / (4π a²)` is `|V_a ψ|²`.

## Main definitions

* `Real.dilatedWindow a`: the window `φ_a`;
* `Real.dilate a ψ`: the dilation `D_a ψ`;
* `Real.stftDilated a ψ x ω`: the STFT `V_a ψ (x, ω)`.

## Main results

* `Real.stftDilated_eq`: `V_a ψ (x, ω) = V (D_a ψ) (x / a, a ω)`;
* `Real.lintegral_eNorm_stftDilated_sq`, `Real.lintegral_eNorm_stftDilated_sq_fst`: the
  marginals;
* `Real.stftDilated_eq_stftDilated_fourier`: the Fourier-side formula;
* `Real.one_le_lintegral_negMulLog_norm_stftDilated_sq`: Lieb's inequality.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

@[expose] public section

/-- Scaling a lower integral over `ℝ`: `∫⁻ g(a x) dx = |a⁻¹| ∫⁻ g`. -/
theorem MeasureTheory.Measure.lintegral_comp_mul_left {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g (a * x) = ENNReal.ofReal |a⁻¹| * ∫⁻ y, g y := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have h := lintegral_map_equiv g e (μ := volume)
  have he : (e : ℝ → ℝ) = (a * ·) := rfl
  rw [he, Real.map_volume_mul_left ha, lintegral_smul_measure] at h
  rw [← h, smul_eq_mul]

namespace Real

/-- The Gaussian window of width `a`, `φ_a(x) = a^{-1/2} φ(x / a)`, normalized in `L²`. -/
noncomputable def dilatedWindow (a x : ℝ) : ℝ := (√a)⁻¹ * gaussianWindow (x / a)

/-- The short-time Fourier transform with the Gaussian window of width `a`. -/
noncomputable def stftDilated (a : ℝ) (ψ : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  ∫ y : ℝ, cexp (-(2 * π * I * y * ω)) * ψ y * (dilatedWindow a (x - y) : ℂ)

/-- The unitary dilation `D_a ψ (y) = √a ψ(a y)` of `L²(ℝ)`. -/
noncomputable def dilate (a : ℝ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ := (√a : ℂ) * ψ (a * y)

/-- The dilated window is nonnegative. -/
theorem dilatedWindow_nonneg (a x : ℝ) : 0 ≤ dilatedWindow a x :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (gaussianWindow_nonneg _)

/-- The STFT with the window of width `a` is the STFT of the dilation `D_a ψ` at
`(x / a, a ω)`. -/
theorem stftDilated_eq {a : ℝ} (ha : 0 < a) (ψ : ℝ → ℂ) (x ω : ℝ) :
    stftDilated a ψ x ω = stft (dilate a ψ) (x / a) (a * ω) := by
  set G : ℝ → ℂ := fun y ↦ cexp (-(2 * π * I * y * ω)) * ψ y * (dilatedWindow a (x - y) : ℂ)
  have hs : (√a : ℂ) = a * ((√a)⁻¹ : ℝ) := by
    have h := Real.mul_self_sqrt ha.le
    rw [← ofReal_mul]; congr 1; field_simp; linarith [h]
  have hH : (fun t : ℝ ↦ cexp (-(2 * π * I * t * ((a * ω : ℝ) : ℂ))) * dilate a ψ t *
      (gaussianWindow (x / a - t) : ℂ)) = fun t ↦ (a : ℂ) * G (a * t) := by
    funext t
    simp only [G, dilate, dilatedWindow, hs]
    rw [show (x - a * t) / a = x / a - t by field_simp]
    push_cast
    ring_nf
  rw [stft, hH, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 ha),
    real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one, one_mul]
  rfl


/-- Multiplication by `a ≠ 0` is quasi-measure-preserving on `ℝ`. -/
theorem quasiMeasurePreserving_const_mul {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (a * ·) (volume : Measure ℝ) volume :=
  ⟨(measurable_const_mul a).aemeasurable, by
    rw [Real.map_volume_mul_left ha]; exact Measure.smul_absolutelyContinuous⟩

/-- The dilation of a square integrable function is square integrable. -/
theorem memLp_dilate {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) : MemLp (dilate a ψ) 2 := by
  have hm : AEStronglyMeasurable (dilate a ψ) :=
    (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_const_mul ha.ne')).const_mul _
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have h := ((hψ.integrable_norm_pow two_ne_zero).comp_mul_left' ha.ne').const_mul a
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only [dilate, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ha.le]

/-- The dilation preserves the `L²` norm, as a lower integral. -/
theorem lintegral_eNorm_dilate_sq {a : ℝ} (ha : 0 < a) (ψ : ℝ → ℂ) :
    ∫⁻ y, ‖dilate a ψ y‖ₑ ^ 2 = ∫⁻ y, ‖ψ y‖ₑ ^ 2 := by
  have h (y : ℝ) : ‖dilate a ψ y‖ₑ ^ 2 = ENNReal.ofReal a * ‖ψ (a * y)‖ₑ ^ 2 := by
    rw [dilate, eNorm_mul, mul_pow, ← ofReal_norm (_ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, Real.sq_sqrt ha.le]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_mul_left ha.ne' (fun t ↦ ‖ψ t‖ₑ ^ 2), ← mul_assoc,
    ← ENNReal.ofReal_mul ha.le, abs_of_pos (inv_pos.2 ha), mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

/-- The dilation preserves the `L²` norm. -/
theorem integral_norm_dilate_sq {a : ℝ} (ha : 0 < a) (ψ : ℝ → ℂ) :
    ∫ y, ‖dilate a ψ y‖ ^ 2 = ∫ y, ‖ψ y‖ ^ 2 := by
  have h (y : ℝ) : ‖dilate a ψ y‖ ^ 2 = a * ‖ψ (a * y)‖ ^ 2 := by
    simp only [dilate, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt ha.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ ‖ψ t‖ ^ 2),
    abs_of_pos (inv_pos.2 ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- `|V_a ψ (x, ω)|² ≤ ‖ψ‖₂²`. -/
theorem norm_stftDilated_sq_le {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x ω : ℝ) :
    ‖stftDilated a ψ x ω‖ ^ 2 ≤ ∫ y, ‖ψ y‖ ^ 2 := by
  rw [stftDilated_eq ha, ← integral_norm_dilate_sq ha]
  exact norm_stft_sq_le (memLp_dilate ha hψ) _ _

/-- The STFT with the window of width `a` is jointly continuous. -/
theorem continuous_stftDilated {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Continuous fun p : ℝ × ℝ ↦ stftDilated a ψ p.1 p.2 := by
  have h : (fun p : ℝ × ℝ ↦ stftDilated a ψ p.1 p.2) =
      (fun q : ℝ × ℝ ↦ stft (dilate a ψ) q.1 q.2) ∘ fun p : ℝ × ℝ ↦ (p.1 / a, a * p.2) :=
    funext fun p ↦ stftDilated_eq ha ψ _ _
  rw [h]
  exact (continuous_stft (memLp_dilate ha hψ)).comp (by fun_prop)

/-- The map `(x, ω) ↦ (x / a, a ω)` preserves lower integrals over the time-frequency plane. -/
theorem lintegral_comp_div_mul {a : ℝ} (ha : 0 < a) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, F (p.1 / a, a * p.2) = ∫⁻ p, F p := by
  have hm : Measurable fun p : ℝ × ℝ ↦ F (p.1 / a, a * p.2) := hF.comp (by fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × ℝ ↦ F (p.1 / a, a * p.2)) hm.aemeasurable,
    lintegral_prod _ hF.aemeasurable]
  have h1 (x : ℝ) : ∫⁻ ω, F (x / a, a * ω) = ENNReal.ofReal a⁻¹ * ∫⁻ ω, F (x / a, ω) := by
    rw [Measure.lintegral_comp_mul_left ha.ne' (fun ω ↦ F (x / a, ω)), abs_of_pos (inv_pos.2 ha)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (fun x : ℝ ↦ ∫⁻ ω, F (x / a, ω)) = fun x ↦ (fun t ↦ ∫⁻ ω, F (t, ω)) (a⁻¹ * x) by
      funext x; rw [div_eq_inv_mul],
    Measure.lintegral_comp_mul_left (inv_ne_zero ha.ne') (fun t ↦ ∫⁻ ω, F (t, ω)), inv_inv,
    abs_of_pos ha, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

/-- **Lieb's inequality** for the STFT with the Gaussian window of width `a`. -/
theorem one_le_lintegral_negMulLog_norm_stftDilated_sq {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ}
    (hψ : MemLp ψ 2) (h1 : ∫ y, ‖ψ y‖ ^ 2 = 1) :
    1 ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (negMulLog (‖stftDilated a ψ p.1 p.2‖ ^ 2)) := by
  have hF : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (negMulLog (‖stft (dilate a ψ) p.1 p.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_negMulLog.measurable.comp
      ((continuous_stft (memLp_dilate ha hψ)).norm.pow 2).measurable)
  simp_rw [stftDilated_eq ha]
  rw [lintegral_comp_div_mul ha hF]
  exact one_le_lintegral_negMulLog_norm_stft_sq (memLp_dilate ha hψ)
    ((integral_norm_dilate_sq ha ψ).trans h1)


/-- `φ_a(t)² = a⁻¹ φ(t / a)²`. -/
theorem dilatedWindow_sq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    dilatedWindow a t ^ 2 = a⁻¹ * gaussianWindow (t / a) ^ 2 := by
  rw [dilatedWindow, mul_pow, inv_pow, Real.sq_sqrt ha.le]

/-- The `q`-marginal of the spectrogram with the window of width `a`:
`∫ |V_a ψ (x, ω)|² dω = ∫ |ψ(y)|² φ_a(x - y)² dy`. -/
theorem lintegral_eNorm_stftDilated_sq {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (x : ℝ) :
    ∫⁻ ω, ‖stftDilated a ψ x ω‖ₑ ^ 2 =
      ∫⁻ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (dilatedWindow a (x - y)) ^ 2 := by
  simp_rw [stftDilated_eq ha]
  rw [Measure.lintegral_comp_mul_left ha.ne' (fun ω ↦ ‖stft (dilate a ψ) (x / a) ω‖ₑ ^ 2),
    lintegral_eNorm_stft_sq (memLp_dilate ha hψ)]
  have h (y : ℝ) : ‖dilate a ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x / a - y)) ^ 2 =
      ENNReal.ofReal a * (fun t ↦ ‖ψ t‖ₑ ^ 2 *
        ENNReal.ofReal (gaussianWindow ((x - t) / a)) ^ 2) (a * y) := by
    rw [dilate, eNorm_mul, mul_pow, ← ofReal_norm (_ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, Real.sq_sqrt ha.le]
    simp only [show (x - a * y) / a = x / a - y by field_simp]
    ring
  have h2 (y : ℝ) : ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (dilatedWindow a (x - y)) ^ 2 =
      ENNReal.ofReal a⁻¹ * (‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow ((x - y) / a)) ^ 2) := by
    rw [← ENNReal.ofReal_pow (dilatedWindow_nonneg _ _), dilatedWindow_sq ha,
      ENNReal.ofReal_mul (inv_pos.2 ha).le, ENNReal.ofReal_pow (gaussianWindow_nonneg _)]
    ring
  simp_rw [h, h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_mul_left ha.ne' (fun t ↦ ‖ψ t‖ₑ ^ 2 *
      ENNReal.ofReal (gaussianWindow ((x - t) / a)) ^ 2), abs_of_pos (inv_pos.2 ha),
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le,
    inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]


/-- The window of width `a` translated by `x` and modulated by `ω`. -/
noncomputable def modulatedDilatedWindow (a x ω : ℝ) (y : ℝ) : ℂ :=
  cexp (2 * π * I * y * ω) * (dilatedWindow a (x - y) : ℂ)

/-- The modulated window of width `a` as a complex Gaussian. -/
theorem modulatedDilatedWindow_eq {a : ℝ} (ha : 0 < a) (x ω y : ℝ) :
    modulatedDilatedWindow a x ω y = ((√a)⁻¹ : ℂ) * 2 ^ (1 / 4 : ℂ) *
      cexp (-(π / a ^ 2) * y ^ 2 + (2 * π * x / a ^ 2 + 2 * π * I * ω) * y +
        -(π * x ^ 2 / a ^ 2)) := by
  simp only [modulatedDilatedWindow, dilatedWindow, gaussianWindow, ofReal_mul, ofReal_exp,
    ofReal_inv]
  rw [ofReal_cpow (by norm_num)]
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [show ∀ (u v w e : ℂ), cexp u * (v * (w * cexp e)) = v * w * (cexp u * cexp e) by
    intros; ring, ← Complex.exp_add]
  push_cast
  congr 2
  field_simp
  ring

/-- The modulated window of width `a` is integrable. -/
theorem integrable_modulatedDilatedWindow {a : ℝ} (ha : 0 < a) (x ω : ℝ) :
    Integrable (modulatedDilatedWindow a x ω) := by
  rw [show modulatedDilatedWindow a x ω = _ from funext (modulatedDilatedWindow_eq ha x ω)]
  have hb : 0 < (((π / a ^ 2 : ℝ)) : ℂ).re := by rw [ofReal_re]; positivity
  refine ((integrable_cexp_quadratic hb (2 * π * x / a ^ 2 + 2 * π * I * ω)
    (-(π * x ^ 2 / a ^ 2))).const_mul (((√a)⁻¹ : ℂ) * 2 ^ (1 / 4 : ℂ))).congr
    (ae_of_all _ fun y ↦ ?_)
  push_cast
  rfl

/-- `|M_ω T_x φ_a (y)| = φ_a(x - y)`. -/
theorem norm_modulatedDilatedWindow (a x ω y : ℝ) :
    ‖modulatedDilatedWindow a x ω y‖ = dilatedWindow a (x - y) := by
  rw [modulatedDilatedWindow, norm_mul,
    show (2 * π * I * y * ω : ℂ) = ((2 * π * y * ω : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (dilatedWindow_nonneg _ _)]

/-- The modulated window of width `a` is square integrable. -/
theorem memLp_modulatedDilatedWindow {a : ℝ} (ha : 0 < a) (x ω : ℝ) :
    MemLp (modulatedDilatedWindow a x ω) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (integrable_modulatedDilatedWindow ha x ω).1).2 ?_
  simp_rw [norm_modulatedDilatedWindow, dilatedWindow_sq ha, gaussianWindow_sq]
  have h := ((integrable_exp_neg_mul_sq (b := 2 * π / a ^ 2) (by positivity)).comp_sub_left
    x).const_mul (a⁻¹ * √2)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [div_pow]
  ring_nf

/-- The Fourier transform of the modulated window of width `a` is a modulated window of width
`1 / a`: `𝓕 (M_ω T_x φ_a) (ξ) = e^{-2π i x (ξ - ω)} φ_{1/a}(ξ - ω)`. -/
theorem fourier_modulatedDilatedWindow {a : ℝ} (ha : 0 < a) (x ω ξ : ℝ) :
    𝓕 (modulatedDilatedWindow a x ω) ξ =
      cexp (-(2 * π * I * x * (ξ - ω))) * (dilatedWindow a⁻¹ (ξ - ω) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  simp_rw [modulatedDilatedWindow_eq ha, smul_eq_mul, mul_left_comm (cexp _), ← Complex.exp_add]
  have (y : ℝ) : ↑(-2 * π * y * ξ) * I + (-(π / a ^ 2) * y ^ 2 +
      (2 * π * x / a ^ 2 + 2 * π * I * ω) * y + -(π * x ^ 2 / a ^ 2)) =
      -(π / a ^ 2) * y ^ 2 + (2 * π * x / a ^ 2 + 2 * π * I * (ω - ξ)) * y +
        -(π * x ^ 2 / a ^ 2) := by
    push_cast; ring
  simp_rw [this]
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (-((π : ℂ) / (a : ℂ) ^ 2)).re < 0 := by
    rw [show -((π : ℂ) / (a : ℂ) ^ 2) = ((-(π / a ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    have : 0 < π / a ^ 2 := by positivity
    linarith
  rw [integral_const_mul, integral_cexp_quadratic hb, neg_neg,
    show (π : ℂ) / (π / (a : ℂ) ^ 2) = ((a ^ 2 : ℝ) : ℂ) by push_cast; field_simp,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (sq_nonneg a),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
  simp only [dilatedWindow, gaussianWindow, Real.sqrt_inv, inv_inv, ofReal_mul, ofReal_exp]
  rw [ofReal_cpow (by norm_num)]
  push_cast
  have hs : (√a : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne'
  have key : ((√a : ℂ))⁻¹ * a = √a := by
    rw [show (a : ℂ) = (√a : ℂ) * (√a : ℂ) by rw [← ofReal_mul, Real.mul_self_sqrt ha.le]]
    field_simp
  have hexp : cexp (-(π * x ^ 2 / a ^ 2) -
      (2 * π * x / a ^ 2 + 2 * π * I * (ω - ξ)) ^ 2 / (4 * -(π / a ^ 2))) =
      cexp (-(2 * π * I * x * (ξ - ω))) * cexp (-π * ((ξ - ω) / (a : ℂ)⁻¹) ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  linear_combination (2 ^ (1 / 4 : ℂ) * cexp (-(π * x ^ 2 / a ^ 2) -
      (2 * π * x / a ^ 2 + 2 * π * I * (ω - ξ)) ^ 2 / (4 * -(π / a ^ 2)))) * key +
    ((√a : ℂ) * 2 ^ (1 / 4 : ℂ)) * hexp


/-- The dilated window is even. -/
theorem dilatedWindow_sub_comm (a x y : ℝ) : dilatedWindow a (y - x) = dilatedWindow a (x - y) := by
  rw [dilatedWindow, dilatedWindow, show (y - x) / a = -((x - y) / a) by ring, gaussianWindow,
    gaussianWindow, neg_sq]

/-- The STFT with the window of width `a` as an `L²` inner product. -/
theorem stftDilated_eq_inner {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x ω : ℝ) :
    stftDilated a ψ x ω = ⟪(memLp_modulatedDilatedWindow ha x ω).toLp _, hψ.toLp ψ⟫_ℂ := by
  rw [L2.inner_def, stftDilated]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_modulatedDilatedWindow ha x ω).coeFn_toLp, hψ.coeFn_toLp] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, modulatedDilatedWindow, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- The STFT with the window of width `a`, computed on the Fourier side:
`V_a ψ (x, ω) = e^{-2π i x ω} V_{1/a} ψ̂ (ω, -x)`. -/
theorem stftDilated_eq_stftDilated_fourier {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (x ω : ℝ) :
    stftDilated a ψ x ω = cexp (-(2 * π * I * x * ω)) *
      stftDilated a⁻¹ (𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ω (-x) := by
  rw [stftDilated_eq_inner ha hψ, ← Lp.inner_fourier_eq, L2.inner_def, stftDilated,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_modulatedDilatedWindow ha x ω).coeFn_fourier_toLp
    (memLp_modulatedDilatedWindow ha x ω)] with ξ hξ
  rw [hξ, fourier_modulatedDilatedWindow ha, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, dilatedWindow_sub_comm _ ξ ω]
  simp only [map_mul, map_neg, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [show cexp (-(2 * π * -I * x * (ξ - ω))) =
      cexp (-(2 * π * I * x * ω)) * cexp (-(2 * π * I * ξ * ((-x : ℝ) : ℂ))) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- The `p`-marginal of the spectrogram with the window of width `a`. -/
theorem lintegral_eNorm_stftDilated_sq_fst {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (ω : ℝ) :
    ∫⁻ x, ‖stftDilated a ψ x ω‖ₑ ^ 2 =
      ∫⁻ ξ, ‖(𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 *
        ENNReal.ofReal (dilatedWindow a⁻¹ (ω - ξ)) ^ 2 := by
  rw [← lintegral_eNorm_stftDilated_sq (inv_pos.2 ha) (Lp.memLp _) ω,
    ← lintegral_neg_eq_self (fun x ↦
      ‖stftDilated a⁻¹ (𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ω x‖ₑ ^ 2)]
  refine lintegral_congr fun x ↦ ?_
  rw [stftDilated_eq_stftDilated_fourier ha hψ, eNorm_mul, show -(2 * π * I * x * ω : ℂ) =
    ((-(2 * π * x * ω) : ℝ) : ℂ) * I by push_cast; ring, eNorm_exp_ofReal_mul_I, one_mul]

end Real
