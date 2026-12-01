/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Fourier.ShortTimeFourier.Bargmann

/-!
# Moyal's identity for the short-time Fourier transform

For fixed `x`, the short-time Fourier transform `ω ↦ V ψ (x, ω)` with the Gaussian window `φ` is
the Fourier transform of `y ↦ ψ(y) φ(x - y)`, which lies in `L¹ ∩ L²` when `ψ ∈ L²`. Plancherel's
theorem on `L¹ ∩ L²` (`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`) gives the marginal
`∫ |V ψ (x, ω)|² dω = ∫ |ψ(y)|² φ(x - y)² dy`,
and integrating in `x` (Tonelli, `∫ φ² = 1`) gives **Moyal's identity**
`∫∫ |V ψ|² = ‖ψ‖₂²`.
The Fourier-side formula `V ψ (x, ω) = e^{-2π i x ω} V ψ̂ (ω, -x)` turns the first marginal into
the second, `∫ |V ψ (x, ω)|² dx = ∫ |ψ̂(ξ)|² φ(ω - ξ)² dξ`.

## Main results

* `Real.stft_eq_fourier`: `V ψ (x, ·)` is a Fourier transform;
* `Real.lintegral_eNorm_stft_sq`, `Real.lintegral_eNorm_stft_sq_fst`: the two marginals;
* `Real.lintegral_eNorm_stft_sq_prod`, `Real.integral_norm_stft_sq`: Moyal's identity;
* `Real.integrable_norm_stft_sq`: the spectrogram is integrable.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser (2001), Theorem 3.2.1.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal FourierTransform

@[expose] public section

namespace Real

/-- The STFT is the Fourier transform of `ψ` times the translated window. -/
theorem stft_eq_fourier (ψ : ℝ → ℂ) (x ω : ℝ) :
    stft ψ x ω = 𝓕 (fun y ↦ ψ y * (gaussianWindow (x - y) : ℂ)) ω := by
  rw [fourier_real_eq_integral_exp_smul, stft]
  congr 1
  funext y
  rw [smul_eq_mul, ← mul_assoc]
  congr 3
  push_cast
  ring

/-- `ψ` times the translated window is square integrable. -/
theorem memLp_mul_gaussianWindow {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x : ℝ) :
    MemLp (fun y ↦ ψ y * (gaussianWindow (x - y) : ℂ)) 2 := by
  refine (hψ.const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)).of_le
    (hψ.aestronglyMeasurable.mul (by unfold gaussianWindow; fun_prop)) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, mul_comm, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (gaussianWindow_nonneg _), Real.norm_of_nonneg (by positivity)]
  gcongr
  unfold gaussianWindow
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := Real.pi_pos
  have := sq_nonneg (x - y)
  nlinarith

/-- `ψ` times the translated window is integrable. -/
theorem integrable_mul_gaussianWindow {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x : ℝ) :
    Integrable (fun y ↦ ψ y * (gaussianWindow (x - y) : ℂ)) := by
  have h : modulatedWindow x 0 = fun y ↦ (gaussianWindow (x - y) : ℂ) := by
    funext y; simp [modulatedWindow]
  exact hψ.integrable_mul (h ▸ memLp_modulatedWindow x 0)

private theorem lintegral_eNorm_sq_eq_eLpNorm_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f) :
    ∫⁻ y, ‖f y‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
  simpa only [ENNReal.rpow_ofNat] using this.symm

/-- The `q`-marginal of the spectrogram: `∫ |V ψ (x, ω)|² dω = ∫ |ψ(y)|² φ(x - y)² dy`. -/
theorem lintegral_eNorm_stft_sq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x : ℝ) :
    ∫⁻ ω, ‖stft ψ x ω‖ₑ ^ 2 =
      ∫⁻ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y)) ^ 2 := by
  have hi := integrable_mul_gaussianWindow hψ x
  have hP := hi.eLpNorm_fourier_two_eq (memLp_mul_gaussianWindow hψ x)
  simp_rw [stft_eq_fourier]
  rw [lintegral_eNorm_sq_eq_eLpNorm_sq hi.continuous_fourier.aestronglyMeasurable, hP,
    ← lintegral_eNorm_sq_eq_eLpNorm_sq hi.aestronglyMeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [eNorm_mul, mul_pow]
  congr 2
  refine (ofReal_norm (_ : ℂ)).symm.trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (gaussianWindow_nonneg _)]

/-- **Moyal's identity**, iterated: `∫∫ |V ψ (x, ω)|² dω dx = ∫ |ψ|²`. -/
theorem lintegral_lintegral_eNorm_stft_sq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    ∫⁻ x, ∫⁻ ω, ‖stft ψ x ω‖ₑ ^ 2 = ∫⁻ y, ‖ψ y‖ₑ ^ 2 := by
  simp_rw [lintegral_eNorm_stft_sq hψ]
  have hm : AEMeasurable (Function.uncurry fun x y ↦
      ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y)) ^ 2) (volume.prod volume) := by
    refine ((hψ.aestronglyMeasurable.eNorm.pow_const 2).comp_snd).mul ?_
    exact (by unfold gaussianWindow; fun_prop : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianWindow (p.1 - p.2)) ^ 2).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_const_mul _ (by unfold gaussianWindow; fun_prop)]
  simp_rw [gaussianWindow_sub_comm y]
  rw [lintegral_ofReal_gaussianWindow_sub_sq, mul_one]

/-- **Moyal's identity**: `∫ |V ψ|² = ∫ |ψ|²` over the time-frequency plane. -/
theorem lintegral_eNorm_stft_sq_prod {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    ∫⁻ p : ℝ × ℝ, ‖stft ψ p.1 p.2‖ₑ ^ 2 = ∫⁻ y, ‖ψ y‖ₑ ^ 2 := by
  rw [Measure.volume_eq_prod,
    lintegral_prod _ ((continuous_stft hψ).eNorm.measurable.pow_const 2).aemeasurable]
  exact lintegral_lintegral_eNorm_stft_sq hψ

/-- The `p`-marginal of the spectrogram: `∫ |V ψ (x, ω)|² dx = ∫ |ψ̂(ξ)|² φ(ω - ξ)² dξ`. -/
theorem lintegral_eNorm_stft_sq_fst {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (ω : ℝ) :
    ∫⁻ x, ‖stft ψ x ω‖ₑ ^ 2 =
      ∫⁻ ξ, ‖(𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 *
        ENNReal.ofReal (gaussianWindow (ω - ξ)) ^ 2 := by
  rw [← lintegral_eNorm_stft_sq (Lp.memLp _) ω,
    ← lintegral_neg_eq_self
      (fun x ↦ ‖stft (𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ω x‖ₑ ^ 2)]
  refine lintegral_congr fun x ↦ ?_
  rw [stft_eq_stft_fourier hψ, eNorm_mul, show -(2 * π * I * x * ω : ℂ) =
    ((-(2 * π * x * ω) : ℝ) : ℂ) * I by push_cast; ring, eNorm_exp_ofReal_mul_I, one_mul]


/-- The spectrogram `|V ψ|²` is integrable over the time-frequency plane. -/
theorem integrable_norm_stft_sq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Integrable fun p : ℝ × ℝ ↦ ‖stft ψ p.1 p.2‖ ^ 2 := by
  refine ⟨((continuous_stft hψ).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_eNorm_stft_sq_prod hψ, lintegral_eNorm_sq_eq hψ]
  exact ENNReal.ofReal_lt_top

/-- **Moyal's identity**: `∫ |V ψ|² = ∫ |ψ|²`, as real integrals. -/
theorem integral_norm_stft_sq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    ∫ p : ℝ × ℝ, ‖stft ψ p.1 p.2‖ ^ 2 = ∫ y, ‖ψ y‖ ^ 2 := by
  have hm : AEStronglyMeasurable fun p : ℝ × ℝ ↦ ‖stft ψ p.1 p.2‖ ^ 2 :=
    ((continuous_stft hψ).norm.pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hm]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_eNorm_stft_sq_prod hψ, lintegral_eNorm_sq_eq hψ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

end Real
