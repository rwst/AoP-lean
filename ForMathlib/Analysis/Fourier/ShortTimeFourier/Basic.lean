/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Integral.MeanInequalities
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# The short-time Fourier transform with a Gaussian window

For `ψ : ℝ → ℂ` and the Gaussian window `φ(x) = 2^{1/4} e^{-π x²}` (`‖φ‖₂ = 1`), the short-time
Fourier transform is
`V ψ (x, ω) = ∫ e^{-2π i y ω} ψ(y) φ(x - y) dy = ⟪M_ω T_x φ, ψ⟫`,
the pairing of `ψ` with the window translated by `x` and modulated by `ω`. Its square `|V ψ|²` is
the spectrogram, or Husimi function, of `ψ`.

For `ψ ∈ L²(ℝ)` this file proves:

* the bound `|V ψ (x, ω)|² ≤ ‖ψ‖₂²`, by Cauchy–Schwarz;
* the Fourier-side formula `V ψ (x, ω) = e^{-2π i x ω} V ψ̂ (ω, -x)`, by Plancherel, where `ψ̂` is
  the Fourier transform on `L²`; the window is its own Fourier transform;
* decay: `V ψ (x, ω) → 0` as `(x, ω) → ∞`. As `|x| → ∞` this holds uniformly in `ω`, by
  Cauchy–Schwarz against the weight `φ(x - y)` and dominated convergence. As `|ω| → ∞` it
  follows from the Fourier-side formula applied to `ψ̂ ∈ L²`.

## Main definitions

* `Real.gaussianWindow`: the window `φ`;
* `Real.modulatedWindow x ω`: the function `y ↦ e^{2π i y ω} φ(x - y)`;
* `Real.stft ψ x ω`: the short-time Fourier transform `V ψ (x, ω)`.

## Main results

* `Real.norm_stft_sq_le`: `|V ψ (x, ω)|² ≤ ∫ |ψ|²`;
* `Real.fourier_modulatedWindow`: the Fourier transform of the modulated window;
* `Real.stft_eq_stft_fourier`: the Fourier-side formula;
* `Real.tendsto_stft_cocompact`: `V ψ → 0` at infinity.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser (2001), Chapter 3.
* F. Nicola, P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  arXiv:2106.03423, Section 2.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

@[expose] public section

namespace Real

/-- The Gaussian window `2^{1/4} e^{-π x²}`, normalized in `L²(ℝ)`. -/
noncomputable def gaussianWindow (x : ℝ) : ℝ := 2 ^ (1 / 4 : ℝ) * rexp (-π * x ^ 2)

/-- The short-time Fourier transform of `ψ` with the Gaussian window:
`V ψ (x, ω) = ∫ e^{-2π i y ω} ψ(y) φ(x - y) dy`. -/
noncomputable def stft (ψ : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  ∫ y : ℝ, cexp (-(2 * π * I * y * ω)) * ψ y * (gaussianWindow (x - y) : ℂ)

/-- The window is nonnegative. -/
theorem gaussianWindow_nonneg (x : ℝ) : 0 ≤ gaussianWindow x := by
  unfold gaussianWindow; positivity

/-- `φ(x)² = √2 e^{-2π x²}`. -/
theorem gaussianWindow_sq (x : ℝ) : gaussianWindow x ^ 2 = √2 * rexp (-(2 * π) * x ^ 2) := by
  unfold gaussianWindow
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.exp_natCast_mul,
    Real.sqrt_eq_rpow]
  norm_num
  ring_nf

/-- The window is normalized: `∫ φ² = 1`. -/
theorem integral_gaussianWindow_sq : ∫ x, gaussianWindow x ^ 2 = 1 := by
  simp_rw [gaussianWindow_sq]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  field_simp
  simp

/-- The window is even. -/
theorem gaussianWindow_sub_comm (x y : ℝ) : gaussianWindow (y - x) = gaussianWindow (x - y) := by
  unfold gaussianWindow; ring_nf

/-- The window tends to zero at infinity. -/
theorem tendsto_gaussianWindow_cocompact : Tendsto gaussianWindow (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ 2 ^ (1 / 4 : ℝ) * rexp (-π * r ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (neg_lt_zero.2 Real.pi_pos))).const_mul (2 ^ (1 / 4 : ℝ))
  convert h.comp (tendsto_norm_cocompact_atTop (E := ℝ)) using 1
  funext x
  simp [gaussianWindow, Real.norm_eq_abs, sq_abs]

/-! ### The bound `|V ψ|² ≤ ‖ψ‖₂²` -/

/-- The pointwise majorant `|V ψ (x, ω)| ≤ ∫ |ψ(y)| φ(x - y) dy`. -/
theorem eNorm_stft_le (ψ : ℝ → ℂ) (x ω : ℝ) :
    ‖stft ψ x ω‖ₑ ≤ ∫⁻ y, ‖ψ y‖ₑ * ENNReal.ofReal (gaussianWindow (x - y)) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y ↦ ?_))
  rw [eNorm_mul, eNorm_mul, show -(2 * π * I * y * ω : ℂ) = ((-(2 * π * y * ω) : ℝ) : ℂ) * I by
    push_cast; ring, eNorm_exp_ofReal_mul_I, one_mul]
  congr 1
  refine (ofReal_norm (_ : ℂ)).symm.trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (gaussianWindow_nonneg _)]

/-- The translated window is normalized: `∫ φ(x - y)² dy = 1`. -/
theorem lintegral_ofReal_gaussianWindow_sub_sq (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (gaussianWindow (x - y)) ^ 2 = 1 := by
  simp_rw [← ENNReal.ofReal_pow (gaussianWindow_nonneg _)]
  rw [lintegral_sub_left_eq_self (fun y ↦ ENNReal.ofReal (gaussianWindow y ^ 2)) x,
    ← ofReal_integral_eq_lintegral_ofReal, integral_gaussianWindow_sq, ENNReal.ofReal_one]
  · simp_rw [gaussianWindow_sq]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  · exact ae_of_all _ fun y ↦ by positivity

/-- `|V ψ (x, ω)|² ≤ ∫ |ψ|²`, as lower Lebesgue integrals. -/
theorem eNorm_stft_sq_le {ψ : ℝ → ℂ} (hψ : AEStronglyMeasurable ψ) (x ω : ℝ) :
    ‖stft ψ x ω‖ₑ ^ 2 ≤ ∫⁻ y, ‖ψ y‖ₑ ^ 2 := by
  calc ‖stft ψ x ω‖ₑ ^ 2
      ≤ (∫⁻ y, ‖ψ y‖ₑ * ENNReal.ofReal (gaussianWindow (x - y))) ^ 2 :=
        pow_le_pow_left₀ zero_le (eNorm_stft_le ψ x ω) 2
    _ ≤ (∫⁻ y, ‖ψ y‖ₑ ^ 2) * ∫⁻ y, ENNReal.ofReal (gaussianWindow (x - y)) ^ 2 :=
        ENNReal.sq_lintegral_mul_le hψ.eNorm (by unfold gaussianWindow; fun_prop)
    _ = ∫⁻ y, ‖ψ y‖ₑ ^ 2 := by rw [lintegral_ofReal_gaussianWindow_sub_sq, mul_one]

/-- For `ψ ∈ L²`, `∫ |ψ|²` as a lower integral is the real integral. -/
theorem lintegral_eNorm_sq_eq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    ∫⁻ y, ‖ψ y‖ₑ ^ 2 = ENNReal.ofReal (∫ y, ‖ψ y‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hψ.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ ↦ by positivity)]
  simp [ENNReal.ofReal_pow]

/-- The STFT is bounded by the `L²` norm: `|V ψ (x, ω)|² ≤ ‖ψ‖₂²`. -/
theorem norm_stft_sq_le {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x ω : ℝ) :
    ‖stft ψ x ω‖ ^ 2 ≤ ∫ y, ‖ψ y‖ ^ 2 := by
  have h := eNorm_stft_sq_le hψ.aestronglyMeasurable x ω
  rw [lintegral_eNorm_sq_eq hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)] at h
  exact h

/-! ### The Fourier side -/

/-- The window translated by `x` and modulated by `ω`: `M_ω T_x φ (y) = e^{2π i y ω} φ(x - y)`. -/
noncomputable def modulatedWindow (x ω : ℝ) (y : ℝ) : ℂ :=
  cexp (2 * π * I * y * ω) * (gaussianWindow (x - y) : ℂ)

/-- The modulated window as a complex Gaussian. -/
theorem modulatedWindow_eq (x ω y : ℝ) :
    modulatedWindow x ω y = 2 ^ (1 / 4 : ℂ) *
      cexp (-π * y ^ 2 + (2 * π * x + 2 * π * I * ω) * y + -π * x ^ 2) := by
  simp only [modulatedWindow, gaussianWindow, ofReal_mul, ofReal_exp]
  rw [ofReal_cpow (by norm_num), mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The modulated window is integrable. -/
theorem integrable_modulatedWindow (x ω : ℝ) : Integrable (modulatedWindow x ω) := by
  rw [show modulatedWindow x ω = _ from funext (modulatedWindow_eq x ω)]
  exact (integrable_cexp_quadratic (b := (π : ℂ)) (by rw [ofReal_re]; exact Real.pi_pos) _
    _).const_mul _

/-- `|M_ω T_x φ (y)| = φ(x - y)`. -/
theorem norm_modulatedWindow (x ω y : ℝ) : ‖modulatedWindow x ω y‖ = gaussianWindow (x - y) := by
  rw [modulatedWindow, norm_mul, show (2 * π * I * y * ω : ℂ) = ((2 * π * y * ω : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (gaussianWindow_nonneg _)]

/-- The modulated window is square integrable. -/
theorem memLp_modulatedWindow (x ω : ℝ) : MemLp (modulatedWindow x ω) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (integrable_modulatedWindow x ω).1).2 ?_
  simp_rw [norm_modulatedWindow, gaussianWindow_sq]
  exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_left x).const_mul _

/-- The Fourier transform of the modulated window:
`𝓕 (M_ω T_x φ) (ξ) = e^{-2π i x (ξ - ω)} φ(ξ - ω)`. -/
theorem fourier_modulatedWindow (x ω ξ : ℝ) :
    𝓕 (modulatedWindow x ω) ξ =
      cexp (-(2 * π * I * x * (ξ - ω))) * (gaussianWindow (ξ - ω) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  simp_rw [modulatedWindow_eq, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  have (y : ℝ) : ↑(-2 * π * y * ξ) * I + (-π * y ^ 2 + (2 * π * x + 2 * π * I * ω) * y +
      -π * x ^ 2) = -π * y ^ 2 + (2 * π * x + 2 * π * I * (ω - ξ)) * y + -π * x ^ 2 := by
    push_cast; ring
  simp_rw [this]
  rw [integral_const_mul, integral_cexp_quadratic (b := -(π : ℂ)) (by simp [Real.pi_pos])]
  simp only [gaussianWindow, ofReal_mul, ofReal_exp]
  rw [ofReal_cpow (by norm_num)]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [neg_neg, div_self hπ, one_cpow, one_mul, mul_left_comm, ← Complex.exp_add]
  push_cast
  congr 2
  field_simp
  ring_nf
  simp [I_sq]
  ring

/-- The STFT as an `L²` inner product with the modulated window. -/
theorem stft_eq_inner {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x ω : ℝ) :
    stft ψ x ω = ⟪(memLp_modulatedWindow x ω).toLp _, hψ.toLp ψ⟫_ℂ := by
  rw [L2.inner_def, stft]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_modulatedWindow x ω).coeFn_toLp, hψ.coeFn_toLp] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, modulatedWindow, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- The STFT computed on the Fourier side: `V ψ (x, ω) = e^{-2π i x ω} V ψ̂ (ω, -x)`. -/
theorem stft_eq_stft_fourier {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (x ω : ℝ) :
    stft ψ x ω = cexp (-(2 * π * I * x * ω)) *
      stft (𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) ω (-x) := by
  rw [stft_eq_inner hψ, ← Lp.inner_fourier_eq, L2.inner_def, stft, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_modulatedWindow x ω).coeFn_fourier_toLp
    (memLp_modulatedWindow x ω)] with ξ hξ
  rw [hξ, fourier_modulatedWindow, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal,
    gaussianWindow_sub_comm ξ ω]
  simp only [map_mul, map_neg, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [show cexp (-(2 * π * -I * x * (ξ - ω))) =
      cexp (-(2 * π * I * x * ω)) * cexp (-(2 * π * I * ξ * ((-x : ℝ) : ℂ))) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-! ### Decay at infinity -/

private theorem tendsto_lintegral_eNorm_sq_mul_gaussianWindow {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Tendsto (fun x ↦ ∫⁻ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y))) (cocompact ℝ)
      (𝓝 0) := by
  have hle (t : ℝ) : gaussianWindow t ≤ 2 ^ (1 / 4 : ℝ) := by
    unfold gaussianWindow
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := Real.pi_pos
    have := sq_nonneg t
    nlinarith
  have hlim (y : ℝ) : Tendsto (fun x ↦ ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y)))
      (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ ENNReal.ofReal (gaussianWindow (x - y))) (cocompact ℝ) (𝓝 0) := by
      have h0 := (ENNReal.tendsto_ofReal tendsto_gaussianWindow_cocompact).comp
        ((Homeomorph.subRight y).isClosedEmbedding.tendsto_cocompact)
      rw [ENNReal.ofReal_zero] at h0
      exact h0.congr fun x ↦ by simp
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.pow_ne_top eNorm_ne_top) :
      (0 : ℝ≥0∞) ≠ 0 ∨ ‖ψ y‖ₑ ^ 2 ≠ ∞)
    rwa [mul_zero] at h2
  have hfin : ∫⁻ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (2 ^ (1 / 4 : ℝ)) ≠ ∞ := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_eNorm_sq_eq hψ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmeas (x : ℝ) : AEMeasurable
      (fun y ↦ ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y))) := by
    have : AEMeasurable (fun y ↦ ENNReal.ofReal (gaussianWindow (x - y))) := by
      unfold gaussianWindow; fun_prop
    exact (hψ.aestronglyMeasurable.eNorm.pow_const 2).mul this
  have hb (x : ℝ) : ∀ᵐ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y)) ≤
      ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (2 ^ (1 / 4 : ℝ)) :=
    ae_of_all _ fun y ↦ by gcongr; exact hle _
  rw [← Metric.cobounded_eq_cocompact] at hlim ⊢
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
    (l := Bornology.cobounded ℝ)
    (F := fun x y ↦ ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y))) (f := fun _ ↦ 0)
    (fun y ↦ ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (2 ^ (1 / 4 : ℝ)))
    (Eventually.of_forall hmeas) (Eventually.of_forall hb) hfin (ae_of_all _ hlim)
  rwa [lintegral_zero] at h

/-- The STFT tends to zero as `|x| → ∞`, uniformly in `ω`. -/
theorem tendsto_stft_comap_fst {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Tendsto (fun p : ℝ × ℝ ↦ stft ψ p.1 p.2) ((cocompact ℝ).comap Prod.fst) (𝓝 0) := by
  set C := ∫⁻ y, ENNReal.ofReal (gaussianWindow y)
  have hC : C ≠ ∞ := by
    refine (Integrable.lintegral_lt_top ?_).ne
    exact (integrable_exp_neg_mul_sq Real.pi_pos).const_mul _
  have hbound (x ω : ℝ) : ‖stft ψ x ω‖ₑ ^ 2 ≤
      (∫⁻ y, ‖ψ y‖ₑ ^ 2 * ENNReal.ofReal (gaussianWindow (x - y))) * C := by
    calc ‖stft ψ x ω‖ₑ ^ 2
        ≤ (∫⁻ y, ‖ψ y‖ₑ * ENNReal.ofReal (gaussianWindow (x - y))) ^ 2 :=
          pow_le_pow_left₀ zero_le (eNorm_stft_le ψ x ω) 2
      _ ≤ _ := ENNReal.sq_lintegral_mul_le_weighted hψ.aestronglyMeasurable.eNorm
          (by unfold gaussianWindow; fun_prop)
      _ = _ := by
          rw [lintegral_sub_left_eq_self (fun y ↦ ENNReal.ofReal (gaussianWindow y)) x]
  have hsq : Tendsto (fun p : ℝ × ℝ ↦ ‖stft ψ p.1 p.2‖ₑ ^ 2) ((cocompact ℝ).comap Prod.fst)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const
      ((tendsto_lintegral_eNorm_sq_mul_gaussianWindow hψ).comp
        (tendsto_comap (f := Prod.fst (α := ℝ) (β := ℝ)))) (Or.inr hC)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun p ↦ hbound p.1 p.2
  refine tendsto_zero_iff_eNorm_tendsto_zero.2 ?_
  have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hsq
  convert h using 2 with p
  · simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  · simp

/-- The STFT tends to zero at infinity in the time-frequency plane. -/
theorem tendsto_stft_cocompact {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Tendsto (fun p : ℝ × ℝ ↦ stft ψ p.1 p.2) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  rw [← Filter.coprod_cocompact, Filter.coprod, tendsto_sup]
  refine ⟨tendsto_stft_comap_fst hψ, ?_⟩
  have hF := tendsto_stft_comap_fst (Lp.memLp (𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)))
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.2, -p.1)) ((cocompact ℝ).comap Prod.snd)
      ((cocompact ℝ).comap Prod.fst) :=
    tendsto_comap_iff.2 tendsto_comap
  refine squeeze_zero_norm (fun p ↦ le_of_eq ?_) (by simpa using (hF.comp hmap).norm)
  rw [stft_eq_stft_fourier hψ, norm_mul, show -(2 * π * I * p.1 * p.2 : ℂ) =
    ((-(2 * π * p.1 * p.2) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    one_mul]

end Real
