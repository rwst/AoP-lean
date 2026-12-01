/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ClassicalUncertaintyPrinciple
public import ForMathlib.Analysis.Fourier.ShortTimeFourier.Dilation

/-!
# Classical uncertainty relation: the Lieb–Wehrl bound for wave functions

The phase-space route to Heisenberg's principle (`heisenberg_of_wehrlBound`) takes Lieb's bound
on the Wehrl entropy as the hypothesis `WehrlBound`. This file proves that hypothesis for every
wave function `ψ ∈ L²(ℝ)` with `‖ψ‖ = 1` and finite second moments of the position density
`ρ_q = |ψ|²` and the momentum density `ρ_p(p) = |ψ̂(p / h)|² / h`, and so proves Heisenberg's
principle `σ_q σ_p ≥ ħ / 2` for such `ψ`.

For a squeeze `s > 0` the Husimi function is
`Q_s(q, p) = |V_a ψ (q, p / h)|² / h`, `a = √(s h)`,
the squared short-time Fourier transform with the Gaussian window of width `a`, i.e. the squared
overlap of `ψ` with the squeezed coherent states of position variance `s ħ / 2` and momentum
variance `ħ / (2 s)`. Then:

* its `q`-marginal is `ρ_q` smeared by the Gaussian of variance `s ħ / 2`, and its `p`-marginal is
  `ρ_p` smeared by the Gaussian of variance `ħ / (2 s)` (Plancherel, `Real.stftDilated` and the
  Fourier-side formula); `moments_of_lintegral_comp_eq` turns this into `∫ Q_s = 1`, the second
  moments and the variances `var ρ_q + s ħ / 2`, `var ρ_p + ħ / (2 s)`;
* `Q_s ≤ 1 / h`, and `|-u log u| ≤ λ u + e^{-λ-1} + |log h| u` with `λ = q² + p²` makes the
  entropy integrable, so `Q_s` is an ensemble;
* `S_h[Q_s] = -∫∫ |V_a ψ|² log |V_a ψ|² ≥ 1` is Lieb's inequality
  (`Real.one_le_lintegral_negMulLog_norm_stftDilated_sq`).

The densities `ρ_q`, `ρ_p` of a wave function need not have finite entropy, so they need not be
ensembles; `heisenberg_of_wehrlBound_of_nonneg` is the version of `heisenberg_of_wehrlBound` for
nonnegative densities.

## Main results

* `ClassicalUncertaintyPrinciple.moments_of_lintegral_comp_eq`: moments of a Gaussian smearing;
* `ClassicalUncertaintyPrinciple.wehrlBound_husimi`: the Lieb–Wehrl bound for wave functions;
* `ClassicalUncertaintyPrinciple.heisenberg_of_wehrlBound_of_nonneg`;
* `ClassicalUncertaintyPrinciple.heisenberg_of_norm_eq_one`: Heisenberg for wave functions.

## References

* E. H. Lieb, *Proof of an entropy conjecture of Wehrl*, Comm. Math. Phys. 62 (1978), 35–41.
* R. L. Frank, *Sharp inequalities for coherent states and their optimizers*,
  Adv. Nonlinear Stud. 23 (2023), 20220050; arXiv:2210.14798.
* F. Nicola, P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  Invent. Math. 230 (2022), 1–30; arXiv:2106.03423.
-/

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal FourierTransform

@[expose] public noncomputable section

namespace ClassicalUncertaintyPrinciple

section Smearing

/-- The variance of a nonnegative weight is nonnegative. -/
lemma var_nonneg_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ f : X → ℝ}
    (h0 : ∀ x, 0 ≤ ρ x) : 0 ≤ var ρ f μ :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (h0 x)

variable {ρ : ℝ → ℝ}

/-- A probability density with a finite second moment has a finite first moment. -/
lemma integrable_mul_of_sq {ρ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ρ t) (hi : Integrable ρ)
    (h2 : Integrable fun t => t ^ 2 * ρ t) : Integrable fun t => t * ρ t := by
  refine (hi.add h2).mono' (by fun_prop (disch := exact hi.aestronglyMeasurable)) ?_
  refine ae_of_all _ fun t => ?_
  simp only [Pi.add_apply]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h0 t)]
  nlinarith [mul_nonneg (h0 t) (sq_nonneg (|t| - 1)), mul_nonneg (h0 t) (abs_nonneg t), sq_abs t]

/-- For a probability density `ρ` with a finite second moment,
`∫ (t - c)² ρ = σ² + (E[t] - c)²`. -/
lemma integral_sub_sq_mul_eq_var_add {ρ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ρ t) (h1 : ∫ t, ρ t = 1)
    (h2 : Integrable fun t => t ^ 2 * ρ t) (c : ℝ) :
    ∫ t, (t - c) ^ 2 * ρ t = var ρ id + (mean ρ id - c) ^ 2 := by
  have hi : Integrable ρ := Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  have h1' := integrable_mul_of_sq h0 hi h2
  rw [var, integral_sub_sq_mul_eq (f := id) hi h1' h2,
    integral_sub_sq_mul_eq (f := fun t => t) hi h1' h2]
  simp only [mean, id, h1]
  ring

/-- The second moment about `d` of the centred Gaussian density of variance `v`. -/
lemma integral_sub_sq_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) :
    ∫ r, (r - d) ^ 2 * gaussianPDFReal 0 v r = v + d ^ 2 := by
  have h2 := integral_sub_sq_mul_gaussianPDFReal (μ := 0) hv
  simp only [sub_zero] at h2
  rw [integral_sub_sq_mul_eq (f := fun t => t) (integrable_gaussianPDFReal 0 v)
    (integrable_mul_gaussianPDFReal hv)
    (by simpa using integrable_sub_sq_mul_gaussianPDFReal (μ := 0) hv 0)]
  simp only [h2, integral_mul_gaussianPDFReal hv, integral_gaussianPDFReal_eq_one 0 hv]
  ring

/-- `(t - c)² ρ` is integrable when `ρ` and `t² ρ` are. -/
lemma integrable_sub_sq_mul_of_sq {ρ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ρ t) (hi : Integrable ρ)
    (h2 : Integrable fun t => t ^ 2 * ρ t) (c : ℝ) : Integrable fun t => (t - c) ^ 2 * ρ t := by
  refine ((h2.sub ((integrable_mul_of_sq h0 hi h2).const_mul (2 * c))).add
    (hi.const_mul (c ^ 2))).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Moments of a Gaussian smearing.** Let `Q ≥ 0` be such that the law of `f` under `Q μ` is
that of `t + r` with `t` distributed by the density `ρ` and `r` by the centred Gaussian of
variance `v`, in the sense that `∫ G(f) Q dμ = ∫∫ G(t + r) ρ(t) γ_v(r)` for every measurable
`G ≥ 0`. If `ρ` has a finite second moment, then `Q` is a probability density, `f² Q` is
integrable, and the variance of `f` is `var ρ + v`. -/
lemma moments_of_lintegral_comp_eq {Q f : X → ℝ} {ρ : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hf : Measurable f) (hQm : AEStronglyMeasurable Q μ) (hQ0 : ∀ x, 0 ≤ Q x)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : ∫ t, ρ t = 1) (hρ2 : Integrable fun t => t ^ 2 * ρ t)
    (hQ : ∀ G : ℝ → ℝ≥0∞, Measurable G → ∫⁻ x, G (f x) * ENNReal.ofReal (Q x) ∂μ =
      ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ r, G (t + r) * ENNReal.ofReal (gaussianPDFReal 0 v r)) :
    Integrable Q μ ∧ ∫ x, Q x ∂μ = 1 ∧ Integrable (fun x => f x ^ 2 * Q x) μ ∧
      var Q f μ = var ρ id + v := by
  have hi : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ1]; norm_num)
  have hγ := integrable_gaussianPDFReal (0 : ℝ) v
  -- the lower integral of `(f - c)² Q`
  have key (c : ℝ) : ∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2 * Q x) ∂μ =
      ENNReal.ofReal (var ρ id + (mean ρ id - c) ^ 2 + v) := by
    have h := hQ (fun q => ENNReal.ofReal ((q - c) ^ 2)) (by fun_prop)
    have hin (t : ℝ) : ∫⁻ r, ENNReal.ofReal ((t + r - c) ^ 2) *
        ENNReal.ofReal (gaussianPDFReal 0 v r) = ENNReal.ofReal (v + (c - t) ^ 2) := by
      rw [← integral_sub_sq_mul_gaussianPDFReal_zero hv (c - t),
        ofReal_integral_eq_lintegral_ofReal (integrable_sub_sq_mul_gaussianPDFReal hv (c - t))
          (ae_of_all _ fun r => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))]
      refine lintegral_congr fun r => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      ring
    simp_rw [hin] at h
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    have hI : Integrable fun t => (t - c) ^ 2 * ρ t + v * ρ t :=
      (integrable_sub_sq_mul_of_sq hρ0 hi hρ2 c).add (hi.const_mul _)
    have hout : ∫⁻ t, ENNReal.ofReal (ρ t) * ENNReal.ofReal (v + (c - t) ^ 2) =
        ENNReal.ofReal (∫ t, ((t - c) ^ 2 * ρ t + v * ρ t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun t => by
        have := hρ0 t; positivity)]
      refine lintegral_congr fun t => ?_
      rw [← ENNReal.ofReal_mul (hρ0 t)]
      congr 1
      ring
    have hval : ∫ t, ((t - c) ^ 2 * ρ t + v * ρ t) = var ρ id + (mean ρ id - c) ^ 2 + v := by
      rw [integral_add (integrable_sub_sq_mul_of_sq hρ0 hi hρ2 c) (hi.const_mul _),
        integral_const_mul, hρ1, integral_sub_sq_mul_eq_var_add hρ0 hρ1 hρ2 c]
      ring
    rw [h, hout, hval]
  have hint (c : ℝ) : Integrable (fun x => (f x - c) ^ 2 * Q x) μ := by
    refine ⟨(((hf.sub_const c).pow_const 2).aestronglyMeasurable.mul hQm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hQ0 x)),
      key]
    exact ENNReal.ofReal_lt_top
  have hE (c : ℝ) : ∫ x, (f x - c) ^ 2 * Q x ∂μ = var ρ id + (mean ρ id - c) ^ 2 + v := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hQ0 x)) (hint c).1, key,
      ENNReal.toReal_ofReal (by
        have := var_nonneg_of_nonneg (f := id) (μ := volume) hρ0; positivity)]
  -- total mass
  have hmass : ∫⁻ x, ENNReal.ofReal (Q x) ∂μ = 1 := by
    have h := hQ (fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [h, ← ofReal_integral_eq_lintegral_ofReal hγ
      (ae_of_all _ fun r => gaussianPDFReal_nonneg _ _ _), integral_gaussianPDFReal_eq_one 0 hv]
    simp only [ENNReal.ofReal_one, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hρ0), hρ1, ENNReal.ofReal_one]
  have hQi : Integrable Q μ := by
    refine ⟨hQm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hQ0), hmass]
    exact ENNReal.one_lt_top
  have hQ1 : ∫ x, Q x ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hQ0) hQm, hmass, ENNReal.toReal_one]
  -- the mean
  have hmean : mean Q f μ = mean ρ id := by
    have e : (fun x => f x * Q x) = fun x =>
        ((f x - -1) ^ 2 * Q x - (f x - 1) ^ 2 * Q x) / 4 := by
      funext x; ring
    rw [mean, e, integral_div, integral_sub (hint _) (hint _), hE, hE]
    ring
  refine ⟨hQi, hQ1, (hint 0).congr (ae_of_all _ fun x => by simp), ?_⟩
  rw [var, hmean, hE, sub_self]
  ring

end Smearing

section Husimi

/-- For `f ∈ L²(ℝ)`, `∫ |f|² = ‖f‖₂²`. -/
lemma integral_norm_sq_eq_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
  rw [Lp.norm_def, ← ENNReal.toReal_pow, h, Real.lintegral_eNorm_sq_eq (Lp.memLp f),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

/-- Smearing a density by a convolution kernel, as lower integrals:
`∫ G(q) ∫ ρ(y) γ(q - y) dy dq = ∫ ρ(t) ∫ G(t + r) γ(r) dr dt`. -/
lemma lintegral_mul_lintegral_sub_eq {ρ γ : ℝ → ℝ} {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hρ : AEMeasurable ρ) (hγ : Measurable γ) :
    ∫⁻ q, G q * ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (γ (q - y)) =
      ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ r, G (t + r) * ENNReal.ofReal (γ r) := by
  have hm : AEMeasurable (Function.uncurry fun q y =>
      G q * (ENNReal.ofReal (ρ y) * ENNReal.ofReal (γ (q - y)))) (volume.prod volume) := by
    refine (hG.comp measurable_fst).aemeasurable.mul
      ((ENNReal.measurable_ofReal.comp_aemeasurable hρ).comp_snd.mul ?_)
    exact (ENNReal.measurable_ofReal.comp
      (hγ.comp (measurable_fst.sub measurable_snd))).aemeasurable
  have e (q : ℝ) : G q * ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (γ (q - y)) =
      ∫⁻ y, G q * (ENNReal.ofReal (ρ y) * ENNReal.ofReal (γ (q - y))) :=
    (lintegral_const_mul'' _ ((ENNReal.measurable_ofReal.comp_aemeasurable hρ).mul
      (ENNReal.measurable_ofReal.comp
        (hγ.comp (measurable_const.sub measurable_id))).aemeasurable)).symm
  simp_rw [e]
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left_eq_self (fun q => G q * (ENNReal.ofReal (ρ t) *
      ENNReal.ofReal (γ (q - t)))) t]
  refine lintegral_congr fun r => ?_
  simp only [add_sub_cancel_left]
  ring

/-- The squared window of width `a` is the centred Gaussian density of variance `a² / (4π)`. -/
lemma dilatedWindow_sq_eq_gaussianPDFReal {a : ℝ} (ha : 0 < a) (r : ℝ) :
    dilatedWindow a r ^ 2 = gaussianPDFReal 0 (a ^ 2 / (4 * π)).toNNReal r := by
  rw [dilatedWindow_sq ha, gaussianWindow_sq, gaussianPDFReal_def]
  have hπ := Real.pi_pos
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ a ^ 2 / (4 * π)), sub_zero]
  rw [show 2 * π * (a ^ 2 / (4 * π)) = (a / √2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring,
    Real.sqrt_sq (by positivity)]
  rw [inv_div, show -r ^ 2 / (2 * (a ^ 2 / (4 * π))) = -(2 * π) * (r / a) ^ 2 by
    field_simp; ring]
  ring

/-- Rescaling the squared window: `φ_b(r / h)² / h = φ_{b h}(r)²`. -/
lemma dilatedWindow_div_sq_div {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (r : ℝ) :
    dilatedWindow b (r / h) ^ 2 / h = dilatedWindow (b * h) r ^ 2 := by
  rw [dilatedWindow_sq hb, dilatedWindow_sq (mul_pos hb hh), div_div, mul_inv]
  field_simp

/-- The position density `ρ_q(q) = |ψ(q)|²`. -/
def posDensity (ψ : Lp ℂ 2 (volume : Measure ℝ)) (q : ℝ) : ℝ := ‖ψ q‖ ^ 2

/-- The momentum density `ρ_p(p) = |ψ̂(p / h)|² / h`, for the momentum `p = h ξ` of the wave
number `ξ`. -/
def momDensity (h : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (p : ℝ) : ℝ :=
  ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) (p / h)‖ ^ 2 / h

/-- The Husimi function of `ψ` for the squeezed coherent states of position variance `s ħ / 2`
and momentum variance `ħ / (2 s)`, divided by `h`:
`Q_s(q, p) = |V_a ψ (q, p / h)|² / h` with the window of width `a = √(s h)`. -/
def husimi (h : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  ‖stftDilated (√(s * h)) ψ x.1 (x.2 / h)‖ ^ 2 / h

variable {h s : ℝ} {ψ : Lp ℂ 2 (volume : Measure ℝ)}

/-- The Husimi function is nonnegative. -/
lemma husimi_nonneg (x : ℝ × ℝ) (hh : 0 < h) : 0 ≤ husimi h ψ s x := by
  unfold husimi; positivity

/-- The Husimi function is continuous. -/
lemma continuous_husimi (hh : 0 < h) (hs : 0 < s) : Continuous (husimi h ψ s) := by
  have hc : Continuous fun p : ℝ × ℝ => stftDilated (√(s * h)) (ψ : ℝ → ℂ) p.1 p.2 :=
    continuous_stftDilated (Real.sqrt_pos.2 (mul_pos hs hh)) (Lp.memLp ψ)
  have h2 := hc.comp (continuous_fst.prodMk (continuous_snd.div_const h))
  refine ((h2.norm.pow 2).div_const h).congr fun x => ?_
  rfl

/-- The `q`-marginal of the Husimi function: `∫ Q_s(q, p) dp = ∫ ρ_q(y) γ(q - y) dy`, with the
Gaussian `γ` of variance `s ħ / 2`. -/
lemma lintegral_husimi_snd (hh : 0 < h) (hs : 0 < s) (q : ℝ) :
    ∫⁻ p, ENNReal.ofReal (husimi h ψ s (q, p)) =
      ∫⁻ y, ENNReal.ofReal (posDensity ψ y) *
        ENNReal.ofReal (gaussianPDFReal 0 (√(s * h) ^ 2 / (4 * π)).toNNReal (q - y)) := by
  have ha : 0 < √(s * h) := Real.sqrt_pos.2 (mul_pos hs hh)
  have e (p : ℝ) : ENNReal.ofReal (husimi h ψ s (q, p)) = ENNReal.ofReal h⁻¹ *
      (fun ω => ‖stftDilated (√(s * h)) ψ q ω‖ₑ ^ 2) (h⁻¹ * p) := by
    simp only [husimi]
    rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_pos.2 hh).le,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, div_eq_inv_mul]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_mul_left (inv_ne_zero hh.ne')
      (fun ω => ‖stftDilated (√(s * h)) ψ q ω‖ₑ ^ 2), inv_inv, abs_of_pos hh, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.2 hh).le, inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul,
    lintegral_eNorm_stftDilated_sq ha (Lp.memLp ψ)]
  refine lintegral_congr fun y => ?_
  rw [posDensity, ← dilatedWindow_sq_eq_gaussianPDFReal ha, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ENNReal.ofReal_pow (dilatedWindow_nonneg _ _)]

/-- The `p`-marginal of the Husimi function: `∫ Q_s(q, p) dq = ∫ ρ_p(y) γ'(p - y) dy`, with the
Gaussian `γ'` of variance `ħ / (2 s)`. -/
lemma lintegral_husimi_fst (hh : 0 < h) (hs : 0 < s) (p : ℝ) :
    ∫⁻ q, ENNReal.ofReal (husimi h ψ s (q, p)) =
      ∫⁻ y, ENNReal.ofReal (momDensity h ψ y) * ENNReal.ofReal (gaussianPDFReal 0
        (((√(s * h))⁻¹ * h) ^ 2 / (4 * π)).toNNReal (p - y)) := by
  have ha : 0 < √(s * h) := Real.sqrt_pos.2 (mul_pos hs hh)
  have e (q : ℝ) : ENNReal.ofReal (husimi h ψ s (q, p)) = ENNReal.ofReal h⁻¹ *
      ‖stftDilated (√(s * h)) ψ q (p / h)‖ₑ ^ 2 := by
    simp only [husimi]
    rw [div_eq_mul_inv _ h, mul_comm, ENNReal.ofReal_mul (inv_pos.2 hh).le,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_eNorm_stftDilated_sq_fst ha (Lp.memLp ψ), Lp.toLp_coeFn]
  set K : ℝ → ℝ≥0∞ := fun ξ => ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 *
    ENNReal.ofReal (dilatedWindow (√(s * h))⁻¹ (p / h - ξ)) ^ 2
  have hK : ∫⁻ ξ, K ξ = ENNReal.ofReal h⁻¹ * ∫⁻ y, K (h⁻¹ * y) := by
    rw [Measure.lintegral_comp_mul_left (inv_ne_zero hh.ne') K, inv_inv, abs_of_pos hh,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hh).le, inv_mul_cancel₀ hh.ne',
      ENNReal.ofReal_one, one_mul]
  rw [hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  simp only [K, momDensity]
  rw [← dilatedWindow_sq_eq_gaussianPDFReal (mul_pos (inv_pos.2 ha) hh),
    ← dilatedWindow_div_sq_div (inv_pos.2 ha) hh, ← ofReal_norm (_ : ℂ),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (dilatedWindow_nonneg _ _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul y h,
    show p / h - h⁻¹ * y = (p - y) / h by field_simp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The position density is nonnegative. -/
lemma posDensity_nonneg (q : ℝ) : 0 ≤ posDensity ψ q := by unfold posDensity; positivity

/-- The momentum density is nonnegative. -/
lemma momDensity_nonneg (hh : 0 < h) (p : ℝ) : 0 ≤ momDensity h ψ p := by
  unfold momDensity; positivity

/-- The position density is a.e. measurable. -/
lemma aemeasurable_posDensity : AEMeasurable (posDensity ψ) :=
  ((Lp.aestronglyMeasurable ψ).norm.pow 2).aemeasurable

/-- The momentum density is a.e. measurable. -/
lemma aemeasurable_momDensity (hh : 0 < h) : AEMeasurable (momDensity h ψ) := by
  have e : (fun p => (𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) (p / h)) =
      (𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) ∘ (h⁻¹ * ·) := by
    funext p; simp [div_eq_inv_mul]
  have hm : AEStronglyMeasurable (fun p => (𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) (p / h)) := by
    rw [e]
    exact (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_const_mul (inv_ne_zero hh.ne'))
  exact (hm.norm.aemeasurable.pow_const 2).div_const h

/-- `∫ ρ_q = ‖ψ‖² = 1`. -/
lemma integral_posDensity (h1 : ‖ψ‖ = 1) : ∫ q, posDensity ψ q = 1 := by
  simp only [posDensity]
  rw [integral_norm_sq_eq_norm_sq, h1, one_pow]

/-- `∫ ρ_p = ‖ψ̂‖² = 1`, by Plancherel. -/
lemma integral_momDensity (hh : 0 < h) (h1 : ‖ψ‖ = 1) : ∫ p, momDensity h ψ p = 1 := by
  simp only [momDensity]
  rw [integral_div, Measure.integral_comp_div
    (fun ξ => ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) h, integral_norm_sq_eq_norm_sq,
    Lp.norm_fourier_eq, h1, abs_of_pos hh, smul_eq_mul, one_pow, mul_one, div_self hh.ne']

/-- The law of `q` under the Husimi function is `ρ_q` smeared by the Gaussian of variance
`s ħ / 2`. -/
lemma lintegral_comp_fst_mul_husimi (hh : 0 < h) (hs : 0 < s) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, G x.1 * ENNReal.ofReal (husimi h ψ s x) =
      ∫⁻ t, ENNReal.ofReal (posDensity ψ t) * ∫⁻ r, G (t + r) *
        ENNReal.ofReal (gaussianPDFReal 0 (√(s * h) ^ 2 / (4 * π)).toNNReal r) := by
  have hQ := ENNReal.measurable_ofReal.comp (continuous_husimi (ψ := ψ) hh hs).measurable
  have hm : Measurable fun x : ℝ × ℝ => G x.1 * ENNReal.ofReal (husimi h ψ s x) :=
    (hG.comp measurable_fst).mul hQ
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have e (q : ℝ) : ∫⁻ p, G q * ENNReal.ofReal (husimi h ψ s (q, p)) =
      G q * ∫⁻ p, ENNReal.ofReal (husimi h ψ s (q, p)) :=
    lintegral_const_mul _ (hQ.comp measurable_prodMk_left)
  simp_rw [e, lintegral_husimi_snd hh hs]
  exact lintegral_mul_lintegral_sub_eq hG aemeasurable_posDensity (measurable_gaussianPDFReal _ _)

/-- The law of `p` under the Husimi function is `ρ_p` smeared by the Gaussian of variance
`ħ / (2 s)`. -/
lemma lintegral_comp_snd_mul_husimi (hh : 0 < h) (hs : 0 < s) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, G x.2 * ENNReal.ofReal (husimi h ψ s x) =
      ∫⁻ t, ENNReal.ofReal (momDensity h ψ t) * ∫⁻ r, G (t + r) * ENNReal.ofReal
        (gaussianPDFReal 0 (((√(s * h))⁻¹ * h) ^ 2 / (4 * π)).toNNReal r) := by
  have hQ := ENNReal.measurable_ofReal.comp (continuous_husimi (ψ := ψ) hh hs).measurable
  have hm : Measurable fun x : ℝ × ℝ => G x.2 * ENNReal.ofReal (husimi h ψ s x) :=
    (hG.comp measurable_snd).mul hQ
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
  have e (p : ℝ) : ∫⁻ q, G p * ENNReal.ofReal (husimi h ψ s (q, p)) =
      G p * ∫⁻ q, ENNReal.ofReal (husimi h ψ s (q, p)) :=
    lintegral_const_mul _ (hQ.comp measurable_prodMk_right)
  simp_rw [e, lintegral_husimi_fst hh hs]
  exact lintegral_mul_lintegral_sub_eq hG (aemeasurable_momDensity hh)
    (measurable_gaussianPDFReal _ _)

/-- `Q_s ≤ 1 / h`, from `|V_a ψ|² ≤ ‖ψ‖² = 1`. -/
lemma husimi_le (hh : 0 < h) (hs : 0 < s) (h1 : ‖ψ‖ = 1) (x : ℝ × ℝ) :
    husimi h ψ s x ≤ h⁻¹ := by
  rw [husimi, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_pos.2 hh).le ?_
  have := norm_stftDilated_sq_le (Real.sqrt_pos.2 (mul_pos hs hh)) (Lp.memLp ψ) x.1 (x.2 / h)
  rwa [integral_norm_sq_eq_norm_sq, h1, one_pow] at this

/-- `|-u log u| ≤ λ u + e^{-λ-1} + |log h| u` for `0 ≤ u ≤ 1 / h` and `λ ≥ 0`: the upper bound is
the Fenchel inequality for `u log u`, the lower bound `-u log u ≥ u log h` is `u ≤ 1 / h`. -/
lemma abs_negMulLog_le {u l : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ h⁻¹) (hl : 0 ≤ l) :
    |negMulLog u| ≤ l * u + rexp (-l - 1) + |log h| * u := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp [(exp_pos _).le]
  have hup : negMulLog u ≤ l * u + rexp (-l - 1) := by
    have := add_one_le_exp (-log u - l - 1)
    rw [show -log u - l - 1 = -l - 1 + -log u by ring, exp_add, exp_neg, exp_log hu0] at this
    have h2 : u * (-l - 1 + -log u + 1) ≤ u * (rexp (-l - 1) * u⁻¹) :=
      mul_le_mul_of_nonneg_left this hu
    rw [negMulLog]
    field_simp at h2
    nlinarith
  have hlo : -(|log h| * u) ≤ negMulLog u := by
    have hl : log u ≤ -log h := by
      rw [← log_inv]; exact log_le_log hu0 hu1
    rw [negMulLog]
    nlinarith [le_abs_self (log h), neg_abs_le (log h)]
  rw [abs_le]
  constructor <;> nlinarith [(exp_pos (-l - 1)).le, abs_nonneg (log h)]

/-- The substitution `p = h ω` in the momentum variable, as lower integrals. -/
lemma lintegral_comp_snd_div (hh : 0 < h) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : ℝ × ℝ, F (x.1, x.2 / h) = ENNReal.ofReal h * ∫⁻ x, F x := by
  have hm : Measurable fun x : ℝ × ℝ => F (x.1, x.2 / h) := hF.comp (by fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hF.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  simp_rw [div_eq_inv_mul]
  rw [Measure.lintegral_comp_mul_left (inv_ne_zero hh.ne') (fun p => F (q, p)), inv_inv,
    abs_of_pos hh]

variable (h ψ) in
/-- The Husimi function is a probability density with the stated moments: its marginals are
`ρ_q` and `ρ_p` smeared by Gaussians of variances `s ħ / 2` and `ħ / (2 s)`. -/
lemma husimi_moments (hh : 0 < h) (hs : 0 < s) (h1 : ‖ψ‖ = 1)
    (hq2 : Integrable fun t => t ^ 2 * posDensity ψ t)
    (hp2 : Integrable fun t => t ^ 2 * momDensity h ψ t) :
    Integrable (husimi h ψ s) ∧ ∫ x, husimi h ψ s x = 1 ∧
      Integrable (fun x => x.1 ^ 2 * husimi h ψ s x) ∧
      Integrable (fun x => x.2 ^ 2 * husimi h ψ s x) ∧
      var (husimi h ψ s) Prod.fst = var (posDensity ψ) id + s * (hbar h / 2) ∧
      var (husimi h ψ s) Prod.snd = var (momDensity h ψ) id + hbar h / 2 / s := by
  have ha : 0 < √(s * h) := Real.sqrt_pos.2 (mul_pos hs hh)
  have hπ := Real.pi_pos
  have hvq : (√(s * h) ^ 2 / (4 * π)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hvp : (((√(s * h))⁻¹ * h) ^ 2 / (4 * π)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (by positivity)).ne'
  obtain ⟨hi, hint, hq, hvarq⟩ := moments_of_lintegral_comp_eq hvq measurable_fst
    (continuous_husimi hh hs).aestronglyMeasurable (fun x => husimi_nonneg x hh)
    posDensity_nonneg (integral_posDensity h1) hq2
    (fun G hG => lintegral_comp_fst_mul_husimi hh hs hG)
  obtain ⟨-, -, hp, hvarp⟩ := moments_of_lintegral_comp_eq hvp measurable_snd
    (continuous_husimi hh hs).aestronglyMeasurable (fun x => husimi_nonneg x hh)
    (momDensity_nonneg hh) (integral_momDensity hh h1) hp2
    (fun G hG => lintegral_comp_snd_mul_husimi hh hs hG)
  refine ⟨hi, hint, hq, hp, ?_, ?_⟩
  · rw [hvarq, Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (mul_pos hs hh).le, hbar]
    field_simp
    ring
  · rw [hvarp, Real.coe_toNNReal _ (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (mul_pos hs hh).le, hbar]
    field_simp
    ring

variable (h ψ) in
/-- The squeezed Husimi function is an ensemble: a probability density of finite entropy. -/
lemma isEnsemble_husimi (hh : 0 < h) (hs : 0 < s) (h1 : ‖ψ‖ = 1)
    (hq2 : Integrable fun t => t ^ 2 * posDensity ψ t)
    (hp2 : Integrable fun t => t ^ 2 * momDensity h ψ t) : IsEnsemble (husimi h ψ s) := by
  obtain ⟨hi, hint, hq, hp, -, -⟩ := husimi_moments h ψ hh hs h1 hq2 hp2
  refine ⟨fun x => husimi_nonneg x hh, hint, ?_⟩
  have hg : Integrable fun x : ℝ × ℝ => rexp (-1) * (rexp (-x.1 ^ 2) * rexp (-x.2 ^ 2)) := by
    have h0 : Integrable fun t : ℝ => rexp (-t ^ 2) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    rw [Measure.volume_eq_prod]
    exact (h0.mul_prod h0).const_mul _
  refine (((hq.add hp).add hg).add (hi.const_mul |log h|)).mono'
    ((Real.continuous_negMulLog.comp (continuous_husimi hh hs)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  have hb := abs_negMulLog_le (husimi_nonneg x hh) (husimi_le hh hs h1 x)
    (by positivity : 0 ≤ x.1 ^ 2 + x.2 ^ 2)
  rw [Real.norm_eq_abs]
  refine hb.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [show -(x.1 ^ 2 + x.2 ^ 2) - 1 = -1 + (-x.1 ^ 2 + -x.2 ^ 2) by ring, exp_add, exp_add]
  ring

variable (h ψ) in
/-- **Lieb's bound for the squeezed Husimi function**: `S_h[Q_s] ≥ 1`. -/
lemma one_le_entropy_husimi (hh : 0 < h) (hs : 0 < s) (h1 : ‖ψ‖ = 1)
    (hq2 : Integrable fun t => t ^ 2 * posDensity ψ t)
    (hp2 : Integrable fun t => t ^ 2 * momDensity h ψ t) : 1 ≤ entropy h (husimi h ψ s) := by
  have hE := isEnsemble_husimi h ψ hh hs h1 hq2 hp2
  have ha : 0 < √(s * h) := Real.sqrt_pos.2 (mul_pos hs hh)
  set u : ℝ × ℝ → ℝ := fun x => ‖stftDilated (√(s * h)) ψ x.1 x.2‖ ^ 2
  have hu (x : ℝ × ℝ) : -(husimi h ψ s x * log (h * husimi h ψ s x)) =
      h⁻¹ * negMulLog (u (x.1, x.2 / h)) := by
    simp only [husimi, u, negMulLog]
    rw [mul_div_cancel₀ _ hh.ne']
    ring
  have hu0 (x : ℝ × ℝ) : 0 ≤ h⁻¹ * negMulLog (u (x.1, x.2 / h)) := by
    refine mul_nonneg (inv_pos.2 hh).le (negMulLog_nonneg (by positivity) ?_)
    have := norm_stftDilated_sq_le ha (Lp.memLp ψ) x.1 (x.2 / h)
    rwa [integral_norm_sq_eq_norm_sq, h1, one_pow] at this
  have hint : Integrable fun x => -(husimi h ψ s x * log (h * husimi h ψ s x)) := by
    refine (hE.integrable_negMulLog.sub (hE.integrable.const_mul (log h))).congr
      (ae_of_all _ fun x => ?_)
    rcases (husimi_nonneg (ψ := ψ) (s := s) x hh).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp only [Pi.sub_apply, negMulLog]
      rw [log_mul hh.ne' h0.ne']
      ring
  have hcont : Continuous u := ((continuous_stftDilated ha (Lp.memLp ψ)).norm.pow 2)
  have hF : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (negMulLog (u x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_negMulLog.comp hcont).measurable
  have hlin : ∫⁻ x, ENNReal.ofReal (-(husimi h ψ s x * log (h * husimi h ψ s x))) =
      ∫⁻ x, ENNReal.ofReal (negMulLog (u x)) := by
    simp_rw [hu, ENNReal.ofReal_mul (inv_pos.2 hh).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_snd_div hh hF, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hh).le,
      inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
  have hL := one_le_lintegral_negMulLog_norm_stftDilated_sq ha (Lp.memLp ψ)
    (by rw [integral_norm_sq_eq_norm_sq, h1, one_pow])
  rw [entropy, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hu x).symm ▸ hu0 x)
    hint.aestronglyMeasurable, hlin]
  have hfin : ∫⁻ x, ENNReal.ofReal (negMulLog (u x)) ≠ ⊤ := by
    rw [← hlin]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hu x).symm ▸ hu0 x)).1
      hint.hasFiniteIntegral |>.ne
  simpa using ENNReal.toReal_mono hfin hL

/-- **The Lieb–Wehrl bound holds for every wave function** with finite second moments of
position and momentum: the squeezed Husimi functions satisfy `WehrlBound`. -/
theorem wehrlBound_husimi (hh : 0 < h) (h1 : ‖ψ‖ = 1)
    (hq2 : Integrable fun t => t ^ 2 * posDensity ψ t)
    (hp2 : Integrable fun t => t ^ 2 * momDensity h ψ t) :
    WehrlBound h (husimi h ψ) (posDensity ψ) (momDensity h ψ) where
  isEnsemble _ hs := isEnsemble_husimi h ψ hh hs h1 hq2 hp2
  integrable_fst _ hs := (husimi_moments h ψ hh hs h1 hq2 hp2).2.2.1
  integrable_snd _ hs := (husimi_moments h ψ hh hs h1 hq2 hp2).2.2.2.1
  var_fst _ hs := (husimi_moments h ψ hh hs h1 hq2 hp2).2.2.2.2.1
  var_snd _ hs := (husimi_moments h ψ hh hs h1 hq2 hp2).2.2.2.2.2
  one_le_entropy _ hs := one_le_entropy_husimi h ψ hh hs h1 hq2 hp2

/-- **Heisenberg from the Lieb–Wehrl bound**, for nonnegative `ρ_q`, `ρ_p` that need not have
finite entropy: the proof of `heisenberg_of_wehrlBound` uses only `0 ≤ var`. -/
theorem heisenberg_of_wehrlBound_of_nonneg {ρq ρp : ℝ → ℝ} {Q : ℝ → ℝ × ℝ → ℝ} (hh : 0 < h)
    (hq : ∀ t, 0 ≤ ρq t) (hp : ∀ t, 0 ≤ ρp t) (W : WehrlBound h Q ρq ρp) :
    Heisenberg h ρq ρp := by
  have vq := var_nonneg_of_nonneg (f := id) (μ := volume) hq
  have vp := var_nonneg_of_nonneg (f := id) (μ := volume) hp
  refine le_mul_of_forall_sq_le_mul (sqrt_nonneg _) (sqrt_nonneg _) (by linarith [hbar_pos hh])
    fun s hs => ?_
  have hb := W.hbar_le_sd_mul_sd hh hs
  rw [sd, sd, W.var_fst s hs, W.var_snd s hs] at hb
  rw [sd, sd, sq_sqrt vq, sq_sqrt vp, show 2 * (hbar h / 2) = hbar h by ring]
  have hc := hbar_pos hh
  have h2 := pow_le_pow_left₀ hc.le hb 2
  rwa [mul_pow, sq_sqrt (add_nonneg vq (by positivity)),
    sq_sqrt (add_nonneg vp (by positivity))] at h2

/-- **Heisenberg's uncertainty principle for wave functions**, from Lieb's bound on the Wehrl
entropy: for `ψ ∈ L²(ℝ)` with `‖ψ‖ = 1` and finite second moments of `ρ_q = |ψ|²` and
`ρ_p(p) = |ψ̂(p / h)|² / h`, `σ_q σ_p ≥ ħ / 2`. -/
theorem heisenberg_of_norm_eq_one (hh : 0 < h) (h1 : ‖ψ‖ = 1)
    (hq2 : Integrable fun t => t ^ 2 * posDensity ψ t)
    (hp2 : Integrable fun t => t ^ 2 * momDensity h ψ t) :
    Heisenberg h (posDensity ψ) (momDensity h ψ) :=
  heisenberg_of_wehrlBound_of_nonneg hh posDensity_nonneg (momDensity_nonneg hh)
    (wehrlBound_husimi hh h1 hq2 hp2)

end Husimi

end ClassicalUncertaintyPrinciple
