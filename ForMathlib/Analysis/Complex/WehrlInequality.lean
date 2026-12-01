/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Complex.LogLaplacianLevelSets
public import ForMathlib.MeasureTheory.Integral.Chebyshev
public import ForMathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The Wehrl–Lieb inequality for Fock-space densities

Let `u : ℂ → ℝ` be `C¹` with `0 ≤ u ≤ 1` and `∫ u = 1`, and write `μ(t) = |{u > t}|` and
`T = sup u`. Assume the divergence bound `∫_{u = t} |∇u| dH¹ ≤ 4 π t μ(t)` (on the regular
part of the level set) for almost every `t > 0`; for `u = |F|² e^{-π|z|²}` with `F` entire it
holds with equality (`Complex.ae_setLIntegral_enorm_fderiv_eq`). Then
`-∫ u log u ≥ 1`, with equality for the coherent state `u = e^{-π|z|²}`. This is Lieb's
solution of Wehrl's conjecture, in the form proved by Frank (Theorem 10, Case 1, with
`Φ(s) = s log s`).

The proof:

* layer cake: `∫ (-u log u) + 1 = ∫₀ᵀ (-log t) μ(t) dt`, from `-x log x + x = ∫₀ˣ (-log t) dt`
  for `0 ≤ x ≤ 1`;
* `μ(t) = log (T / t) + r(t)` with `r ≥ 0` antitone on `(0, T]`
  (`Complex.antitoneOn_volumeReal_setOf_lt_add_log`), and `∫₀ᵀ r = 1 - T`;
* `∫₀ᵀ (-log t) log (T / t) dt = T (2 - log T)`, by the fundamental theorem of calculus;
* Chebyshev's integral inequality for the antitone `-log t` and `r`:
  `∫₀ᵀ (-log t) r ≥ (1 - log T)(1 - T)`;
* the sum is `1 + T - log T ≥ 2`.

All integrands are nonnegative, so the computation runs in `ℝ≥0∞`.

For `u = |F|² e^{-π|z|²}` with `F` entire, `Δ log u = -4π` where `F ≠ 0`, because `log |F|` is
harmonic there and `Δ |z|² = 4`. The divergence identity
(`Complex.ae_setLIntegral_enorm_fderiv_eq`) then supplies the divergence bound, which gives
Lieb's inequality for every such `u` with `∫ u = 1`, `u ≤ 1` and `u → 0` at infinity.

## Main results

* `Complex.one_le_lintegral_negMulLog_of_divergence_bound`;
* `Complex.laplacian_log_fockDensity`;
* `Complex.one_le_lintegral_negMulLog_fockDensity`: Lieb's inequality.

## References

* E. H. Lieb, *Proof of an entropy conjecture of Wehrl*, Comm. Math. Phys. 62 (1978).
* R. L. Frank, *Sharp inequalities for coherent states and their optimizers*,
  arXiv:2210.14798.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal

@[expose] public section

namespace Real

/-- `t ↦ t (log t)²` is continuous on `[0, ∞)`. -/
theorem continuousOn_mul_log_sq : ContinuousOn (fun t : ℝ ↦ t * log t ^ 2) (Ici 0) := by
  have h : Continuous fun t : ℝ ↦ 4 * (√t * log √t) ^ 2 :=
    continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
  refine h.continuousOn.congr fun t ht ↦ ?_
  simp only [mem_Ici] at ht
  show _ = 4 * (√t * log √t) ^ 2
  rw [Real.log_sqrt ht, mul_pow, Real.sq_sqrt ht]
  ring

/-- `∫₀ᵀ (-log t) dt = T (1 - log T)`. -/
theorem lintegral_Ioc_ofReal_neg_log {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (-log t) = ENNReal.ofReal (T * (1 - log T)) := by
  rw [intervalIntegral.lintegral_ofReal_eq_sub_of_hasDerivAt (G := fun t ↦ t - t * log t) hT
    (by fun_prop (disch := exact Real.continuous_mul_log.continuousOn))]
  · congr 1; simp; ring
  · intro t ht
    convert (hasDerivAt_id' t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne')) using 1
    rw [mul_inv_cancel₀ ht.1.ne']
    ring
  · intro t ht
    exact neg_nonneg.2 (Real.log_nonpos ht.1.le (ht.2.le.trans hT1))

/-- `∫₀ᵀ (log T - log t) dt = T`. -/
theorem lintegral_Ioc_ofReal_log_sub_log {T : ℝ} (hT : 0 < T) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (log T - log t) = ENNReal.ofReal T := by
  rw [intervalIntegral.lintegral_ofReal_eq_sub_of_hasDerivAt
    (G := fun t ↦ t * log T - t * log t + t) hT.le
    (by fun_prop (disch := exact Real.continuous_mul_log.continuousOn))]
  · congr 1; simp
  · intro t ht
    convert (((hasDerivAt_id' t).mul_const (log T)).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne'))).add (hasDerivAt_id' t) using 1
    rw [mul_inv_cancel₀ ht.1.ne']
    ring
  · intro t ht
    exact sub_nonneg.2 (Real.log_le_log ht.1 ht.2.le)

/-- `∫₀ᵀ (log T - log t) (-log t) dt = T (2 - log T)` for `0 ≤ T ≤ 1`. -/
theorem lintegral_Ioc_ofReal_log_sub_log_mul_neg_log {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal ((log T - log t) * -log t) =
      ENNReal.ofReal (T * (2 - log T)) := by
  have hc : ContinuousOn (fun t : ℝ ↦ t * log t) (Icc 0 T) :=
    Real.continuous_mul_log.continuousOn
  rw [intervalIntegral.lintegral_ofReal_eq_sub_of_hasDerivAt
    (G := fun t ↦ -log T * (t * log t - t) + t * log t ^ 2 - 2 * (t * log t) + 2 * t) hT]
  · congr 1; simp; ring
  · exact (((continuousOn_const.mul (hc.sub continuousOn_id)).add
      (continuousOn_mul_log_sq.mono Icc_subset_Ici_self)).sub (continuousOn_const.mul hc)).add
      (continuousOn_const.mul continuousOn_id)
  · intro t ht
    have hne := ht.1.ne'
    have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_log hne)
    have h2 := (hasDerivAt_id' t).mul ((Real.hasDerivAt_log hne).pow 2)
    convert ((((h1.sub (hasDerivAt_id' t)).const_mul (-log T)).add h2).sub
      (h1.const_mul 2)).add ((hasDerivAt_id' t).const_mul 2) using 1
    field_simp
    simp only [Pi.pow_apply]
    ring
  · intro t ht
    exact mul_nonneg (sub_nonneg.2 (Real.log_le_log ht.1 ht.2.le))
      (neg_nonneg.2 (Real.log_nonpos ht.1.le (ht.2.le.trans hT1)))

end Real

namespace Complex

variable {u : ℂ → ℝ}

/-- **The Wehrl–Lieb bound from the divergence bound.** Let `u : ℂ → ℝ` be `C¹` with
`0 ≤ u ≤ 1` and `∫ u = 1`, and assume `∫_{u = t} |∇u| dH¹ ≤ 4 π t |{u > t}|` for almost every
`t > 0`. Then `∫ -u log u ≥ 1`. -/
theorem one_le_lintegral_negMulLog_of_divergence_bound (hu : ContDiff ℝ 1 u)
    (h0 : ∀ z, 0 ≤ u z) (h1 : ∀ z, u z ≤ 1) (hint : ∫⁻ z, ENNReal.ofReal (u z) = 1)
    (hdiv : ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤
        ENNReal.ofReal (4 * π * t) * volume {z | t < u z}) :
    1 ≤ ∫⁻ z, ENNReal.ofReal (negMulLog (u z)) := by
  have hc : Continuous u := hu.continuous
  have hm : Measurable u := hc.measurable
  -- superlevel sets have finite area, by Markov's inequality
  have hfin : ∀ t, 0 < t → volume {z | t < u z} ≠ ∞ := by
    intro t ht
    have ht' : ENNReal.ofReal t ≠ 0 := by simpa using ht
    have hsub : {z | t < u z} ⊆ {z | ENNReal.ofReal t ≤ ENNReal.ofReal (u z)} :=
      fun z hz ↦ ENNReal.ofReal_le_ofReal (le_of_lt hz)
    have hM := meas_ge_le_lintegral_div (μ := volume) hm.ennreal_ofReal.aemeasurable ht'
      ENNReal.ofReal_ne_top
    rw [hint] at hM
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top ht')
      ((measure_mono hsub).trans hM)
  -- the maximum `T` of `u`
  have hbdd : BddAbove (range u) := ⟨1, by rintro _ ⟨z, rfl⟩; exact h1 z⟩
  set T := ⨆ z, u z with hT_def
  have hTu : ∀ z, u z ≤ T := fun z ↦ le_ciSup hbdd z
  have hT : ∀ t < T, ∃ z, t < u z := fun t ht ↦ exists_lt_of_lt_ciSup ht
  have hT1 : T ≤ 1 := ciSup_le h1
  have hT0 : 0 < T := by
    by_contra hneg
    replace hneg := not_lt.1 hneg
    have : ∀ z, ENNReal.ofReal (u z) = 0 := fun z ↦ ENNReal.ofReal_eq_zero.2 ((hTu z).trans hneg)
    simp [this] at hint
  have hlogT : Real.log T ≤ 0 := Real.log_nonpos hT0.le hT1
  -- `μ(t) = log (T / t) + r(t)` with `r ≥ 0` antitone on `(0, T]`
  set r : ℝ → ℝ := fun t ↦ volume.real {z | t < u z} - (Real.log T - Real.log t) with hr
  have hr0 : ∀ t ∈ Ioc 0 T, 0 ≤ r t := fun t ht ↦ by
    have := log_div_le_volumeReal_setOf_lt hu hfin hdiv hT ht
    rw [Real.log_div hT0.ne' ht.1.ne'] at this
    simp only [hr]
    linarith
  have hranti : AntitoneOn r (Ioc 0 T) := fun a ha b hb hab ↦ by
    have := antitoneOn_volumeReal_setOf_lt_add_log hu hfin hdiv hT ha hb hab
    simp only [hr] at this ⊢
    linarith
  -- integrals against the distribution function, split at `T`
  have hsplit (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
      ∫⁻ t in Ioi 0, volume {z | t < u z} * w t =
        (∫⁻ t in Ioc 0 T, ENNReal.ofReal (Real.log T - Real.log t) * w t) +
          ∫⁻ t in Ioc 0 T, ENNReal.ofReal (r t) * w t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT0.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hzero : ∫⁻ t in Ioi T, volume {z | t < u z} * w t = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) (fun t ht ↦ ?_)]
      · simp
      · have : {z | t < u z} = ∅ :=
          eq_empty_of_forall_notMem fun z hz ↦ ((hTu z).trans_lt (mem_Ioi.1 ht)).not_gt hz
        simp [this]
    rw [hzero, add_zero,
      ← lintegral_add_left (f := fun t ↦ ENNReal.ofReal (Real.log T - Real.log t) * w t)
        (((measurable_const.sub Real.measurable_log).ennreal_ofReal).mul hw)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hlt : 0 ≤ Real.log T - Real.log t := sub_nonneg.2 (Real.log_le_log ht.1 ht.2)
    rw [← add_mul, ← ENNReal.ofReal_add hlt (hr0 t ht), hr, add_sub_cancel, measureReal_def,
      ENNReal.ofReal_toReal (hfin t ht.1)]
  -- `∫ r = 1 - T`
  have hR : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (r t) = 1 - ENNReal.ofReal T := by
    have h := lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall h0) hm.aemeasurable
    have h2 := hsplit (fun _ ↦ 1) measurable_const
    simp only [mul_one] at h2
    rw [hint, h2, Real.lintegral_Ioc_ofReal_log_sub_log hT0] at h
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [h, add_comm])
  -- the layer cake for `-u log u + u = ∫₀ᵘ (-log t) dt`
  have hmax : ∀ t ∈ Ioc 0 T, max (-Real.log t) 0 = -Real.log t := fun t ht ↦
    max_eq_left (neg_nonneg.2 (Real.log_nonpos ht.1.le (ht.2.trans hT1)))
  have hN : (∫⁻ z, ENNReal.ofReal (negMulLog (u z))) + 1 =
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal ((Real.log T - Real.log t) * -Real.log t)) +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (-Real.log t) * ENNReal.ofReal (r t) := by
    have hg : ∀ t > (0 : ℝ), IntervalIntegrable (fun t ↦ max (-Real.log t) 0) volume 0 t :=
      fun t _ ↦ intervalIntegral.intervalIntegrable_log'.mono_fun
        (Real.measurable_log.neg.max measurable_const).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          simp only [Real.norm_eq_abs]
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs _) (abs_nonneg _))
    have hlc := lintegral_comp_eq_lintegral_meas_lt_mul volume (Eventually.of_forall h0)
      hm.aemeasurable hg (Eventually.of_forall fun t ↦ le_max_right _ _)
    rw [hsplit (fun t ↦ ENNReal.ofReal (max (-Real.log t) 0))
      (Real.measurable_log.neg.max measurable_const).ennreal_ofReal] at hlc
    rw [← hint, ← lintegral_add_left (f := fun z ↦ ENNReal.ofReal (negMulLog (u z)))
      (continuous_negMulLog.comp hc).measurable.ennreal_ofReal]
    convert hlc using 1
    · refine lintegral_congr fun z ↦ ?_
      rw [← ENNReal.ofReal_add (negMulLog_nonneg (h0 z) (h1 z)) (h0 z)]
      congr 1
      rw [intervalIntegral.integral_congr (g := fun t ↦ -Real.log t) (fun t ht ↦ ?_)]
      · rw [intervalIntegral.integral_neg, integral_log]
        simp [negMulLog]
        ring
      · rw [uIcc_of_le (h0 z)] at ht
        exact max_eq_left (neg_nonneg.2 (Real.log_nonpos ht.1 (ht.2.trans (h1 z))))
    · congr 1
      · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [hmax t ht, ENNReal.ofReal_mul (sub_nonneg.2 (Real.log_le_log ht.1 ht.2))]
      · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [hmax t ht, mul_comm]
  -- Chebyshev for the antitone `-log t` and `r`
  have hcheb := setLIntegral_mul_setLIntegral_le_of_antitoneOn (μ := volume) measurableSet_Ioc
    (f := fun t ↦ ENNReal.ofReal (-Real.log t)) (g := fun t ↦ ENNReal.ofReal (r t))
    (fun a ha b _ hab ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log ha.1 hab)))
    (fun a ha b hb hab ↦ ENNReal.ofReal_le_ofReal (hranti ha hb hab))
  rw [Real.lintegral_Ioc_ofReal_neg_log hT0.le hT1, hR, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_mul hT0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hT0.le, mul_assoc,
    ← ENNReal.ofReal_mul (by linarith)] at hcheb
  have hB := (ENNReal.mul_le_mul_iff_right (by simpa using hT0) ENNReal.ofReal_ne_top).1 hcheb
  rw [Real.lintegral_Ioc_ofReal_log_sub_log_mul_neg_log hT0.le hT1] at hN
  have hsum : ENNReal.ofReal 2 ≤ (∫⁻ z, ENNReal.ofReal (negMulLog (u z))) + 1 := by
    rw [hN]
    refine le_trans ?_ (add_le_add le_rfl hB)
    rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : T * (2 - Real.log T) + (1 - Real.log T) * (1 - T) = 1 + T - Real.log T := by ring
    rw [this]
    linarith [Real.log_le_sub_one_of_pos hT0]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one,
    ENNReal.ofReal_one] at hsum
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hsum

section Fock

open InnerProductSpace Topology
open scoped Laplacian

/-- The Laplacian of `‖z‖²` on `ℂ` is `4`. -/
theorem laplacian_norm_sq : Δ (fun z : ℂ ↦ ‖z‖ ^ 2) = fun _ ↦ (4 : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  funext x
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2) x ![v, v] = 2 * ‖v‖ ^ 2 := by
    have hL : (2 • ⇑(innerSL ℝ (E := ℂ))) = ⇑((2 : ℕ) • innerSL ℝ (E := ℂ)) := by
      funext y; simp
    rw [iteratedFDeriv_two_apply, fderiv_norm_sq, hL, ContinuousLinearMap.fderiv]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg (2 * ·) (real_inner_self_eq_norm_sq v)
  rw [h2, h2]
  simp
  norm_num

/-- `log (|F|² e^{-π|z|²})` has Laplacian `-4π` where `F ≠ 0`, for `F` entire. -/
theorem laplacian_log_fockDensity {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ}
    (hz : F z ≠ 0) :
    Δ (fun w ↦ Real.log (‖F w‖ ^ 2 * Real.exp (-π * ‖w‖ ^ 2))) z = -4 * π := by
  have hH := (hF.analyticAt z).harmonicAt_log_norm hz
  have hc : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hev : (fun w ↦ Real.log (‖F w‖ ^ 2 * Real.exp (-π * ‖w‖ ^ 2))) =ᶠ[𝓝 z]
      ((2 : ℝ) • fun w ↦ Real.log ‖F w‖) - (π • fun w : ℂ ↦ ‖w‖ ^ 2) := by
    filter_upwards [hF.continuous.continuousAt.eventually_ne hz] with w hw
    have : ‖F w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.log_mul (pow_ne_zero 2 this) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h1 : ContDiffAt ℝ 2 ((2 : ℝ) • fun w ↦ Real.log ‖F w‖) z := by
    convert hH.1.const_smul (2 : ℝ) using 1
  have h2 : ContDiffAt ℝ 2 (π • fun w : ℂ ↦ ‖w‖ ^ 2) z := by
    convert hc.const_smul π using 1
  rw [(laplacian_congr_nhds hev).eq_of_nhds, h1.laplacian_sub h2, laplacian_smul _ hH.1,
    laplacian_smul _ hc, laplacian_norm_sq, hH.2.self_of_nhds]
  simp
  ring

/-- **Lieb's inequality** (Wehrl's conjecture). Let `F` be entire with `u = |F|² e^{-π|z|²}`
satisfying `∫ u = 1`, `u ≤ 1` and `u → 0` at infinity. Then `-∫ u log u ≥ 1`. -/
theorem one_le_lintegral_negMulLog_fockDensity {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hint : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2)) = 1)
    (hle : ∀ z, ‖F z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2) ≤ 1)
    (hdecay : Tendsto (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2)) (cocompact ℂ) (𝓝 0)) :
    1 ≤ ∫⁻ z, ENNReal.ofReal (negMulLog (‖F z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2))) := by
  set u : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2) with hu_def
  have hu : ContDiff ℝ 2 u :=
    ((contDiff_norm_sq ℝ).comp ((hF.contDiff (n := 2)).restrict_scalars ℝ)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have h0 : ∀ z, 0 ≤ u z := fun z ↦ by positivity
  have hΔ : ∀ z, 0 < u z → Δ (fun w ↦ Real.log (u w)) z = -4 * π := fun z hz ↦ by
    refine laplacian_log_fockDensity hF fun hFz ↦ ?_
    simp [u, hFz] at hz
  have hdiv := ae_setLIntegral_enorm_fderiv_eq hu h0 hdecay hΔ
  exact one_le_lintegral_negMulLog_of_divergence_bound (hu.of_le (by norm_num)) h0 hle hint
    (by filter_upwards [hdiv] with t ht ht0 using (ht ht0).le)

end Fock

end Complex
