/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import ForMathlib.MeasureTheory.Integral.Minkowski
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The midpoint gaps of `log` and of `-x log x` are squares of metrics

For `x, y > 0` let `log ((x + y) / 2) - (log x + log y) / 2` be the midpoint gap of the logarithm. It
equals `log (cosh u)` with `u = (log x - log y) / 2`. Since `log (cosh u) / u²` decreases for `u > 0`,
the function `√(log (cosh u))` is subadditive, and the square root of the gap is a metric.

The midpoint gap of `η(x) = -x log x` (`Real.negMulLogGap`) is an integral of such gaps,

`η((x + y) / 2) - (η(x) + η(y)) / 2 = ∫_{t > 0} (gap of log at x + t and y + t) dt`,

because `-log (x + t)` has in `t` the antiderivative `η(x + t) + t`. By Minkowski's inequality in
`L²(dt)` its square root satisfies the triangle inequality too. This is the theorem of Endres and
Schindelin, *A new metric for probability distributions* (2003), at one point. Their proof compares
derivatives; the one here also works for matrices
(`ForMathlib.Analysis.Matrix.LogDetGap`).

## Main definitions

* `Real.logGap`: the midpoint gap of `log`.

## Main statements

* `Real.logGap_eq_log_cosh`;
* `Real.sqrt_logGap_le_add`: the triangle inequality for `√(logGap x y)`;
* `Real.integral_sum_mul_log_add`: `∫_{t > 0} ∑ᵢ cᵢ log (xᵢ + t) dt = ∑ᵢ cᵢ η(xᵢ)` if
  `∑ᵢ cᵢ = ∑ᵢ cᵢ xᵢ = 0` and the integrand is non-negative;
* `Real.integral_logGap_add`: the integral formula for `negMulLogGap`;
* `Real.sqrt_negMulLogGap_le_add`: the triangle inequality for `√(negMulLogGap x y)`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Real

/-! ### The function `log (cosh u)` -/

lemma log_cosh_nonneg (u : ℝ) : 0 ≤ log (cosh u) := log_nonneg (one_le_cosh u)

/-- `u tanh u ≤ 2 log (cosh u)` for `u ≥ 0`. -/
lemma mul_sinh_div_cosh_le {u : ℝ} (hu : 0 ≤ u) : u * (sinh u / cosh u) ≤ 2 * log (cosh u) := by
  have hd (x : ℝ) : HasDerivAt (fun u ↦ 2 * log (cosh u) - u * (sinh u / cosh u))
      ((sinh x * cosh x - x) / cosh x ^ 2) x := by
    have hc := (cosh_pos x).ne'
    refine ((((hasDerivAt_cosh x).log hc).const_mul 2).sub ((hasDerivAt_id x).mul
      ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc))).congr_deriv ?_
    simp only [id, Pi.div_apply]
    field_simp
    linear_combination (-x) * cosh_sq x
  have hmono : MonotoneOn (fun u ↦ 2 * log (cosh u) - u * (sinh u / cosh u)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h₁ := self_le_sinh_iff.2 (le_of_lt hx)
    have h₂ := one_le_cosh x
    exact div_nonneg (by nlinarith [le_of_lt (mem_Ioi.1 hx)]) (by positivity)
  simpa using hmono self_mem_Ici hu hu

/-- `log (cosh u) / u²` decreases for `u > 0`. -/
lemma antitoneOn_log_cosh_div_sq : AntitoneOn (fun u ↦ log (cosh u) / u ^ 2) (Ioi 0) := by
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun u ↦ log (cosh u) / u ^ 2)
      ((x * (sinh x / cosh x) - 2 * log (cosh x)) / x ^ 3) x := by
    refine (((hasDerivAt_cosh x).log (cosh_pos x).ne').div (hasDerivAt_pow 2 x)
      (by positivity)).congr_deriv ?_
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx ↦ (hd hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  have hx₀ : 0 < x := interior_subset hx
  rw [(hd hx₀).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mul_sinh_div_cosh_le hx₀.le)) (by positivity)

/-- `√(log (cosh u))` is subadditive. -/
lemma sqrt_log_cosh_add_le (u v : ℝ) :
    √(log (cosh (u + v))) ≤ √(log (cosh u)) + √(log (cosh v)) := by
  -- the claim for positive numbers: `(u / (u + v)) √(log cosh (u + v)) ≤ √(log cosh u)`
  have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      u / (u + v) * √(log (cosh (u + v))) ≤ √(log (cosh u)) := by
    have huv : 0 < u + v := by positivity
    refine le_sqrt_of_sq_le ?_
    have := antitoneOn_log_cosh_div_sq (mem_Ioi.2 hu) (mem_Ioi.2 huv) (by linarith)
    simp only [] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    rw [mul_pow, sq_sqrt (log_cosh_nonneg _), div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  -- the claim for non-negative numbers
  have key₂ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      √(log (cosh (u + v))) ≤ √(log (cosh u)) + √(log (cosh v)) := by
    rcases hu.eq_or_lt with rfl | hu
    · simp
    rcases hv.eq_or_lt with rfl | hv
    · simp
    have h₁ := key hu hv
    have h₂ := key hv hu
    rw [add_comm v u] at h₂
    calc √(log (cosh (u + v)))
        = u / (u + v) * √(log (cosh (u + v))) + v / (u + v) * √(log (cosh (u + v))) := by
          field_simp
      _ ≤ _ := add_le_add h₁ h₂
  calc √(log (cosh (u + v))) ≤ √(log (cosh (|u| + |v|))) :=
        sqrt_le_sqrt (log_le_log (cosh_pos _) (cosh_le_cosh.2 ((abs_add_le u v).trans
          (le_abs_self _))))
    _ ≤ √(log (cosh |u|)) + √(log (cosh |v|)) := key₂ (abs_nonneg u) (abs_nonneg v)
    _ = _ := by rw [cosh_abs, cosh_abs]

/-! ### The midpoint gap of the logarithm -/

/-- The midpoint gap `log ((x + y) / 2) - (log x + log y) / 2` of the logarithm. -/
@[expose] noncomputable def logGap (x y : ℝ) : ℝ := log ((x + y) / 2) - (log x + log y) / 2

lemma logGap_eq_log_cosh {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logGap x y = log (cosh (log x / 2 - log y / 2)) := by
  have h₁ : exp (log x / 2) ^ 2 = x := by rw [← exp_natCast_mul]; simp [mul_div_cancel₀, exp_log hx]
  have h₂ : exp (log y / 2) ^ 2 = y := by rw [← exp_natCast_mul]; simp [mul_div_cancel₀, exp_log hy]
  have h₃ : cosh (log x / 2 - log y / 2) = (x + y) / 2 * exp (-((log x + log y) / 2)) := by
    rw [cosh_eq, show -((log x + log y) / 2) = -(log x / 2) + -(log y / 2) by ring,
      show log x / 2 - log y / 2 = log x / 2 + -(log y / 2) by ring,
      show -(log x / 2 + -(log y / 2)) = -(log x / 2) + log y / 2 by ring, exp_add, exp_add, exp_add,
      exp_neg, exp_neg]
    nth_rw 3 [← h₁]
    nth_rw 3 [← h₂]
    field_simp
  rw [h₃, log_mul (by positivity) (exp_pos _).ne', log_exp, logGap]
  ring

lemma logGap_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ logGap x y :=
  logGap_eq_log_cosh hx hy ▸ log_cosh_nonneg _

/-- The square root of the midpoint gap of the logarithm satisfies the triangle inequality. -/
theorem sqrt_logGap_le_add {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    √(logGap x z) ≤ √(logGap x y) + √(logGap y z) := by
  rw [logGap_eq_log_cosh hx hz, logGap_eq_log_cosh hx hy, logGap_eq_log_cosh hy hz]
  convert sqrt_log_cosh_add_le (log x / 2 - log y / 2) (log y / 2 - log z / 2) using 4
  ring

/-! ### The integral formula -/

/-- `(x + T) log (x + T) - (x + T) log T → x` for `T → ∞`. -/
private lemma tendsto_negMulLog_add (x : ℝ) :
    Tendsto (fun T ↦ -negMulLog (x + T) - (x + T) * log T) atTop (𝓝 x) := by
  have h₁ := tendsto_mul_log_one_add_div_atTop x
  have h₂ : Tendsto (fun T ↦ x * log (1 + x / T)) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ ↦ 1 + x / T) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := x)).div_atTop (tendsto_id (α := ℝ))).const_add 1
    simpa using (this.log one_ne_zero).const_mul x
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-x)] with T hT hxT
  have : 1 + x / T = (x + T) / T := by field_simp; ring
  rw [this, log_div (by linarith) hT.ne', negMulLog]
  ring

variable {ι : Type*} [Fintype ι] {c x : ι → ℝ}

private lemma hasDerivAt_sum (hc : ∑ i, c i = 0) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ ∑ i, c i * -negMulLog (x i + t)) (∑ i, c i * log (x i + t)) t := by
  have h (i : ι) : HasDerivAt (fun t ↦ c i * -negMulLog (x i + t)) (c i * (log (x i + t) + 1)) t := by
    have hi : x i + t ≠ 0 := by linarith [hx i]
    refine (((hasDerivAt_negMulLog hi).comp_const_add (x i) t).neg.const_mul (c i)).congr_deriv ?_
    ring
  refine (HasDerivAt.fun_sum fun i _ ↦ h i).congr_deriv ?_
  simp only [mul_add, mul_one, Finset.sum_add_distrib, hc, add_zero]

private lemma tendsto_sum (hc : ∑ i, c i = 0) (hcx : ∑ i, c i * x i = 0) :
    Tendsto (fun t ↦ ∑ i, c i * -negMulLog (x i + t)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_negMulLog_add (x i)).const_mul (c i)
  rw [hcx] at h
  refine h.congr fun T ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_add,
    Finset.sum_add_distrib, hc, hcx]
  ring

private lemma continuousWithinAt_sum :
    ContinuousWithinAt (fun t ↦ ∑ i, c i * -negMulLog (x i + t)) (Ici 0) 0 :=
  (by fun_prop : Continuous fun t ↦ ∑ i, c i * -negMulLog (x i + t)).continuousWithinAt

/-- If `∑ᵢ cᵢ = ∑ᵢ cᵢ xᵢ = 0` and `∑ᵢ cᵢ log (xᵢ + t) ≥ 0` for `t > 0`, this function of `t` is
integrable. -/
theorem integrableOn_sum_mul_log_add (hc : ∑ i, c i = 0) (hcx : ∑ i, c i * x i = 0)
    (hx : ∀ i, 0 ≤ x i) (h₀ : ∀ t > 0, 0 ≤ ∑ i, c i * log (x i + t)) :
    IntegrableOn (fun t ↦ ∑ i, c i * log (x i + t)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg continuousWithinAt_sum (fun _ ht ↦ hasDerivAt_sum hc hx ht) h₀
    (tendsto_sum hc hcx)

/-- If `∑ᵢ cᵢ = ∑ᵢ cᵢ xᵢ = 0` and `∑ᵢ cᵢ log (xᵢ + t) ≥ 0` for `t > 0`, then
`∫_{t > 0} ∑ᵢ cᵢ log (xᵢ + t) dt = ∑ᵢ cᵢ η(xᵢ)` with `η(x) = -x log x`. -/
theorem integral_sum_mul_log_add (hc : ∑ i, c i = 0) (hcx : ∑ i, c i * x i = 0)
    (hx : ∀ i, 0 ≤ x i) (h₀ : ∀ t > 0, 0 ≤ ∑ i, c i * log (x i + t)) :
    ∫ t in Ioi 0, ∑ i, c i * log (x i + t) = ∑ i, c i * negMulLog (x i) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg continuousWithinAt_sum
    (fun _ ht ↦ hasDerivAt_sum hc hx ht) h₀ (tendsto_sum hc hcx)]
  simp

private lemma sum_eq_logGap (x y t : ℝ) :
    ∑ i, ![1, -2⁻¹, -2⁻¹] i * log (![(x + y) / 2, x, y] i + t) = logGap (x + t) (y + t) := by
  simp only [Fin.sum_univ_three, Matrix.cons_val, logGap]
  rw [show (x + t + (y + t)) / 2 = (x + y) / 2 + t by ring]
  ring

private lemma logGap_hyp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ i, (![1, -2⁻¹, -2⁻¹] : Fin 3 → ℝ) i = 0 ∧
      ∑ i, ![1, -2⁻¹, -2⁻¹] i * ![(x + y) / 2, x, y] i = 0 ∧ (∀ i, 0 ≤ ![(x + y) / 2, x, y] i) ∧
      ∀ t > 0, 0 ≤ ∑ i, ![1, -2⁻¹, -2⁻¹] i * log (![(x + y) / 2, x, y] i + t) := by
  refine ⟨by norm_num [Fin.sum_univ_three], ?_, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    ring
  · fin_cases i <;> simp <;> positivity
  · rw [sum_eq_logGap]
    exact logGap_nonneg (by positivity) (by positivity)

lemma integrableOn_logGap_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t ↦ logGap (x + t) (y + t)) (Ioi 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := logGap_hyp hx hy
  simpa only [sum_eq_logGap] using integrableOn_sum_mul_log_add h₁ h₂ h₃ h₄

/-- The midpoint gap of `-x log x` is an integral of midpoint gaps of `log`. -/
theorem integral_logGap_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ t in Ioi 0, logGap (x + t) (y + t) = negMulLogGap x y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := logGap_hyp hx hy
  simp only [← sum_eq_logGap]
  rw [integral_sum_mul_log_add h₁ h₂ h₃ h₄]
  simp only [Fin.sum_univ_three, Matrix.cons_val, negMulLogGap]
  ring

/-- **Endres and Schindelin**, at one point: the square root of the midpoint gap of `-x log x`
satisfies the triangle inequality. -/
theorem sqrt_negMulLogGap_le_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(negMulLogGap x z) ≤ √(negMulLogGap x y) + √(negMulLogGap y z) := by
  have h {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ logGap (a + t) (b + t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      logGap_nonneg (by positivity) (by positivity)
  rw [← integral_logGap_add hx hz, ← integral_logGap_add hx hy, ← integral_logGap_add hy hz]
  exact sqrt_integral_le_add (integrableOn_logGap_add hx hy) (integrableOn_logGap_add hy hz)
    (h hx hy) (h hy hz) <| ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      sqrt_logGap_le_add (by positivity) (by positivity) (by positivity)

end Real
