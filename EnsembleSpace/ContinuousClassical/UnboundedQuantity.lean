/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Expectation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ForMathlib.MeasureTheory.Integral.Fatou
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unbounded statistical quantities of the continuous classical spaces

The section *Statistical quantities* of the chapter *Ensemble spaces* of *Assumptions of Physics*
identifies the bounded statistical quantities of the classical spaces with the expectations of the
bounded random variables. In the discrete case, and in the quantum case, every statistical quantity
is bounded (`EnsembleSpace.DiscreteClassical.exists_abs_le_of_isStatisticalQuantity`,
`EnsembleSpace.Quantum.exists_abs_le_of_isStatisticalQuantity`). This file shows that it is not so
in the continuous case: if `f ≥ 0` and `∫ e^f dμ < ∞`, the expectation of `f` is finite for every
density of finite entropy and is a statistical quantity. On the unit interval `f(x) = -(log x) / 2`
is such a random variable, and it is not bounded.

**Proof.** For `y ≥ 0`, `t y ≤ y log y - y + e^t` (Young's inequality). So `f ρ` and
`k(ρ) = ρ log ρ - ρ + e^f - f ρ` are non-negative with the sum `ρ log ρ - ρ + e^f`, whose integral
is `-S(ρ) - 1 + ∫ e^f dμ`. If `ρₙ → ρ` in the topology of the ensemble space, the integrals of these
sums converge, because the entropy is continuous. For a subsequence the densities converge almost
everywhere, and then the integrals of both non-negative parts must converge
(`MeasureTheory.tendsto_integral_of_tendsto_integral_add`).

Finite entropy bounds how much a density can be concentrated on small sets, and this keeps the
expectation of a random variable with a logarithmic singularity finite. Point masses are
absent here, and the entropy is not bounded below, so the proof of the discrete case fails.

## Main results

* `EnsembleSpace.ContinuousClassical.isStatisticalQuantity_expectation_of_integrable_exp`;
* `EnsembleSpace.ContinuousClassical.exists_isStatisticalQuantity_not_bounded`.
-/

@[expose] public section

open Convexity Filter MeasureTheory Real Set Topology unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Young's inequality for `y log y` and the exponential function. -/
lemma mul_le_mul_log_sub_add_exp {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    t * y ≤ -negMulLog y - y + exp t := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa using (exp_pos t).le
  have h := add_one_le_exp (t - log y)
  rw [exp_sub, exp_log hy, le_div_iff₀ hy] at h
  rw [negMulLog]
  linarith

variable {f : Ω → ℝ}

/-- If `f ≥ 0` and `∫ e^f dμ < ∞`, the expectation of `f` is finite in every density of finite
entropy. -/
lemma integrable_mul_of_integrable_exp (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (hexp : Integrable (fun x ↦ exp (f x)) μ) (a : Density μ) :
    Integrable (fun x ↦ f x * a x) μ := by
  refine ((a.integrable_negMulLog.neg.sub a.integrable).add hexp).mono'
    (hf.aestronglyMeasurable.mul a.integrable.1) ?_
  filter_upwards [a.nonneg] with x hx
  rw [norm_of_nonneg (mul_nonneg (h₀ x) hx)]
  exact mul_le_mul_log_sub_add_exp hx _

/-- **If `f ≥ 0` and `∫ e^f dμ < ∞`, the expectation of `f` is a statistical quantity**, even if
`f` is not bounded. -/
theorem isStatisticalQuantity_expectation_of_integrable_exp [SigmaFinite μ] [NeZero μ]
    [IsSeparable μ] (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (hexp : Integrable (fun x ↦ exp (f x)) μ) :
    IsStatisticalQuantity (expectation (μ := μ) f) := by
  have hi := integrable_mul_of_integrable_exp hf h₀ hexp
  refine ⟨?_, fun p a b ↦ expectation_mix p (hi a) (hi b)⟩
  -- the second non-negative part and the integral of the sum
  set k : Density μ → Ω → ℝ := fun a x ↦ -negMulLog (a x) - a x + exp (f x) - f x * a x
  have hs (a : Density μ) : Integrable (fun x ↦ -negMulLog (a x) - a x + exp (f x)) μ :=
    (a.integrable_negMulLog.neg.sub a.integrable).add hexp
  have hk (a : Density μ) : Integrable (k a) μ := (hs a).sub (hi a)
  have hsum (a : Density μ) :
      ∫ x, (f x * a x + k a x) ∂μ = -diffEntropy a - 1 + ∫ x, exp (f x) ∂μ := by
    simp only [k, add_sub_cancel]
    have h₁ : Integrable (fun x ↦ -negMulLog (a x)) μ := a.integrable_negMulLog.neg
    have h₂ : Integrable (fun x ↦ -negMulLog (a x) - a x) μ := h₁.sub a.integrable
    rw [integral_add h₂ hexp, integral_sub h₁ a.integrable, integral_neg, a.integral_eq_one]
    rfl
  have hg : Continuous fun q : ℝ × ℝ ↦ -negMulLog q.1 - q.1 + exp q.2 - q.2 * q.1 := by fun_prop
  have : FirstCountableTopology (Density μ) := inferInstance
  refine continuous_iff_seqContinuous.2 fun u a hu ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hun : Tendsto (fun n ↦ u (ns n)) atTop (𝓝 a) := hu.comp hns
  have hL : Tendsto (fun n ↦ (u (ns n)).toL1) atTop (𝓝 a.toL1) :=
    (continuous_toL1.tendsto a).comp hun
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_tendsto_integral_add (f := fun n x ↦ f x * u (ns (ms n)) x)
    (g := fun n ↦ k (u (ns (ms n)))) (F := fun x ↦ f x * a x) (G := k a) (fun n ↦ hi _)
    (fun n ↦ hk _) (hi a) (hk a) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [(u (ns (ms n))).nonneg] with x hx using mul_nonneg (h₀ x) hx
  · filter_upwards [(u (ns (ms n))).nonneg] with x hx
      using sub_nonneg.2 (mul_le_mul_log_sub_add_exp hx _)
  · filter_upwards [a.nonneg] with x hx using mul_nonneg (h₀ x) hx
  · filter_upwards [a.nonneg] with x hx using sub_nonneg.2 (mul_le_mul_log_sub_add_exp hx _)
  · filter_upwards [hae] with x hx using hx.const_mul _
  · filter_upwards [hae] with x hx
    exact (hg.tendsto (a x, f x)).comp (hx.prodMk_nhds tendsto_const_nhds)
  · simp only [hsum]
    exact (((continuous_diffEntropy.tendsto a).comp (hun.comp hms.tendsto_atTop)).neg.sub_const
      1).add_const _

/-! ### The example on the unit interval -/

/-- The random variable `-(log x) / 2` on the unit interval, and `0` elsewhere. -/
noncomputable def halfNegLog (x : ℝ) : ℝ := max (-log x / 2) 0

lemma integrable_exp_halfNegLog :
    Integrable (fun x ↦ exp (halfNegLog x)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have h : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [halfNegLog, max_eq_left (by linarith [log_nonpos hx.1.le hx.2]), rpow_def_of_pos hx.1]
  congr 1
  ring

/-- **The continuous classical space of the unit interval has an unbounded statistical
quantity**, the expectation of `-(log x) / 2`. -/
theorem exists_isStatisticalQuantity_not_bounded :
    ∃ F : Density (volume.restrict (Ioc (0 : ℝ) 1)) → ℝ,
      IsStatisticalQuantity F ∧ ∀ M, ∃ a, M < F a := by
  have : NeZero (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hf : Measurable halfNegLog := by unfold halfNegLog; fun_prop
  have h₀ (x : ℝ) : 0 ≤ halfNegLog x := le_max_right _ _
  refine ⟨expectation halfNegLog, isStatisticalQuantity_expectation_of_integrable_exp hf h₀
    integrable_exp_halfNegLog, fun M ↦ ?_⟩
  -- the uniform distribution on `(0, ε]` with `ε = e^(-2 (|M| + 1))`
  set ε := exp (-2 * (|M| + 1))
  have hε : 0 < ε := exp_pos _
  have hε₁ : ε ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg M])
  have hs : MeasurableSet (Ioc 0 ε) := measurableSet_Ioc
  have hv : (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 ε) = ENNReal.ofReal ε := by
    rw [Measure.restrict_apply hs, inter_eq_left.2 (Ioc_subset_Ioc_right hε₁), Real.volume_Ioc,
      sub_zero]
  have hv₀ : (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 ε) ≠ 0 := by rw [hv]; simpa using hε
  have hvT : (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc 0 ε) ≠ ∞ := by rw [hv]; simp
  set a := uniform (Ioc 0 ε) hs hv₀ hvT
  refine ⟨a, (lt_of_le_of_lt (le_abs_self M) (lt_add_one _)).trans_le ?_⟩
  have h₁ : ∫ x, (|M| + 1) * a x ∂(volume.restrict (Ioc (0 : ℝ) 1)) = |M| + 1 := by
    rw [integral_const_mul, a.integral_eq_one, mul_one]
  rw [← h₁]
  refine integral_mono_ae (a.integrable.const_mul _)
    (integrable_mul_of_integrable_exp hf h₀ integrable_exp_halfNegLog a) ?_
  filter_upwards [uniform_ae hs hv₀ hvT, a.nonneg] with x hx hxa
  by_cases hxs : x ∈ Ioc 0 ε
  · refine mul_le_mul_of_nonneg_right (le_max_of_le_left ?_) hxa
    have : log x ≤ -2 * (|M| + 1) := (log_le_iff_le_exp hxs.1).2 hxs.2
    linarith
  · have : a x = 0 := by rw [hx, indicator_of_notMem hxs]
    simp [this]

end EnsembleSpace.ContinuousClassical
