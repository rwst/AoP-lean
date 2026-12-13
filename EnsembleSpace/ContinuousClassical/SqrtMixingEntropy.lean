/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.SqrtMixingEntropy
import EnsembleSpace.ContinuousClassical.BrietHarremoes
import ForMathlib.Analysis.SpecialFunctions.Log.LogGap
import ForMathlib.InformationTheory.JensenShannon
import ForMathlib.MeasureTheory.Integral.Minkowski

/-!
# The metric `√MS` in the continuous classical space

For probability densities of finite entropy the square root of the mixing entropy is a metric. `MS` is
the integral over the points `x` of the midpoint gap of `η(y) = -y log y` at the values of the two
densities. The square root of the gap satisfies the triangle inequality at every point
(`Real.sqrt_negMulLogGap_le_add`), and Minkowski's inequality carries this over to the integral. The
metric has the same Cauchy sequences and the same topology as the mixing distance.

## Main results

* `EnsembleSpace.ContinuousClassical.sqrt_mixingEntropy_le_add`: the triangle inequality;
* `EnsembleSpace.ContinuousClassical.sqrtMixingEntropyMetricSpace`: the metric `√MS`;
* `EnsembleSpace.ContinuousClassical.sqrtMixingEntropyMetricSpace_toUniformSpace`: it defines the
  same uniform structure as `D`.
-/

@[expose] public noncomputable section

open MeasureTheory Real

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- The square root of the mixing entropy satisfies the triangle inequality. -/
theorem sqrt_mixingEntropy_le_add (a b c : Density μ) :
    √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c) := by
  have h (a b : Density μ) : 0 ≤ᵐ[μ] fun x ↦ negMulLogGap (a x) (b x) := by
    filter_upwards [a.nonneg, b.nonneg] with x h₁ h₂ using negMulLogGap_nonneg h₁ h₂
  simp only [mixingEntropy_eq_integral]
  refine sqrt_integral_le_add (integrable_negMulLogGap a.integrable b.integrable a.nonneg b.nonneg)
    (integrable_negMulLogGap b.integrable c.integrable b.nonneg c.nonneg) (h a b) (h b c) ?_
  filter_upwards [a.nonneg, b.nonneg, c.nonneg] with x h₁ h₂ h₃
  exact sqrt_negMulLogGap_le_add h₁ h₂ h₃

variable (μ) in
/-- The metric `√MS` on the probability densities of finite entropy. -/
@[implicit_reducible]
def sqrtMixingEntropyMetricSpace : MetricSpace (Density μ) :=
  sqrtMixingEntropyMetric sqrt_mixingEntropy_le_add

/-- `√MS` and `D` define the same uniform structure, hence the same Cauchy sequences and the same
topology. -/
theorem sqrtMixingEntropyMetricSpace_toUniformSpace :
    (sqrtMixingEntropyMetricSpace μ).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : Density μ → _) inferInstance :=
  sqrtMixingEntropyMetric_toUniformSpace _ one_half_pos (log_pos one_lt_two)
    (fun a b ↦ le_of_eq_of_le (by ring) (sq_div_two_le_mixingEntropy a b))
    fun a b ↦ (mixingEntropy_le a b).trans_eq (mul_comm _ _)

end EnsembleSpace.ContinuousClassical
