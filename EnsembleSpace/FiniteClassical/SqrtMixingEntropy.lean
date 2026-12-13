/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.SqrtMixingEntropy
import EnsembleSpace.FiniteClassical.BrietHarremoes
import ForMathlib.Analysis.SpecialFunctions.Log.LogGap
import ForMathlib.MeasureTheory.Integral.Minkowski

/-!
# The metric `√MS` for finitely many outcomes

For the distributions on a finite set with the Shannon entropy, the square root of the mixing entropy
is a metric (Endres and Schindelin), with the same Cauchy sequences and the same topology as the
mixing distance. The case of countably many outcomes is in
`EnsembleSpace.DiscreteClassical.SqrtMixingEntropy`.

## Main results

* `EnsembleSpace.FiniteClassical.sqrt_mixingEntropy_le_add`: the triangle inequality;
* `EnsembleSpace.FiniteClassical.sqrtMixingEntropyMetricSpace`: the metric `√MS`;
* `EnsembleSpace.FiniteClassical.sqrtMixingEntropyMetricSpace_toUniformSpace`: it defines the same
  uniform structure as `D`.
-/

@[expose] public noncomputable section

open Convexity Real

namespace EnsembleSpace.FiniteClassical

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The square root of the mixing entropy satisfies the triangle inequality. -/
theorem sqrt_mixingEntropy_le_add (a b c : StdSimplex ℝ α) :
    √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c) := by
  simp only [mixingEntropy_eq_sum, ← tsum_fintype (L := .unconditional α)]
  exact sqrt_tsum_le_add .of_finite .of_finite
    (fun i ↦ negMulLogGap_nonneg (a.weights_nonneg i) (b.weights_nonneg i))
    (fun i ↦ negMulLogGap_nonneg (b.weights_nonneg i) (c.weights_nonneg i))
    fun i ↦ sqrt_negMulLogGap_le_add (a.weights_nonneg i) (b.weights_nonneg i) (c.weights_nonneg i)

variable (α) in
/-- The metric `√MS` on the distributions on a finite set. -/
@[implicit_reducible]
def sqrtMixingEntropyMetricSpace : MetricSpace (StdSimplex ℝ α) :=
  sqrtMixingEntropyMetric sqrt_mixingEntropy_le_add

/-- `√MS` and `D` define the same uniform structure, hence the same Cauchy sequences and the same
topology. -/
theorem sqrtMixingEntropyMetricSpace_toUniformSpace :
    (sqrtMixingEntropyMetricSpace α).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : StdSimplex ℝ α → _) inferInstance :=
  sqrtMixingEntropyMetric_toUniformSpace _ one_half_pos (log_pos one_lt_two)
    (fun a b ↦ le_of_eq_of_le (by ring) (sq_div_two_le_mixingEntropy a b))
    fun a b ↦ (mixingEntropy_le a b).trans_eq (mul_comm _ _)

end EnsembleSpace.FiniteClassical
