/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.MixingDistance
public import EnsembleSpace.SqrtMixingEntropy
import EnsembleSpace.DiscreteClassical.BrietHarremoes
import ForMathlib.Analysis.SpecialFunctions.Log.LogGap
import ForMathlib.MeasureTheory.Integral.Minkowski

/-!
# The metric `√MS` for countably many outcomes

In the discrete classical spaces the square root of the mixing entropy is a metric. `MS(a, b)` is the
weighted sum `∑ᵢ wᵢ gap(aᵢ, bᵢ)` of the midpoint gaps of `η(x) = -x log x`. The square root of each
term satisfies the triangle inequality (`Real.sqrt_negMulLogGap_le_add`), and Minkowski's inequality
carries this over to the sum. For the Shannon entropy this is the theorem of Endres and Schindelin.

The triangle inequality holds for all weights. If the weights are bounded below, as for the Shannon
entropy, `√MS` and `D` have the same Cauchy sequences and the same topology. In general they do not
(`EnsembleSpace.DiscreteClassical.Pinsker`): in Example 23 of the note the point distributions form a
Cauchy sequence for the metric `√MS`.

## Main results

* `EnsembleSpace.DiscreteClassical.sqrt_mixingEntropy_le_add`: the triangle inequality;
* `EnsembleSpace.DiscreteClassical.sqrtMixingEntropyMetricSpace`: the metric `√MS`;
* `EnsembleSpace.DiscreteClassical.sqrtMixingEntropyMetricSpace_toUniformSpace`: it defines the same
  uniform structure as `D` if the weights are bounded below.
-/

@[expose] public noncomputable section

open Real Set

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1} [Countable α] [Nonempty α]

/-- The square root of the mixing entropy satisfies the triangle inequality. -/
theorem sqrt_mixingEntropy_le_add (a b c : Distribution w) :
    √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c) := by
  rw [← (hasSum_mixingEntropy a c).tsum_eq, ← (hasSum_mixingEntropy a b).tsum_eq,
    ← (hasSum_mixingEntropy b c).tsum_eq]
  refine sqrt_tsum_le_add (hasSum_mixingEntropy a b).summable (hasSum_mixingEntropy b c).summable
    (fun i ↦ mul_nonneg (w i).2.1.le (negMulLogGap_nonneg (a.nonneg i) (b.nonneg i)))
    (fun i ↦ mul_nonneg (w i).2.1.le (negMulLogGap_nonneg (b.nonneg i) (c.nonneg i))) fun i ↦ ?_
  simp only [sqrt_mul (w i).2.1.le, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (sqrt_negMulLogGap_le_add (a.nonneg i) (b.nonneg i) (c.nonneg i)) (sqrt_nonneg _)

variable (w) in
/-- The metric `√MS` on the distributions of finite entropy. -/
@[implicit_reducible]
def sqrtMixingEntropyMetricSpace : MetricSpace (Distribution w) :=
  sqrtMixingEntropyMetric sqrt_mixingEntropy_le_add

/-- If the weights are bounded below, `√MS` and `D` define the same uniform structure, hence the same
Cauchy sequences and the same topology. -/
theorem sqrtMixingEntropyMetricSpace_toUniformSpace {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    (sqrtMixingEntropyMetricSpace w).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : Distribution w → _) inferInstance := by
  refine sqrtMixingEntropyMetric_toUniformSpace _ (half_pos hc) (log_pos one_lt_two) (fun a b ↦ ?_)
    fun a b ↦ (mixingEntropy_le a b).trans_eq (mul_comm _ _)
  refine le_trans ?_ (mul_le_mixingEntropy hc.le hw a b)
  have := sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg a b], mixingDistance_le_one a b⟩
  calc c / 2 * mixingDistance a b ^ 2 = c * (mixingDistance a b ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le

end EnsembleSpace.DiscreteClassical
