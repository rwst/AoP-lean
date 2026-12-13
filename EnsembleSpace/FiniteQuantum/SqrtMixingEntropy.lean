/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.SqrtMixingEntropy
import EnsembleSpace.FiniteQuantum.BrietHarremoes
import ForMathlib.Analysis.Matrix.LogDetGap

/-!
# The metric `√MS` for density matrices

For density matrices with the von Neumann entropy the square root of the mixing entropy is a metric
(Virosztek). The matrices need not commute, so there is no common set of outcomes to sum over. Instead,
`MS(ρ, τ)` is the integral over `t > 0` of the midpoint gap of `log det` at `ρ + t` and `τ + t`. The
square root of that gap satisfies the triangle inequality for every `t` (Sra), and Minkowski's
inequality carries this over to the integral. The proofs are in
`ForMathlib.Analysis.Matrix.LogDetGap`. The metric has the same Cauchy sequences and the same
topology as the trace distance.

## Main results

* `EnsembleSpace.FiniteQuantum.sqrt_mixingEntropy_le_add`: the triangle inequality;
* `EnsembleSpace.FiniteQuantum.sqrtMixingEntropyMetricSpace`: the metric `√MS`;
* `EnsembleSpace.FiniteQuantum.sqrtMixingEntropyMetricSpace_toUniformSpace`: it defines the same
  uniform structure as `D`.
-/

@[expose] public noncomputable section

open Matrix Real

namespace EnsembleSpace.FiniteQuantum

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {𝕜 : Type*} [RCLike 𝕜]

lemma mixingEntropy_eq_vonNeumannEntropy (ρ τ : DensityMatrix n 𝕜) :
    mixingEntropy ρ τ = ((2⁻¹ : ℝ) • (ρ.1 + τ.1)).vonNeumannEntropy -
      2⁻¹ * ρ.1.vonNeumannEntropy - 2⁻¹ * τ.1.vonNeumannEntropy := by
  rw [mixingEntropy, entropy_eq_vonNeumann, entropy_eq_vonNeumann, entropy_eq_vonNeumann, vonNeumann,
    val_mix, coe_half, coe_symm_half, ← smul_add]
  rfl

/-- The square root of the mixing entropy satisfies the triangle inequality. -/
theorem sqrt_mixingEntropy_le_add (ρ τ ω : DensityMatrix n 𝕜) :
    √(mixingEntropy ρ ω) ≤ √(mixingEntropy ρ τ) + √(mixingEntropy τ ω) := by
  simp only [mixingEntropy_eq_vonNeumannEntropy]
  exact ρ.posSemidef.sqrt_vonNeumannEntropy_gap_le_add τ.posSemidef ω.posSemidef

variable (n 𝕜) in
/-- The metric `√MS` on the density matrices. -/
@[implicit_reducible]
def sqrtMixingEntropyMetricSpace : MetricSpace (DensityMatrix n 𝕜) :=
  sqrtMixingEntropyMetric sqrt_mixingEntropy_le_add

/-- `√MS` and `D` define the same uniform structure, hence the same Cauchy sequences and the same
topology. -/
theorem sqrtMixingEntropyMetricSpace_toUniformSpace :
    (sqrtMixingEntropyMetricSpace n 𝕜).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : DensityMatrix n 𝕜 → _) inferInstance :=
  sqrtMixingEntropyMetric_toUniformSpace _ one_half_pos (log_pos one_lt_two)
    (fun a b ↦ le_of_eq_of_le (by ring) (sq_div_two_le_mixingEntropy a b))
    fun a b ↦ (mixingEntropy_le a b).trans_eq (mul_comm _ _)

end EnsembleSpace.FiniteQuantum
