/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Quantum.EntropicTopology
public import EnsembleSpace.SqrtMixingEntropy
import EnsembleSpace.FiniteQuantum.SqrtMixingEntropy
import EnsembleSpace.Quantum.BrietHarremoes
import EnsembleSpace.Quantum.FiniteCutoff

/-!
# The metric `√MS` for density operators

For the density operators of finite entropy on a separable Hilbert space of any dimension the square
root of the mixing entropy is a metric (Virosztek). For density matrices this is
`EnsembleSpace.FiniteQuantum.sqrt_mixingEntropy_le_add`. The mixing entropy of two density operators
is the limit of the mixing entropies of their cutoffs to finitely many vectors of a Hilbert basis
(`EnsembleSpace.Quantum.tendsto_mixingEntropy_cutoffMatrix`), so the triangle inequality passes to
the limit. The metric has the same Cauchy sequences and the same topology as the trace distance. In
infinite dimension this is not the topology `τ_S` of the ensemble space
(`EnsembleSpace.Quantum.lt_mixingTopology_iff`).

## Main results

* `EnsembleSpace.Quantum.sqrt_mixingEntropy_le_add`: the triangle inequality;
* `EnsembleSpace.Quantum.sqrtMixingEntropyMetricSpace`: the metric `√MS`;
* `EnsembleSpace.Quantum.sqrtMixingEntropyMetricSpace_toUniformSpace`: it defines the same uniform
  structure as `D`.
-/

@[expose] public noncomputable section

open Real

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [Nontrivial E]

/-- The square root of the mixing entropy satisfies the triangle inequality. -/
theorem sqrt_mixingEntropy_le_add (ρ τ ω : DensityOperator E) :
    √(mixingEntropy ρ ω) ≤ √(mixingEntropy ρ τ) + √(mixingEntropy τ ω) := by
  classical
  obtain ⟨w, b, ⟨i₀⟩⟩ := exists_hilbertBasis_index ρ
  exact le_of_tendsto_of_tendsto' (tendsto_mixingEntropy_cutoffMatrix b i₀ ρ ω).sqrt
    ((tendsto_mixingEntropy_cutoffMatrix b i₀ ρ τ).sqrt.add
      (tendsto_mixingEntropy_cutoffMatrix b i₀ τ ω).sqrt)
    fun _ ↦ FiniteQuantum.sqrt_mixingEntropy_le_add _ _ _

variable (E) in
/-- The metric `√MS` on the density operators of finite entropy. -/
@[implicit_reducible]
def sqrtMixingEntropyMetricSpace : MetricSpace (DensityOperator E) :=
  sqrtMixingEntropyMetric sqrt_mixingEntropy_le_add

/-- `√MS` and `D` define the same uniform structure, hence the same Cauchy sequences and the same
topology. -/
theorem sqrtMixingEntropyMetricSpace_toUniformSpace :
    (sqrtMixingEntropyMetricSpace E).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : DensityOperator E → _) inferInstance :=
  sqrtMixingEntropyMetric_toUniformSpace _ one_half_pos (log_pos one_lt_two)
    (fun a b ↦ le_of_eq_of_le (by ring) (sq_div_two_le_mixingEntropy a b))
    fun a b ↦ (mixingEntropy_le a b).trans_eq (mul_comm _ _)

end EnsembleSpace.Quantum
