/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistanceEntropy

/-!
# The square root of the mixing entropy as a metric

The note on ensemble space completeness (`book-problems/ES4/ES4.tex`) says after Proposition 17 that
in the standard cases `√MS` is itself a metric, with the same Cauchy sequences and the same topology
as the mixing distance `D`. The axioms give `MS(a, a) = 0`, symmetry, and `a = b` if `MS(a, b) = 0`.
The triangle inequality is not a consequence of the axioms that is known to us. It is proved for the
models one by one, in the files `SqrtMixingEntropy` of the directories `FiniteClassical`,
`DiscreteClassical`, `ContinuousClassical` and `FiniteQuantum`.

This file contains the part that is common to all models. The bounds `c D² ≤ MS ≤ C D` of
Proposition 17 imply that `√MS` and `D` define the same uniform structure, hence the same Cauchy
sequences and the same topology.

## Main definitions

* `EnsembleSpace.sqrtMixingEntropyMetric`: the metric `√MS`, if it satisfies the triangle
  inequality.

## Main results

* `EnsembleSpace.sqrtMixingEntropyMetric_toUniformSpace`: it defines the uniform structure of the
  mixing distance if `c D² ≤ MS ≤ C D`.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- The square root of the mixing entropy as a metric, if it satisfies the triangle inequality. It is
not an instance: its topology need not be the one of the ensemble space. -/
@[implicit_reducible]
def sqrtMixingEntropyMetric
    (h : ∀ a b c : X, √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c)) :
    MetricSpace X where
  dist a b := √(mixingEntropy a b)
  dist_self a := by rw [mixingEntropy_self, sqrt_zero]
  dist_comm a b := by rw [mixingEntropy_comm]
  dist_triangle := h
  eq_of_dist_eq_zero {a b} h₀ :=
    mixingEntropy_eq_zero_iff.1 ((sqrt_eq_zero (mixingEntropy_nonneg a b)).1 h₀)

lemma dist_sqrtMixingEntropyMetric
    (h : ∀ a b c : X, √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c))
    (a b : X) : (sqrtMixingEntropyMetric h).dist a b = √(mixingEntropy a b) := rfl

/-- If `c D² ≤ MS ≤ C D`, the metrics `√MS` and `D` define the same uniform structure. So they have
the same Cauchy sequences and the same topology. -/
theorem sqrtMixingEntropyMetric_toUniformSpace
    (h : ∀ a b c : X, √(mixingEntropy a c) ≤ √(mixingEntropy a b) + √(mixingEntropy b c))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ a b : X, c * mixingDistance a b ^ 2 ≤ mixingEntropy a b)
    (hhi : ∀ a b : X, mixingEntropy a b ≤ C * mixingDistance a b) :
    (sqrtMixingEntropyMetric h).toUniformSpace =
      .comap (MixingMetric.toMixingMetric : X → MixingMetric X) inferInstance := by
  refine UniformSpace.ext (((sqrtMixingEntropyMetric h).toPseudoMetricSpace.uniformity_dist).trans
    (Eq.trans ?_ (congrArg (Filter.comap _) Metric.uniformity_basis_dist.eq_biInf).symm))
  simp only [comap_iInf, comap_principal]
  refine le_antisymm (le_iInf₂ fun ε hε ↦ ?_) (le_iInf₂ fun ε hε ↦ ?_)
  · -- `√MS < √c ε` implies `D < ε`
    refine iInf₂_le_of_le (√c * ε) (by positivity) (principal_mono.2 fun q hq ↦ ?_)
    have h₁ : √(mixingEntropy q.1 q.2) < √c * ε := hq
    have h₂ : √c * mixingDistance q.1 q.2 ≤ √(mixingEntropy q.1 q.2) := by
      rw [← sqrt_sq (mixingDistance_nonneg q.1 q.2), ← sqrt_mul hc.le]
      exact sqrt_le_sqrt (hlo _ _)
    exact lt_of_mul_lt_mul_left (h₂.trans_lt h₁) (sqrt_nonneg c)
  · -- `D < ε² / C` implies `√MS < ε`
    refine iInf₂_le_of_le (ε ^ 2 / C) (by positivity) (principal_mono.2 fun q hq ↦ ?_)
    have h₁ : mixingDistance q.1 q.2 < ε ^ 2 / C := hq
    refine (sqrt_lt' hε).2 ((hhi _ _).trans_lt ?_)
    rwa [lt_div_iff₀' hC] at h₁

end EnsembleSpace
