/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.MixingDistanceEntropy
import EnsembleSpace.FiniteQuantum.BrietHarremoes
import EnsembleSpace.FiniteQuantum.MixingDistance
import EnsembleSpace.FiniteQuantum.MixtureComplete
import EnsembleSpace.MixingDistanceContinuity

/-!
# The coarsest admissible topology of the finite quantum space

Theorem 18 (b) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case in finite dimension: every topology on the density matrices that satisfies the axioms of
ensemble, mixture and entropy, with the von Neumann entropy, contains the topology `τ_S` of the
metric `D + |ΔS|`.

In finite dimension `τ_S` is the topology of the matrix entries, the one of the instance
`EnsembleSpace.FiniteQuantum.instEnsembleSpace`, and also the topology of the mixing distance `D`
alone. The density matrices form a compact space on which `D` is continuous, and a compact topology
has no strictly coarser Hausdorff topology. So the distinction between `τ_S` and `τ_D`, Theorem
18 (c), appears only in infinite dimension.

The proof of (b) is the one of the note. The mixing entropy is continuous for every topology that
satisfies the axioms, so `ρ → τ` gives `MS(ρ, τ) → 0`, and then `D(ρ, τ) → 0` by the lower bound of
Proposition 17 (`EnsembleSpace.FiniteQuantum.le_mixingEntropy`).

## Main definitions

* `EnsembleSpace.FiniteQuantum.entropicMetricSpace`: the metric `D + |ΔS|`.

## Main results

* `EnsembleSpace.FiniteQuantum.isHomeomorph_toMixingMetric`,
  `EnsembleSpace.FiniteQuantum.tendsto_iff`: the topology of the matrix entries is the topology of
  `D`;
* `EnsembleSpace.FiniteQuantum.entropicMetricSpace_toTopologicalSpace`: it is also `τ_S`;
* `EnsembleSpace.FiniteQuantum.continuous_of_entropy_eq`: a map from any ensemble space into the
  density matrices that respects mixtures and the entropy is continuous;
* `EnsembleSpace.FiniteQuantum.le_of_ensembleSpace`: Theorem 18 (b).
-/

@[expose] public noncomputable section

open Convexity Filter Topology unitInterval

namespace EnsembleSpace.FiniteQuantum

open MixingMetric

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] [DecidableEq n] [Nonempty n]

/-! ### The topology of the matrix entries is `τ_D` and `τ_S` -/

/-- The topology of the matrix entries is the topology of the mixing distance. -/
theorem isHomeomorph_toMixingMetric :
    IsHomeomorph (toMixingMetric : DensityMatrix n 𝕜 → MixingMetric (DensityMatrix n 𝕜)) :=
  EnsembleSpace.isHomeomorph_toMixingMetric
    (continuous_mixingDistance_iff.1 continuous_mixingDistance)

/-- Density matrices converge entry by entry if and only if their mixing distance from the limit
tends to zero. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → DensityMatrix n 𝕜} {ρ : DensityMatrix n 𝕜} :
    Tendsto u l (𝓝 ρ) ↔ Tendsto (fun k ↦ mixingDistance (u k) ρ) l (𝓝 0) := by
  rw [isHomeomorph_toMixingMetric.isInducing.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_def, dist_toMixingMetric]

variable (n 𝕜) in
/-- The metric `D(ρ, τ) + |S(ρ) - S(τ)|`. -/
@[implicit_reducible]
def entropicMetricSpace : MetricSpace (DensityMatrix n 𝕜) where
  dist ρ τ := mixingDistance ρ τ + |vonNeumann ρ - vonNeumann τ|
  dist_self ρ := by simp
  dist_comm ρ τ := by rw [mixingDistance_comm, abs_sub_comm]
  dist_triangle ρ τ ω := by
    linarith [mixingDistance_triangle ρ τ ω,
      abs_sub_le (vonNeumann ρ) (vonNeumann τ) (vonNeumann ω)]
  eq_of_dist_eq_zero {ρ τ} h := eq_of_mixingDistance_eq_zero
    ((add_eq_zero_iff_of_nonneg (mixingDistance_nonneg ρ τ) (abs_nonneg _)).1 h).1

variable (n 𝕜) in
/-- In finite dimension `τ_S`, the topology of the metric `D + |ΔS|`, is the topology of the matrix
entries. -/
theorem entropicMetricSpace_toTopologicalSpace :
    (entropicMetricSpace n 𝕜).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (DensityMatrix n 𝕜)) := by
  refine TopologicalSpace.ext_nhds fun ρ ↦ ?_
  have h₁ : @nhds _ (entropicMetricSpace n 𝕜).toUniformSpace.toTopologicalSpace ρ =
      comap (fun τ ↦ mixingDistance τ ρ + |vonNeumann τ - vonNeumann ρ|) (𝓝 0) := by
    let := entropicMetricSpace n 𝕜
    exact (nhds_comap_dist ρ).symm
  rw [h₁]
  refine le_antisymm ?_ (Tendsto.le_comap ?_)
  · exact tendsto_iff.2 <| squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun _ ↦ le_add_of_nonneg_right (abs_nonneg _)) tendsto_comap
  · have h := (tendsto_iff.1 (tendsto_id (x := 𝓝 ρ))).add
      ((continuous_vonNeumann.tendsto ρ).sub_const (vonNeumann ρ)).abs
    simpa using h

/-! ### Theorem 18 (b) -/

/-- A map from any ensemble space into the density matrices that respects mixtures and the entropy
is continuous. -/
theorem continuous_of_entropy_eq {Y : Type*} [ConvexSpace ℝ Y] [TopologicalSpace Y]
    [EnsembleSpace Y] {f : Y → DensityMatrix n 𝕜}
    (hf : ∀ (p : I) (a b : Y), f (mix p a b) = mix p (f a) (f b))
    (hS : ∀ a, vonNeumann (f a) = entropy a) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff.2 ?_
  rw [← tendsto_mixingEntropy_iff]
  refine (tendsto_mixingEntropy tendsto_id).congr fun b ↦ ?_
  simp only [mixingEntropy, entropy_eq_vonNeumann, ← hf, hS, id]

/-- **Theorem 18 (b)**, quantum case in finite dimension: every topology on the density matrices
that satisfies the axioms with the von Neumann entropy contains the topology of the matrix entries,
which is `τ_S` (`entropicMetricSpace_toTopologicalSpace`). -/
theorem le_of_ensembleSpace (t : TopologicalSpace (DensityMatrix n 𝕜))
    (E : @EnsembleSpace (DensityMatrix n 𝕜) _ t) (hE : ∀ ρ, E.entropy ρ = vonNeumann ρ) :
    t ≤ instTopologicalSpaceSubtype := by
  rw [← continuous_id_iff_le]
  exact @continuous_of_entropy_eq n 𝕜 _ _ _ _ (DensityMatrix n 𝕜) _ t E id (fun _ _ _ ↦ rfl)
    fun ρ ↦ (hE ρ).symm

end EnsembleSpace.FiniteQuantum
