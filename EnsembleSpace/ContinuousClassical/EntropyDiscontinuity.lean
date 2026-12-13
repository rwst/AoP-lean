/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.MixingDistance
public import EnsembleSpace.MixingDistanceEntropy
public import ForMathlib.MeasureTheory.Measure.DisjointSeq
import EnsembleSpace.UnboundedEntropy
import ForMathlib.MeasureTheory.Measure.PrescribedVolume

/-!
# The entropy is not continuous for the mixing distance

Theorem 18 (c) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
continuous classical space (`EnsembleSpace.ContinuousClassical.Basic`): if `L¹(μ)` is
infinite-dimensional, the topology `τ_S` of `D + |ΔS|` is strictly finer than the topology `τ_D` of
the mixing distance.

"Infinite-dimensional" is stated as: there are infinitely many disjoint sets of finite non-zero
volume (`MeasureTheory.Measure.HasDisjointSeq`). Then there are sets of arbitrarily large finite
volume or of arbitrarily small non-zero volume. The uniform distribution on a set of volume `V` has
the entropy `log V`, so the entropy is unbounded above or below, and an unbounded entropy is never
continuous for `D` (`EnsembleSpace.UnboundedEntropy`). In a phase space both cases occur, and
confinement to a finite volume leaves the second.

## Main definitions

* `EnsembleSpace.ContinuousClassical.mixingTopology`: the topology `τ_D` of the mixing distance.

## Main results

* `EnsembleSpace.ContinuousClassical.exists_le_abs_diffEntropy`: the entropy is unbounded;
* `EnsembleSpace.ContinuousClassical.exists_tendsto_mixingDistance_not_tendsto`: every density is a
  limit for `D` of densities that do not converge to it in `τ_S`;
* `EnsembleSpace.ContinuousClassical.lt_mixingTopology`: Theorem 18 (c);
* `EnsembleSpace.ContinuousClassical.hasDisjointSeq_of_isAddHaarMeasure`: the hypothesis holds for a
  Haar measure, in particular for the Liouville measure of `ℝⁿ × ℝⁿ`.
-/

@[expose] public noncomputable section

open Convexity Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- With infinitely many disjoint sets of finite non-zero volume the entropy is unbounded. -/
lemma exists_le_abs_diffEntropy (h : μ.HasDisjointSeq) (C : ℝ) :
    ∃ a : Density μ, C ≤ |diffEntropy a| := by
  rcases h.large_or_small with hl | hs
  · obtain ⟨V, hV, hC, hT⟩ := hl (ENNReal.ofReal (exp C)) ENNReal.ofReal_ne_top
    refine ⟨uniform V hV (ne_bot_of_gt hC) hT, ?_⟩
    rw [diffEntropy_uniform, measureReal_def]
    refine le_trans ?_ (le_abs_self _)
    rw [le_log_iff_exp_le (ENNReal.toReal_pos (ne_bot_of_gt hC) hT)]
    exact (ENNReal.ofReal_le_iff_le_toReal hT).1 hC.le
  · obtain ⟨V, hV, h₀, hC⟩ := hs (ENNReal.ofReal (exp (-C))) (by simp [exp_pos])
    have hT : μ V ≠ ∞ := ne_top_of_lt hC
    refine ⟨uniform V hV h₀ hT, ?_⟩
    rw [diffEntropy_uniform, measureReal_def]
    refine le_trans ?_ (neg_le_abs _)
    rw [le_neg, log_le_iff_le_exp (ENNReal.toReal_pos h₀ hT)]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hC.le

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- Every density is a limit for the mixing distance of densities that do not converge to it in
`τ_S`. -/
theorem exists_tendsto_mixingDistance_not_tendsto (h : μ.HasDisjointSeq) (a : Density μ) :
    ∃ u : ℕ → Density μ, Tendsto (fun n ↦ mixingDistance (u n) a) atTop (𝓝 0) ∧
      ¬ Tendsto u atTop (𝓝 a) := by
  obtain ⟨u, h₁, h₂⟩ :=
    exists_tendsto_mixingDistance_not_tendsto_entropy (exists_le_abs_diffEntropy h) a
  exact ⟨u, h₁, fun hu ↦ h₂ ((continuous_entropy.tendsto a).comp hu)⟩

open MixingMetric

variable (μ) in
/-- The topology `τ_D` of the mixing distance. -/
abbrev mixingTopology : TopologicalSpace (Density μ) :=
  .induced toMixingMetric inferInstance

/-- Convergence in `τ_D` is convergence of the mixing distance. -/
lemma tendsto_mixingTopology_iff {ι : Type*} {l : Filter ι} {u : ι → Density μ} {a : Density μ} :
    Tendsto u l (@nhds _ (mixingTopology μ) a) ↔
      Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_iff_dist_tendsto_zero]
  rfl

/-- **Theorem 18 (c)** of the note, continuous classical case: if there are infinitely many disjoint
sets of finite non-zero volume, the topology `τ_S` of `D + |ΔS|` is strictly finer than the topology
`τ_D` of the mixing distance. -/
theorem lt_mixingTopology (h : μ.HasDisjointSeq) :
    (inferInstance : TopologicalSpace (Density μ)) < mixingTopology μ := by
  refine LE.le.lt_of_not_ge (continuous_iff_le_induced.1 <| continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_dist_tendsto_zero.2 (tendsto_iff.1 tendsto_id).1) fun hle ↦ ?_
  obtain ⟨a⟩ := (EnsembleSpace.nonempty : Nonempty (Density μ))
  obtain ⟨u, h₁, h₂⟩ := exists_tendsto_mixingDistance_not_tendsto h a
  exact h₂ ((tendsto_mixingTopology_iff.2 h₁).mono_right (nhds_mono hle))

omit [SigmaFinite μ] [NeZero μ] [IsSeparable μ] in
/-- A Haar measure on a real vector space of finite non-zero dimension has infinitely many disjoint
sets of finite non-zero volume. -/
lemma hasDisjointSeq_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : μ.HasDisjointSeq := by
  obtain ⟨s, hd, hm, hv⟩ := μ.exists_pairwise_disjoint_measure_eq fun _ ↦ 1
  exact ⟨s, hd, fun n ↦ ⟨hm n, by simp [hv], by simp [hv]⟩⟩

end EnsembleSpace.ContinuousClassical
