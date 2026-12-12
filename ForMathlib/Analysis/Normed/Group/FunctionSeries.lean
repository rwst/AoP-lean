/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Continuity of series with coefficients tending to zero

`continuous_tsum` requires a summable bound of the terms. For a series `∑ᵢ fᵢ(x) • bᵢ` it is enough
that `∑ᵢ ‖fᵢ(x)‖` is bounded uniformly in `x` and that `bᵢ → 0`: outside a finite set of indices the
terms sum to at most `C δ` for every `x`, so the series is a uniform limit of finite sums. This is
the continuity of the pairing of a bounded subset of `ℓ¹`, with the topology of the coordinates, and
`c₀`.

## Main statements

* `continuous_tsum_smul_of_tendsto_zero`
-/

public section

open Filter Topology

variable {ι X 𝕜 E : Type*} [TopologicalSpace X] [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E]

/-- If the `fᵢ` are continuous, `∑ᵢ ‖fᵢ(x)‖ ≤ C` for all `x`, and `bᵢ → 0`, then
`x ↦ ∑ᵢ fᵢ(x) • bᵢ` is continuous. -/
theorem continuous_tsum_smul_of_tendsto_zero {f : ι → X → 𝕜} {b : ι → E} {C : ℝ}
    (hf : ∀ i, Continuous (f i)) (hC : ∀ (s : Finset ι) (x : X), ∑ i ∈ s, ‖f i x‖ ≤ C)
    (hb : Tendsto b cofinite (𝓝 0)) : Continuous fun x ↦ ∑' i, f i x • b i := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact continuous_iff_continuousAt.2 isEmptyElim
  have hC₀ : 0 ≤ C := by simpa using hC ∅ x₀
  have hfs (x : X) : Summable fun i ↦ ‖f i x‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ hC s x
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  set δ : ℝ := ε / (C + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hfin : {i | ¬ ‖b i‖ < δ}.Finite := by
    simpa using (Metric.tendsto_nhds.1 hb δ hδ)
  -- outside `s` the terms are at most `δ ‖fᵢ(x)‖`
  set s := hfin.toFinset
  have hs (i : ι) (hi : i ∉ s) : ‖b i‖ ≤ δ := by
    by_contra h
    exact hi (hfin.mem_toFinset.2 fun h' ↦ h h'.le)
  have hle (x : X) (i : ι) : ‖(if i ∈ s then 0 else f i x • b i : E)‖ ≤ ‖f i x‖ * δ := by
    split_ifs with hi
    · simpa using mul_nonneg (norm_nonneg _) hδ.le
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hs i hi) (norm_nonneg _)
  refine ⟨fun x ↦ ∑ i ∈ s, f i x • b i, continuous_finsetSum _ fun i _ ↦ (hf i).smul
    continuous_const, fun x ↦ hu ?_⟩
  have h₁ : Summable fun i ↦ if i ∈ s then 0 else f i x • b i :=
    .of_norm_bounded ((hfs x).mul_right δ) (hle x)
  have h₂ : HasSum (fun i ↦ if i ∈ s then f i x • b i else 0) (∑ i ∈ s, f i x • b i) := by
    rw [← Finset.sum_congr rfl fun i hi ↦ ite_eq_left (e := (0 : E)) hi]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
  have h₃ : ∑' i, f i x • b i =
      ∑ i ∈ s, f i x • b i + ∑' i, if i ∈ s then 0 else f i x • b i := by
    refine ((h₂.add h₁.hasSum).congr_fun fun i ↦ ?_).tsum_eq
    split_ifs <;> simp
  rw [h₃, dist_eq_norm, add_sub_cancel_left]
  calc _ ≤ ∑' i, ‖f i x‖ * δ := tsum_of_norm_bounded ((hfs x).mul_right δ).hasSum (hle x)
    _ ≤ C * δ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right ((hfs x).tsum_le_of_sum_le fun s ↦ hC s x) hδ.le
    _ < ε := by
      rw [hδ_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
