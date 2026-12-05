/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Basic

/-!
# Strong derivatives after a compact operator

If `t ↦ T t x` is differentiable for every `x` (a strong derivative), then `t ↦ T t ∘ K` is
differentiable in operator norm for every compact `K`. Along a sequence the difference quotients
are bounded by Banach–Steinhaus, and bounded strongly convergent operators converge uniformly on
the compact closure of the image of the unit ball under `K`
(`ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator`).

## Main results

* `ContinuousLinearMap.tendsto_comp_of_isCompactOperator`: strong convergence along a countably
  generated filter becomes norm convergence after a compact operator.
* `ContinuousLinearMap.hasDerivAt_comp_of_isCompactOperator`: the same for derivatives.
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Strong convergence after a compact operator, along a countably generated filter.** If
`A i → A` strongly and `K` is compact, then `A i ∘ K → A ∘ K` in operator norm. Along a sequence
the `A i` are bounded by Banach–Steinhaus. -/
theorem tendsto_comp_of_isCompactOperator {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G} (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)))
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ A i ∘L K) l (𝓝 (A₀ ∘L K)) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hseq : ∀ x, Tendsto (fun n ↦ (A (u n) - A₀) x) atTop (𝓝 0) := fun x => by
    simpa using ((hlim x).comp hu).sub_const (A₀ x)
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖A (u n) - A₀‖ ≤ C := banach_steinhaus fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hseq x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have h := tendsto_comp_zero_of_isCompactOperator hC hseq K hK
  have h2 := h.add_const (A₀ ∘L K)
  simp only [sub_comp, sub_add_cancel, zero_add] at h2
  exact h2

omit [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] in
/-- **Strong derivative after a compact operator.** If `t ↦ T t x` has derivative `A x` at `t₀`
for every `x` and `K` is compact, then `t ↦ T t ∘ K` has derivative `A ∘ K` in operator norm. -/
theorem hasDerivAt_comp_of_isCompactOperator [NormedSpace ℂ E] [NormedSpace ℂ F]
    [NormedSpace ℂ G] {T : ℝ → F →L[ℂ] G} {A : F →L[ℂ] G} {t₀ : ℝ}
    (h : ∀ x, HasDerivAt (fun t ↦ T t x) (A x) t₀) {K : E →L[ℂ] F} (hK : IsCompactOperator K) :
    HasDerivAt (fun t ↦ T t ∘L K) (A ∘L K) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let D : ℝ → F →L[ℂ] G := fun s ↦ s⁻¹ • (T (t₀ + s) - T t₀)
  have hD : ∀ x, Tendsto (fun s ↦ D s x) (𝓝[≠] 0) (𝓝 (A x)) := fun x => by
    simpa [D] using hasDerivAt_iff_tendsto_slope_zero.mp (h x)
  have := tendsto_comp_of_isCompactOperator hD hK
  refine this.congr fun s => ?_
  simp only [D, smul_comp, sub_comp]

end ContinuousLinearMap
