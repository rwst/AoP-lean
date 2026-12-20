/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# A closed operator followed by an operator that is bounded below

If `T : E → F` is a closed partially defined operator and `R : F → G` is a bounded operator with
`‖y‖ ≤ K ‖R y‖`, then `R ∘ T` is closed. For example `R = √P` for a bounded operator `P ≥ c > 0`.

## Main results

* `LinearPMap.IsClosed.compPMap`.
-/

open Filter Topology
open scoped NNReal

public section

namespace LinearPMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **`R ∘ T` is closed** if `T` is closed and `R` is bounded and bounded below. -/
theorem IsClosed.compPMap [CompleteSpace F] {T : E →ₗ.[𝕜] F} (hT : T.IsClosed) (R : F →L[𝕜] G)
    {K : ℝ≥0} (hR : AntilipschitzWith K R) : ((R : F →ₗ[𝕜] G).compPMap T).IsClosed := by
  set S := (R : F →ₗ[𝕜] G).compPMap T
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y hy using fun n => S.mem_graph_iff.1 (hu n)
  have h1 : Tendsto (fun n => (y n : E)) atTop (𝓝 p.1) := by
    simp_rw [fun n => (hy n).1]
    exact (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => R (T (y n))) atTop (𝓝 p.2) := by
    have h := (continuous_snd.tendsto p).comp hlim
    refine h.congr fun n => ?_
    exact (hy n).2.symm
  -- the limit is `R z`, and `T yₙ → z` because `R` is bounded below
  obtain ⟨z, hz⟩ : p.2 ∈ Set.range R :=
    (hR.isClosed_range R.uniformContinuous).mem_of_tendsto h2 (.of_forall fun n => ⟨_, rfl⟩)
  have h3 : Tendsto (fun n => T (y n)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h4 : Tendsto (fun n => (K : ℝ) * dist (R (T (y n))) (R z)) atTop (𝓝 0) := by
      have h5 := (tendsto_iff_dist_tendsto_zero.1 (hz ▸ h2)).const_mul (K : ℝ)
      rwa [mul_zero] at h5
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hR.le_mul_dist _ _) h4
  have h5 : (p.1, z) ∈ T.graph :=
    (show _root_.IsClosed (T.graph : Set (E × F)) from hT).mem_of_tendsto (h1.prodMk_nhds h3)
      (.of_forall fun n => T.mem_graph_iff.2 ⟨y n, rfl, rfl⟩)
  obtain ⟨w, hw1, hw2⟩ := T.mem_graph_iff.1 h5
  refine S.mem_graph_iff.2 ⟨w, hw1, ?_⟩
  change R (T w) = p.2
  rw [hw2, hz]

end LinearPMap
