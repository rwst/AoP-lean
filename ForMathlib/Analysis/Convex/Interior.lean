/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Convex absorbing sets in finite dimension

In a finite-dimensional normed space, a convex set that contains a positive multiple of every vector
is a neighborhood of zero.
-/

public section

open Set Topology

/-- In a finite-dimensional normed space, a convex set that contains a positive multiple of every
vector is a neighborhood of zero. -/
theorem Convex.mem_nhds_zero_of_forall_exists_smul_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : Convex ℝ s)
    (h : ∀ v : E, ∃ r : ℝ, 0 < r ∧ r • v ∈ s) : s ∈ 𝓝 0 := by
  have h0 : (0 : E) ∈ s := by
    obtain ⟨r, -, hr⟩ := h 0
    rwa [smul_zero] at hr
  have hspan : affineSpan ℝ s = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0, h0⟩,
      vectorSpan_eq_span_vsub_set_right ℝ h0]
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨r, hr, hv⟩ := h v
    rw [← inv_smul_smul₀ hr.ne' v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r • v, hv, by simp⟩)
  obtain ⟨y, hy⟩ := hs.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨r, hr, hy'⟩ := h (-y)
  rw [← mem_interior_iff_mem_nhds]
  refine hs.openSegment_interior_self_subset_interior hy hy'
    ⟨r / (1 + r), 1 / (1 + r), by positivity, by positivity, by field_simp; ring, ?_⟩
  module
