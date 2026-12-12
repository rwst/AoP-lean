/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Countable convex combinations in closed convex sets

A closed convex set in a real topological vector space contains the countable convex
combinations `∑' i, w i • z i` of its points, whenever the series converges.

## Main results

* `Convex.tsum_mem`: a closed convex set contains the convergent countable convex combinations
  of its points.
-/

@[expose] public section

open Filter Topology Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- A closed convex set contains the convergent countable convex combinations of its points. -/
theorem Convex.tsum_mem (hs : Convex ℝ s) (hsc : IsClosed s) {w : ℕ → ℝ} {z : ℕ → E}
    (h₀ : ∀ i, 0 ≤ w i) (h₁ : HasSum w 1) (hz : ∀ i, z i ∈ s)
    (hwz : Summable fun i ↦ w i • z i) : ∑' i, w i • z i ∈ s := by
  classical
  -- the finite convex combinations `(1 - Σ_{i<n} wᵢ) z₀ + Σ_{i<n} wᵢ zᵢ`
  set T : ℕ → E := fun n ↦ (1 - ∑ i ∈ range n, w i) • z 0 + ∑ i ∈ range n, w i • z i
  have hT : ∀ n, T n ∈ s := fun n ↦ by
    have hle : ∑ i ∈ range n, w i ≤ 1 := sum_le_hasSum _ (fun i _ ↦ h₀ i) h₁
    have := hs.sum_mem (t := insertNone (range n))
      (w := fun o ↦ o.elim (1 - ∑ i ∈ range n, w i) w) (z := fun o ↦ o.elim (z 0) z)
      (by rintro (_ | i) _ <;> simp [h₀, hle]) (by simp [sum_insertNone])
      (by rintro (_ | i) _ <;> simp [hz])
    simpa [sum_insertNone, T] using this
  have hlim : Tendsto T atTop (𝓝 ((1 - 1 : ℝ) • z 0 + ∑' i, w i • z i)) :=
    ((tendsto_const_nhds.sub h₁.tendsto_sum_nat).smul_const _).add
      hwz.hasSum.tendsto_sum_nat
  rw [sub_self, zero_smul, zero_add] at hlim
  exact hsc.mem_of_tendsto hlim (Eventually.of_forall hT)
