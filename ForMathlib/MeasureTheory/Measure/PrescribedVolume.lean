/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Disjoint sets of prescribed volumes

In a real normed space of finite non-zero dimension with an additive Haar measure `μ`, there are
pairwise disjoint measurable sets with any given finite volumes `v 0, v 1, …`: the shells
`closedBall 0 (R (k + 1)) \ closedBall 0 (R k)`, where the ball of radius `R k` has the volume
`v 0 + … + v (k - 1)`.

## Main statements

* `MeasureTheory.Measure.exists_measure_closedBall_eq`: balls have every finite volume;
* `MeasureTheory.Measure.exists_pairwise_disjoint_measure_eq`: disjoint sets of given volumes.
-/

public section

open Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Every finite volume is the volume of a closed ball. -/
theorem exists_measure_closedBall_eq (v : ℝ≥0) : ∃ r : ℝ, 0 ≤ r ∧ μ (closedBall 0 r) = v := by
  have h₀ : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have hT : μ (closedBall 0 1) ≠ ∞ := measure_closedBall_lt_top.ne
  set u : ℝ≥0 := v / (μ (closedBall 0 1)).toNNReal with hu
  refine ⟨(u : ℝ) ^ ((finrank ℝ E : ℝ)⁻¹), by positivity, ?_⟩
  rw [addHaar_closedBall' μ _ (by positivity),
    Real.rpow_inv_natCast_pow (NNReal.coe_nonneg u) finrank_pos.ne', ENNReal.ofReal_coe_nnreal,
    hu, ENNReal.coe_div (ENNReal.toNNReal_ne_zero.2 ⟨h₀, hT⟩), ENNReal.coe_toNNReal hT,
    ENNReal.div_mul_cancel h₀ hT]

/-- There are pairwise disjoint measurable sets of any given finite volumes. -/
theorem exists_pairwise_disjoint_measure_eq (v : ℕ → ℝ≥0) :
    ∃ s : ℕ → Set E, Pairwise (Function.onFun Disjoint s) ∧ (∀ k, MeasurableSet (s k)) ∧
      ∀ k, μ (s k) = v k := by
  choose R hR₀ hR using fun k ↦ exists_measure_closedBall_eq μ (∑ i ∈ Finset.range k, v i)
  have hsub (k : ℕ) : closedBall (0 : E) (R k) ⊆ closedBall 0 (R (k + 1)) := by
    rcases le_total (R k) (R (k + 1)) with h | h
    · exact closedBall_subset_closedBall h
    -- otherwise both balls have the same volume and hence the same radius
    have hle := measure_mono (μ := μ) (closedBall_subset_closedBall (x := (0 : E)) h)
    rw [hR, hR, ENNReal.coe_le_coe, Finset.sum_range_succ] at hle
    have hv : v k = 0 := by simpa using hle
    have heq : μ (closedBall 0 (R k)) = μ (closedBall 0 (R (k + 1))) := by
      rw [hR, hR, Finset.sum_range_succ, hv, add_zero]
    rw [addHaar_closedBall' μ _ (hR₀ _), addHaar_closedBall' μ _ (hR₀ _),
      ENNReal.mul_left_inj (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne,
      ENNReal.ofReal_eq_ofReal_iff (pow_nonneg (hR₀ _) _) (pow_nonneg (hR₀ _) _),
      pow_left_inj₀ (hR₀ _) (hR₀ _) finrank_pos.ne'] at heq
    rw [heq]
  have hmono : Monotone fun k ↦ closedBall (0 : E) (R k) := monotone_nat_of_le_succ hsub
  refine ⟨fun k ↦ closedBall 0 (R (k + 1)) \ closedBall 0 (R k), fun i j hij ↦ ?_,
    fun k ↦ measurableSet_closedBall.diff measurableSet_closedBall, fun k ↦ ?_⟩
  · wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact disjoint_sdiff_right.mono_left (sdiff_subset.trans (hmono (Nat.succ_le_of_lt hlt)))
  · rw [measure_sdiff (hsub k) measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne, hR, hR, Finset.sum_range_succ, ENNReal.coe_add,
      ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]

end MeasureTheory.Measure
