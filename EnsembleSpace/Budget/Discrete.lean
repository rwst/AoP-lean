/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Budget.Basic
import EnsembleSpace.DiscreteClassical.Separate

/-!
# A budget without the condition on the resolution

Remark 2 of `book-problems/ES4/ES4-op1-op1.tex`, first part. For the discrete topology every set of
outcomes is open, so `Budget N` is the space with the condition (C) on the mean cost alone. It is not
reducible: `x = ¾ δ_g + ¼ δ_b` and `y = ¾ δ_g' + ¼ δ_b`, with `g ≠ g'` free and `1 ≤ N_b < 4`, share only
the outcome `b`, which costs too much to be an ensemble. So they are separate and not orthogonal.

The second part of the remark, that with (R) alone `D` is the total variation distance, is
`EnsembleSpace.Budget.mixingDistance_eq_tvDist_of_eq_zero`.

## Main results

* `EnsembleSpace.Budget.not_isReducible_of_discreteTopology`.
-/

@[expose] public section

open Convexity Real Set unitInterval
open scoped NNReal

namespace EnsembleSpace.Budget

open DiscreteClassical

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {N : α → ℝ≥0}

/-- The ensemble `¾ δ_g + ¼ δ_b`. -/
private lemma exists_threeQuarters [DecidableEq α] {g b : α} (hg : N g = 0) (hb : N b < 4) :
    ∃ x : Budget N, ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
      dist x = mix t (pointMass g) (pointMass b) := by
  let t : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have h (i : α) : HasSum (fun j ↦ (N j : ℝ) * pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) i j) (N i) := by
    convert hasSum_ite_eq i (N i : ℝ) using 2 with j
    rw [pointMass_apply]
    split_ifs with hj <;> simp [hj]
  have hb' : (N b : ℝ) < 4 := mod_cast hb
  refine ⟨ofDist (mix t (pointMass g) (pointMass b)) (isOpen_discrete _) (m := N b / 4) ?_
    (by linarith), t, by norm_num [t], by norm_num [t], rfl⟩
  convert ((h g).mul_left (3 / 4)).add ((h b).mul_left (1 / 4)) using 1
  · funext j
    rw [mix_apply, coe_symm_eq]
    simp only [t]
    ring
  · rw [hg, NNReal.coe_zero]
    ring

/-- **Remark 2** of `ES4-op1-op1`: with a budget but without the condition on the resolution, the space is
not reducible. -/
theorem not_isReducible_of_discreteTopology [Countable α] [Nonempty (Budget N)] {g g' b : α}
    (hgg' : g ≠ g') (hg : N g = 0) (hg' : N g' = 0) (hb₁ : 1 ≤ N b) (hb₄ : N b < 4) :
    ¬ IsReducible (Budget N) := by
  classical
  intro h
  obtain ⟨x, t, ht₀, ht₁, hx⟩ := exists_threeQuarters hg hb₄
  obtain ⟨y, s, hs₀, hs₁, hy⟩ := exists_threeQuarters hg' hb₄
  have hsep : Separate x y := fun hc ↦ by
    obtain ⟨c, hcx, hcy⟩ := hasCommonComponent_iff.1 hc
    -- `c` can only give `b`
    have hc₀ (i : α) (hi : i ≠ b) : dist c i = 0 := by
      rcases eq_or_ne i g with rfl | hig
      · refine apply_eq_zero_of_isComponent (isComponent_dist hcy) ?_
        simp [hy, mix_apply, pointMass_apply, hgg', hi]
      · refine apply_eq_zero_of_isComponent (isComponent_dist hcx) ?_
        simp [hx, mix_apply, pointMass_apply, hig, hi]
    have hcb : dist c b = 1 := (hasSum_single b hc₀).unique (dist c).hasSum
    have hm : mean c = N b := by
      refine c.hasSum_mean.unique ?_
      simpa [hcb] using hasSum_single (f := fun i ↦ (N i : ℝ) * dist c i) b
        fun i hi ↦ by rw [hc₀ i hi, mul_zero]
    have hb' : (1 : ℝ) ≤ N b := mod_cast hb₁
    linarith [c.mean_lt_one]
  rcases orthogonal_iff.1 (h.orthogonal_of_separate x y hsep) b with h' | h'
  · refine ((pos_mix_iff ht₀ ht₁ (pointMass g) (pointMass b) b).2 (.inr ?_)).ne' (hx ▸ h')
    simp [pointMass_apply]
  · refine ((pos_mix_iff hs₀ hs₁ (pointMass g') (pointMass b) b).2 (.inr ?_)).ne' (hy ▸ h')
    simp [pointMass_apply]

end EnsembleSpace.Budget
