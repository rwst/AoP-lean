/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.MixingEntropy
public import EnsembleSpace.MixingDistance
import EnsembleSpace.DiscreteClassical.MixingDistance

/-!
# The axioms do not imply a Pinsker-type inequality

Example 23 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`). In every
discrete classical space two distinct outcomes `δᵢ`, `δⱼ` have mixing distance one: no dilution
below the proportion 1 : 1 hides their difference. For the weighted entropy `S_w` their mixing
entropy is `(wᵢ + wⱼ) / 2` bits. If `w` tends to zero, the `δᵢ` are therefore a Cauchy sequence for
the mixing entropy although they are pairwise separate. So the axioms of ensemble, mixture and
entropy give no lower bound `MS ≥ ψ(D)` with `ψ(1) > 0`, the note's condition (P).

`natWeight` is a concrete weight on `ℕ` as in the note: one on two outcomes, so that the unit of
entropy is still fixed by a pair of orthogonal ensembles, and tending to zero.

## Main results

* `EnsembleSpace.DiscreteClassical.mixingDistance_pointMass`: `D(δᵢ, δⱼ) = 1` for `i ≠ j`;
* `EnsembleSpace.DiscreteClassical.mixingEntropy_pointMass`: `MS(δᵢ, δⱼ) = (wᵢ + wⱼ) / 2 · log 2`
  for `i ≠ j`;
* `EnsembleSpace.DiscreteClassical.tendsto_mixingEntropy_pointMass`: if `w → 0`, the `δᵢ` are
  Cauchy for the mixing entropy;
* `EnsembleSpace.DiscreteClassical.le_zero_of_forall_le_mixingEntropy`: if `w → 0`, every lower
  bound `ψ(D) ≤ MS` has `ψ(1) ≤ 0`;
* `EnsembleSpace.DiscreteClassical.not_exists_pinsker`: an ensemble space without a Pinsker-type
  inequality.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1} [DecidableEq α]

/-- Distinct outcomes have mixing distance one. -/
lemma mixingDistance_pointMass {i j : α} (h : i ≠ j) :
    mixingDistance (pointMass (w := w) i) (pointMass j) = 1 := by
  refine le_antisymm (mixingDistance_le_one _ _) ?_
  have := sub_le_tvDist (pointMass (w := w) i) (pointMass j) i
  rwa [← mixingDistance_eq_tvDist, pointMass_apply, pointMass_apply, ite_eq_left rfl,
    ite_eq_right h, sub_zero] at this

variable [Countable α] [Nonempty α]

/-- The mixing entropy of two distinct outcomes is the mean of their weights, in bits. -/
lemma mixingEntropy_pointMass {i j : α} (h : i ≠ j) :
    mixingEntropy (pointMass (w := w) i) (pointMass j) = (w i + w j) / 2 * log 2 := by
  have key : weightedEntropy (mix half (pointMass (w := w) i) (pointMass j)) =
      ∑ k ∈ {i, j}, (w k : ℝ) * negMulLog (mix half (pointMass (w := w) i) (pointMass j) k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [mix_apply, pointMass_apply, hk.1, hk.2]
  rw [mixingEntropy, entropy_eq_weightedEntropy, entropy_eq_weightedEntropy,
    entropy_eq_weightedEntropy, weightedEntropy_pointMass, weightedEntropy_pointMass, key,
    Finset.sum_pair h]
  simp only [mix_apply, pointMass_apply, ite_eq_right h, ite_eq_right h.symm, ite_true, coe_half,
    coe_symm_half, mul_one, mul_zero, add_zero, zero_add, sub_zero, negMulLog, log_inv]
  ring

/-- If the weights tend to zero, the outcomes form a Cauchy sequence for the mixing entropy. -/
lemma tendsto_mixingEntropy_pointMass (hw : Tendsto (fun i ↦ (w i : ℝ)) cofinite (𝓝 0)) :
    Tendsto (fun q : α × α ↦ mixingEntropy (pointMass (w := w) q.1) (pointMass q.2))
      (cofinite ×ˢ cofinite) (𝓝 0) := by
  have h : Tendsto (fun q : α × α ↦ ((w q.1 : ℝ) + w q.2) / 2 * log 2) (cofinite ×ˢ cofinite)
      (𝓝 ((0 + 0) / 2 * log 2)) :=
    (((hw.comp tendsto_fst).add (hw.comp tendsto_snd)).div_const 2).mul_const (log 2)
  refine squeeze_zero (fun q ↦ mixingEntropy_nonneg _ _) (fun q ↦ ?_) (by simpa using h)
  by_cases hq : q.1 = q.2
  · rw [hq, mixingEntropy_self]
    exact mul_nonneg (div_nonneg (add_nonneg (weight_pos _).le (weight_pos _).le) zero_le_two)
      (log_nonneg one_le_two)
  · exact (mixingEntropy_pointMass hq).le

/-- **Example 23**: if there are infinitely many outcomes and the weights tend to zero, a lower
bound `ψ(D) ≤ MS` of the mixing entropy by a function of the mixing distance has `ψ(1) ≤ 0`. -/
theorem le_zero_of_forall_le_mixingEntropy [Infinite α]
    (hw : Tendsto (fun i ↦ (w i : ℝ)) cofinite (𝓝 0)) {ψ : ℝ → ℝ}
    (hψ : ∀ a b : Distribution w, ψ (mixingDistance a b) ≤ mixingEntropy a b) : ψ 1 ≤ 0 := by
  -- `ψ 1 ≤ (wᵢ + wⱼ) / 2 · log 2` for `i ≠ j`; let `j → ∞` and then `i → ∞`
  have h₁ (i : α) : ψ 1 ≤ (w i + 0) / 2 * log 2 := by
    refine ge_of_tendsto (((hw.const_add (w i : ℝ)).div_const 2).mul_const (log 2)) ?_
    filter_upwards [(finite_singleton i).compl_mem_cofinite] with j hj
    have hij : i ≠ j := fun h ↦ hj h.symm
    rw [← mixingEntropy_pointMass hij, ← mixingDistance_pointMass (w := w) hij]
    exact hψ _ _
  have h₂ := ((hw.add_const 0).div_const 2).mul_const (log 2)
  simpa using ge_of_tendsto' h₂ h₁

/-! ### A concrete weight on `ℕ` -/

/-- The weight `1, 1, 1/2, 1/3, …` on `ℕ`. -/
def natWeight (n : ℕ) : Ioc (0 : ℝ) 1 :=
  ⟨(max (n : ℝ) 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (le_max_right _ _)⟩

lemma tendsto_natWeight : Tendsto (fun n ↦ (natWeight n : ℝ)) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) tendsto_natCast_atTop_atTop)

/-- The outcomes `0` and `1` are orthogonal. -/
lemma orthogonal_pointMass_natWeight :
    Orthogonal (pointMass (w := natWeight) 0) (pointMass 1) :=
  (orthogonal_pointMass_iff zero_ne_one).2 ⟨by simp [natWeight], by simp [natWeight]⟩

/-- **Example 23**: the space of the weight `natWeight` satisfies no Pinsker-type inequality
`ψ(D) ≤ MS` with `ψ(1) > 0`. -/
theorem not_exists_pinsker : ¬ ∃ ψ : ℝ → ℝ, 0 < ψ 1 ∧
    ∀ a b : Distribution natWeight, ψ (mixingDistance a b) ≤ mixingEntropy a b :=
  fun ⟨_, h, hψ⟩ ↦ h.not_ge (le_zero_of_forall_le_mixingEntropy tendsto_natWeight hψ)

end EnsembleSpace.DiscreteClassical
