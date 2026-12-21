/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.InfiniteMixture
import EnsembleSpace.MixtureEntropy

/-!
# Mixtures with the weights `1/2, 1/4, 1/8, …`

If the ensembles `e₀, e₁, …` have the entropy zero, the partial mixtures of `Σᵢ 2^{-(i+1)} eᵢ` have
entropies of at most `2 log 2`: a selection with these weights needs two random bits on average.
This is used in Example 12 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`).

## Main results

* `EnsembleSpace.Weights.entropy_partialMix_halving_le`.
-/

@[expose] public section

open Convexity Finset Real

namespace EnsembleSpace.Weights

/-- `Pₙ = 1 - 2^{-(n+1)}`. -/
lemma P_halving (n : ℕ) : halving.P n = 1 - (1 / 2) ^ (n + 1) := by
  induction n with
  | zero => simp [P, halving_apply]; norm_num
  | succ n ih => rw [P_succ, ih, halving_apply]; ring

lemma sum_negMulLog_halving (n : ℕ) : ∑ i ∈ range (n + 1), negMulLog (halving i) =
    log 2 * (2 - (n + 3) * (1 / 2) ^ (n + 1)) := by
  have h : ∀ i, negMulLog (halving i) = log 2 * ((i + 1) * (1 / 2) ^ (i + 1)) := fun i => by
    rw [halving_apply, negMulLog, log_pow, one_div, log_inv]
    push_cast
    ring
  simp only [h]
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The Shannon entropy of the weights of the partial mixtures is at most two bits. -/
lemma sum_negMulLog_div_P_halving_le (n : ℕ) :
    ∑ i ∈ range (n + 1), negMulLog (halving i / halving.P n) ≤ 2 * log 2 := by
  have h1 := halving.sum_negMulLog_range n
  have hP := halving.P_pos n
  have hP1 := halving.P_le_one n
  have h2 : 0 ≤ negMulLog (halving.P n) := negMulLog_nonneg hP.le hP1
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hx : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
  rw [sum_negMulLog_halving] at h1
  refine le_of_mul_le_mul_left ?_ hP
  calc _ ≤ log 2 * (2 - (n + 3) * (1 / 2) ^ (n + 1)) := by linarith
    _ ≤ log 2 * (2 - 2 * (1 / 2) ^ (n + 1)) := by
        gcongr
        linarith [n.cast_nonneg (α := ℝ)]
    _ = _ := by rw [P_halving]; ring

/-- The partial mixtures of `Σᵢ 2^{-(i+1)} eᵢ` have entropies of at most `2 log 2`, if the `eᵢ` have
the entropy zero. -/
theorem entropy_partialMix_halving_le {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] {e : ℕ → X} (he : ∀ i, entropy (e i) = 0) (n : ℕ) :
    entropy (halving.partialMix e n) ≤ 2 * log 2 := by
  have h1 := entropy_finMix_le halving e (s := range (n + 1)) nonempty_range_add_one
    fun i _ => halving.pos i
  rw [← partialMix_eq_finMix, mixBound] at h1
  simp only [he, mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1.trans (sum_negMulLog_div_P_halving_le n)

end EnsembleSpace.Weights
