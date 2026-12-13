/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.PSeries

/-!
# Convergence of the Bertrand series `∑ 1 / (n (log n) ^ s)`

## Main statements

* `Real.summable_nat_mul_log_rpow_inv`: for a real number `s` the series
  `∑' n : ℕ, (n * log n ^ s)⁻¹` converges if and only if `1 < s`. By Cauchy condensation it is
  equivalent to the `p`-series with exponent `s`.
* `Real.summable_nat_mul_log_pow_inv`: the same for a natural exponent.
* `Real.not_summable_nat_mul_log_inv`: the series `∑' n : ℕ, (n * log n)⁻¹` diverges.
-/

public section

open Filter

namespace Real

/-- The Bertrand series `∑' n : ℕ, (n * log n ^ s)⁻¹` converges if and only if `1 < s`. -/
theorem summable_nat_mul_log_rpow_inv {s : ℝ} :
    Summable (fun n : ℕ ↦ ((n : ℝ) * log n ^ s)⁻¹) ↔ 1 < s := by
  rcases lt_or_ge s 0 with hs | hs
  · -- for `s < 0` the terms exceed those of the harmonic series
    refine iff_of_false (fun h ↦ not_summable_natCast_inv ?_) (by linarith)
    refine summable_of_isBigO_nat h (.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
    have hn₀ : (0 : ℝ) < n := mod_cast hn
    replace hl : 1 ≤ log n := hl
    have hr : log n ^ s ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl hs.le
    have hr₀ : 0 < log n ^ s := rpow_pos_of_pos (by linarith) s
    rw [one_mul, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (mul_le_of_le_one_right hn₀.le hr)
  have hl₂ : log 2 ^ s ≠ 0 := (rpow_pos_of_pos (log_pos one_lt_two) s).ne'
  have h₀ (n : ℕ) : 0 ≤ ((n : ℝ) * log n ^ s)⁻¹ :=
    inv_nonneg.2 (mul_nonneg n.cast_nonneg (rpow_nonneg (log_natCast_nonneg n) s))
  have hanti : ∀ᶠ n : ℕ in atTop,
      (((n + 1 : ℕ) : ℝ) * log (n + 1 : ℕ) ^ s)⁻¹ ≤ ((n : ℝ) * log n ^ s)⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn₁ : (1 : ℝ) < n := mod_cast hn
    have hn' : (n : ℝ) ≤ (n + 1 : ℕ) := mod_cast n.le_succ
    have hl : 0 < log n := log_pos hn₁
    have : 0 < log n ^ s := rpow_pos_of_pos hl s
    gcongr
  refine (summable_condensed_iff_of_eventually_nonneg (.of_forall h₀) hanti).symm.trans <|
    (summable_congr fun k ↦ ?_).trans <|
      (summable_mul_left_iff (inv_ne_zero hl₂)).trans summable_nat_rpow_inv
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_rpow k.cast_nonneg (log_pos one_lt_two).le,
    mul_inv, mul_inv_cancel_left₀ h2, mul_inv, mul_comm]

/-- The Bertrand series `∑' n : ℕ, (n * log n ^ k)⁻¹` converges if and only if `1 < k`. -/
theorem summable_nat_mul_log_pow_inv {k : ℕ} :
    Summable (fun n : ℕ ↦ ((n : ℝ) * log n ^ k)⁻¹) ↔ 1 < k := by
  simpa using summable_nat_mul_log_rpow_inv (s := k)

/-- The series `∑' n : ℕ, (n * log n)⁻¹` diverges. -/
theorem not_summable_nat_mul_log_inv : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) * log n)⁻¹) := by
  simpa using (summable_nat_mul_log_pow_inv (k := 1)).not

end Real
