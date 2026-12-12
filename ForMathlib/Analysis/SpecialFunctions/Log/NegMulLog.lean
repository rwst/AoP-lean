/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Strict subadditivity of `x ↦ -x log x`, and weights of infinite Shannon entropy

## Main statements

* `Real.negMulLog_add_lt`, `Real.negMulLog_add_eq_iff`: TauCeti's subadditivity
  `negMulLog (x + y) ≤ negMulLog x + negMulLog y` for `x, y ≥ 0` (`Real.negMulLog_add_le`) is
  strict for `x, y > 0`, so equality holds exactly when `x = 0` or `y = 0`.
* `Real.abs_negMulLog_le`: `|negMulLog x| ≤ 1 + x ^ 2` for `x ≥ 0`.
* `Real.negMulLog_le_exp_neg_one`: `negMulLog x ≤ e⁻¹` for `x ≥ 0`.
* `Real.negMulLog_le_add_negMulLog`: `negMulLog x ≤ y + negMulLog y` for `0 ≤ x ≤ y ≤ 1`.
  So sub-probability weights dominated by weights of finite Shannon entropy have finite Shannon
  entropy.
* `Real.exists_hasSum_one_tsum_negMulLog_eq_top`: there are countably many weights `wᵢ ≥ 0`
  with `∑ᵢ wᵢ = 1` and Shannon entropy `∑ᵢ -wᵢ log wᵢ = ∞`. Block `k` has `2 ^ 2 ^ (k + 1)`
  equal weights of total `2⁻¹ ^ (k + 1)`, and contributes at least `log 2` to the entropy.
-/

public section

open scoped ENNReal

namespace Real

lemma negMulLog_add_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    negMulLog (x + y) < negMulLog x + negMulLog y := by
  have h1 : log x < log (x + y) := log_lt_log hx (by linarith)
  have h2 : log y < log (x + y) := log_lt_log hy (by linarith)
  simp only [negMulLog]
  nlinarith [mul_lt_mul_of_pos_left h1 hx, mul_lt_mul_of_pos_left h2 hy]

lemma negMulLog_add_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) = negMulLog x + negMulLog y ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hxy
    exact (negMulLog_add_lt (hx.lt_of_ne' hxy.1) (hy.lt_of_ne' hxy.2)).ne h
  · rintro (rfl | rfl) <;> simp

lemma abs_negMulLog_le {x : ℝ} (hx : 0 ≤ x) : |negMulLog x| ≤ 1 + x ^ 2 := by
  rcases le_or_gt x 1 with h1 | h1
  · rw [abs_of_nonneg (negMulLog_nonneg hx h1)]
    nlinarith [negMulLog_le_one_sub_self hx]
  · have hl := log_le_sub_one_of_pos (by linarith : 0 < x)
    have h0 : 0 ≤ x * log x := mul_log_nonneg h1.le
    rw [negMulLog_eq_neg, abs_neg, abs_of_nonneg h0]
    nlinarith

lemma negMulLog_le_exp_neg_one {x : ℝ} (hx : 0 ≤ x) : negMulLog x ≤ exp (-1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (exp_pos _).le
  · have h := mul_exp_neg_le_exp_neg_one (-log x)
    rw [neg_neg, exp_log hx] at h
    rw [negMulLog]
    linarith

lemma negMulLog_le_add_negMulLog {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    negMulLog x ≤ y + negMulLog y := by
  rcases (hx.trans hxy).eq_or_lt with rfl | hy₀
  · simp [le_antisymm hxy hx]
  have ht₀ : 0 ≤ x / y := div_nonneg hx hy₀.le
  have ht₁ : x / y ≤ 1 := (div_le_one hy₀).2 hxy
  have h₁ : negMulLog (x / y) ≤ 1 := (negMulLog_le_one_sub_self ht₀).trans (by linarith)
  calc negMulLog x = negMulLog (x / y * y) := by rw [div_mul_cancel₀ _ hy₀.ne']
    _ = y * negMulLog (x / y) + x / y * negMulLog y := negMulLog_mul _ _
    _ ≤ y * 1 + 1 * negMulLog y := add_le_add (mul_le_mul_of_nonneg_left h₁ hy₀.le)
        (mul_le_mul_of_nonneg_right ht₁ (negMulLog_nonneg hy₀.le hy))
    _ = y + negMulLog y := by ring

theorem exists_hasSum_one_tsum_negMulLog_eq_top :
    ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
      ∑' i, ENNReal.ofReal (negMulLog (w i)) = ∞ := by
  set N : ℕ → ℕ := fun k => 2 ^ 2 ^ (k + 1)
  set a : ℕ → ℝ := fun k => 1 / 2 / 2 ^ k
  have ha0 : ∀ k, 0 < a k := fun k => by positivity
  have hN0 : ∀ k, (0 : ℝ) < N k := fun k => by positivity
  set w : (Σ k, Fin (N k)) → ℝ := fun i => a i.1 / N i.1
  have hw0 : ∀ i, 0 ≤ w i := fun i => (div_pos (ha0 _) (hN0 _)).le
  have hfib : ∀ k, HasSum (fun j : Fin (N k) => w ⟨k, j⟩) (a k) := fun k => by
    convert hasSum_fintype (fun j : Fin (N k) => w ⟨k, j⟩) using 1
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(hN0 k).ne']
  have hw : HasSum w 1 := by
    refine (hasSum_geometric_two' 1).sigma_of_hasSum hfib ?_
    refine (summable_sigma_of_nonneg hw0).mpr ⟨fun k => (hfib k).summable, ?_⟩
    simp only [fun k => (hfib k).tsum_eq]
    exact (hasSum_geometric_two' 1).summable
  refine ⟨_, inferInstance, w, hw0, hw, ?_⟩
  have hblock : ∀ k, ENNReal.ofReal (log 2) ≤
      ∑' j : Fin (N k), ENNReal.ofReal (negMulLog (w ⟨k, j⟩)) := fun k => by
    simp only [w]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlogN : log (N k) = 2 ^ (k + 1) * log 2 := by simp [N, Real.log_pow]
    have hloga : log (a k) ≤ 0 := log_nonpos (ha0 k).le (by
      simp only [a]
      rw [div_div, div_le_one (by positivity)]
      linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) one_le_two (n := k)])
    have hak : a k * 2 ^ (k + 1) = 1 := by
      simp only [a]
      field_simp
      ring
    simp only [negMulLog]
    rw [log_div (ha0 k).ne' (hN0 k).ne', hlogN]
    have : (N k : ℝ) * (-(a k / N k) * (log (a k) - 2 ^ (k + 1) * log 2)) =
        log 2 * (a k * 2 ^ (k + 1)) - a k * log (a k) := by
      field_simp [(hN0 k).ne']
      ring
    rw [this, hak]
    nlinarith [ha0 k]
  rw [tsum_sigma', eq_top_iff]
  calc ∞ = ∑' _ : ℕ, ENNReal.ofReal (log 2) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr (log_pos one_lt_two)).ne').symm
    _ ≤ _ := tsum_le_tsum hblock

end Real
