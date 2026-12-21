/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The defect of the binary entropy from `log 2`, and the midpoint gap of `x ↦ -x log x`

The function `ψ(u) = log 2 - binEntropy ((1 + u) / 2)` on `[-1, 1]` is the amount by which the
entropy of a biased coin falls short of that of a fair one, in terms of the bias `u`. It is even
and convex, with `ψ(0) = 0` and `ψ(±1) = log 2`, and lies between `u² / 2` and `|u| log 2`.

In the other direction `2 p (1 - p) ≤ binEntropy p`: the binary entropy is at least the probability
that two independent trials differ.

For `x, y ≥ 0` the midpoint gap `η((x + y) / 2) - (η(x) + η(y)) / 2` of `η(x) = -x log x`, the
integrand of the Jensen–Shannon divergence, is `(x + y) / 2 · ψ(|x - y| / (x + y))`.

## Main definitions

* `Real.negMulLogGap`: the midpoint gap of `negMulLog`.

## Main statements

* `Real.two_mul_mul_one_sub_le_binEntropy`: `2 p (1 - p) ≤ binEntropy p`;
* `Real.binEntropy_add_le_log_exp_add_exp`, `Real.binEntropy_add_eq_log_exp_add_exp_iff`:
  `binEntropy p + p x + (1 - p) y ≤ log (exp x + exp y)`, with equality exactly for
  `p = exp x / (exp x + exp y)`;
* `Real.convexOn_log_two_sub_binEntropy`: `ψ` is convex on `[-1, 1]`;
* `Real.strictMonoOn_log_two_sub_binEntropy`: `ψ` is strictly increasing on `[0, 1]`;
* `Real.sq_div_two_le_log_two_sub_binEntropy`: `u² / 2 ≤ ψ(u)`;
* `Real.log_two_sub_binEntropy_le`: `ψ(u) ≤ |u| log 2`, strictly unless `u ∈ {-1, 0, 1}`
  (`Real.log_two_sub_binEntropy_lt`);
* `Real.negMulLogGap_eq`: the gap in terms of `ψ`;
* `Real.negMulLog_add_negMulLog_sub_le`: `η(x) + η(y) - η(x + y) ≤ (x + y) log 2` for `x, y ≥ 0`;
* `Real.negMulLogGap_le`, `Real.negMulLogGap_eq_iff`: it is at most `|x - y| / 2 · log 2`, with
  equality exactly when `x = y`, `x = 0` or `y = 0`.
-/

public section

open Set

namespace Real

/-- The binary entropy is at least the probability `2 p (1 - p)` that two independent trials
differ. -/
theorem two_mul_mul_one_sub_le_binEntropy {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    2 * (p * (1 - p)) ≤ binEntropy p := by
  have key {x : ℝ} (hx : 0 ≤ x) : x * (1 - x) ≤ negMulLog x := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [negMulLog, neg_mul, ← mul_neg]
      gcongr
      linarith [log_le_sub_one_of_pos hx]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith [key hp₀, key (sub_nonneg.2 hp₁)]

/-! ### The maximum of `binEntropy p + p x + (1 - p) y` -/

/-- For `p` in `(0, 1)` the expression `binEntropy p + p x + (1 - p) y` is
`p log (exp x / p) + (1 - p) log (exp y / (1 - p))`. -/
private lemma binEntropy_add_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (x y : ℝ) :
    binEntropy p + p * x + (1 - p) * y =
      p * log (exp x / p) + (1 - p) * log (exp y / (1 - p)) := by
  have h : 0 < 1 - p := sub_pos.2 hp₁
  rw [log_div (exp_pos x).ne' hp₀.ne', log_div (exp_pos y).ne' h.ne', log_exp, log_exp,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

private lemma binEntropy_add_lt {p x y : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hp : p ≠ exp x / (exp x + exp y)) :
    binEntropy p + p * x + (1 - p) * y < log (exp x + exp y) := by
  have hx := exp_pos x
  have hy := exp_pos y
  rcases hp₀.eq_or_lt with rfl | hp₀
  · simpa using (lt_log_iff_exp_lt (by positivity)).2 (by linarith : exp y < exp x + exp y)
  rcases hp₁.eq_or_lt with rfl | hp₁
  · simpa using (lt_log_iff_exp_lt (by positivity)).2 (by linarith : exp x < exp x + exp y)
  have h : 0 < 1 - p := sub_pos.2 hp₁
  have hne : exp x / p ≠ exp y / (1 - p) := fun h' ↦ hp <| by
    rw [div_eq_div_iff hp₀.ne' h.ne'] at h'
    rw [eq_div_iff (by positivity)]
    linarith
  have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (div_pos hx hp₀)) (mem_Ioi.2 (div_pos hy h)) hne
    hp₀ h (by ring)
  rwa [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_div_cancel₀ _ hp₀.ne',
    mul_div_cancel₀ _ h.ne', ← binEntropy_add_eq hp₀ hp₁] at this

/-- `binEntropy p + p x + (1 - p) y` reaches `log (exp x + exp y)` exactly for
`p = exp x / (exp x + exp y)`. -/
theorem binEntropy_add_eq_log_exp_add_exp_iff {p x y : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    binEntropy p + p * x + (1 - p) * y = log (exp x + exp y) ↔
      p = exp x / (exp x + exp y) := by
  refine ⟨fun h ↦ by_contra fun hp ↦ (binEntropy_add_lt hp₀ hp₁ hp).ne h, ?_⟩
  rintro rfl
  have hx := exp_pos x
  have hy := exp_pos y
  have h : 1 - exp x / (exp x + exp y) = exp y / (exp x + exp y) := by field_simp; ring
  rw [binEntropy_add_eq (by positivity) (by rw [div_lt_one] <;> linarith), h,
    div_div_cancel₀ hx.ne', div_div_cancel₀ hy.ne', ← h]
  ring

/-- **The Gibbs inequality for two terms**: `binEntropy p + p x + (1 - p) y ≤ log (exp x + exp y)`.
-/
theorem binEntropy_add_le_log_exp_add_exp {p x y : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    binEntropy p + p * x + (1 - p) * y ≤ log (exp x + exp y) := by
  by_cases hp : p = exp x / (exp x + exp y)
  · exact ((binEntropy_add_eq_log_exp_add_exp_iff hp₀ hp₁).2 hp).le
  · exact (binEntropy_add_lt hp₀ hp₁ hp).le

/-! ### The defect `log 2 - binEntropy ((1 + u) / 2)` -/

lemma continuous_log_two_sub_binEntropy :
    Continuous fun u : ℝ ↦ log 2 - binEntropy ((1 + u) / 2) := by fun_prop

lemma log_two_sub_binEntropy_nonneg (u : ℝ) : 0 ≤ log 2 - binEntropy ((1 + u) / 2) :=
  sub_nonneg.2 binEntropy_le_log_two

lemma log_two_sub_binEntropy_neg (u : ℝ) :
    log 2 - binEntropy ((1 + -u) / 2) = log 2 - binEntropy ((1 + u) / 2) := by
  rw [show (1 + -u) / 2 = 1 - (1 + u) / 2 by ring, binEntropy_one_sub]

lemma log_two_sub_binEntropy_abs (u : ℝ) :
    log 2 - binEntropy ((1 + |u|) / 2) = log 2 - binEntropy ((1 + u) / 2) := by
  rcases abs_choice u with h | h
  · rw [h]
  · rw [h, log_two_sub_binEntropy_neg]

private lemma hasDerivAt_log_two_sub_binEntropy {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u ↦ log 2 - binEntropy ((1 + u) / 2))
      ((log ((1 + u) / 2) - log ((1 - u) / 2)) / 2) u := by
  have h := (hasDerivAt_binEntropy (p := (1 + u) / 2) (by linarith [hu.1])
    (by linarith [hu.2])).comp u (((hasDerivAt_id' u).const_add 1).div_const 2)
  refine (h.const_sub (log 2)).congr_deriv ?_
  rw [show 1 - (1 + u) / 2 = (1 - u) / 2 by ring]
  ring

private lemma hasDerivAt_log_sub_log {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ (log ((1 + u) / 2) - log ((1 - u) / 2)) / 2) (1 / (1 - u ^ 2)) u := by
  have h₁ : 0 < 1 + u := by linarith [hu.1]
  have h₂ : 0 < 1 - u := by linarith [hu.2]
  have h₃ : 1 - u ^ 2 ≠ 0 := by nlinarith
  have := ((((hasDerivAt_id' u).const_add 1).div_const 2).log (by positivity)).sub
    ((((hasDerivAt_id' u).const_sub 1).div_const 2).log (by positivity))
  convert this.div_const 2 using 1
  field_simp
  ring

/-- `u ↦ log 2 - binEntropy ((1 + u) / 2) - u² / 2` is convex on `[-1, 1]`: its second derivative
is `1 / (1 - u²) - 1`. -/
private lemma convexOn_log_two_sub_binEntropy_sub_sq :
    ConvexOn ℝ (Icc (-1) 1) fun u ↦ log 2 - binEntropy ((1 + u) / 2) - u ^ 2 / 2 := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (by fun_prop)
    (f' := fun u ↦ (log ((1 + u) / 2) - log ((1 - u) / 2)) / 2 - u)
    (f'' := fun u ↦ 1 / (1 - u ^ 2) - 1) ?_ ?_ ?_ <;> rw [interior_Icc] <;> intro u hu
  · convert ((hasDerivAt_log_two_sub_binEntropy hu).sub
      ((hasDerivAt_pow 2 u).div_const 2)).hasDerivWithinAt using 1
    simp
  · exact ((hasDerivAt_log_sub_log hu).sub (hasDerivAt_id' u)).hasDerivWithinAt
  · have : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [sub_nonneg, le_div_iff₀ this]
    nlinarith [sq_nonneg u]

theorem convexOn_log_two_sub_binEntropy :
    ConvexOn ℝ (Icc (-1) 1) fun u ↦ log 2 - binEntropy ((1 + u) / 2) := by
  refine (convexOn_log_two_sub_binEntropy_sub_sq.add
    (((Even.convexOn_pow (𝕜 := ℝ) even_two).subset (subset_univ _) (convex_Icc _ _)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2))).congr fun u _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul]
  ring

/-- `u² / 2 ≤ log 2 - binEntropy ((1 + u) / 2)`. -/
theorem sq_div_two_le_log_two_sub_binEntropy {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    u ^ 2 / 2 ≤ log 2 - binEntropy ((1 + u) / 2) := by
  have h := convexOn_log_two_sub_binEntropy_sub_sq.2 hu
    (show -u ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, log_two_sub_binEntropy_neg, even_two.neg_pow] at h
  rw [show 1 / 2 * u + 1 / 2 * -u = 0 by ring, add_zero, one_div, binEntropy_two_inv] at h
  linarith

lemma strictMonoOn_log_two_sub_binEntropy :
    StrictMonoOn (fun u ↦ log 2 - binEntropy ((1 + u) / 2)) (Icc 0 1) := fun u hu v hv huv ↦
  sub_lt_sub_left (binEntropy_strictAntiOn (a := (1 + u) / 2) (b := (1 + v) / 2)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
    (by linarith)) _

lemma log_two_sub_binEntropy_pos {u : ℝ} (hu : u ≠ 0) :
    0 < log 2 - binEntropy ((1 + u) / 2) :=
  sub_pos.2 (binEntropy_lt_log_two.2 fun h ↦ hu (by linarith))

/-- The chord bound is strict between the biases `0` and `±1`. -/
theorem log_two_sub_binEntropy_lt {u : ℝ} (hu₀ : u ≠ 0) (hu₁ : |u| < 1) :
    log 2 - binEntropy ((1 + u) / 2) < |u| * log 2 := by
  have h₀ : 0 < |u| := abs_pos.2 hu₀
  have h := strictConcave_binEntropy.2 (show (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num) (sub_pos.2 hu₁) h₀ (by ring)
  simp only [smul_eq_mul, binEntropy_two_inv, binEntropy_one, mul_zero, add_zero, mul_one] at h
  rw [← log_two_sub_binEntropy_abs, show (1 + |u|) / 2 = (1 - |u|) * 2⁻¹ + |u| by ring]
  linarith

/-- `log 2 - binEntropy ((1 + u) / 2) ≤ |u| log 2`. -/
theorem log_two_sub_binEntropy_le {u : ℝ} (hu : |u| ≤ 1) :
    log 2 - binEntropy ((1 + u) / 2) ≤ |u| * log 2 := by
  rcases eq_or_ne u 0 with rfl | hu₀
  · simp
  rcases hu.eq_or_lt with hu₁ | hu₁
  · rw [← log_two_sub_binEntropy_abs, hu₁]
    norm_num
  · exact (log_two_sub_binEntropy_lt hu₀ hu₁).le

/-! ### The midpoint gap of `negMulLog` -/

/-- The midpoint gap `η((x + y) / 2) - (η(x) + η(y)) / 2` of `η = negMulLog`: the integrand of the
Jensen–Shannon divergence, in nats. -/
@[expose] noncomputable def negMulLogGap (x y : ℝ) : ℝ :=
  negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2

lemma negMulLogGap_comm (x y : ℝ) : negMulLogGap x y = negMulLogGap y x := by
  simp only [negMulLogGap, add_comm]

@[simp] lemma negMulLogGap_self (x : ℝ) : negMulLogGap x x = 0 := by
  simp [negMulLogGap, add_self_div_two]

@[fun_prop] lemma continuous_negMulLogGap : Continuous fun q : ℝ × ℝ ↦ negMulLogGap q.1 q.2 := by
  unfold negMulLogGap
  fun_prop

private lemma negMulLog_two_inv : negMulLog (2⁻¹ : ℝ) = log 2 / 2 := by
  simp only [negMulLog, log_inv]
  ring

private lemma negMulLogGap_mul (s p : ℝ) :
    negMulLogGap (s * p) (s * (1 - p)) = s / 2 * (log 2 - binEntropy p) := by
  rw [negMulLogGap, show (s * p + s * (1 - p)) / 2 = s * 2⁻¹ by ring, negMulLog_mul, negMulLog_mul,
    negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_two_inv]
  ring

/-- The gap in terms of `s = x + y` and the bias `u = |x - y| / s`. For `x + y = 0` both sides
vanish if `x, y ≥ 0`. -/
theorem negMulLogGap_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLogGap x y =
      (x + y) / 2 * (log 2 - binEntropy ((1 + |x - y| / (x + y)) / 2)) := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain rfl : x = 0 := by linarith
    obtain rfl : y = 0 := by linarith
    simp
  have h := negMulLogGap_mul (x + y) ((1 + (x - y) / (x + y)) / 2)
  rw [show (x + y) * ((1 + (x - y) / (x + y)) / 2) = x by field_simp; ring,
    show (x + y) * (1 - (1 + (x - y) / (x + y)) / 2) = y by field_simp; ring] at h
  rw [h, ← log_two_sub_binEntropy_abs ((x - y) / (x + y)), abs_div, abs_of_pos hs]

lemma abs_sub_div_add_mem_Icc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| / (x + y) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)⟩

lemma negMulLogGap_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ negMulLogGap x y := by
  rw [negMulLogGap_eq hx hy]
  exact mul_nonneg (by positivity) (log_two_sub_binEntropy_nonneg _)

/-- `η(x) + η(y) - η(x + y) = (x + y) log 2 - 2 (η((x + y) / 2) - (η(x) + η(y)) / 2)`. -/
lemma negMulLog_add_negMulLog_sub (x y : ℝ) :
    negMulLog x + negMulLog y - negMulLog (x + y) = (x + y) * log 2 - 2 * negMulLogGap x y := by
  rw [negMulLogGap, div_eq_mul_inv (x + y) 2, negMulLog_mul, negMulLog_two_inv]
  ring

/-- The defect of subadditivity of `negMulLog` is at most `(x + y) log 2`. -/
lemma negMulLog_add_negMulLog_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y - negMulLog (x + y) ≤ (x + y) * log 2 := by
  rw [negMulLog_add_negMulLog_sub]
  linarith [negMulLogGap_nonneg hx hy]

/-- The gap is at most `|x - y| / 2 · log 2`. -/
theorem negMulLogGap_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLogGap x y ≤ |x - y| / 2 * log 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain rfl : x = 0 := by linarith
    obtain rfl : y = 0 := by linarith
    simp
  have hu := abs_sub_div_add_mem_Icc hx hy
  rw [negMulLogGap_eq hx hy]
  calc _ ≤ (x + y) / 2 * (|x - y| / (x + y) * log 2) := by
        gcongr
        exact (log_two_sub_binEntropy_le (by rw [abs_of_nonneg hu.1]; exact hu.2)).trans_eq
          (by rw [abs_of_nonneg hu.1])
    _ = |x - y| / 2 * log 2 := by field_simp

/-- The gap reaches `|x - y| / 2 · log 2` exactly when `x = y`, `x = 0` or `y = 0`. -/
theorem negMulLogGap_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLogGap x y = |x - y| / 2 * log 2 ↔ x = y ∨ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    obtain ⟨hxy, hx₀, hy₀⟩ := hne
    have hx' : 0 < x := hx.lt_of_ne' hx₀
    have hy' : 0 < y := hy.lt_of_ne' hy₀
    have hs : 0 < x + y := by positivity
    have hu := abs_sub_div_add_mem_Icc hx hy
    have hu₀ : |x - y| / (x + y) ≠ 0 := (div_pos (abs_pos.2 (sub_ne_zero.2 hxy)) hs).ne'
    have hu₁ : |x - y| / (x + y) < 1 := by
      rw [div_lt_one hs, abs_lt]
      constructor <;> linarith
    have hlt := log_two_sub_binEntropy_lt hu₀ (by rwa [abs_of_nonneg hu.1])
    rw [abs_of_nonneg hu.1] at hlt
    have := mul_lt_mul_of_pos_left hlt (show 0 < (x + y) / 2 by positivity)
    rw [← negMulLogGap_eq hx hy, h] at this
    exact absurd this (by rw [not_lt]; apply le_of_eq; field_simp)
  · have key (z : ℝ) (hz : 0 ≤ z) : negMulLogGap z 0 = z / 2 * log 2 := by
      rw [negMulLogGap, add_zero, negMulLog_zero, add_zero, div_eq_mul_inv z 2, negMulLog_mul,
        negMulLog_two_inv]
      ring
    rintro (rfl | rfl | rfl)
    · simp
    · rw [negMulLogGap_comm, key y hy, zero_sub, abs_neg, abs_of_nonneg hy]
    · rw [key x hx, sub_zero, abs_of_nonneg hx]

end Real
