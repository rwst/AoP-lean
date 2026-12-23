/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Normalized Hermite polynomials and Mehler's formula on the diagonal

The polynomials `χₙ = Heₙ / √n!`, with the probabilists' Hermite polynomials `Heₙ`, are orthonormal
for the standard normal distribution. They satisfy

`u χₙ(u) = √(n+1) χₙ₊₁(u) + √n χₙ₋₁(u)`,

and this recursion determines them up to a factor. This file proves Mehler's formula for equal
arguments,

`∑ₙ χₙ(u)² rⁿ = (1 - r²)^{-1/2} exp (r u² / (1 + r))` for real `u` and `|r| < 1`,

and the bound `χₙ(u)² ≤ 4 √n exp (u²/2)` for `n ≥ 1`, which follows from it.

The proof uses only the recursion. With `F(r) = ∑ₙ χₙ² rⁿ` and `G(r) = ∑ₙ √(n+1) χₙ χₙ₊₁ rⁿ` it
gives `(1 + r) G = u F` and `(1 - r²) F' = u (1 - r) G + r F`, a linear differential equation for
`F`.

## Main definitions

* `Polynomial.normHermite n u = Heₙ(u) / √n!`, for `u` real or complex.

## Main results

* `Polynomial.mul_normHermite`: the recursion;
* `Polynomial.eq_mul_normHermite`: its solutions are the multiples of `χₙ(u)`;
* `Polynomial.half_le_normHermite`: `|χ₁(u)|² + |χ₂(u)|² ≥ 1/2` for every complex `u`;
* `Polynomial.hasSum_normHermite_sq_mul_pow`: **Mehler's formula**;
* `Polynomial.normHermite_sq_le`: the bound.
-/

open Filter Topology

@[expose] public noncomputable section

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The normalized Hermite polynomial `χₙ(u) = Heₙ(u) / √n!`. -/
def normHermite (n : ℕ) (u : 𝕜) : 𝕜 := aeval u (hermite n) / ((√(n.factorial : ℝ) : ℝ) : 𝕜)

@[simp] lemma normHermite_zero (u : 𝕜) : normHermite 0 u = 1 := by simp [normHermite]

@[simp] lemma normHermite_one (u : 𝕜) : normHermite 1 u = u := by simp [normHermite]

lemma normHermite_ofReal (n : ℕ) (u : ℝ) :
    normHermite n (u : 𝕜) = ((normHermite n u : ℝ) : 𝕜) := by
  have h : aeval (u : 𝕜) (hermite n) = ((aeval u (hermite n) : ℝ) : 𝕜) := by
    simpa using aeval_algebraMap_apply (A := ℝ) 𝕜 u (hermite n)
  rw [normHermite, normHermite, h]
  simp

private lemma sqrt_succ_ne_zero (n : ℕ) : ((√((n : ℝ) + 1) : ℝ) : 𝕜) ≠ 0 :=
  RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

private lemma sqrt_factorial_succ (n : ℕ) :
    √((n + 1).factorial : ℝ) = √((n : ℝ) + 1) * √(n.factorial : ℝ) := by
  rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
  push_cast
  rfl

/-- **The recursion** `u χₙ₊₁(u) = √(n+2) χₙ₊₂(u) + √(n+1) χₙ(u)`. -/
theorem mul_normHermite_succ (n : ℕ) (u : 𝕜) : u * normHermite (n + 1) u =
    ((√((n : ℝ) + 2) : ℝ) : 𝕜) * normHermite (n + 2) u +
      ((√((n : ℝ) + 1) : ℝ) : 𝕜) * normHermite n u := by
  have h0 : ((√(n.factorial : ℝ) : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 := sqrt_succ_ne_zero (𝕜 := 𝕜) n
  have h4 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have h2 := sqrt_succ_ne_zero (𝕜 := 𝕜) (n + 1)
  rw [h4] at h2
  have h3 : ((√((n : ℝ) + 1) : ℝ) : 𝕜) * ((√((n : ℝ) + 1) : ℝ) : 𝕜) = (n : 𝕜) + 1 := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [normHermite, normHermite, normHermite, aeval_hermite_add_two, sqrt_factorial_succ (n + 1),
    sqrt_factorial_succ n, h4]
  push_cast
  field_simp
  linear_combination (-aeval u (hermite n)) * h3

/-- **The recursion** `u χₙ(u) = √(n+1) χₙ₊₁(u) + √n χₙ₋₁(u)`. For `n = 0` the last term is `0`. -/
theorem mul_normHermite (n : ℕ) (u : 𝕜) : u * normHermite n u =
    ((√((n : ℝ) + 1) : ℝ) : 𝕜) * normHermite (n + 1) u +
      ((√(n : ℝ) : ℝ) : 𝕜) * normHermite (n - 1) u := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_normHermite_succ, Nat.add_sub_cancel]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]

/-- **The recursion determines the polynomials up to a factor.** -/
theorem eq_mul_normHermite {c : ℕ → 𝕜} {u : 𝕜} (hc : ∀ n : ℕ, u * c n =
    ((√((n : ℝ) + 1) : ℝ) : 𝕜) * c (n + 1) + ((√(n : ℝ) : ℝ) : 𝕜) * c (n - 1)) (n : ℕ) :
    c n = c 0 * normHermite n u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      refine mul_left_cancel₀ (sqrt_succ_ne_zero (𝕜 := 𝕜) n) ?_
      have h1 := hc n
      have h2 := mul_normHermite n u
      rw [ih n (Nat.lt_succ_self n), ih (n - 1) (by omega)] at h1
      linear_combination c 0 * h2 - h1

/-- `|χ₁(u)|² + |χ₂(u)|² ≥ 1/2` for every complex `u`. -/
theorem half_le_normHermite (u : 𝕜) :
    1 / 2 ≤ ‖normHermite 1 u‖ ^ 2 + ‖normHermite 2 u‖ ^ 2 := by
  have h1 : ((√2 : ℝ) : 𝕜) * normHermite 2 u = u * u - 1 := by
    have h2 := mul_normHermite_succ 0 u
    simp only [Nat.cast_zero, zero_add, normHermite_one, normHermite_zero, Real.sqrt_one,
      RCLike.ofReal_one, one_mul] at h2
    linear_combination -h2
  have h3 : 2 * ‖normHermite 2 u‖ ^ 2 = ‖u * u - 1‖ ^ 2 := by
    rw [← h1, norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt zero_le_two]
  have h4 : |‖u‖ * ‖u‖ - 1| ≤ ‖u * u - 1‖ := by
    simpa using abs_norm_sub_norm_le (u * u) 1
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs] at h5
  rw [normHermite_one]
  nlinarith [sq_nonneg (‖u‖ ^ 2)]

/-! ### Convergence -/

/-- The series `∑ₙ (n+1) (|χₙ(u)| + |χₙ₊₁(u)|)² rⁿ` converges for `0 ≤ r < 1`. -/
lemma summable_normHermite_aux (u : 𝕜) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun n : ℕ =>
      ((n : ℝ) + 1) * (‖normHermite n u‖ + ‖normHermite (n + 1) u‖) ^ 2 * r ^ n := by
  set m : ℕ → ℝ := fun n => ‖normHermite n u‖ + ‖normHermite (n + 1) u‖
  have hm0 : ∀ n, 0 ≤ m n := fun n => by positivity
  have hm : ∀ n : ℕ, m (n + 1) ≤ (1 + ‖u‖ / √((n : ℝ) + 1)) * m n := fun n => by
    have h2 : 0 < √((n : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    have h3 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h4 : √((n : ℝ) + 1) ≤ √((n : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
    have h5 : √((n : ℝ) + 2) * ‖normHermite (n + 2) u‖ ≤
        ‖u‖ * ‖normHermite (n + 1) u‖ + √((n : ℝ) + 1) * ‖normHermite n u‖ := by
      have h6 := mul_normHermite_succ n u
      have h7 : ((√((n : ℝ) + 2) : ℝ) : 𝕜) * normHermite (n + 2) u =
          u * normHermite (n + 1) u - ((√((n : ℝ) + 1) : ℝ) : 𝕜) * normHermite n u := by
        rw [h6]; ring
      have h8 := congrArg norm h7
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos h2] at h8
      rw [h8]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos h3]
    have h9 : ‖normHermite (n + 2) u‖ ≤
        ‖u‖ / √((n : ℝ) + 1) * ‖normHermite (n + 1) u‖ + ‖normHermite n u‖ := by
      refine le_of_mul_le_mul_left ?_ h3
      have h10 : √((n : ℝ) + 1) * (‖u‖ / √((n : ℝ) + 1) * ‖normHermite (n + 1) u‖ +
          ‖normHermite n u‖) =
          ‖u‖ * ‖normHermite (n + 1) u‖ + √((n : ℝ) + 1) * ‖normHermite n u‖ := by
        field_simp
      rw [h10]
      exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans h5
    have h11 : 0 ≤ ‖u‖ / √((n : ℝ) + 1) * ‖normHermite n u‖ := by positivity
    simp only [m]
    linarith [h9, h11,
      add_mul 1 (‖u‖ / √((n : ℝ) + 1)) (‖normHermite n u‖ + ‖normHermite (n + 1) u‖),
      mul_add (‖u‖ / √((n : ℝ) + 1)) ‖normHermite n u‖ ‖normHermite (n + 1) u‖]
  -- the quotient of two terms tends to `r`
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
      (1 + ‖u‖ / √((n : ℝ) + 1)) ^ 2 * r) atTop (𝓝 r) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h2)
      rw [add_zero] at h4
      refine h4.congr fun n => ?_
      field_simp
      ring
    have h5 : Tendsto (fun n : ℕ => 1 + ‖u‖ / √((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ((Real.tendsto_sqrt_atTop.comp h2).const_div_atTop _)
    simpa using (h3.mul (h5.pow 2)).mul_const r
  obtain ⟨s, hrs, hs1⟩ := exists_between h1
  refine summable_of_ratio_norm_eventually_le hs1 ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hrs)] with n hn
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  change (((n + 1 : ℕ) : ℝ) + 1) * m (n + 1) ^ 2 * r ^ (n + 1) ≤
    s * (((n : ℝ) + 1) * m n ^ 2 * r ^ n)
  have h3 := pow_le_pow_left₀ (hm0 _) (hm n) 2
  calc (((n + 1 : ℕ) : ℝ) + 1) * m (n + 1) ^ 2 * r ^ (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ) + 1) * ((1 + ‖u‖ / √((n : ℝ) + 1)) * m n) ^ 2 * r ^ (n + 1) := by
        gcongr
    _ = (((n : ℝ) + 2) / ((n : ℝ) + 1) * (1 + ‖u‖ / √((n : ℝ) + 1)) ^ 2 * r) *
        (((n : ℝ) + 1) * m n ^ 2 * r ^ n) := by
        push_cast
        field_simp
        ring
    _ ≤ s * (((n : ℝ) + 1) * m n ^ 2 * r ^ n) :=
        mul_le_mul_of_nonneg_right hn.le (by positivity)

/-! ### Mehler's formula -/

section Mehler

variable (u : ℝ)

private lemma norm_le_aux (n : ℕ) (r : ℝ) {x : ℝ}
    (hx : |x| ≤ ((n : ℝ) + 1) * (‖normHermite n u‖ + ‖normHermite (n + 1) u‖) ^ 2) :
    ‖x * r ^ n‖ ≤
      ((n : ℝ) + 1) * (‖normHermite n u‖ + ‖normHermite (n + 1) u‖) ^ 2 * |r| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr

/-- `∑ₙ (n+1) χₙ² rⁿ` converges. -/
lemma summable_succ_mul_normHermite_sq {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * normHermite n u ^ 2 * r ^ n := by
  refine .of_norm_bounded (summable_normHermite_aux u (abs_nonneg r) hr) fun n =>
    norm_le_aux u n r ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), abs_pow]
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- `∑ₙ (n+1) χₙ₊₁² rⁿ` converges. -/
lemma summable_succ_mul_normHermite_succ_sq {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * normHermite (n + 1) u ^ 2 * r ^ n := by
  refine .of_norm_bounded (summable_normHermite_aux u (abs_nonneg r) hr) fun n =>
    norm_le_aux u n r ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), abs_pow]
  gcongr
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- `∑ₙ √(n+1) χₙ χₙ₊₁ rⁿ` converges. -/
lemma summable_sqrt_mul_normHermite {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ =>
      √((n : ℝ) + 1) * (normHermite n u * normHermite (n + 1) u) * r ^ n := by
  refine .of_norm_bounded (summable_normHermite_aux u (abs_nonneg r) hr) fun n =>
    norm_le_aux u n r ?_
  have h1 : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Real.norm_eq_abs]
  have h2 := abs_nonneg (normHermite n u)
  have h3 := abs_nonneg (normHermite (n + 1) u)
  gcongr
  nlinarith

/-- `∑ₙ χₙ² rⁿ` converges. -/
lemma summable_normHermite_sq {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ => normHermite n u ^ 2 * r ^ n := by
  refine .of_norm_bounded (summable_normHermite_aux u (abs_nonneg r) hr) fun n =>
    norm_le_aux u n r ?_
  rw [abs_pow]
  have h1 : ‖normHermite n u‖ ^ 2 ≤ (‖normHermite n u‖ + ‖normHermite (n + 1) u‖) ^ 2 := by
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  refine h1.trans (le_mul_of_one_le_left (by positivity) ?_)
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- A shifted power series. -/
private lemma tsum_shift {f : ℕ → ℝ} {r : ℝ} (hf : Summable fun n => f n * r ^ n) :
    HasSum (fun n : ℕ => (if n = 0 then 0 else f (n - 1)) * r ^ n) (r * ∑' n, f n * r ^ n) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
    Finset.sum_range_one, ite_true, zero_mul, sub_zero]
  exact (hf.hasSum.mul_left r).congr_fun fun n => by ring

/-- The derivative of `F(r) = ∑ₙ χₙ² rⁿ`. -/
private lemma hasDerivAt_tsum_normHermite_sq {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun r => ∑' n : ℕ, normHermite n u ^ 2 * r ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * normHermite (n + 1) u ^ 2 * r ^ n) r := by
  obtain ⟨R, hrR, hR⟩ := exists_between hr
  have hR0 : 0 ≤ R := (abs_nonneg r).trans hrR.le
  have hs1 : Summable fun n : ℕ => (n : ℝ) * normHermite n u ^ 2 * R ^ (n - 1) := by
    refine (summable_nat_add_iff 1).1
      ((summable_succ_mul_normHermite_succ_sq u (r := R) (by rwa [abs_of_nonneg hR0])).congr
        fun n => ?_)
    push_cast
    rfl
  have h1 := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (t := Set.Ioo (-R) R) (y₀ := 0) (y := r)
    (g := fun n r => normHermite n u ^ 2 * r ^ n)
    (g' := fun n r => normHermite n u ^ 2 * ((n : ℝ) * r ^ (n - 1))) hs1 isOpen_Ioo
    isPreconnected_Ioo (fun n y _ => (hasDerivAt_pow n y).const_mul _) (fun n y hy => ?_)
    ⟨by linarith [(abs_nonneg r).trans_lt hrR], (abs_nonneg r).trans_lt hrR⟩
    (summable_normHermite_sq u (by simp)) (abs_lt.1 hrR)
  · convert h1 using 1
    have hs2 : Summable fun n : ℕ => normHermite n u ^ 2 * ((n : ℝ) * r ^ (n - 1)) := by
      refine (summable_nat_add_iff 1).1
        ((summable_succ_mul_normHermite_succ_sq u hr).congr fun n => ?_)
      push_cast
      ring
    rw [hs2.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  · have h2 : |y| ≤ R := (abs_lt.2 hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, sq_abs, Nat.abs_cast]
    calc normHermite n u ^ 2 * (n * |y| ^ (n - 1)) ≤ normHermite n u ^ 2 * (n * R ^ (n - 1)) := by
          gcongr
      _ = _ := by ring

/-- The differential equation `(1 - r²) F' = (u² (1 - r)/(1 + r) + r) F`. -/
private lemma deriv_tsum_normHermite_sq {r : ℝ} (hr : |r| < 1) :
    (1 - r ^ 2) * ∑' n : ℕ, ((n : ℝ) + 1) * normHermite (n + 1) u ^ 2 * r ^ n =
      (u ^ 2 * (1 - r) / (1 + r) + r) * ∑' n : ℕ, normHermite n u ^ 2 * r ^ n := by
  have hr1 : 0 < 1 + r := by linarith [(abs_lt.1 hr).1]
  set F := ∑' n : ℕ, normHermite n u ^ 2 * r ^ n with hF
  set G := ∑' n : ℕ, √((n : ℝ) + 1) * (normHermite n u * normHermite (n + 1) u) * r ^ n with hG
  set F' := ∑' n : ℕ, ((n : ℝ) + 1) * normHermite (n + 1) u ^ 2 * r ^ n with hF'
  have hsF := (summable_normHermite_sq u hr).hasSum
  have hsG := (summable_sqrt_mul_normHermite u hr).hasSum
  have hsF' := (summable_succ_mul_normHermite_succ_sq u hr).hasSum
  have hs2 := (summable_succ_mul_normHermite_sq u hr).hasSum
  have hshG := tsum_shift (summable_sqrt_mul_normHermite u hr)
  have hsh2 := tsum_shift (summable_succ_mul_normHermite_sq u hr)
  have hshF' := tsum_shift (summable_succ_mul_normHermite_succ_sq u hr)
  -- `∑ₙ (n+1) χₙ² rⁿ = r F' + F`
  have e1 : ∑' n : ℕ, ((n : ℝ) + 1) * normHermite n u ^ 2 * r ^ n = r * F' + F := by
    refine hs2.unique ((hshF'.add hsF).congr_fun fun n => ?_)
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      push_cast
      ring
  have hq : ∀ n : ℕ, √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := fun n =>
    Real.mul_self_sqrt (by positivity)
  have hrec := fun n : ℕ => mul_normHermite (𝕜 := ℝ) n u
  simp only [RCLike.ofReal_real_eq_id, id] at hrec
  -- `G = u F - r G`
  have e2 : G = u * F - r * G := by
    refine hsG.unique (((hsF.mul_left u).sub hshG).congr_fun fun n => ?_)
    cases n with
    | zero =>
      have h := hrec 0
      simp only [CharP.cast_eq_zero, zero_add, Real.sqrt_one, one_mul, normHermite_zero,
        normHermite_one] at h ⊢
      simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      have h := hrec (n + 1)
      rw [Nat.add_sub_cancel] at h
      push_cast at h ⊢
      linear_combination (-(normHermite (n + 1) u * r ^ (n + 1))) * h
  -- `F' = u G - u r G + r (r F' + F)`
  have e3 : F' = u * G - u * (r * G) + r * (r * F' + F) := by
    rw [← e1]
    refine hsF'.unique ((((hsG.mul_left u).sub (hshG.mul_left u)).add hsh2).congr_fun fun n => ?_)
    cases n with
    | zero =>
      simp
      ring
    | succ n =>
      simp only [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      have h := hrec (n + 1)
      rw [Nat.add_sub_cancel] at h
      have h1 := hq n
      have h2 := hq (n + 1)
      push_cast at h h2 ⊢
      set a := √((n : ℝ) + 1)
      set b := √((n : ℝ) + 1 + 1)
      set x := normHermite n u
      set y := normHermite (n + 1) u
      set z := normHermite (n + 1 + 1) u
      have h3 : ((n : ℝ) + 1 + 1) * z ^ 2 = u * (b * (y * z)) - u * (a * (x * y)) +
          ((n : ℝ) + 1) * x ^ 2 := by
        linear_combination (-(b * z) + a * x) * h - z ^ 2 * h2 + x ^ 2 * h1
      linear_combination r ^ (n + 1) * h3
  have e4 : G = u * F / (1 + r) := by
    rw [eq_div_iff hr1.ne']
    linear_combination e2
  rw [e4] at e3
  field_simp at e3 ⊢
  linear_combination e3

/-- **Mehler's formula for equal arguments**: `∑ₙ χₙ(u)² rⁿ = (1 - r²)^{-1/2} exp (r u² / (1 + r))`
for real `u` and `|r| < 1`. -/
theorem hasSum_normHermite_sq_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => normHermite n u ^ 2 * r ^ n)
      ((√(1 - r ^ 2))⁻¹ * Real.exp (r / (1 + r) * u ^ 2)) := by
  have hs := (summable_normHermite_sq u hr).hasSum
  convert hs using 1
  -- `F(r) √(1 - r²) exp (- r u² / (1 + r))` is constant
  let K : ℝ → ℝ := fun r => (∑' n : ℕ, normHermite n u ^ 2 * r ^ n) *
    (√(1 - r ^ 2) * Real.exp (-(r / (1 + r) * u ^ 2)))
  have hK : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt K 0 s := fun s hs => by
    have h1 : |s| < 1 := abs_lt.2 hs
    have h2 : 0 < 1 + s := by linarith [hs.1]
    have h3 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hq : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := Real.mul_self_sqrt h3.le
    have hq0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 h3
    have d1 : HasDerivAt (fun s : ℝ => √(1 - s ^ 2)) (-(2 * s) / (2 * √(1 - s ^ 2))) s := by
      have := ((hasDerivAt_pow 2 s).const_sub 1).sqrt h3.ne'
      simpa using this
    have d2 : HasDerivAt (fun s : ℝ => Real.exp (-(s / (1 + s) * u ^ 2)))
        (Real.exp (-(s / (1 + s) * u ^ 2)) * -((1 * (1 + s) - s * 1) / (1 + s) ^ 2 * u ^ 2)) s :=
      ((HasDerivAt.div (hasDerivAt_id' s) ((hasDerivAt_id' s).const_add 1) h2.ne').mul_const
        _).neg.exp
    have d3 := (hasDerivAt_tsum_normHermite_sq u h1).mul (d1.mul d2)
    refine d3.congr_deriv ?_
    have hode := deriv_tsum_normHermite_sq u h1
    set F := ∑' n : ℕ, normHermite n u ^ 2 * s ^ n
    set F' := ∑' n : ℕ, ((n : ℝ) + 1) * normHermite (n + 1) u ^ 2 * s ^ n
    set E := Real.exp (-(s / (1 + s) * u ^ 2))
    set q := √(1 - s ^ 2)
    change F' * (q * E) + F * (-(2 * s) / (2 * q) * E +
      q * (E * -((1 * (1 + s) - s * 1) / (1 + s) ^ 2 * u ^ 2))) = 0
    have h4 : q * (F' * (q * E) + F * (-(2 * s) / (2 * q) * E +
        q * (E * -((1 * (1 + s) - s * 1) / (1 + s) ^ 2 * u ^ 2)))) =
        E * ((q * q) * F' - F * s - F * (q * q) * u ^ 2 / (1 + s) ^ 2) := by
      field_simp
      ring
    refine mul_left_cancel₀ hq0.ne' ?_
    rw [h4, hq, hode, mul_zero]
    field_simp
    ring
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hr
  have h5 : K r = K 0 := by
    refine (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := K)
      (fun s hs => (hK s hs).differentiableAt.differentiableWithinAt) (fun s hs => ?_) hr'
      (by norm_num)
    rw [fderivWithin_of_isOpen isOpen_Ioo hs]
    ext
    simpa using (hK s hs).deriv
  have h6 : K 0 = 1 := by
    simp only [K]
    rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    simp
  rw [h6] at h5
  have h3 : 0 < 1 - r ^ 2 := by nlinarith [hr'.1, hr'.2]
  have h7 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 h3
  simp only [K, Real.exp_neg] at h5
  have h8 := Real.exp_pos (r / (1 + r) * u ^ 2)
  field_simp at h5 ⊢
  linear_combination -h5

/-- **The bound** `χₙ(u)² ≤ 4 √n exp (u²/2)` for real `u` and `n ≥ 1`. -/
theorem normHermite_sq_le {n : ℕ} (hn : 1 ≤ n) :
    normHermite n u ^ 2 ≤ 4 * √n * Real.exp (u ^ 2 / 2) := by
  rcases hn.eq_or_lt with rfl | hn2
  · have h1 := Real.add_one_le_exp (u ^ 2 / 2)
    rw [normHermite_one, Nat.cast_one, Real.sqrt_one]
    nlinarith [sq_nonneg u]
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpos : (0 : ℝ) < n := by linarith
  set r : ℝ := 1 - 1 / n with hr
  have h1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn0
  have h2 : 0 < 1 / (n : ℝ) := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hsum := hasSum_normHermite_sq_mul_pow u (abs_lt.2 ⟨by linarith, hr1⟩)
  have h3 : normHermite n u ^ 2 * r ^ n ≤ (√(1 - r ^ 2))⁻¹ * Real.exp (r / (1 + r) * u ^ 2) :=
    le_hasSum hsum n fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)
  -- `rⁿ ≥ 1/4`
  have h4 : 1 / 4 ≤ r ^ n := by
    have h5 := one_add_mul_self_le_rpow_one_add (s := -(1 / (n : ℝ))) (by linarith)
      (p := (n : ℝ) / 2) (by linarith)
    have h6 : 1 + (n : ℝ) / 2 * -(1 / (n : ℝ)) = 1 / 2 := by field_simp; ring
    rw [h6, ← sub_eq_add_neg, ← hr] at h5
    have h7 := pow_le_pow_left₀ (by norm_num) h5 2
    rw [← Real.rpow_mul_natCast hr0, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast] at h7
    linarith
  -- `1 - r² ≥ 1/n`
  have h5 : 1 / (n : ℝ) ≤ 1 - r ^ 2 := by rw [hr]; nlinarith
  have h6 : (√(1 - r ^ 2))⁻¹ ≤ √n := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_le_comm₀ (h2.trans_le h5) hpos]
    simpa using h5
  have h7 : r / (1 + r) * u ^ 2 ≤ u ^ 2 / 2 := by
    have h8 : r / (1 + r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    nlinarith [sq_nonneg u]
  have h9 : (√(1 - r ^ 2))⁻¹ * Real.exp (r / (1 + r) * u ^ 2) ≤ √n * Real.exp (u ^ 2 / 2) :=
    mul_le_mul h6 (Real.exp_le_exp.2 h7) (Real.exp_pos _).le (Real.sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (normHermite n u))]

end Mehler

end Polynomial
