/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The exponential of an element with `x³ = x` or `x³ = -x`

In a real Banach algebra the exponentials of such elements are combinations of `1`, `x` and `x²`:

* `exp (t x) = 1 + sinh t x + (cosh t - 1) x²` if `x³ = x`,
* `exp (t x) = 1 + sin t x + (1 - cos t) x²` if `x³ = -x`.

The first is the formula for the boosts in the Lorentz group, the second is the formula of
Rodrigues for the rotations of the space `ℝ³`.

## Main results

* `NormedSpace.eq_exp_smul_mul_of_hasDerivAt`: the solutions of `F' = x F`;
* `NormedSpace.exp_smul_of_pow_three_eq_self`, `NormedSpace.exp_smul_of_pow_three_eq_neg`.
-/

public section

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {x : 𝔸}

/-- **The solutions of `F' = x F`** are `F t = exp (t x) F 0`. -/
theorem eq_exp_smul_mul_of_hasDerivAt {F : ℝ → 𝔸} (hF : ∀ t, HasDerivAt F (x * F t) t) (t : ℝ) :
    F t = exp (t • x) * F 0 := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => exp (s • -x) * F s) 0 s := fun s => by
    refine ((hasDerivAt_exp_smul_const (-x) s).mul (hF s)).congr_deriv ?_
    rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simp only [zero_smul, exp_zero, one_mul] at h2
  have h3 : exp (t • x) * exp (t • -x) = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_add_of_commute, smul_neg, add_neg_cancel, exp_zero]
    exact ((Commute.refl x).neg_right.smul_left t).smul_right t
  rw [← h2, ← mul_assoc, h3, one_mul]

/-- `exp (t x) = 1 + sinh t x + (cosh t - 1) x²`, if `x³ = x`. -/
theorem exp_smul_of_pow_three_eq_self (hx : x ^ 3 = x) (t : ℝ) :
    exp (t • x) = 1 + Real.sinh t • x + (Real.cosh t - 1) • x ^ 2 := by
  have h1 := eq_exp_smul_mul_of_hasDerivAt (x := x)
    (F := fun t : ℝ => 1 + Real.sinh t • x + (Real.cosh t - 1) • x ^ 2) (fun s => ?_) t
  · simpa using h1.symm
  · refine ((((Real.hasDerivAt_sinh s).smul_const x).const_add 1).add
      (((Real.hasDerivAt_cosh s).sub_const 1).smul_const (x ^ 2))).congr_deriv ?_
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← sq, ← pow_succ' x 2, hx]
    module

/-- **The formula of Rodrigues**: `exp (t x) = 1 + sin t x + (1 - cos t) x²`, if `x³ = -x`. -/
theorem exp_smul_of_pow_three_eq_neg (hx : x ^ 3 = -x) (t : ℝ) :
    exp (t • x) = 1 + Real.sin t • x + (1 - Real.cos t) • x ^ 2 := by
  have h1 := eq_exp_smul_mul_of_hasDerivAt (x := x)
    (F := fun t : ℝ => 1 + Real.sin t • x + (1 - Real.cos t) • x ^ 2) (fun s => ?_) t
  · simpa using h1.symm
  · refine ((((Real.hasDerivAt_sin s).smul_const x).const_add 1).add
      (((Real.hasDerivAt_cos s).const_sub 1).smul_const (x ^ 2))).congr_deriv ?_
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← sq, ← pow_succ' x 2, hx]
    module

end NormedSpace
