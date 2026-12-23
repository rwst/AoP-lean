/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The square of a sum, with a parameter

For real `x`, `y` and `δ > 0`, `(x + y)² ≤ (1 + δ) x² + (1 + δ⁻¹) y²`. For `x, y ≥ 0` the square of
the sum is the infimum of the right side over `δ`. So the triangle inequality for square roots of
quadratic forms can be replaced by a family of inequalities that are linear in the quadratic forms.

## Main results

* `Real.add_sq_le_of_pos`: the inequality;
* `Real.le_add_sq_of_forall`: a bound by the right side for all `δ > 0` is a bound by `(x + y)²`.
-/

public section

open Filter Topology

namespace Real

/-- `(x + y)² ≤ (1 + δ) x² + (1 + δ⁻¹) y²` for `δ > 0`. -/
theorem add_sq_le_of_pos {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    (x + y) ^ 2 ≤ (1 + δ) * x ^ 2 + (1 + δ⁻¹) * y ^ 2 := by
  have h1 : (1 + δ) * x ^ 2 + (1 + δ⁻¹) * y ^ 2 - (x + y) ^ 2 = δ⁻¹ * (δ * x - y) ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ δ⁻¹ * (δ * x - y) ^ 2 := by positivity
  linarith

/-- If `a ≤ (1 + δ) x² + (1 + δ⁻¹) y²` for all `δ > 0`, then `a ≤ (x + y)²`. -/
theorem le_add_sq_of_forall {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ δ : ℝ, 0 < δ → a ≤ (1 + δ) * x ^ 2 + (1 + δ⁻¹) * y ^ 2) : a ≤ (x + y) ^ 2 := by
  have h1 : ∀ ε : ℝ, 0 < ε → a ≤ (x + ε + (y + ε)) ^ 2 := fun ε hε => by
    have hx' : 0 < x + ε := by linarith
    have hy' : 0 < y + ε := by linarith
    refine (h ((y + ε) / (x + ε)) (div_pos hy' hx')).trans ?_
    have h2 : (1 + (y + ε) / (x + ε)) * x ^ 2 + (1 + ((y + ε) / (x + ε))⁻¹) * y ^ 2 ≤
        (1 + (y + ε) / (x + ε)) * (x + ε) ^ 2 + (1 + ((y + ε) / (x + ε))⁻¹) * (y + ε) ^ 2 := by
      gcongr <;> linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : Tendsto (fun ε : ℝ => (x + ε + (y + ε)) ^ 2) (𝓝[>] 0) (𝓝 ((x + 0 + (y + 0)) ^ 2)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (x + ε + (y + ε)) ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [add_zero, add_zero] at h2
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h1 ε hε)

end Real
