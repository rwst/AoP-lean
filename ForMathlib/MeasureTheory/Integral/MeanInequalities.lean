/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Cauchy–Schwarz for a function and its reciprocal

For `g : α → ℝ≥0∞` with `0 < g < ∞` almost everywhere, `ν(univ)² ≤ (∫ g⁻¹) (∫ g)`. This is
Hölder's inequality `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2`, applied to
`g^(-1/2)` and `g^(1/2)`.

## Main results

* `ENNReal.measure_univ_sq_le_lintegral_inv_mul_lintegral`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace ENNReal

/-- **Cauchy–Schwarz** in the form `ν(univ)² ≤ (∫ g⁻¹) (∫ g)` for `0 < g < ∞` a.e. -/
theorem measure_univ_sq_le_lintegral_inv_mul_lintegral {α : Type*} {mα : MeasurableSpace α}
    {ν : Measure α} {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) (h0 : ∀ᵐ x ∂ν, g x ≠ 0)
    (htop : ∀ᵐ x ∂ν, g x ≠ ∞) :
    ν univ ^ 2 ≤ (∫⁻ x, (g x)⁻¹ ∂ν) * ∫⁻ x, g x ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (hg.pow_const (-(1 / 2) : ℝ)) (hg.pow_const ((1 / 2) : ℝ))
  have h1 : ∫⁻ x, ((fun x ↦ g x ^ (-(1 / 2) : ℝ)) * fun x ↦ g x ^ ((1 / 2) : ℝ)) x ∂ν =
      ν univ := by
    rw [← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [h0, htop] with x hx0 hxtop
    simp [← ENNReal.rpow_add _ _ hx0 hxtop]
  have ea (x : α) : (g x ^ (-(1 / 2) : ℝ)) ^ (2 : ℝ) = (g x)⁻¹ := by
    rw [← ENNReal.rpow_mul]; norm_num [ENNReal.rpow_neg_one]
  have eb (x : α) : (g x ^ ((1 / 2) : ℝ)) ^ (2 : ℝ) = g x := by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [h1] at h
  simp only [ea, eb] at h
  calc ν univ ^ 2
      ≤ ((∫⁻ x, (g x)⁻¹ ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂ν) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ x, (g x)⁻¹ ∂ν) * ∫⁻ x, g x ∂ν := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

end ENNReal
