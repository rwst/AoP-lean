/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Cauchy–Schwarz for lower Lebesgue integrals

Forms of Hölder's inequality `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2`, squared so
that no `rpow` appears:

* `(∫ f g)² ≤ (∫ f²) (∫ g²)`;
* `(∫ f w)² ≤ (∫ f² w) (∫ w)`, a weighted form, from `f w = (f w^{1/2}) w^{1/2}`;
* `ν(univ)² ≤ (∫ g⁻¹) (∫ g)` for `0 < g < ∞` almost everywhere, from `g^(-1/2)` and `g^(1/2)`.

## Main results

* `ENNReal.sq_lintegral_mul_le`, and for weighted sums `ENNReal.sq_tsum_mul_le`;
* `ENNReal.sq_lintegral_mul_le_weighted`;
* `ENNReal.measure_univ_sq_le_lintegral_inv_mul_lintegral`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace ENNReal

variable {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}

/-- **Cauchy–Schwarz** for lower Lebesgue integrals: `(∫ f g)² ≤ (∫ f²) (∫ g²)`. -/
theorem sq_lintegral_mul_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ x, f x * g x ∂ν) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂ν) * ∫⁻ x, g x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply] at h
  calc (∫⁻ x, f x * g x ∂ν) ^ 2
      ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ x, f x ^ 2 ∂ν) * ∫⁻ x, g x ^ 2 ∂ν := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Cauchy–Schwarz** for weighted sums: `(∑ w a b)² ≤ (∑ w a²) (∑ w b²)`. -/
theorem sq_tsum_mul_le {κ : Type*} (w a b : κ → ℝ≥0∞) :
    (∑' i, w i * (a i * b i)) ^ 2 ≤ (∑' i, w i * a i ^ 2) * ∑' i, w i * b i ^ 2 := by
  let _ : MeasurableSpace κ := ⊤
  have h := sq_lintegral_mul_le (ν := Measure.sum fun i => w i • Measure.dirac i) (f := a) (g := b)
    (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
  simpa only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul] using h

/-- **Cauchy–Schwarz** with a weight: `(∫ f w)² ≤ (∫ f² w) (∫ w)`. -/
theorem sq_lintegral_mul_le_weighted {f w : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hw : AEMeasurable w ν) :
    (∫⁻ x, f x * w x ∂ν) ^ 2 ≤ (∫⁻ x, f x ^ 2 * w x ∂ν) * ∫⁻ x, w x ∂ν := by
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have e1 : ∫⁻ x, f x * w x ∂ν = ∫⁻ x, (f x * w x ^ (1 / 2 : ℝ)) * w x ^ (1 / 2 : ℝ) ∂ν :=
    lintegral_congr fun x ↦ by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e2 : ∫⁻ x, f x ^ 2 * w x ∂ν = ∫⁻ x, (f x * w x ^ (1 / 2 : ℝ)) ^ 2 ∂ν :=
    lintegral_congr fun x ↦ by rw [mul_pow, hsq]
  have e3 : ∫⁻ x, w x ∂ν = ∫⁻ x, (w x ^ (1 / 2 : ℝ)) ^ 2 ∂ν := by simp only [hsq]
  rw [e1, e2, e3]
  exact sq_lintegral_mul_le (hf.mul (hw.pow_const _)) (hw.pow_const _)

/-- **Cauchy–Schwarz** in the form `ν(univ)² ≤ (∫ g⁻¹) (∫ g)` for `0 < g < ∞` a.e. -/
theorem measure_univ_sq_le_lintegral_inv_mul_lintegral {g : α → ℝ≥0∞} (hg : AEMeasurable g ν)
    (h0 : ∀ᵐ x ∂ν, g x ≠ 0) (htop : ∀ᵐ x ∂ν, g x ≠ ∞) :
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
