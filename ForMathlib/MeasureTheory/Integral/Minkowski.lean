/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The square root of an integral and the triangle inequality

If `√f ≤ √g + √h` at almost every point, then `√(∫ f) ≤ √(∫ g) + √(∫ h)`. This is Minkowski's
inequality in `L²` for `√g` and `√h`. It is stated for `g` and `h` themselves, since in the
applications `f = δ(a, c)²`, `g = δ(a, b)²`, `h = δ(b, c)²` with a family of metrics `δ`: then
`√(∫ δ²)` satisfies the triangle inequality.

## Main statements

* `MeasureTheory.sqrt_integral_le_add`: the statement for integrals;
* `Real.sqrt_tsum_le_add`: the statement for sums over a countable type.
-/

public section

open MeasureTheory Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}

/-- Cauchy–Schwarz for square roots: `∫ √g √h ≤ √(∫ g) √(∫ h)`. -/
theorem integral_sqrt_mul_sqrt_le (hg : Integrable g μ) (hh : Integrable h μ) (hg₀ : 0 ≤ᵐ[μ] g)
    (hh₀ : 0 ≤ᵐ[μ] h) : ∫ x, √(g x) * √(h x) ∂μ ≤ √(∫ x, g x ∂μ) * √(∫ x, h x ∂μ) := by
  have hL {k : α → ℝ} (hk : Integrable k μ) (hk₀ : 0 ≤ᵐ[μ] k) :
      MemLp (fun x ↦ √(k x)) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (continuous_sqrt.comp_aestronglyMeasurable hk.1)]
    refine hk.congr ?_
    filter_upwards [hk₀] with x hx using (sq_sqrt hx).symm
  have hI {k : α → ℝ} (hk₀ : 0 ≤ᵐ[μ] k) :
      (∫ x, √(k x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = √(∫ x, k x ∂μ) := by
    rw [← sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hk₀] with x hx
    rw [rpow_two, sq_sqrt hx]
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg HolderConjugate.two_two
    (.of_forall fun _ ↦ sqrt_nonneg _) (.of_forall fun _ ↦ sqrt_nonneg _)
    (hL hg hg₀) (hL hh hh₀)).trans_eq ?_
  rw [hI hg₀, hI hh₀]

/-- **Minkowski's inequality**: if `√f ≤ √g + √h` almost everywhere, then
`√(∫ f) ≤ √(∫ g) + √(∫ h)`. -/
theorem sqrt_integral_le_add (hg : Integrable g μ) (hh : Integrable h μ) (hg₀ : 0 ≤ᵐ[μ] g)
    (hh₀ : 0 ≤ᵐ[μ] h) (hfgh : ∀ᵐ x ∂μ, √(f x) ≤ √(g x) + √(h x)) :
    √(∫ x, f x ∂μ) ≤ √(∫ x, g x ∂μ) + √(∫ x, h x ∂μ) := by
  by_cases hf : Integrable f μ
  swap
  · rw [integral_undef hf, sqrt_zero]
    positivity
  -- `√g √h` is integrable, being at most `(g + h) / 2`
  have hgh : Integrable (fun x ↦ √(g x) * √(h x)) μ := by
    refine ((hg.add hh).div_const 2).mono' ((continuous_sqrt.comp_aestronglyMeasurable hg.1).mul
      (continuous_sqrt.comp_aestronglyMeasurable hh.1)) ?_
    filter_upwards [hg₀, hh₀] with x h₁ h₂
    rw [norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (√(g x) - √(h x)), sq_sqrt h₁, sq_sqrt h₂]
  refine sqrt_le_left (by positivity) |>.2 ?_
  calc ∫ x, f x ∂μ ≤ ∫ x, (g x + h x + 2 * (√(g x) * √(h x))) ∂μ := by
        refine integral_mono_ae hf ((hg.add hh).add (hgh.const_mul 2)) ?_
        filter_upwards [hg₀, hh₀, hfgh] with x h₁ h₂ h₃
        have := (sqrt_le_left (by positivity)).1 h₃
        nlinarith [sq_sqrt h₁, sq_sqrt h₂]
    _ = ∫ x, g x ∂μ + ∫ x, h x ∂μ + 2 * ∫ x, √(g x) * √(h x) ∂μ := by
        have h₁ : Integrable (fun x ↦ g x + h x) μ := hg.add hh
        rw [integral_add h₁ (hgh.const_mul 2), integral_const_mul, integral_add hg hh]
    _ ≤ (√(∫ x, g x ∂μ) + √(∫ x, h x ∂μ)) ^ 2 := by
        have := integral_sqrt_mul_sqrt_le hg hh hg₀ hh₀
        nlinarith [sq_sqrt (integral_nonneg_of_ae hg₀), sq_sqrt (integral_nonneg_of_ae hh₀)]

end MeasureTheory

namespace Real

/-- **Minkowski's inequality** for sums: if `√f ≤ √g + √h`, then `√(∑ f) ≤ √(∑ g) + √(∑ h)`. -/
theorem sqrt_tsum_le_add {ι : Type*} [Countable ι] {f g h : ι → ℝ} (hg : Summable g)
    (hh : Summable h) (hg₀ : ∀ i, 0 ≤ g i) (hh₀ : ∀ i, 0 ≤ h i)
    (hfgh : ∀ i, √(f i) ≤ √(g i) + √(h i)) : √(∑' i, f i) ≤ √(∑' i, g i) + √(∑' i, h i) := by
  by_cases hf : Summable f
  swap
  · rw [tsum_eq_zero_of_not_summable hf, sqrt_zero]
    positivity
  let _ : MeasurableSpace ι := ⊤
  have hint {φ : ι → ℝ} (h : Summable φ) : ∫ i, φ i ∂.count = ∑' i, φ i := by
    rw [integral_countable (integrable_count_iff.2 h.abs)]
    simp [Measure.real]
  rw [← hint hf, ← hint hg, ← hint hh]
  exact sqrt_integral_le_add (integrable_count_iff.2 hg.abs) (integrable_count_iff.2 hh.abs)
    (ae_of_all _ hg₀) (ae_of_all _ hh₀) (ae_of_all _ hfgh)

end Real
