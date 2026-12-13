/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fatou's lemma for the Bochner integral of non-negative functions

## Main statements

* `MeasureTheory.integrable_of_tendsto_ae_of_integral_le`: the almost everywhere limit of
  non-negative integrable functions with bounded integrals is integrable.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- If `fₙ ≥ 0` are integrable with `∫ fₙ ≤ C` and `fₙ → f` almost everywhere, then `f` is
integrable. -/
theorem integrable_of_tendsto_ae_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ) (hf₀ : ∀ n, 0 ≤ᵐ[μ] f n)
    (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf n).1) h, ?_⟩
  have hb (n : ℕ) : ∫⁻ x, ‖f n x‖ₑ ∂μ ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf n)]
    refine ENNReal.ofReal_le_ofReal ((integral_congr_ae ?_).trans_le (hC n))
    filter_upwards [hf₀ n] with x hx using Real.norm_of_nonneg hx
  calc ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, liminf (fun n ↦ ‖f n x‖ₑ) atTop ∂μ :=
        lintegral_congr_ae (by filter_upwards [h] with x hx using hx.eNorm.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).1.aemeasurable.eNorm
    _ ≤ ENNReal.ofReal C := liminf_le_of_le (by isBoundedDefault) fun b hb' ↦
        let ⟨n, hn⟩ := hb'.exists
        hn.trans (hb n)
    _ < ∞ := ENNReal.ofReal_lt_top

end MeasureTheory
