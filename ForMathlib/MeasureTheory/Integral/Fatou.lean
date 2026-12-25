/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fatou's lemma for the Bochner integral of non-negative functions

## Main statements

* `MeasureTheory.integrable_of_tendsto_ae_of_integral_le`: the almost everywhere limit of
  non-negative integrable functions with bounded integrals is integrable.
* `MeasureTheory.integrable_and_integral_le_of_tendsto_ae`: moreover the bound on the integrals
  passes to the limit.
* `MeasureTheory.tendsto_integral_of_tendsto_integral_add`: if two sequences of non-negative
  functions converge almost everywhere and the integrals of their sums converge to the integral of
  the sum of the limits, the integrals of each sequence converge to the integral of its limit.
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

/-- **Fatou's lemma**: if `fₙ ≥ 0` are integrable with `∫ fₙ ≤ C` and `fₙ → g` almost everywhere,
then `g` is integrable and `∫ g ≤ C`. -/
theorem integrable_and_integral_le_of_tendsto_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ) (hf₀ : ∀ n, 0 ≤ᵐ[μ] f n)
    (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have hg := integrable_of_tendsto_ae_of_integral_le hf hf₀ hC h
  have hg₀ : 0 ≤ᵐ[μ] g := by
    filter_upwards [h, ae_all_iff.2 hf₀] with x hx h₀ using ge_of_tendsto' hx h₀
  refine ⟨hg, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg₀ hg.1]
  refine ENNReal.toReal_le_of_le_ofReal ((integral_nonneg_of_ae (hf₀ 0)).trans (hC 0)) ?_
  calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop ∂μ :=
        lintegral_congr_ae (by
          filter_upwards [h] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).1.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal C := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        refine hn.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hf₀ n)]
        exact ENNReal.ofReal_le_ofReal (hC n)

/-- If the integrals of `f n + g n` converge to the integral of `F + G` for non-negative functions
with `f n → F` and `g n → G` almost everywhere, the integrals of `f n` converge to the integral
of `F`. -/
theorem tendsto_integral_of_tendsto_integral_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {F G : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hF : Integrable F μ) (hG : Integrable G μ) (hf₀ : ∀ n, 0 ≤ᵐ[μ] f n) (hg₀ : ∀ n, 0 ≤ᵐ[μ] g n)
    (hF₀ : 0 ≤ᵐ[μ] F) (hG₀ : 0 ≤ᵐ[μ] G)
    (hfF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hgG : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)))
    (h : Tendsto (fun n ↦ ∫ x, (f n x + g n x) ∂μ) atTop (𝓝 (∫ x, (F x + G x) ∂μ))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  -- by dominated convergence, the integrals of the minimum with the limit converge
  have key {f : ℕ → α → ℝ} {F : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ)
      (hf₀ : ∀ n, 0 ≤ᵐ[μ] f n) (hF₀ : 0 ≤ᵐ[μ] F)
      (hfF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
      Tendsto (fun n ↦ ∫ x, min (f n x) (F x) ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence F (fun n ↦ ((hf n).inf hF).1) hF
      (fun n ↦ ?_) ?_
    · filter_upwards [hf₀ n, hF₀] with x h₁ h₂
      rw [Real.norm_of_nonneg (le_min h₁ h₂)]
      exact min_le_right _ _
    · filter_upwards [hfF] with x hx
      simpa using hx.min (tendsto_const_nhds (x := F x))
  have hm := key hf hF hf₀ hF₀ hfF
  have hm' := key hg hG hg₀ hG₀ hgG
  have hle {f : α → ℝ} {F : α → ℝ} (hf : Integrable f μ) (hF : Integrable F μ) :
      ∫ x, min (f x) (F x) ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono (hf.inf hF) hf fun x ↦ min_le_left _ _
  rw [integral_add hF hG] at h
  have hu := h.sub hm'
  rw [add_sub_cancel_right] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm hu (fun n ↦ hle (hf n) hF) fun n ↦ ?_
  have h₁ := hle (hg n) hG
  simp only [integral_add (hf n) (hg n)]
  linarith

end MeasureTheory
