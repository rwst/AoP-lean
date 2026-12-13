/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ForMathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity on `L¹` of the integral of a function of linear growth

If `φ : E × F → ℝ` is continuous and `|φ (x, y)| ≤ C (‖x‖ + ‖y‖)`, then
`(f, g) ↦ ∫ φ (f x, g x) dμ` is continuous on `L¹(μ, E) × L¹(μ, F)`, for every measure `μ`. This is
Krasnoselskii's theorem on superposition (Nemytskii) operators for `L¹`, integrated. The proof
passes to a subsequence that converges almost everywhere and uses dominated convergence with the
convergent dominating functions `C (‖fₙ‖ + ‖gₙ‖)`.

## Main statements

* `MeasureTheory.continuous_integral_comp₂`
-/

public section

open Filter Topology

namespace MeasureTheory

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- If `φ` is continuous with `|φ (x, y)| ≤ C (‖x‖ + ‖y‖)`, then `(f, g) ↦ ∫ φ (f x, g x) dμ` is
continuous on `L¹ × L¹`. -/
theorem continuous_integral_comp₂ {φ : E × F → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ x y, |φ (x, y)| ≤ C * (‖x‖ + ‖y‖)) :
    Continuous fun q : Lp E 1 μ × Lp F 1 μ ↦ ∫ x, φ (q.1 x, q.2 x) ∂μ := by
  refine continuous_iff_continuousAt.2 fun q ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h₁ : Tendsto (fun n ↦ (ns n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hns
  have h₂ : Tendsto (fun n ↦ (ns n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hns
  obtain ⟨ms, hms, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₂.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  have hk := hms.tendsto_atTop.comp hks.tendsto_atTop
  refine ⟨ms ∘ ks, ?_⟩
  have hL₁ : Tendsto (fun n ↦ ‖(ns (ms (ks n))).1 - q.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (h₁.comp hk)
  have hL₂ : Tendsto (fun n ↦ ‖(ns (ms (ks n))).2 - q.2‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (h₂.comp hk)
  have hint (r : Lp E 1 μ × Lp F 1 μ) : Integrable (fun x ↦ C * (‖r.1 x‖ + ‖r.2 x‖)) μ :=
    ((L1.integrable_coeFn r.1).norm.add (L1.integrable_coeFn r.2).norm).const_mul C
  refine tendsto_integral_of_dominated_of_tendsto_L1
    (H := fun n x ↦ C * (‖(ns (ms (ks n))).1 x‖ + ‖(ns (ms (ks n))).2 x‖))
    (h := fun x ↦ C * (‖q.1 x‖ + ‖q.2 x‖))
    (fun n ↦ hφ.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).prodMk
      (Lp.aestronglyMeasurable _))) (fun n ↦ hint _) (hint q)
    (fun n ↦ ae_of_all _ fun x ↦ hC _ _) ?_ ?_ ?_
  · filter_upwards [hae₁, hae₂] with x hx hy
    exact (hφ.tendsto _).comp ((hx.comp hks.tendsto_atTop).prodMk_nhds hy)
  · filter_upwards [hae₁, hae₂] with x hx hy
    exact ((hx.comp hks.tendsto_atTop).norm.add hy.norm).const_mul C
  · have hlim := (hL₁.add hL₂).const_mul |C|
    rw [add_zero, mul_zero] at hlim
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
      ← integral_add (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm,
      ← integral_const_mul]
    refine integral_mono_ae ((hint _).sub (hint q)).abs
      (((L1.integrable_coeFn _).norm.add (L1.integrable_coeFn _).norm).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (ns (ms (ks n))).1 q.1, Lp.coeFn_sub (ns (ms (ks n))).2 q.2]
      with x hx hy
    rw [hx, hy, Pi.sub_apply, Pi.sub_apply, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (abs_norm_sub_norm_le _ _) (abs_norm_sub_norm_le _ _))

end MeasureTheory
