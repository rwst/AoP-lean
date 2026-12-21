/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.Separate
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Separateness in the continuous classical ensemble spaces

The statements of the book (chapter *Ensemble spaces*) on separateness and decomposability, for the
probability densities of finite entropy with respect to a measure `μ`.

A part of a density can be split off. If `0 ≤ f ≤ a` almost everywhere, with the total probability
`m = ∫ f dμ ∈ (0, 1)`, then `a = m (f / m) + (1 - m) ((a - f) / (1 - m))`. This is a mixture in the
ensemble space, because both parts have finite entropy: `|η(x)| ≤ y + |η(y)|` for `0 ≤ x ≤ y` and
`η(x) = -x log x`. The book does not discuss this point. Two choices of `f` give the results:

* `f = min(a, b)` is a common component of `a` and `b`, unless almost everywhere one of the two
  densities vanishes;
* for `e = p a + p̄ b` with `a ≠ b`, the sample space is divided into the set `{a > b}` and its
  complement. Both have a positive probability in `e`, so `e` is a mixture of its restrictions to
  the two sets.

The measure can have atoms. The book's proof of the second statement assumes that there are none.

## Main results

* `EnsembleSpace.ContinuousClassical.exists_eq_mix`: splitting off a part of a density;
* `EnsembleSpace.ContinuousClassical.separate_iff`: two densities are separate if and only if almost
  everywhere one of them vanishes;
* `EnsembleSpace.ContinuousClassical.separate_iff_mutuallySingular`: this means that the two
  probability measures are mutually singular;
* `EnsembleSpace.ContinuousClassical.preservesSeparateness`: mixtures preserve separateness;
* `EnsembleSpace.ContinuousClassical.separatelyDecomposable`: every decomposable density is a
  mixture of two separate ones.
-/

@[expose] public section

open Convexity MeasureTheory Real Set unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A function `f` with `0 ≤ f ≤ a` has finite entropy if the density `a` has. -/
lemma integrable_negMulLog_of_le (a : Density μ) {f : Ω → ℝ} (hf : Integrable f μ)
    (h₀ : 0 ≤ᵐ[μ] f) (hfa : f ≤ᵐ[μ] a) : Integrable (fun x ↦ negMulLog (f x)) μ := by
  refine (a.integrable.add a.integrable_negMulLog.abs).mono'
    (continuous_negMulLog.comp_aestronglyMeasurable hf.1) ?_
  filter_upwards [h₀, hfa] with x h₁ h₂ using abs_negMulLog_le_add_abs h₁ h₂

/-- The density `f / ∫ f dμ`, for `f ≥ 0` with a positive integral and finite entropy. -/
private lemma exists_normalized {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f)
    (hS : Integrable (fun x ↦ negMulLog (f x)) μ) {m : ℝ} (hm : ∫ x, f x ∂μ = m) (hm₀ : 0 < m) :
    ∃ c : Density μ, c =ᵐ[μ] fun x ↦ m⁻¹ * f x :=
  ⟨_, Density.ofFun_ae (hf.const_mul m⁻¹) (nonneg_const_mul (inv_nonneg.2 hm₀.le) h₀)
    (by rw [integral_const_mul, hm, inv_mul_cancel₀ hm₀.ne'])
    (integrable_negMulLog_const_mul _ hf hS)⟩

/-- Splitting off a part `f` of a density `a`: `a = m (f / m) + (1 - m) ((a - f) / (1 - m))` with
`m = ∫ f dμ`. -/
theorem exists_eq_mix (a : Density μ) {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f)
    (hfa : f ≤ᵐ[μ] a) {p : I} (hp : ∫ x, f x ∂μ = p) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∃ c d : Density μ, (c =ᵐ[μ] fun x ↦ (p : ℝ)⁻¹ * f x) ∧
      (d =ᵐ[μ] fun x ↦ (σ p : ℝ)⁻¹ * (a x - f x)) ∧ a = mix p c d := by
  have hq₀ : 0 < (σ p : ℝ) := by rw [coe_symm_eq]; linarith
  have hg : Integrable (fun x ↦ a x - f x) μ := a.integrable.sub hf
  have hg₀ : 0 ≤ᵐ[μ] fun x ↦ a x - f x := by filter_upwards [hfa] with x hx using sub_nonneg.2 hx
  have hga : (fun x ↦ a x - f x) ≤ᵐ[μ] a := by
    filter_upwards [h₀] with x hx using sub_le_self _ hx
  obtain ⟨c, hc⟩ := exists_normalized hf h₀ (integrable_negMulLog_of_le a hf h₀ hfa) hp hp₀
  obtain ⟨d, hd⟩ := exists_normalized hg hg₀ (integrable_negMulLog_of_le a hg hg₀ hga)
    (m := σ p) (by rw [integral_sub a.integrable hf, a.integral_eq_one, hp, coe_symm_eq]) hq₀
  refine ⟨c, d, hc, hd, Density.ext ?_⟩
  filter_upwards [mix_ae p c d, hc, hd] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, mul_inv_cancel_left₀ hp₀.ne', mul_inv_cancel_left₀ hq₀.ne', add_sub_cancel]

/-- Two densities with `a ≤ b` almost everywhere are equal, since both have the integral one. -/
lemma eq_of_ae_le {a b : Density μ} (h : a ≤ᵐ[μ] b) : a = b :=
  Density.ext <| (integral_eq_iff_of_ae_le a.integrable b.integrable h).1
    (a.integral_eq_one.trans b.integral_eq_one.symm)

/-- A part `f` of a density `a`, `0 ≤ f ≤ a` with `∫ f dμ > 0`, is a component of `a` after
normalization. -/
theorem exists_isComponent (a : Density μ) {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f)
    (hfa : f ≤ᵐ[μ] a) (hm : 0 < ∫ x, f x ∂μ) :
    ∃ c : Density μ, (c =ᵐ[μ] fun x ↦ (∫ x, f x ∂μ)⁻¹ * f x) ∧ IsComponent c a := by
  have hm₁ : ∫ x, f x ∂μ ≤ 1 := a.integral_eq_one ▸ integral_mono_ae hf a.integrable hfa
  rcases hm₁.eq_or_lt with h₁ | h₁
  · refine ⟨a, ?_, .refl a⟩
    filter_upwards [(integral_eq_iff_of_ae_le hf a.integrable hfa).1
      (h₁.trans a.integral_eq_one.symm)] with x hx
    rw [h₁, inv_one, one_mul, hx]
  · obtain ⟨c, d, hc, -, h⟩ := exists_eq_mix a hf h₀ hfa (p := ⟨_, hm.le, hm₁⟩) rfl hm h₁
    exact ⟨c, hc, _, hm, d, h⟩

/-- Where `a` vanishes, its components vanish. -/
lemma ae_eq_zero_of_isComponent {a c : Density μ} (h : IsComponent c a) :
    ∀ᵐ x ∂μ, a x = 0 → c x = 0 := by
  obtain ⟨p, hp, y, rfl⟩ := h
  filter_upwards [mix_ae p c y, c.nonneg, y.nonneg] with x hx h₁ h₂ h
  rw [hx, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 h₁) (mul_nonneg (σ p).2.1 h₂)] at h
  exact (mul_eq_zero.1 h.1).resolve_left hp.ne'

/-- **Two densities are separate if and only if almost everywhere one of them vanishes.** -/
theorem separate_iff {a b : Density μ} : Separate a b ↔ ∀ᵐ x ∂μ, a x = 0 ∨ b x = 0 := by
  refine ⟨fun h ↦ ?_, fun h hab ↦ ?_⟩
  · have hf : Integrable (fun x ↦ min (a x) (b x)) μ := a.integrable.inf b.integrable
    have h₀ : 0 ≤ᵐ[μ] fun x ↦ min (a x) (b x) := by
      filter_upwards [a.nonneg, b.nonneg] with x h₁ h₂ using le_min h₁ h₂
    have hm : ∫ x, min (a x) (b x) ∂μ = 0 := by
      by_contra hm
      have hm' := (integral_nonneg_of_ae h₀).lt_of_ne' hm
      obtain ⟨c, hc, hca⟩ := exists_isComponent a hf h₀ (.of_forall fun x ↦ min_le_left _ _) hm'
      obtain ⟨d, hd, hdb⟩ := exists_isComponent b hf h₀ (.of_forall fun x ↦ min_le_right _ _) hm'
      obtain rfl : c = d := Density.ext (hc.trans hd.symm)
      exact h (hasCommonComponent_iff.2 ⟨c, hca, hdb⟩)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h₀ hf).1 hm] with x hx
    rcases min_choice (a x) (b x) with h' | h'
    · exact .inl (h' ▸ hx)
    · exact .inr (h' ▸ hx)
  · obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
    have hc : c =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h, ae_eq_zero_of_isComponent hca, ae_eq_zero_of_isComponent hcb]
        with x h₁ h₂ h₃ using h₁.elim h₂ h₃
    exact zero_ne_one ((integral_congr_ae hc).trans (by simp) |>.symm.trans c.integral_eq_one)

/-- The probability measure of a density. -/
noncomputable def Density.toMeasure (a : Density μ) : Measure Ω :=
  μ.withDensity fun x ↦ ENNReal.ofReal (a x)

/-- **Two densities are separate if and only if their probability measures are mutually
singular.** -/
theorem separate_iff_mutuallySingular {a b : Density μ} :
    Separate a b ↔ a.toMeasure ⟂ₘ b.toMeasure := by
  have hma : Measurable fun x ↦ ENNReal.ofReal (a x) :=
    (Lp.stronglyMeasurable a.toL1).measurable.ennreal_ofReal
  have hmb : Measurable fun x ↦ ENNReal.ofReal (b x) :=
    (Lp.stronglyMeasurable b.toL1).measurable.ennreal_ofReal
  have hs₀ : MeasurableSet {x | ENNReal.ofReal (a x) = 0} := hma (measurableSet_singleton 0)
  rw [separate_iff]
  refine ⟨fun h ↦ ⟨{x | ENNReal.ofReal (a x) = 0}, hs₀, ?_, ?_⟩, ?_⟩
  · rw [Density.toMeasure, withDensity_apply _ hs₀, setLIntegral_congr_fun hs₀ fun x hx ↦ hx]
    simp
  · rw [Density.toMeasure, withDensity_apply _ hs₀.compl, lintegral_eq_zero_iff hmb,
      Filter.EventuallyEq, ae_restrict_iff' hs₀.compl]
    filter_upwards [h] with x hx hxa
    rcases hx with hx | hx
    · exact absurd (by simp [hx]) hxa
    · simp [hx]
  · rintro ⟨s, hs, h₁, h₂⟩
    rw [Density.toMeasure, withDensity_apply _ hs, lintegral_eq_zero_iff hma, Filter.EventuallyEq,
      ae_restrict_iff' hs] at h₁
    rw [Density.toMeasure, withDensity_apply _ hs.compl, lintegral_eq_zero_iff hmb,
      Filter.EventuallyEq, ae_restrict_iff' hs.compl] at h₂
    filter_upwards [h₁, h₂, a.nonneg, b.nonneg] with x hx₁ hx₂ ha hb
    by_cases hx : x ∈ s
    · exact .inl (le_antisymm (ENNReal.ofReal_eq_zero.1 (hx₁ hx)) ha)
    · exact .inr (le_antisymm (ENNReal.ofReal_eq_zero.1 (hx₂ hx)) hb)

variable (μ) in
/-- **Mixtures preserve separateness** in the continuous classical ensemble spaces. -/
theorem preservesSeparateness : PreservesSeparateness (Density μ) := by
  intro e a b ha hb p
  rw [separate_iff] at ha hb ⊢
  filter_upwards [ha, hb, mix_ae p a b] with x h₁ h₂ hx
  rcases h₁ with h₁ | h₁
  · exact .inl h₁
  rcases h₂ with h₂ | h₂
  · exact .inl h₂
  · exact .inr (by rw [hx, h₁, h₂, mul_zero, mul_zero, add_zero])

/-- Where the mixture of `a` and `b` vanishes, both vanish. If this is so almost everywhere on the
set `{b < a}`, then `a ≤ b`. -/
private lemma ae_le_of_setIntegral_mix_eq_zero {p : I} (hp₀ : 0 < (p : ℝ)) {a b : Density μ}
    {s : Set Ω} (hs : MeasurableSet s) (hab : ∀ x, x ∉ s → a x ≤ b x)
    (h : ∫ x in s, mix p a b x ∂μ = 0) : a ≤ᵐ[μ] b := by
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (mix p a b).nonneg)
    (mix p a b).integrable.integrableOn, Filter.EventuallyEq, ae_restrict_iff' hs] at h
  filter_upwards [h, mix_ae p a b, a.nonneg, b.nonneg] with x h₁ h₂ ha hb
  by_cases hx : x ∈ s
  · have h₃ := h₁ hx
    rw [h₂, Pi.zero_apply, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 ha)
      (mul_nonneg (σ p).2.1 hb)] at h₃
    rw [(mul_eq_zero.1 h₃.1).resolve_left hp₀.ne']
    exact hb
  · exact hab x hx

variable (μ) in
/-- **The continuous classical ensemble spaces are separately decomposable.** -/
theorem separatelyDecomposable : SeparatelyDecomposable (Density μ) := by
  rintro _ ⟨p, hp₀, hp₁, a, b, hab, rfl⟩
  set e := mix p a b with he
  set s : Set Ω := {x | b x < a x}
  have hs : MeasurableSet s := measurableSet_lt (Lp.stronglyMeasurable b.toL1).measurable
    (Lp.stronglyMeasurable a.toL1).measurable
  have hq₀ : 0 < (σ p : ℝ) := by rw [coe_symm_eq]; linarith
  -- both parts have a positive probability
  have h₀ (t : Set Ω) : 0 ≤ ∫ x in t, e x ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae e.nonneg)
  have h₁ : 0 < ∫ x in s, e x ∂μ := (h₀ s).lt_of_ne' fun h ↦
    hab (eq_of_ae_le (ae_le_of_setIntegral_mix_eq_zero hp₀ hs (fun x hx ↦ not_lt.1 hx) h))
  have h₂ : 0 < ∫ x in sᶜ, e x ∂μ := (h₀ sᶜ).lt_of_ne' fun h ↦ by
    rw [he, mix_symm] at h
    exact hab (eq_of_ae_le (ae_le_of_setIntegral_mix_eq_zero hq₀ hs.compl
      (fun x hx ↦ (not_not.1 hx : b x < a x).le) h)).symm
  have h₃ := integral_add_compl hs e.integrable
  rw [e.integral_eq_one] at h₃
  have h₄ : ∫ x, s.indicator e x ∂μ = ∫ x in s, e x ∂μ := integral_indicator hs
  obtain ⟨c, d, hc, hd, h⟩ := exists_eq_mix e (f := s.indicator e) (e.integrable.indicator hs)
    (by filter_upwards [e.nonneg] with x hx using indicator_nonneg (fun _ _ ↦ hx) x)
    (by filter_upwards [e.nonneg] with x hx using indicator_le_self' (fun _ _ ↦ hx) x)
    (p := ⟨∫ x in s, e x ∂μ, h₁.le, by linarith⟩) h₄ h₁ (by change ∫ x in s, e x ∂μ < 1; linarith)
  refine ⟨_, h₁, by change ∫ x in s, e x ∂μ < 1; linarith, c, d, separate_iff.2 ?_, h⟩
  filter_upwards [hc, hd] with x hxc hxd
  by_cases hx : x ∈ s
  · exact .inr (by simp [hxd, hx])
  · exact .inl (by simp [hxc, hx])

end EnsembleSpace.ContinuousClassical
