/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.StatisticalProperty
import EnsembleSpace.BoundedQuantity
import EnsembleSpace.ContinuousClassical.MixingDistance
import EnsembleSpace.MixingDistanceContinuity
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator

/-!
# Bounded statistical quantities of the continuous classical spaces are expectations

From the section *Statistical quantities* of the chapter *Ensemble spaces* of *Assumptions of
Physics*, continuous classical case. A random variable is a measurable function `f : Ω → ℝ` on the
phase space. Its expectation in the density `ρ` is `∫ f ρ dμ`. The statistical quantities with
values in `[lo, hi]` are exactly the expectations of the random variables with values in `[lo, hi]`.

**Proof.** The book extends an affine function to `L¹(μ)` by its values at the normalized positive
and negative parts, and uses that it is defined on all probability densities. An ensemble space has
only the densities of finite entropy. Here the extension uses differences of ensembles instead
(`EnsembleSpace.exists_strongDual_add_const`), and it determines the quantity up to a constant:
`F(ρ) = φ(ρ) + c`, with a continuous linear functional `φ` on `L¹(μ)`. By the duality of `L¹` and
`L^∞`, `φ` is the integral against a bounded function `g`. So `F` is the expectation of `f = g + c`.
The value of `F` at the uniform distribution on a set of finite volume is the mean of `f` on this
set. All these means lie in `[lo, hi]`, hence so does `f`, almost everywhere.

The bound cannot be omitted, see `EnsembleSpace.ContinuousClassical.UnboundedQuantity`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.expectation f a`.

## Main results

* `EnsembleSpace.ContinuousClassical.isStatisticalQuantity_expectation`;
* `EnsembleSpace.ContinuousClassical.exists_eq_expectation_of_affine`;
* `EnsembleSpace.ContinuousClassical.isStatisticalQuantity_and_mem_Icc_iff`: the statement of the
  book;
* `EnsembleSpace.ContinuousClassical.ae_eq_of_expectation_eq`: the random variable is unique up to
  null sets;
* `EnsembleSpace.ContinuousClassical.exists_isStatisticalQuantity_ne`: bounded statistical
  quantities separate ensembles.
-/

@[expose] public noncomputable section

open Convexity MeasureTheory Set unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The expectation `∫ f ρ dμ` of the random variable `f` in the density `ρ`. -/
def expectation (f : Ω → ℝ) (a : Density μ) : ℝ := ∫ x, f x * a x ∂μ

/-- A bounded random variable has an expectation in every density. -/
lemma integrable_mul_of_abs_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, |f x| ≤ M) (a : Density μ) : Integrable (fun x ↦ f x * a x) μ :=
  a.integrable.bdd_mul hf hM

/-- The expectation respects mixing. -/
lemma expectation_mix {f : Ω → ℝ} (p : I) {a b : Density μ}
    (ha : Integrable (fun x ↦ f x * a x) μ) (hb : Integrable (fun x ↦ f x * b x) μ) :
    expectation f (mix p a b) = p * expectation f a + σ p * expectation f b := by
  rw [expectation, expectation, expectation, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ha.const_mul _) (hb.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [mix_ae p a b] with x hx
  rw [hx]
  ring

lemma abs_le_of_mem_Icc {x lo hi : ℝ} (h : x ∈ Icc lo hi) : |x| ≤ max |lo| |hi| :=
  abs_le_max_abs_abs h.1 h.2

/-- The expectation lies between the bounds of the random variable. -/
lemma expectation_mem_Icc {f : Ω → ℝ} (hf : Measurable f) {lo hi : ℝ}
    (hI : ∀ x, f x ∈ Icc lo hi) (a : Density μ) : expectation f a ∈ Icc lo hi := by
  have h := integrable_mul_of_abs_le (μ := μ) hf.aestronglyMeasurable
    (.of_forall fun x ↦ abs_le_of_mem_Icc (hI x)) a
  have h₁ (c : ℝ) : ∫ x, c * a x ∂μ = c := by rw [integral_const_mul, a.integral_eq_one, mul_one]
  constructor
  · rw [← h₁ lo]
    refine integral_mono_ae (a.integrable.const_mul lo) h ?_
    filter_upwards [a.nonneg] with x hx using mul_le_mul_of_nonneg_right (hI x).1 hx
  · rw [← h₁ hi]
    refine integral_mono_ae h (a.integrable.const_mul hi) ?_
    filter_upwards [a.nonneg] with x hx using mul_le_mul_of_nonneg_right (hI x).2 hx

/-- The expectation in the uniform distribution on a set of volume `V` is the mean over the set. -/
lemma expectation_uniform (f : Ω → ℝ) {s : Set Ω} (hs : MeasurableSet s) (h₀ : μ s ≠ 0)
    (hT : μ s ≠ ∞) :
    expectation f (uniform s hs h₀ hT) = (μ.real s)⁻¹ * ∫ x in s, f x ∂μ := by
  rw [← integral_const_mul, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [uniform_ae hs h₀ hT] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs, mul_comm]

/-- If all expectations of `f` are non-negative, so is `f`, almost everywhere. -/
lemma ae_nonneg_of_expectation_nonneg [SigmaFinite μ] {f : Ω → ℝ}
    (hf : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn f s μ)
    (h : ∀ a : Density μ, 0 ≤ expectation f a) : 0 ≤ᵐ[μ] f := by
  refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite hf fun s hs hT ↦ ?_
  rcases eq_or_ne (μ s) 0 with h₀ | h₀
  · rw [setIntegral_measure_zero _ h₀]
  · have := h (uniform s hs h₀ hT.ne)
    rw [expectation_uniform] at this
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 (ENNReal.toReal_pos h₀ hT.ne))).1 this

/-- **The random variable is determined by its expectations**, up to null sets. -/
theorem ae_eq_of_expectation_eq [SigmaFinite μ] {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {M : ℝ} (hfM : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hgM : ∀ᵐ x ∂μ, |g x| ≤ M) (h : ∀ a : Density μ, expectation f a = expectation g a) :
    f =ᵐ[μ] g := by
  have key {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
      (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) (hgM : ∀ᵐ x ∂μ, |g x| ≤ M)
      (h : ∀ a : Density μ, expectation f a = expectation g a) : f ≤ᵐ[μ] g := by
    have : 0 ≤ᵐ[μ] fun x ↦ g x - f x := by
      refine ae_nonneg_of_expectation_nonneg (fun s hs hT ↦ ?_) fun a ↦ ?_
      · exact (IntegrableOn.of_bound hT hg.restrict M (ae_restrict_of_ae hgM)).sub
          (IntegrableOn.of_bound hT hf.restrict M (ae_restrict_of_ae hfM))
      · simp only [expectation, sub_mul]
        rw [integral_sub (integrable_mul_of_abs_le hg hgM a) (integrable_mul_of_abs_le hf hfM a)]
        exact (sub_eq_zero.2 (h a).symm).ge
    filter_upwards [this] with x hx using sub_nonneg.1 hx
  exact (key hf hg hfM hgM h).antisymm (key hg hf hgM hfM fun a ↦ (h a).symm)

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- The expectation of a bounded random variable is a statistical quantity. -/
theorem isStatisticalQuantity_expectation {f : Ω → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : IsStatisticalQuantity (expectation (μ := μ) f) := by
  have hI (a : Density μ) := expectation_mem_Icc hf (fun x ↦ abs_le.1 (hM x)) a
  have hi (a : Density μ) :=
    integrable_mul_of_abs_le hf.aestronglyMeasurable (.of_forall hM) a
  have hm (p : I) (a b : Density μ) := expectation_mix (f := f) p (hi a) (hi b)
  exact ⟨continuous_of_affine (continuous_mixingDistance_iff.1 continuous_mixingDistance)
    hm (fun a ↦ (hI a).1) fun a ↦ (hI a).2, hm⟩

/-- **An affine function with values in `[lo, hi]` is the expectation of a random variable with
values in `[lo, hi]`.** Its continuity is not needed. -/
theorem exists_eq_expectation_of_affine {F : Density μ → ℝ}
    (hF : ∀ (p : I) (a b : Density μ), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hI : ∀ a, F a ∈ Icc lo hi) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc lo hi) ∧ F = expectation f := by
  obtain ⟨φ, c, hφ⟩ := exists_strongDual_add_const (T := Density.toL1 (μ := μ)) toL1_mix
    (K := 1 / 2) (fun a b ↦ by rw [mixingDistance_eq_norm]; linarith) hF (fun a ↦ (hI a).1)
    fun a ↦ (hI a).2
  obtain ⟨g, hg, hgb, hφg⟩ :=
    (TauCeti.hasRNPWith_rclike ℝ μ).exists_apply_eq_integral_smul φ
  -- `F` is the expectation of `h = g + c`
  set h : Ω → ℝ := fun x ↦ g x + c
  have hm : AEStronglyMeasurable h μ := hg.add aestronglyMeasurable_const
  have hb : ∀ᵐ x ∂μ, |h x| ≤ ‖φ‖ + |c| := by
    filter_upwards [hgb] with x hx
    exact (abs_add_le _ _).trans (add_le_add_left hx _)
  have hFh (a : Density μ) : F a = expectation h a := by
    have h₁ : Integrable (fun x ↦ g x * a x) μ := integrable_mul_of_abs_le hg hgb a
    simp only [expectation, h, add_mul]
    rw [hφ, hφg, integral_add h₁ (a.integrable.const_mul c), integral_const_mul, a.integral_eq_one,
      mul_one]
    simp only [smul_eq_mul, mul_comm]
  have hloc (s : Set Ω) (hT : μ s < ∞) : IntegrableOn h s μ :=
    IntegrableOn.of_bound hT hm.restrict _ (ae_restrict_of_ae hb)
  have hc (t : ℝ) (a : Density μ) : expectation (fun x ↦ h x - t) a = F a - t := by
    simp only [expectation, sub_mul]
    rw [integral_sub (integrable_mul_of_abs_le hm hb a) (a.integrable.const_mul t),
      integral_const_mul, a.integral_eq_one, mul_one, hFh, expectation]
  -- the means of `h` over sets of finite volume are values of `F`
  have hlo : ∀ᵐ x ∂μ, lo ≤ h x := by
    have := ae_nonneg_of_expectation_nonneg (μ := μ) (f := fun x ↦ h x - lo)
      (fun s _ hT ↦ (hloc s hT).sub (integrableOn_const hT.ne))
      fun a ↦ by rw [hc]; exact sub_nonneg.2 (hI a).1
    filter_upwards [this] with x hx using sub_nonneg.1 hx
  have hhi : ∀ᵐ x ∂μ, h x ≤ hi := by
    have := ae_nonneg_of_expectation_nonneg (μ := μ) (f := fun x ↦ -(h x - hi))
      (fun s _ hT ↦ ((hloc s hT).sub (integrableOn_const hT.ne)).neg) fun a ↦ by
        have : expectation (fun x ↦ -(h x - hi)) a = -expectation (fun x ↦ h x - hi) a := by
          simp only [expectation, neg_mul, integral_neg]
        rw [this, hc]
        linarith [(hI a).2]
    filter_upwards [this] with x hx
    have : 0 ≤ -(h x - hi) := hx
    linarith
  -- a measurable version with values in `[lo, hi]`
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (Density μ))
  have hle : lo ≤ hi := (hI a₀).1.trans (hI a₀).2
  refine ⟨fun x ↦ max lo (min hi (hm.mk h x)),
    measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable),
    fun x ↦ ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩, funext fun a ↦ (hFh a).trans ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [hm.ae_eq_mk, hlo, hhi] with x h₁ h₂ h₃
  rw [← h₁, min_eq_right h₃, max_eq_right h₂]

/-- **The statistical quantities with values in `[lo, hi]` are exactly the expectations of the
random variables with values in `[lo, hi]`.** -/
theorem isStatisticalQuantity_and_mem_Icc_iff {F : Density μ → ℝ} {lo hi : ℝ} :
    (IsStatisticalQuantity F ∧ ∀ a, F a ∈ Icc lo hi) ↔
      ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc lo hi) ∧ F = expectation f := by
  constructor
  · rintro ⟨hF, hI⟩
    exact exists_eq_expectation_of_affine hF.map_mix hI
  · rintro ⟨f, hf, hI, rfl⟩
    exact ⟨isStatisticalQuantity_expectation hf fun x ↦ abs_le_of_mem_Icc (hI x),
      expectation_mem_Icc hf hI⟩

/-- **Bounded statistical quantities separate ensembles.** One with values in `[0, 1]`, the
probability of an event, suffices. -/
theorem exists_isStatisticalQuantity_ne {a b : Density μ} (h : a ≠ b) :
    ∃ F : Density μ → ℝ, IsStatisticalQuantity F ∧ (∀ c, F c ∈ Icc 0 1) ∧ F a ≠ F b := by
  set A := {x | b x < a x}
  have hA : MeasurableSet A := measurableSet_lt a b
  have hf : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hI (x : Ω) : A.indicator (fun _ ↦ (1 : ℝ)) x ∈ Icc 0 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hP (c : Density μ) : expectation (A.indicator fun _ ↦ (1 : ℝ)) c = prob c A := by
    rw [prob, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  refine ⟨_, isStatisticalQuantity_expectation hf fun x ↦ abs_le_of_mem_Icc (hI x),
    expectation_mem_Icc hf hI, fun he ↦ h (eq_of_mixingDistance_eq_zero ?_)⟩
  rw [hP, hP] at he
  rw [← prob_sub_prob_eq_mixingDistance, sub_eq_zero]
  exact he

end EnsembleSpace.ContinuousClassical
