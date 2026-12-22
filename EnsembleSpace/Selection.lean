/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.CommonSplit
public import EnsembleSpace.Reducible
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ensemble spaces closed under selection

Theorem 11 and Corollary 12 of `book-problems/ES4/ES4-op1-op1.tex`. The ensembles are probability
densities with respect to a measure `μ`, and the space is *closed under selection*: with `ρ` it
contains every probability density `σ ≤ C ρ`. So one may keep an instance of a preparation with a
probability that depends on its outcome, and discard it otherwise. The entropy and the topology are
any that satisfy the axioms. The measure `μ` is arbitrary; with the counting measure the ensembles are
discrete distributions.

Then the mixing distance is the total variation distance, and two ensembles are separate if and only if
almost everywhere one of the densities vanishes. If separate ensembles are orthogonal, every two
distinct ensembles `a`, `b` are split by the question "is the outcome in `{b < a}`?", and the split is
separating. So the Pinsker-type inequality of the standard cases holds, the mixing distance is
continuous, and the space is reducible.

## Main definitions

* `EnsembleSpace.SelectionRep X μ`: a representation of the convex space `X` by probability densities
  for `μ`, closed under selection.

## Main results

* `EnsembleSpace.SelectionRep.mixingDistance_eq`: Theorem 11(a);
* `EnsembleSpace.SelectionRep.separate_iff`: Theorem 11(b);
* `EnsembleSpace.SelectionRep.hasSeparatingSplit`, `EnsembleSpace.SelectionRep.le_mixingEntropy`,
  `EnsembleSpace.SelectionRep.continuous_mixingDistance`, `EnsembleSpace.SelectionRep.isReducible`:
  Theorem 11(c);
* `EnsembleSpace.SelectionRep.tfae`: Corollary 12.
-/

@[expose] public noncomputable section

open Convexity MeasureTheory Real Set unitInterval

namespace EnsembleSpace

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A representation of the convex space `X` by probability densities for `μ` that respects mixtures,
is injective, and is closed under selection: condition (H) of `ES4-op1-op1`. -/
structure SelectionRep (X : Type*) [ConvexSpace ℝ X] (μ : Measure Ω) where
  /-- The probability density of an ensemble. -/
  density : X → Ω → ℝ
  integrable (a : X) : Integrable (density a) μ
  nonneg (a : X) : 0 ≤ᵐ[μ] density a
  integral_eq_one (a : X) : ∫ x, density a x ∂μ = 1
  density_mix (p : I) (a b : X) :
    density (mix p a b) =ᵐ[μ] fun x ↦ p * density a x + σ p * density b x
  ext {a b : X} : density a =ᵐ[μ] density b → a = b
  /-- With `ρ` the space contains every probability density `σ ≤ C ρ`. -/
  exists_of_le (a : X) (f : Ω → ℝ) (C : ℝ) : Integrable f μ → 0 ≤ᵐ[μ] f → ∫ x, f x ∂μ = 1 →
    (f ≤ᵐ[μ] fun x ↦ C * density a x) → ∃ c : X, density c =ᵐ[μ] f

namespace SelectionRep

variable {X : Type*} [ConvexSpace ℝ X] {μ : Measure Ω} (R : SelectionRep X μ)

/-! ### Selected parts -/

/-- A part `0 ≤ f ≤ a` of a density with the integral `m > 0` is an ensemble after normalization. -/
lemma exists_normalized (a : X) {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f)
    (hfa : f ≤ᵐ[μ] R.density a) {m : ℝ} (hm : ∫ x, f x ∂μ = m) (hm₀ : 0 < m) :
    ∃ c : X, ∀ᵐ x ∂μ, m * R.density c x = f x := by
  obtain ⟨c, hc⟩ := R.exists_of_le a (fun x ↦ m⁻¹ * f x) m⁻¹ (hf.const_mul _)
    (by filter_upwards [h₀] with x hx using mul_nonneg (inv_nonneg.2 hm₀.le) hx)
    (by rw [integral_const_mul, hm, inv_mul_cancel₀ hm₀.ne'])
    (by filter_upwards [hfa] with x hx using mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hm₀.le))
  exact ⟨c, by filter_upwards [hc] with x hx; rw [hx, mul_inv_cancel_left₀ hm₀.ne']⟩

lemma integral_const_mul_density (r : ℝ) (a : X) : ∫ x, r * R.density a x ∂μ = r := by
  rw [integral_const_mul, R.integral_eq_one, mul_one]

/-- An ensemble is a mixture if its density is. -/
lemma eq_mix {a c d : X} {p : I}
    (h : ∀ᵐ x ∂μ, R.density a x = p * R.density c x + σ p * R.density d x) : a = mix p c d :=
  R.ext (Filter.EventuallyEq.trans h (R.density_mix p c d).symm)

/-- Where `a` vanishes, its components vanish. -/
lemma ae_eq_zero_of_isComponent {a c : X} (h : IsComponent c a) :
    ∀ᵐ x ∂μ, R.density a x = 0 → R.density c x = 0 := by
  obtain ⟨p, hp, y, rfl⟩ := h
  filter_upwards [R.density_mix p c y, R.nonneg c, R.nonneg y] with x hx h₁ h₂ h
  rw [hx, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 h₁) (mul_nonneg (σ p).2.1 h₂)] at h
  exact (mul_eq_zero.1 h.1).resolve_left hp.ne'

/-- A part `0 ≤ f ≤ a` of a density with the integral `m > 0` is, normalized, a component of `a`. -/
lemma isComponent_of_le {a c : X} {f : Ω → ℝ} (h₀ : 0 ≤ᵐ[μ] f) (hfa : f ≤ᵐ[μ] R.density a) {m : ℝ}
    (hm₀ : 0 < m) (hc : ∀ᵐ x ∂μ, m * R.density c x = f x) : IsComponent c a := by
  have hf : Integrable f μ := ((R.integrable c).const_mul m).congr hc
  have hm : ∫ x, f x ∂μ = m := by rw [← integral_congr_ae hc, R.integral_const_mul_density]
  have hm₁ : m ≤ 1 := by
    rw [← hm, ← R.integral_eq_one a]
    exact integral_mono_ae hf (R.integrable a) hfa
  rcases hm₁.eq_or_lt with rfl | h₁
  · refine R.ext (a := c) (b := a) ?_ ▸ .refl c
    filter_upwards [hc, (integral_eq_iff_of_ae_le hf (R.integrable a) hfa).1
      (hm.trans (R.integral_eq_one a).symm)] with x h₁ h₂
    rw [← h₂, ← h₁, one_mul]
  · obtain ⟨d, hd⟩ := R.exists_normalized a ((R.integrable a).sub hf)
      (by filter_upwards [hfa] with x hx using sub_nonneg.2 hx)
      (by filter_upwards [h₀] with x hx using sub_le_self _ hx) (m := 1 - m)
      (by simp only [Pi.sub_apply]; rw [integral_sub (R.integrable a) hf, R.integral_eq_one, hm])
      (sub_pos.2 h₁)
    refine ⟨⟨m, hm₀.le, h₁.le⟩, hm₀, d, R.eq_mix ?_⟩
    filter_upwards [hc, hd] with x h₂ h₃
    rw [coe_symm_eq, h₂, h₃, Pi.sub_apply, add_sub_cancel]

/-! ### Theorem 11 (a): the mixing distance -/

lemma integrable_max_sub (a b : X) :
    Integrable (fun x ↦ max (R.density a x - R.density b x) 0) μ :=
  ((R.integrable a).sub (R.integrable b)).pos_part

lemma max_sub_le (a b : X) :
    (fun x ↦ max (R.density a x - R.density b x) 0) ≤ᵐ[μ] R.density a := by
  filter_upwards [R.nonneg a, R.nonneg b] with x hx hy using max_le (sub_le_self _ hy) hx

/-- The total variation distance is the integral of the positive part of the difference. -/
lemma integral_abs_sub_div_two (a b : X) : (∫ x, |R.density a x - R.density b x| ∂μ) / 2 =
    ∫ x, max (R.density a x - R.density b x) 0 ∂μ := by
  have h (x y : ℝ) : |x - y| / 2 = max (x - y) 0 - 2⁻¹ * (x - y) := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring
  rw [← integral_div]
  simp only [h]
  have hs : Integrable (fun x ↦ 2⁻¹ * (R.density a x - R.density b x)) μ :=
    ((R.integrable a).sub (R.integrable b)).const_mul _
  rw [integral_sub (R.integrable_max_sub a b) hs, integral_const_mul,
    integral_sub (R.integrable a) (R.integrable b), R.integral_eq_one, R.integral_eq_one, sub_self,
    mul_zero, sub_zero]

lemma integral_max_sub_comm (a b : X) : ∫ x, max (R.density a x - R.density b x) 0 ∂μ =
    ∫ x, max (R.density b x - R.density a x) 0 ∂μ := by
  rw [← integral_abs_sub_div_two, ← integral_abs_sub_div_two]
  simp only [abs_sub_comm]

/-- The integral of the positive part of the difference is positive for distinct ensembles. -/
lemma integral_max_sub_pos {a b : X} (hab : a ≠ b) :
    0 < ∫ x, max (R.density a x - R.density b x) 0 ∂μ := by
  have h₀ (a b : X) : 0 ≤ fun x ↦ max (R.density a x - R.density b x) 0 := fun x ↦ le_max_right _ _
  refine (integral_nonneg (h₀ a b)).lt_of_ne' fun h ↦ hab (R.ext ?_)
  have h' := h
  rw [integral_eq_zero_iff_of_nonneg (h₀ a b) (R.integrable_max_sub a b)] at h
  rw [integral_max_sub_comm,
    integral_eq_zero_iff_of_nonneg (h₀ b a) (R.integrable_max_sub b a)] at h'
  filter_upwards [h, h'] with x h₁ h₂
  exact le_antisymm (sub_nonpos.1 (max_eq_right_iff.1 h₁)) (sub_nonpos.1 (max_eq_right_iff.1 h₂))

/-- **Theorem 11(a)** of `ES4-op1-op1`: the mixing distance is the total variation distance. -/
theorem mixingDistance_eq (a b : X) :
    mixingDistance a b = (∫ x, |R.density a x - R.density b x| ∂μ) / 2 := by
  rw [integral_abs_sub_div_two]
  rcases eq_or_ne a b with rfl | hab
  · simp
  set T := ∫ x, max (R.density a x - R.density b x) 0 ∂μ with hT
  have hT₀ : 0 < T := R.integral_max_sub_pos hab
  have hdil {k : ℝ} (hk : 0 ≤ k) (e c : X) :
      ∀ᵐ x ∂μ, (1 + k) * R.density (dilute k e c) x = R.density e x + k * R.density c x := by
    filter_upwards [R.density_mix (toI (1 + k)⁻¹) e c] with x hx
    rw [dilute, hx, coe_symm_eq, coe_toI_inv hk]
    field_simp
    ring
  refine le_antisymm (mixingDistance_le_of_hides hT₀.le ?_) (le_csInf (nonempty_hides a b) ?_)
  · obtain ⟨d, hd⟩ := R.exists_normalized a (R.integrable_max_sub a b)
      (.of_forall fun x ↦ le_max_right _ _) (R.max_sub_le a b) hT.symm hT₀
    obtain ⟨c, hc⟩ := R.exists_normalized b (R.integrable_max_sub b a)
      (.of_forall fun x ↦ le_max_right _ _) (R.max_sub_le b a)
      (by rw [← integral_max_sub_comm]) hT₀
    refine ⟨c, d, R.ext ?_⟩
    filter_upwards [hdil hT₀.le a c, hdil hT₀.le b d, hc, hd] with x h₁ h₂ h₃ h₄
    refine mul_left_cancel₀ (show 1 + T ≠ 0 by positivity) ?_
    rw [h₁, h₂, h₃, h₄]
    rcases le_total (R.density a x) (R.density b x) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · rintro k ⟨⟨hk, -⟩, c, d, h⟩
    rw [← R.integral_const_mul_density k d]
    refine integral_mono_ae (R.integrable_max_sub a b) ((R.integrable d).const_mul k) ?_
    have hb := hdil hk b d
    rw [← h] at hb
    filter_upwards [hdil hk a c, hb, R.nonneg c, R.nonneg d] with x h₁ h₂ hc hd
    exact max_le (by linarith [mul_nonneg hk hc]) (mul_nonneg hk hd)

/-! ### Theorem 11 (b): separateness -/

/-- **Theorem 11(b)** of `ES4-op1-op1`: two ensembles are separate if and only if almost everywhere one
of the densities vanishes. -/
theorem separate_iff {a b : X} :
    Separate a b ↔ ∀ᵐ x ∂μ, R.density a x = 0 ∨ R.density b x = 0 := by
  refine ⟨fun h ↦ ?_, fun h hab ↦ ?_⟩
  · have hf : Integrable (fun x ↦ min (R.density a x) (R.density b x)) μ :=
      (R.integrable a).inf (R.integrable b)
    have h₀ : 0 ≤ᵐ[μ] fun x ↦ min (R.density a x) (R.density b x) := by
      filter_upwards [R.nonneg a, R.nonneg b] with x h₁ h₂ using le_min h₁ h₂
    have hm : ∫ x, min (R.density a x) (R.density b x) ∂μ = 0 := by
      by_contra hm
      have hm' := (integral_nonneg_of_ae h₀).lt_of_ne' hm
      obtain ⟨c, hc⟩ := R.exists_normalized a hf h₀ (.of_forall fun x ↦ min_le_left _ _) rfl hm'
      exact h (hasCommonComponent_iff.2 ⟨c,
        R.isComponent_of_le h₀ (.of_forall fun x ↦ min_le_left _ _) hm' hc,
        R.isComponent_of_le h₀ (.of_forall fun x ↦ min_le_right _ _) hm' hc⟩)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h₀ hf).1 hm] with x hx
    rcases min_choice (R.density a x) (R.density b x) with h' | h'
    · exact .inl (h' ▸ hx)
    · exact .inr (h' ▸ hx)
  · obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
    have hc : R.density c =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h, R.ae_eq_zero_of_isComponent hca, R.ae_eq_zero_of_isComponent hcb]
        with x h₁ h₂ h₃ using h₁.elim h₂ h₃
    exact zero_ne_one ((integral_congr_ae hc).trans (by simp) |>.symm.trans (R.integral_eq_one c))

include R in
/-- Separate ensembles have the mixing distance one. -/
theorem mixingDistance_eq_one_of_separate {a b : X} (h : Separate a b) : mixingDistance a b = 1 := by
  rw [R.mixingDistance_eq, R.integral_abs_sub_div_two, ← R.integral_eq_one a]
  refine integral_congr_ae ?_
  filter_upwards [R.separate_iff.1 h, R.nonneg a, R.nonneg b] with x hx ha hb
  rcases hx with hx | hx
  · rw [hx, zero_sub, max_eq_right (neg_nonpos.2 hb)]
  · rw [hx, sub_zero]
    exact max_eq_left ha

/-! ### Theorem 11 (c): the separating split -/

/-- The part of `a` with outcomes in `S`, if `S` has a positive probability `m`. -/
lemma exists_restrict (a : X) {S : Set Ω} (hS : NullMeasurableSet S μ)
    (hm : 0 < ∫ x, S.indicator (R.density a) x ∂μ) :
    ∃ c : X, (∀ᵐ x ∂μ, (∫ x, S.indicator (R.density a) x ∂μ) * R.density c x =
      S.indicator (R.density a) x) ∧ ∀ᵐ x ∂μ, x ∉ S → R.density c x = 0 := by
  obtain ⟨c, hc⟩ := R.exists_normalized a ((R.integrable a).indicator₀ hS)
    (by filter_upwards [R.nonneg a] with x hx using indicator_nonneg (fun _ _ ↦ hx) x)
    (by filter_upwards [R.nonneg a] with x hx using indicator_le_self' (fun _ _ ↦ hx) x) rfl hm
  refine ⟨c, hc, ?_⟩
  filter_upwards [hc] with x hx hxS
  rw [indicator_of_notMem hxS] at hx
  exact (mul_eq_zero.1 hx).resolve_left hm.ne'

/-- The part of `a` with outcomes in `S`. If the probability of `S` is zero, any ensemble `d` that
lives on `S` can take its place. -/
lemma exists_restrict_or (a d : X) {S : Set Ω} (hS : NullMeasurableSet S μ)
    (hd : ∀ᵐ x ∂μ, x ∉ S → R.density d x = 0) :
    ∃ c : X, (∀ᵐ x ∂μ, (∫ x, S.indicator (R.density a) x ∂μ) * R.density c x =
      S.indicator (R.density a) x) ∧ ∀ᵐ x ∂μ, x ∉ S → R.density c x = 0 := by
  have h₀ : 0 ≤ᵐ[μ] S.indicator (R.density a) := by
    filter_upwards [R.nonneg a] with x hx using indicator_nonneg (fun _ _ ↦ hx) x
  rcases (integral_nonneg_of_ae h₀).eq_or_lt with h | h
  · refine ⟨d, ?_, hd⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h₀ ((R.integrable a).indicator₀ hS)).1 h.symm]
      with x hx
    rw [← h, zero_mul, hx, Pi.zero_apply]
  · exact R.exists_restrict a hS h

lemma nullMeasurableSet_lt (a b : X) :
    NullMeasurableSet {x | R.density b x < R.density a x} μ :=
  _root_.nullMeasurableSet_lt (R.integrable b).1.aemeasurable (R.integrable a).1.aemeasurable

/-- The probability of the complement. -/
lemma integral_indicator_compl (a : X) {S : Set Ω} (hS : NullMeasurableSet S μ) :
    ∫ x, Sᶜ.indicator (R.density a) x ∂μ = 1 - ∫ x, S.indicator (R.density a) x ∂μ := by
  rw [eq_sub_iff_add_eq', ← integral_add ((R.integrable a).indicator₀ hS)
    ((R.integrable a).indicator₀ hS.compl), ← R.integral_eq_one a]
  exact integral_congr_ae (.of_forall fun x ↦ indicator_self_add_compl_apply S (R.density a) x)

lemma integral_indicator_mem (a : X) {S : Set Ω} (hS : NullMeasurableSet S μ) :
    ∫ x, S.indicator (R.density a) x ∂μ ∈ Icc (0 : ℝ) 1 := by
  have h (S : Set Ω) : 0 ≤ ∫ x, S.indicator (R.density a) x ∂μ := integral_nonneg_of_ae <| by
    filter_upwards [R.nonneg a] with x hx using indicator_nonneg (fun _ _ ↦ hx) x
  exact ⟨h S, by linarith [h Sᶜ, R.integral_indicator_compl a hS]⟩

/-- For `A = {b < a}` the positive part of `a - b` is the difference of the parts on `A`. -/
lemma indicator_sub_indicator (a b : X) (x : Ω) :
    {x | R.density b x < R.density a x}.indicator (R.density a) x -
      {x | R.density b x < R.density a x}.indicator (R.density b) x =
        max (R.density a x - R.density b x) 0 := by
  by_cases h : R.density b x < R.density a x
  · have hx : x ∈ {x | R.density b x < R.density a x} := h
    rw [indicator_of_mem hx, indicator_of_mem hx, max_eq_left (sub_nonneg.2 h.le)]
  · have hx : x ∉ {x | R.density b x < R.density a x} := h
    rw [indicator_of_notMem hx, indicator_of_notMem hx, max_eq_right (sub_nonpos.2 (not_lt.1 h)), sub_self]

lemma indicator_compl_sub_indicator_compl (a b : X) (x : Ω) :
    {x | R.density b x < R.density a x}ᶜ.indicator (R.density b) x -
      {x | R.density b x < R.density a x}ᶜ.indicator (R.density a) x =
        max (R.density b x - R.density a x) 0 := by
  by_cases h : R.density b x < R.density a x
  · have hx : x ∉ {x | R.density b x < R.density a x}ᶜ := fun h' ↦ h' h
    rw [indicator_of_notMem hx, indicator_of_notMem hx, max_eq_right (by linarith), sub_self]
  · have hx : x ∈ {x | R.density b x < R.density a x}ᶜ := h
    rw [indicator_of_mem hx, indicator_of_mem hx, max_eq_left (sub_nonneg.2 (not_lt.1 h))]

/-- The probabilities of `{b < a}` differ by the total variation distance. -/
lemma integral_indicator_sub (a b : X) :
    ∫ x, {x | R.density b x < R.density a x}.indicator (R.density a) x ∂μ -
      ∫ x, {x | R.density b x < R.density a x}.indicator (R.density b) x ∂μ =
        ∫ x, max (R.density a x - R.density b x) 0 ∂μ := by
  have hA := R.nullMeasurableSet_lt a b
  rw [← integral_sub ((R.integrable a).indicator₀ hA) ((R.integrable b).indicator₀ hA)]
  simp only [R.indicator_sub_indicator a b]

/-- The two parts of an ensemble make up the ensemble. -/
lemma eq_mix_of_restrict {a a₁ a₂ : X} {S : Set Ω} (hS : NullMeasurableSet S μ) {α : I}
    (hα : (α : ℝ) = ∫ x, S.indicator (R.density a) x ∂μ)
    (h₁ : ∀ᵐ x ∂μ, (∫ x, S.indicator (R.density a) x ∂μ) * R.density a₁ x =
      S.indicator (R.density a) x)
    (h₂ : ∀ᵐ x ∂μ, (∫ x, Sᶜ.indicator (R.density a) x ∂μ) * R.density a₂ x =
      Sᶜ.indicator (R.density a) x) : a = mix α a₁ a₂ := by
  refine R.eq_mix ?_
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [coe_symm_eq, hα, ← R.integral_indicator_compl a hS, hx₁, hx₂]
  exact (indicator_self_add_compl_apply S (R.density a) x).symm

section Orthogonal

variable [TopologicalSpace X] [EnsembleSpace X]

include R in
/-- **Theorem 11(c)** of `ES4-op1-op1`: if separate ensembles are orthogonal, every two distinct
ensembles have a separating split, given by the question "is the outcome in `{b < a}`?". -/
theorem hasSeparatingSplit (hX : ∀ a b : X, Separate a b → Orthogonal a b) {a b : X} (hab : a ≠ b) :
    HasSeparatingSplit a b := by
  set A : Set Ω := {x | R.density b x < R.density a x} with hAdef
  have hA : NullMeasurableSet A μ := R.nullMeasurableSet_lt a b
  set T := ∫ x, max (R.density a x - R.density b x) 0 ∂μ with hTdef
  have hT : 0 < T := R.integral_max_sub_pos hab
  let α : I := ⟨_, R.integral_indicator_mem a hA⟩
  let β : I := ⟨_, R.integral_indicator_mem b hA⟩
  have hα : (α : ℝ) = ∫ x, A.indicator (R.density a) x ∂μ := rfl
  have hβ : (β : ℝ) = ∫ x, A.indicator (R.density b) x ∂μ := rfl
  have hαβ : (α : ℝ) - β = T := R.integral_indicator_sub a b
  have hα' := R.integral_indicator_compl a hA
  have hβ' := R.integral_indicator_compl b hA
  have hα₀ : 0 < (α : ℝ) := by linarith [β.2.1]
  have hβ₁ : 0 < 1 - (β : ℝ) := by linarith [α.2.2]
  -- the parts; those with coefficient zero are replaced by the parts of the other ensemble
  obtain ⟨a₁, ha₁, ha₁'⟩ := R.exists_restrict a hA (hα ▸ hα₀)
  obtain ⟨b₂, hb₂, hb₂'⟩ := R.exists_restrict b hA.compl (by rw [hβ', ← hβ]; exact hβ₁)
  obtain ⟨b₁, hb₁, hb₁'⟩ := R.exists_restrict_or b a₁ hA ha₁'
  obtain ⟨a₂, ha₂, ha₂'⟩ := R.exists_restrict_or a b₂ hA.compl hb₂'
  have horth {c d : X} (hc : ∀ᵐ x ∂μ, x ∉ A → R.density c x = 0)
      (hd : ∀ᵐ x ∂μ, x ∉ Aᶜ → R.density d x = 0) : Orthogonal c d := by
    refine hX c d (R.separate_iff.2 ?_)
    filter_upwards [hc, hd] with x h₁ h₂
    by_cases hx : x ∈ A
    · exact .inr (h₂ fun h ↦ h hx)
    · exact .inl (h₁ hx)
  -- the surpluses
  obtain ⟨a', ha'⟩ := R.exists_normalized a (R.integrable_max_sub a b)
    (.of_forall fun x ↦ le_max_right _ _) (R.max_sub_le a b) hTdef.symm hT
  obtain ⟨b', hb'⟩ := R.exists_normalized b (R.integrable_max_sub b a)
    (.of_forall fun x ↦ le_max_right _ _) (R.max_sub_le b a)
    (by rw [← integral_max_sub_comm]) hT
  refine ⟨α, β, a₁, a₂, b₁, b₂, ⟨R.eq_mix_of_restrict hA hα ha₁ ha₂,
    R.eq_mix_of_restrict hA hβ hb₁ hb₂, horth ha₁' ha₂', horth ha₁' hb₂', horth hb₁' ha₂',
    horth hb₁' hb₂'⟩, by linarith, ?_, ?_⟩
  · have hu : (toI (β / α) : ℝ) = β / α :=
      coe_toI (div_nonneg β.2.1 hα₀.le) ((div_le_one hα₀).2 (by linarith))
    refine ⟨toI (β / α), a', by rw [hu, mul_div_cancel₀ _ hα₀.ne'], R.eq_mix ?_⟩
    filter_upwards [ha₁, hb₁, ha'] with x h₁ h₂ h₃
    rw [← hα] at h₁
    rw [← hβ] at h₂
    refine mul_left_cancel₀ hα₀.ne' ?_
    have := R.indicator_sub_indicator a b x
    rw [← h₃, ← hAdef, ← h₁, ← h₂, ← hαβ] at this
    rw [coe_symm_eq, hu]
    field_simp
    linarith
  · have hv : (toI ((1 - α) / (1 - β)) : ℝ) = (1 - α) / (1 - β) :=
      coe_toI (div_nonneg (by linarith [α.2.2]) hβ₁.le) ((div_le_one hβ₁).2 (by linarith))
    refine ⟨toI ((1 - α) / (1 - β)), b', by
      rw [hv, coe_symm_eq, coe_symm_eq, mul_div_cancel₀ _ hβ₁.ne'], R.eq_mix ?_⟩
    filter_upwards [ha₂, hb₂, hb'] with x h₁ h₂ h₃
    rw [hα', ← hα] at h₁
    rw [hβ', ← hβ] at h₂
    refine mul_left_cancel₀ hβ₁.ne' ?_
    have := R.indicator_compl_sub_indicator_compl a b x
    rw [← h₃, ← hAdef, ← h₁, ← h₂, ← hαβ] at this
    rw [coe_symm_eq, hv]
    field_simp
    linarith

include R in
/-- **Theorem 11(c)** of `ES4-op1-op1`, in nats: `MS ≥ ψ(D)` if separate ensembles are orthogonal. -/
theorem le_mixingEntropy (hX : ∀ a b : X, Separate a b → Orthogonal a b) (a b : X) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b :=
  le_mixingEntropy_of_hasSeparatingSplit (fun _ _ ↦ R.hasSeparatingSplit hX) a b

include R in
/-- **Theorem 11(c)** of `ES4-op1-op1`: the mixing distance is continuous if separate ensembles are
orthogonal. -/
theorem continuous_mixingDistance (hX : ∀ a b : X, Separate a b → Orthogonal a b) :
    Continuous fun q : X × X ↦ mixingDistance q.1 q.2 :=
  continuous_mixingDistance_of_hasSeparatingSplit fun _ _ ↦ R.hasSeparatingSplit hX

omit [TopologicalSpace X] [EnsembleSpace X] in
include R in
/-- A space closed under selection is separately decomposable: `e = p a + p̄ b` with `a ≠ b` is the
mixture of its parts on `{b < a}` and on the complement. -/
theorem separatelyDecomposable : SeparatelyDecomposable X := by
  rintro e ⟨p, hp₀, hp₁, a, b, hab, he⟩
  set A : Set Ω := {x | R.density b x < R.density a x}
  have hA : NullMeasurableSet A μ := R.nullMeasurableSet_lt a b
  have hT := R.integral_max_sub_pos hab
  rw [← R.integral_indicator_sub a b] at hT
  have hα := R.integral_indicator_mem a hA
  have hβ := R.integral_indicator_mem b hA
  have hE : ∫ x, A.indicator (R.density e) x ∂μ = p * ∫ x, A.indicator (R.density a) x ∂μ +
      (1 - p) * ∫ x, A.indicator (R.density b) x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (((R.integrable a).indicator₀ hA).const_mul _)
        (((R.integrable b).indicator₀ hA).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [he ▸ R.density_mix p a b] with x hx
    by_cases h : x ∈ A
    · simp only [indicator_of_mem h, hx, coe_symm_eq]
    · simp only [indicator_of_notMem h, mul_zero, add_zero]
  have h₀ : 0 < ∫ x, A.indicator (R.density e) x ∂μ := by
    rw [hE]
    nlinarith [mul_nonneg (sub_nonneg.2 hp₁.le) hβ.1, hβ.1]
  have h₁ : ∫ x, A.indicator (R.density e) x ∂μ < 1 := by
    rw [hE]
    nlinarith [hα.2, mul_pos (sub_pos.2 hp₁) (by linarith [hα.2] :
      0 < 1 - ∫ x, A.indicator (R.density b) x ∂μ)]
  obtain ⟨c, hc, hc'⟩ := R.exists_restrict e hA h₀
  obtain ⟨d, hd, hd'⟩ := R.exists_restrict e hA.compl (by
    rw [R.integral_indicator_compl e hA]; linarith)
  refine ⟨⟨_, h₀.le, h₁.le⟩, h₀, h₁, c, d, R.separate_iff.2 ?_, R.eq_mix_of_restrict hA rfl hc hd⟩
  filter_upwards [hc', hd'] with x h₁ h₂
  by_cases hx : x ∈ A
  · exact .inr (h₂ fun h ↦ h hx)
  · exact .inl (h₁ hx)

include R in
/-- **Theorem 11(c)** of `ES4-op1-op1`: a space closed under selection in which separate ensembles are
orthogonal is reducible. -/
theorem isReducible (hX : ∀ a b : X, Separate a b → Orthogonal a b) : IsReducible X :=
  ⟨R.separatelyDecomposable, hX⟩

include R in
/-- **Corollary 12** of `ES4-op1-op1`, in nats: in a space closed under selection, "separate ensembles
are orthogonal", the Pinsker-type inequality `MS ≥ ψ(D)`, and "`MS` is one bit if `D = 1`" are
equivalent. -/
theorem tfae : List.TFAE [
    ∀ a b : X, Separate a b → Orthogonal a b,
    ∀ a b : X, log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b,
    ∀ a b : X, mixingDistance a b = 1 → mixingEntropy a b = log 2] := by
  tfae_have 1 → 2 := R.le_mixingEntropy
  tfae_have 2 → 3 := fun h a b hab ↦ by
    have := h a b
    rw [hab] at this
    norm_num at this
    exact le_antisymm (mixingEntropy_le_log_two a b) this
  tfae_have 3 → 1 := fun h a b hab ↦
    mixingEntropy_eq_log_two_iff.1 (h a b (R.mixingDistance_eq_one_of_separate hab))
  tfae_finish

end Orthogonal

end SelectionRep

/-- A reducible ensemble space whose mixing distance is not continuous has no representation by
probability densities, for any measure, that is closed under selection. -/
theorem IsReducible.isEmpty_selectionRep {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] (h : IsReducible X)
    (hD : ¬ Continuous fun q : X × X ↦ mixingDistance q.1 q.2) (μ : Measure Ω) :
    IsEmpty (SelectionRep X μ) :=
  ⟨fun R ↦ hD (R.continuous_mixingDistance h.orthogonal_of_separate)⟩

end EnsembleSpace
