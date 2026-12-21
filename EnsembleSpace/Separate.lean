/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Component
public import EnsembleSpace.LinearExtension
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Decomposability and separateness

The definitions of the book's section *Decomposability* (chapter *Ensemble spaces*) and its theorem
that an ensemble space is monodecomposable if and only if mixtures preserve separateness.

Components are handled in the linear extension `W`, ordered by the cone of weighted ensembles
`r · a`, `r ≥ 0`: `b` is a component of `a` if and only if `t b ≤ a` for some `t > 0`
(`EnsembleSpace.isComponent_iff`). Transitivity of components and the theorem on separateness are
then statements about sums of positive elements.

## Main definitions

* `EnsembleSpace.ensembleCone X`: the cone of weighted ensembles in the linear extension.
* `EnsembleSpace.IsDecomposable`, `EnsembleSpace.IsSeparatelyDecomposable`,
  `EnsembleSpace.IsMultidecomposable`: the notions for an ensemble. All weights are in `(0, 1)`.
* `EnsembleSpace.SeparatelyDecomposable X`, `EnsembleSpace.Monodecomposable X`: every decomposable
  ensemble is separately decomposable, not multidecomposable.
* `EnsembleSpace.PreservesSeparateness X`: mixtures preserve separateness.

## Main results

* `EnsembleSpace.IsComponent.trans`: components of components are components.
* `EnsembleSpace.Separate.mix`: separateness extends from one mixture to all mixtures.
* `EnsembleSpace.isExtremePoint_iff_not_isDecomposable`.
* `EnsembleSpace.monodecomposable_iff`: a space is monodecomposable if and only if mixtures
  preserve separateness.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

open WeightedEnsemble

variable {X : Type*} [ConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

/-! ### The cone of weighted ensembles -/

variable (X) in
/-- The cone of weighted ensembles `r · a`, `r ≥ 0`, in the linear extension. -/
def ensembleCone : PointedCone ℝ (LinearExtension ℝ X) where
  carrier := range (toW : WeightedEnsemble X → LinearExtension ℝ X)
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, toW_add x y⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro t _ ⟨x, rfl⟩
    exact exists_toW_eq_smul t.2 x

lemma smul_mem_ensembleCone {t : ℝ} (ht : 0 ≤ t) {w : LinearExtension ℝ X}
    (hw : w ∈ ensembleCone X) : t • w ∈ ensembleCone X :=
  (ensembleCone X).smul_mem ht hw

lemma of_mem_ensembleCone (a : X) : j a ∈ ensembleCone X := ⟨pos 1 one_pos a, toW_pos_one a⟩

lemma smul_of_mem_ensembleCone {r : ℝ} (hr : 0 ≤ r) (a : X) : r • j a ∈ ensembleCone X :=
  smul_mem_ensembleCone hr (of_mem_ensembleCone a)

lemma eq_zero_or_exists_of_mem_ensembleCone {w : LinearExtension ℝ X} (hw : w ∈ ensembleCone X) :
    w = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ a : X, w = r • j a := by
  obtain ⟨x, rfl⟩ := hw
  cases x with
  | zero => exact .inl rfl
  | pos r hr a => exact .inr ⟨r, hr, a, rfl⟩

lemma mass_nonneg_of_mem_ensembleCone {w : LinearExtension ℝ X} (hw : w ∈ ensembleCone X) :
    0 ≤ m w := by
  rcases eq_zero_or_exists_of_mem_ensembleCone hw with rfl | ⟨r, hr, a, rfl⟩
  · simp
  · simpa using hr.le

section Cancellative

variable [IsCancellativeConvexSpace ℝ X]

/-- If `t b ≤ r a` for the order of the cone and `t > 0`, then `b` is a component of `a`. -/
lemma isComponent_of_smul_sub_smul_mem {r t : ℝ} (ht : 0 < t) {a b : X}
    (h : r • j a - t • j b ∈ ensembleCone X) : IsComponent b a := by
  have hr : 0 < r := by
    have := mass_nonneg_of_mem_ensembleCone h
    simp only [map_sub, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one] at this
    linarith
  rcases eq_zero_or_exists_of_mem_ensembleCone h with h0 | ⟨s, hs, x, hx⟩
  · have hm := congrArg m h0
    simp only [map_sub, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one, map_zero,
      sub_eq_zero] at hm
    subst hm
    rw [← smul_sub, smul_eq_zero_iff_right hr.ne', sub_eq_zero] at h0
    rw [LinearExtension.of_injective h0]
    exact .refl b
  · have hm := congrArg m hx
    simp only [map_sub, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one] at hm
    have h1 : t / (t + s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hrts : r = t + s := by linarith
    refine ⟨toI (t / (t + s)), by rw [coe_toI (by positivity) h1]; positivity, x, ?_⟩
    refine LinearExtension.of_injective (R := ℝ) (smul_right_injective _ hr.ne' ?_)
    change r • j a = r • j (mix (toI (t / (t + s))) b x)
    conv_rhs => rw [hrts, ← smul_of_add_smul_of ht.le hs.le (by positivity) b x, ← hx]
    abel

/-- `b` is a component of `a` if and only if `t b ≤ a` for some `t > 0`, in the order given by the
cone of weighted ensembles. -/
theorem isComponent_iff {a b : X} :
    IsComponent b a ↔ ∃ t : ℝ, 0 < t ∧ j a - t • j b ∈ ensembleCone X := by
  constructor
  · rintro ⟨p, hp, x, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [of_mix, add_sub_cancel_left]
    exact smul_of_mem_ensembleCone (σ p).2.1 x
  · rintro ⟨t, ht, h⟩
    exact isComponent_of_smul_sub_smul_mem (r := 1) ht (by rwa [one_smul])

/-- A component of a component is a component. -/
theorem IsComponent.trans {a b c : X} (hcb : IsComponent c b) (hba : IsComponent b a) :
    IsComponent c a := by
  rw [isComponent_iff] at hcb hba ⊢
  obtain ⟨s, hs, h₁⟩ := hcb
  obtain ⟨t, ht, h₂⟩ := hba
  refine ⟨t * s, mul_pos ht hs, ?_⟩
  convert add_mem h₂ (smul_mem_ensembleCone ht.le h₁) using 1
  module

omit [IsCancellativeConvexSpace ℝ X] in
/-- The first term of a mixture is a component. -/
lemma isComponent_mix_left {p : I} (hp : 0 < (p : ℝ)) (a b : X) : IsComponent a (mix p a b) :=
  ⟨p, hp, b, rfl⟩

omit [IsCancellativeConvexSpace ℝ X] in
/-- The second term of a mixture is a component. -/
lemma isComponent_mix_right {p : I} (hp : (p : ℝ) < 1) (a b : X) : IsComponent b (mix p a b) :=
  ⟨σ p, by rw [coe_symm_eq]; linarith, a, mix_symm p a b⟩

/-- An ensemble separate from `a` is separate from the components of `a`. -/
lemma Separate.of_isComponent {e a b : X} (h : Separate e a) (hb : IsComponent b a) :
    Separate e b := fun h' ↦ by
  obtain ⟨c, h₁, h₂⟩ := hasCommonComponent_iff.1 h'
  exact h (hasCommonComponent_iff.2 ⟨c, h₁, h₂.trans hb⟩)

/-- Separateness extends to all mixtures: if `e` is separate from one mixture `p a + p̄ b` with
`p ∈ (0, 1)`, it is separate from all mixtures of `a` and `b`. -/
theorem Separate.mix {e a b : X} {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (h : Separate e (mix p a b)) (q : I) : Separate e (mix q a b) := by
  refine h.of_isComponent (isComponent_iff.2 ⟨min (p : ℝ) (σ p), lt_min hp₀ ?_, ?_⟩)
  · rw [coe_symm_eq]
    linarith
  · have h₁ : (0 : ℝ) ≤ p - min (p : ℝ) (σ p) * q := by
      nlinarith [min_le_left (p : ℝ) (σ p), q.2.1, q.2.2, le_min p.2.1 (σ p).2.1]
    have h₂ : (0 : ℝ) ≤ σ p - min (p : ℝ) (σ p) * σ q := by
      nlinarith [min_le_right (p : ℝ) (σ p), (σ q).2.1, (σ q).2.2, le_min p.2.1 (σ p).2.1]
    convert add_mem (smul_of_mem_ensembleCone h₁ a) (smul_of_mem_ensembleCone h₂ b) using 1
    rw [of_mix, of_mix]
    module

end Cancellative

/-! ### Decomposability -/

/-- `e` is decomposable: a mixture of two distinct ensembles with weights in `(0, 1)`. -/
def IsDecomposable (e : X) : Prop :=
  ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : X, a ≠ b ∧ e = mix p a b

/-- `e` is separately decomposable: a mixture of two separate ensembles with weights in
`(0, 1)`. -/
def IsSeparatelyDecomposable (e : X) : Prop :=
  ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : X, Separate a b ∧ e = mix p a b

/-- `e` is multidecomposable: `e = p a₁ + p̄ a₂ = q b₁ + q̄ b₂` with weights in `(0, 1)` and `a₁`
separate from both `b₁` and `b₂`. -/
def IsMultidecomposable (e : X) : Prop :=
  ∃ p q : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ ∃ a₁ a₂ b₁ b₂ : X,
    e = mix p a₁ a₂ ∧ e = mix q b₁ b₂ ∧ Separate a₁ b₁ ∧ Separate a₁ b₂

variable (X) in
/-- Every decomposable ensemble is separately decomposable. -/
def SeparatelyDecomposable : Prop := ∀ e : X, IsDecomposable e → IsSeparatelyDecomposable e

variable (X) in
/-- Every decomposable ensemble is monodecomposable, that is, not multidecomposable. -/
def Monodecomposable : Prop := ∀ e : X, IsDecomposable e → ¬ IsMultidecomposable e

variable (X) in
/-- Mixtures preserve separateness: an ensemble separate from `a` and `b` is separate from all
their mixtures. -/
def PreservesSeparateness : Prop :=
  ∀ e a b : X, Separate e a → Separate e b → ∀ p : I, Separate e (mix p a b)

/-- The extreme points are the ensembles that are not decomposable. -/
theorem isExtremePoint_iff_not_isDecomposable [IsCancellativeConvexSpace ℝ X] {e : X} :
    IsExtremePoint e ↔ ¬ IsDecomposable e := by
  constructor
  · rintro h ⟨p, hp₀, hp₁, a, b, hab, rfl⟩
    exact hab ((h a (isComponent_mix_left hp₀ a b)).trans
      (h b (isComponent_mix_right hp₁ a b)).symm)
  · intro h a ha
    obtain ⟨p, hp₀, hp₁, x, rfl⟩ := ha.exists_lt_one
    by_contra hne
    refine h ⟨p, hp₀, hp₁, a, x, fun hax ↦ hne ?_, rfl⟩
    rw [← hax, mix_self]

/-- An ensemble space is monodecomposable if and only if mixtures preserve separateness. -/
theorem monodecomposable_iff [IsCancellativeConvexSpace ℝ X] :
    Monodecomposable X ↔ PreservesSeparateness X := by
  constructor
  · intro h e a b hea heb p hc
    rcases p.2.1.eq_or_lt with hp₀ | hp₀
    · rw [show p = 0 from Subtype.ext hp₀.symm, mix_zero] at hc
      exact heb hc
    rcases p.2.2.eq_or_lt with hp₁ | hp₁
    · rw [show p = 1 from Subtype.ext hp₁, mix_one] at hc
      exact hea hc
    rcases eq_or_ne a b with rfl | hab
    · rw [mix_self] at hc
      exact hea hc
    obtain ⟨d, hde, hdc⟩ := hasCommonComponent_iff.1 hc
    obtain ⟨q, hq₀, hq₁, x, hx⟩ := hdc.exists_lt_one
    exact h (mix p a b) ⟨p, hp₀, hp₁, a, b, hab, rfl⟩ ⟨q, p, hq₀, hq₁, hp₀, hp₁, d, x, a, b,
      hx, rfl, (hea.symm.of_isComponent hde).symm, (heb.symm.of_isComponent hde).symm⟩
  · rintro h e - ⟨p, q, hp₀, -, -, -, a₁, a₂, b₁, b₂, h₁, h₂, h₃, h₄⟩
    refine h a₁ b₁ b₂ h₃ h₄ q ?_
    rw [← h₂, h₁]
    exact (isComponent_mix_left hp₀ a₁ a₂).hasCommonComponent

end EnsembleSpace
