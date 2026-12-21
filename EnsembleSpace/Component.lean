/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance

/-!
# Components and separate ensembles

The definitions of the book's section *Convex structure* (chapter *Ensemble spaces*): an ensemble
`b` is a *component* of `a` if `a = p b + p̄ x` with `p > 0`; two ensembles are *separate* if they
have no common component; an *extreme point* has no component but itself. The notion of an internal
point, of which every ensemble is a component, is `EnsembleSpace.IsInternal`.

## Main definitions

* `EnsembleSpace.IsComponent b a`: `b` is a component of `a`.
* `EnsembleSpace.HasCommonComponent a b`, `EnsembleSpace.Separate a b`.
* `EnsembleSpace.IsExtremePoint e`.
-/

@[expose] public noncomputable section

open Convexity unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-- `b` is a component of `a`: `a = p b + p̄ x` with `p > 0`. -/
def IsComponent (b a : X) : Prop := ∃ p : I, 0 < (p : ℝ) ∧ ∃ x : X, a = mix p b x

/-- `a` and `b` have a common component: `a = μ c + μ̄ a'` and `b = ν c + ν̄ b'` with `μ, ν > 0`. -/
def HasCommonComponent (a b : X) : Prop :=
  ∃ (c : X) (μ ν : I), 0 < (μ : ℝ) ∧ 0 < (ν : ℝ) ∧ ∃ a' b' : X, a = mix μ c a' ∧ b = mix ν c b'

lemma hasCommonComponent_iff {a b : X} :
    HasCommonComponent a b ↔ ∃ c, IsComponent c a ∧ IsComponent c b := by
  constructor
  · rintro ⟨c, μ, ν, hμ, hν, a', b', ha, hb⟩
    exact ⟨c, ⟨μ, hμ, a', ha⟩, ⟨ν, hν, b', hb⟩⟩
  · rintro ⟨c, ⟨μ, hμ, a', ha⟩, ⟨ν, hν, b', hb⟩⟩
    exact ⟨c, μ, ν, hμ, hν, a', b', ha, hb⟩

/-- `a` and `b` are separate: they have no common component. -/
def Separate (a b : X) : Prop := ¬ HasCommonComponent a b

/-- An extreme point: an ensemble that has no component distinct from itself. -/
def IsExtremePoint (e : X) : Prop := ∀ a : X, IsComponent a e → a = e

/-- Every ensemble is a component of itself. -/
lemma IsComponent.refl (a : X) : IsComponent a a := ⟨1, by simp, a, by simp⟩

lemma IsComponent.hasCommonComponent {a b : X} (h : IsComponent b a) : HasCommonComponent b a :=
  hasCommonComponent_iff.2 ⟨b, .refl b, h⟩

lemma HasCommonComponent.symm {a b : X} (h : HasCommonComponent a b) : HasCommonComponent b a := by
  rw [hasCommonComponent_iff] at h ⊢
  obtain ⟨c, h₁, h₂⟩ := h
  exact ⟨c, h₂, h₁⟩

lemma Separate.symm {a b : X} (h : Separate a b) : Separate b a := fun h' ↦ h h'.symm

/-- Distinct extreme points are separate. -/
lemma IsExtremePoint.separate {a b : X} (ha : IsExtremePoint a) (hb : IsExtremePoint b)
    (hab : a ≠ b) : Separate a b := fun h ↦ by
  obtain ⟨c, h₁, h₂⟩ := hasCommonComponent_iff.1 h
  exact hab ((ha c h₁).symm.trans (hb c h₂))

/-- A component of weight `μ` contains a component of each weight `κ ≤ μ`. -/
lemma mix_eq_mix_mix_of_le {κ μ : I} (hκ : (κ : ℝ) ≤ μ) (hκ1 : (κ : ℝ) < 1) (hμ : 0 < (μ : ℝ))
    (c x : X) :
    mix μ c x = mix κ c (mix (toI ((μ - κ) / (1 - κ))) c x) := by
  have h1 : 0 < 1 - (κ : ℝ) := by linarith
  have hr : (toI ((μ - κ) / (1 - κ)) : ℝ) = (μ - κ) / (1 - κ) :=
    coe_toI (div_nonneg (by linarith) h1.le) ((div_le_one h1).2 (by linarith [μ.2.2]))
  have ht : (toI (κ / μ) : ℝ) = κ / μ := coe_toI (div_nonneg κ.2.1 hμ.le) ((div_le_one hμ).2 hκ)
  rw [mix_assoc (t := μ) (t' := toI (κ / μ)), mix_self]
  · rw [ht]
    field_simp
  · rw [coe_symm_eq, coe_symm_eq, hr, ht]
    field_simp

/-- A component is a component with a weight in `(0, 1)`. -/
lemma IsComponent.exists_lt_one {a b : X} (h : IsComponent b a) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ x : X, a = mix p b x := by
  obtain ⟨p, hp, x, rfl⟩ := h
  have hκ : (toI ((p : ℝ) / 2) : ℝ) = p / 2 :=
    coe_toI (by positivity) (by linarith [p.2.2])
  refine ⟨toI ((p : ℝ) / 2), by rw [hκ]; positivity, by rw [hκ]; linarith [p.2.2], _,
    mix_eq_mix_mix_of_le (by rw [hκ]; linarith) (by rw [hκ]; linarith [p.2.2]) hp b x⟩

end EnsembleSpace
