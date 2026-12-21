/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Orthogonality

/-!
# Internal points, extreme points and separateness

General statements of the book's section *Convex structure* (chapter *Ensemble spaces*): the
internal points form a convex set (`pm-es-internalPointsConvex`), and the list of properties of
components and separateness. Some of the list is in `EnsembleSpace.Component`: every ensemble is a
component of itself (`EnsembleSpace.IsComponent.refl`), separateness is symmetric
(`EnsembleSpace.Separate.symm`), and distinct extreme points are separate
(`EnsembleSpace.IsExtremePoint.separate`).

Two criteria are added for the standard examples. An ensemble of least entropy is an extreme point,
because the entropy is strictly concave; pure states and the certain outcomes are of this kind. And
if separate ensembles are orthogonal, then mixtures preserve separateness, because they preserve
orthogonality; this is so in the classical spaces.

## Main results

* `EnsembleSpace.IsInternal.of_isComponent`: an ensemble with an internal point as a component is
  an internal point;
* `EnsembleSpace.isConvexSet_isInternal`: the internal points form a convex set;
* `EnsembleSpace.not_separate_self`, `EnsembleSpace.IsComponent.not_separate`,
  `EnsembleSpace.IsInternal.not_separate`, `EnsembleSpace.Separate.not_isInternal`;
* `EnsembleSpace.isExtremePoint_of_forall_entropy_le`;
* `EnsembleSpace.preservesSeparateness_of_orthogonal`.
-/

@[expose] public section

open Convexity unitInterval Set

namespace EnsembleSpace

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-- A component of an ensemble is not separate from it. -/
lemma IsComponent.not_separate {a b : X} (h : IsComponent b a) : ¬ Separate b a :=
  not_not_intro h.hasCommonComponent

/-- Separateness is irreflexive. -/
lemma not_separate_self (a : X) : ¬ Separate a a := (IsComponent.refl a).not_separate

/-- An internal point is not separate from any ensemble. -/
lemma IsInternal.not_separate {e : X} (he : IsInternal e) (a : X) : ¬ Separate a e :=
  IsComponent.not_separate (he a)

/-- Separate ensembles are boundary points: the second one is not internal. By symmetry neither is
the first one. -/
lemma Separate.not_isInternal {a b : X} (h : Separate a b) : ¬ IsInternal b :=
  fun hb ↦ hb.not_separate a h

variable [IsCancellativeConvexSpace ℝ X]

/-- An ensemble with an internal point as a component is an internal point. -/
theorem IsInternal.of_isComponent {a e : X} (ha : IsInternal a) (h : IsComponent a e) :
    IsInternal e := fun c ↦ IsComponent.trans (ha c) h

variable (X) in
/-- **The internal points form a convex set.** It is enough that one of the two ensembles is
internal, if it is mixed with a coefficient other than zero
(`EnsembleSpace.IsInternal.of_isComponent`). -/
theorem isConvexSet_isInternal : IsConvexSet ℝ {e : X | IsInternal e} := by
  refine .of_convexCombPair_mem fun s t hs ht hst a ha b hb ↦ ?_
  rw [mix_eq_convexCombPair hs ht hst a b]
  rcases hs.eq_or_lt with rfl | hs'
  · obtain rfl : t = 1 := by simpa using hst
    convert hb using 1
    exact (mix_zero a b)
  · exact IsInternal.of_isComponent ha (isComponent_mix_left hs' a b)

end Convex

section Entropy

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- An ensemble of least entropy is an extreme point. -/
theorem isExtremePoint_of_forall_entropy_le {e : X} (h : ∀ x : X, entropy e ≤ entropy x) :
    IsExtremePoint e := by
  intro a ha
  obtain ⟨p, hp₀, hp₁, x, rfl⟩ := ha.exists_lt_one
  have hq₀ : 0 < (σ p : ℝ) := by rw [coe_symm_eq]; linarith
  have h₁ := entropy_mix_ge p a x
  have h₂ := mul_le_mul_of_nonneg_left (h a) hp₀.le
  have h₃ := mul_le_mul_of_nonneg_left (h x) hq₀.le
  have h₄ : (p : ℝ) * entropy (mix p a x) + σ p * entropy (mix p a x) = entropy (mix p a x) := by
    rw [← add_mul, coe_add_coe_symm, one_mul]
  rcases eq_of_entropy_mix_eq p a x (by linarith) with rfl | rfl | rfl
  · rw [mix_self]
  · simp at hp₀
  · simp at hp₁

/-- If separate ensembles are orthogonal, then mixtures preserve separateness. -/
theorem preservesSeparateness_of_orthogonal (h : ∀ a b : X, Separate a b → Orthogonal a b) :
    PreservesSeparateness X := by
  intro e a b ha hb p
  rcases p.2.1.eq_or_lt with hp₀ | hp₀
  · obtain rfl : p = 0 := Subtype.ext hp₀.symm
    rwa [mix_zero]
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · obtain rfl : p = 1 := Subtype.ext hp₁
    rwa [mix_one]
  exact Orthogonal.separate ((isOrthogonalFor_mix_iff p e a b hp₀ hp₁).1 ⟨h _ _ ha, h _ _ hb⟩)

end Entropy

end EnsembleSpace
