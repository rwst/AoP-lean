/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Separate

/-!
# Orthogonality and components

The properties of orthogonality in the book's section *Orthogonality* (chapter *Ensemble spaces*,
`pm-es-orthoProps`). Irreflexivity and symmetry are `EnsembleSpace.not_orthogonal_self` and
`EnsembleSpace.orthogonal_comm`. This file adds that an ensemble is not orthogonal to its
components, and that orthogonal ensembles are separate.

## Main definitions

* `EnsembleSpace.IsOrthogonallyDecomposable`: a mixture of two orthogonal ensembles with weights
  in `(0, 1)`.

## Main results

* `EnsembleSpace.IsComponent.not_orthogonal`: components are not orthogonal;
* `EnsembleSpace.Orthogonal.separate`: orthogonal ensembles are separate;
* `EnsembleSpace.IsOrthogonallyDecomposable.isSeparatelyDecomposable`.
-/

@[expose] public section

open Convexity unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- An ensemble orthogonal to `a` is orthogonal to the components of `a`. -/
lemma Orthogonal.of_isComponent {a b c : X} (h : Orthogonal a b) (hc : IsComponent c b) :
    Orthogonal a c := by
  obtain ⟨p, hp₀, hp₁, x, rfl⟩ := hc.exists_lt_one
  exact ((isOrthogonalFor_mix_iff p a c x hp₀ hp₁).2 h).1

/-- **Components are not orthogonal**: an ensemble is not orthogonal to its components. -/
theorem IsComponent.not_orthogonal {a b : X} (h : IsComponent b a) : ¬ Orthogonal a b :=
  fun hab ↦ not_orthogonal_self b (hab.symm.of_isComponent h)

/-- **Orthogonal ensembles are separate.** -/
theorem Orthogonal.separate {a b : X} (h : Orthogonal a b) : Separate a b := fun hab ↦ by
  obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
  exact hca.not_orthogonal (h.of_isComponent hcb)

/-- `e` is orthogonally decomposable: a mixture of two orthogonal ensembles with weights in
`(0, 1)`. -/
def IsOrthogonallyDecomposable (e : X) : Prop :=
  ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : X, Orthogonal a b ∧ e = mix p a b

/-- An orthogonally decomposable ensemble is separately decomposable. -/
theorem IsOrthogonallyDecomposable.isSeparatelyDecomposable {e : X}
    (h : IsOrthogonallyDecomposable e) : IsSeparatelyDecomposable e := by
  obtain ⟨p, hp₀, hp₁, a, b, hab, he⟩ := h
  exact ⟨p, hp₀, hp₁, a, b, hab.separate, he⟩

end EnsembleSpace
