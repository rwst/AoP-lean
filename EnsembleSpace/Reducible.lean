/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Separate
public import EnsembleSpace.DiscreteClassical.Basic
import EnsembleSpace.DiscreteClassical.Separate
import EnsembleSpace.Orthogonality

/-!
# Reducible ensemble spaces

The book (chapter *Ensemble spaces*, `pm-es-reducibility`) calls an ensemble space reducible if every
decomposable ensemble is a mixture of two separate ensembles and separate ensembles are orthogonal.
This is its candidate for the classical case.

## Main definitions

* `EnsembleSpace.IsReducible X`: `X` is reducible.

## Main results

* `EnsembleSpace.IsReducible.separate_iff_orthogonal`: in a reducible space separate and orthogonal
  are the same.
* `EnsembleSpace.DiscreteClassical.isReducible`: the discrete classical space is reducible.
-/

@[expose] public section

open Convexity Set

namespace EnsembleSpace

/-- An ensemble space is reducible if every decomposable ensemble is separately decomposable and
separate ensembles are orthogonal. -/
structure IsReducible (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] :
    Prop where
  separatelyDecomposable : SeparatelyDecomposable X
  orthogonal_of_separate : ∀ a b : X, Separate a b → Orthogonal a b

/-- In a reducible space separate and orthogonal are the same. -/
theorem IsReducible.separate_iff_orthogonal {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] (h : IsReducible X) {a b : X} : Separate a b ↔ Orthogonal a b :=
  ⟨h.orthogonal_of_separate a b, Orthogonal.separate⟩

/-- The discrete classical space is reducible. -/
theorem DiscreteClassical.isReducible (α : Type*) [Countable α] [Nonempty α] :
    IsReducible (Distribution (1 : α → Ioc (0 : ℝ) 1)) :=
  ⟨separatelyDecomposable _, fun _ _ h ↦ orthogonal_iff_of_one.2 (separate_iff.1 h)⟩

end EnsembleSpace
