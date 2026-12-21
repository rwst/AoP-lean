/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.OrthogonalHull
public import ForMathlib.Order.Concept

/-!
# The lattices of orthogonal and of separate subspaces

The book's section *Orthogonal and separate subspaces* (chapter *Ensemble spaces*). Orthogonality
and separateness are irreflexive symmetric relations. For such a relation `R` the book defines the
complement `Uᴿ`, the set of the elements that are related to all elements of `U`, the closure `Uᴿᴿ`,
and the `R`-subspaces, the sets with `Uᴿᴿ = U`. In Mathlib this is formal concept analysis: `Uᴿ` is
`upperPolar R U`, the closure is `extentClosure R`, and the lattice of the `R`-subspaces is
`Concept X X R`, with the subspace as the extent and its complement as the intent. The general
properties of this lattice are in `Mathlib.Order.Concept` and `ForMathlib.Order.Concept`.

An orthogonal subspace contains the hulls of its subsets. A separate subspace need not be convex,
but it contains the components of its elements. So an ensemble that is a component of an element of
`A` and of an element of `B` is in `A ∩ B`, which means that disjoint separate subspaces are
separate. This makes the lattice of the separate subspaces a complete Boolean algebra.

## Main definitions

* `EnsembleSpace.OrthogonalSubspace X`, `EnsembleSpace.SeparateSubspace X`: the two lattices;
* `EnsembleSpace.separateSet U`, `EnsembleSpace.IsSeparateSubspace U`;
* `EnsembleSpace.SeparateSubspace.instCompleteBooleanAlgebra`.

## Main results

* `EnsembleSpace.IsOrthogonalSubspace.convexHull_subset`,
  `EnsembleSpace.IsOrthogonalSubspace.sigmaHull_subset`,
  `EnsembleSpace.IsOrthogonalSubspace.closedHull_subset`;
* `EnsembleSpace.IsSeparateSubspace.mem_of_isComponent`,
  `EnsembleSpace.IsOrthogonalSubspace.mem_of_isComponent`;
* `EnsembleSpace.preservesSeparateness_iff_isConvexSet`: mixtures preserve separateness if and only
  if all separate subspaces are convex.
-/

@[expose] public section

open Convexity Order Set unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-! ### Separate subspaces -/

instance : Std.Symm (Separate (X := X)) := ⟨fun _ _ ↦ Separate.symm⟩

instance : Std.Irrefl (Separate (X := X)) :=
  ⟨fun a h ↦ h (IsComponent.refl a).hasCommonComponent⟩

/-- The set `U^⫫` of the ensembles that are separate from all elements of `U`. -/
def separateSet (U : Set X) : Set X := {a | ∀ b ∈ U, Separate b a}

/-- **A separate subspace** of an ensemble space: `U^⫫⫫ = U`. -/
def IsSeparateSubspace (U : Set X) : Prop := separateSet (separateSet U) = U

lemma separateSet_eq_upperPolar (U : Set X) : separateSet U = upperPolar Separate U := rfl

lemma isSeparateSubspace_iff_isExtent {U : Set X} :
    IsSeparateSubspace U ↔ IsExtent Separate U := by
  rw [isExtent_iff, lowerPolar_eq_upperPolar]
  rfl

lemma isSeparateSubspace_separateSet (U : Set X) : IsSeparateSubspace (separateSet U) := by
  rw [isSeparateSubspace_iff_isExtent, separateSet_eq_upperPolar, ← lowerPolar_eq_upperPolar]
  exact isExtent_lowerPolar

variable (X) in
/-- **The lattice of the separate subspaces.** The extent of an element is the subspace, the intent
is its complement. -/
abbrev SeparateSubspace : Type _ := Concept X X Separate

lemma SeparateSubspace.isSeparateSubspace (A : SeparateSubspace X) :
    IsSeparateSubspace A.extent := isSeparateSubspace_iff_isExtent.2 A.isExtent_extent

lemma SeparateSubspace.separateSet_extent (A : SeparateSubspace X) :
    separateSet A.extent = Aᶜ.extent := A.upperPolar_extent

section Cancellative

variable [IsCancellativeConvexSpace ℝ X]

/-- The components of the elements of `U^⫫` are in `U^⫫`. -/
lemma mem_separateSet_of_isComponent {U : Set X} {a c : X} (ha : a ∈ separateSet U)
    (hc : IsComponent c a) : c ∈ separateSet U := fun b hb ↦ (ha b hb).of_isComponent hc

/-- **A separate subspace contains the components of its elements.** -/
theorem IsSeparateSubspace.mem_of_isComponent {U : Set X} (hU : IsSeparateSubspace U) {a c : X}
    (ha : a ∈ U) (hc : IsComponent c a) : c ∈ U := by
  rw [← hU] at ha ⊢
  exact mem_separateSet_of_isComponent ha hc

/-- **Disjoint separate subspaces are separate.** -/
theorem SeparateSubspace.le_compl_of_disjoint {A B : SeparateSubspace X} (h : Disjoint A B) :
    A ≤ Bᶜ := by
  refine Concept.le_compl_iff.2 fun a ha b hb hab ↦ ?_
  obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
  exact Set.disjoint_left.1 (Concept.disjoint_iff_extent.1 h)
    (A.isSeparateSubspace.mem_of_isComponent ha hca)
    (B.isSeparateSubspace.mem_of_isComponent hb hcb)

/-- **The lattice of the separate subspaces is a complete Boolean algebra.** -/
instance SeparateSubspace.instCompleteBooleanAlgebra :
    CompleteBooleanAlgebra (SeparateSubspace X) :=
  Concept.completeBooleanAlgebra fun _ _ ↦ le_compl_of_disjoint

end Cancellative

/-- Mixtures preserve separateness if and only if all separate subspaces are convex. -/
theorem preservesSeparateness_iff_isConvexSet :
    PreservesSeparateness X ↔ ∀ U : Set X, IsSeparateSubspace U → IsConvexSet ℝ U := by
  refine ⟨fun h U hU ↦ ?_, fun h e a b ha hb p ↦ ?_⟩
  · rw [← hU]
    exact isConvexSet_iff_mix_mem.2 fun p a ha b hb e he ↦ h e a b (ha e he) (hb e he) p
  · exact isConvexSet_iff_mix_mem.1 (h _ (isSeparateSubspace_separateSet {e})) p a
      (fun _ hc ↦ hc ▸ ha) b (fun _ hc ↦ hc ▸ hb) e rfl

/-! ### Orthogonal subspaces -/

variable [TopologicalSpace X] [EnsembleSpace X] {U V : Set X}

instance : Std.Symm (Orthogonal (X := X)) := ⟨fun _ _ ↦ Orthogonal.symm⟩

instance : Std.Irrefl (Orthogonal (X := X)) := ⟨not_orthogonal_self⟩

lemma orthogonalSet_eq_upperPolar (U : Set X) : orthogonalSet U = upperPolar Orthogonal U := rfl

lemma isOrthogonalSubspace_iff_isExtent : IsOrthogonalSubspace U ↔ IsExtent Orthogonal U := by
  rw [isExtent_iff, lowerPolar_eq_upperPolar]
  rfl

variable (X) in
/-- **The lattice of the orthogonal subspaces.** The extent of an element is the subspace, the
intent is its orthogonal complement. -/
abbrev OrthogonalSubspace : Type _ := Concept X X Orthogonal

lemma OrthogonalSubspace.isOrthogonalSubspace (A : OrthogonalSubspace X) :
    IsOrthogonalSubspace A.extent := isOrthogonalSubspace_iff_isExtent.2 A.isExtent_extent

lemma OrthogonalSubspace.orthogonalSet_extent (A : OrthogonalSubspace X) :
    orthogonalSet A.extent = Aᶜ.extent := A.upperPolar_extent

/-- The components of the elements of `Uᗮ` are in `Uᗮ`. -/
lemma mem_orthogonalSet_of_isComponent {a c : X} (ha : a ∈ orthogonalSet U)
    (hc : IsComponent c a) : c ∈ orthogonalSet U := fun b hb ↦ (ha b hb).of_isComponent hc

/-- **An orthogonal subspace contains the components of its elements.** -/
theorem IsOrthogonalSubspace.mem_of_isComponent (hU : IsOrthogonalSubspace U) {a c : X}
    (ha : a ∈ U) (hc : IsComponent c a) : c ∈ U := by
  rw [← hU] at ha ⊢
  exact mem_orthogonalSet_of_isComponent ha hc

/-- **An orthogonal subspace contains the convex hulls of its subsets.** -/
theorem IsOrthogonalSubspace.convexHull_subset (hU : IsOrthogonalSubspace U) (h : V ⊆ U) :
    convexHull ℝ V ⊆ U := convexHull_min h hU.isConvexSet

/-- **An orthogonal subspace contains the closed hulls of its subsets.** -/
theorem IsOrthogonalSubspace.closedHull_subset (hU : IsOrthogonalSubspace U) (h : V ⊆ U) :
    closedHull V ⊆ U := closedHull_min h hU.isConvexSet hU.isClosed

/-- **An orthogonal subspace contains the `σ`-hulls of its subsets.** -/
theorem IsOrthogonalSubspace.sigmaHull_subset (hU : IsOrthogonalSubspace U) (h : V ⊆ U) :
    sigmaHull V ⊆ U := (sigmaHull_subset_closedHull V).trans (hU.closedHull_subset h)

/-- **An orthogonal subspace is equal to its three hulls.** -/
theorem IsOrthogonalSubspace.hulls_eq (hU : IsOrthogonalSubspace U) :
    convexHull ℝ U = U ∧ sigmaHull U = U ∧ closedHull U = U :=
  ⟨hU.isConvexSet.convexHull_eq_self,
    (hU.sigmaHull_subset subset_rfl).antisymm (subset_sigmaHull U),
    (hU.closedHull_subset subset_rfl).antisymm (subset_closedHull U)⟩

/-- A convex closed set need not be an orthogonal subspace: a set `{e}` is one only if `e` is an
extreme point. -/
lemma IsOrthogonalSubspace.isExtremePoint {e : X} (h : IsOrthogonalSubspace {e}) :
    IsExtremePoint e := fun _ ha ↦ h.mem_of_isComponent rfl ha

/-- An orthogonal set is separate: `Uᗮ ⊆ U^⫫`. -/
lemma orthogonalSet_subset_separateSet (U : Set X) : orthogonalSet U ⊆ separateSet U :=
  fun _ ha b hb ↦ (ha b hb).separate

end EnsembleSpace
