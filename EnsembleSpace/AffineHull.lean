/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Hull
public import EnsembleSpace.LinearExtension

import EnsembleSpace.EntropyDilution

/-!
# Affine sets and affine hulls

A set of ensembles is *affine* if it contains the affine combinations `r a + (1 - r) b` of its
elements, whenever they exist as ensembles (chapter *Ensemble spaces* of *Assumptions of Physics*).
The affine hull `ahull A` is the smallest affine set that contains `A`, the closed affine hull
`cahull A` the smallest closed one. We construct the first through the linear extension `W`: it
consists of the ensembles in the affine span of `A` in `W`, that is, of the finite affine
combinations of elements of `A`.

It is not obvious that combinations of two ensembles are enough, because the partial sums of an
affine combination `∑ᵢ rᵢ eᵢ` need not be ensembles. They are enough, since the terms with positive
coefficients form a mixture `b` and the others a mixture `c`, and `∑ᵢ rᵢ eᵢ = (1 + s) b - s c`.

## Main definitions

* `EnsembleSpace.IsAffineSet A`;
* `EnsembleSpace.affineHull`, `EnsembleSpace.closedAffineHull`: closure operators.

## Main results

* `EnsembleSpace.mem_affineHull_iff_affineSpan`, `EnsembleSpace.mem_affineHull_iff`: the affine
  hull in the linear extension; ensembles have mass one, so the linear span gives the same;
* `EnsembleSpace.affineHull_subset_closedAffineHull`;
* `EnsembleSpace.affineHull_convexHull`, `EnsembleSpace.affineHull_eq_self`;
* the affine sets and the closed affine sets form complete lattices.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

local notation "j" => LinearExtension.of ℝ

section Convex

variable {X : Type*} [ConvexSpace ℝ X] {A B : Set X}

local notation "m" => LinearExtension.mass ℝ X

/-- **An affine set** contains the affine combinations `r a + (1 - r) b` of its elements that
exist. -/
def IsAffineSet (A : Set X) : Prop :=
  ∀ r : ℝ, ∀ a ∈ A, ∀ b ∈ A, ∀ e : X, r • j a + (1 - r) • j b = j e → e ∈ A

lemma IsAffineSet.isConvexSet (hA : IsAffineSet A) : IsConvexSet ℝ A :=
  isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ hA p a ha b hb _ (by rw [of_mix, coe_symm_eq])

/-- An intersection of affine sets is affine. -/
lemma IsAffineSet.sInter {S : Set (Set X)} (h : ∀ A ∈ S, IsAffineSet A) : IsAffineSet (⋂₀ S) :=
  fun r a ha b hb e he A hA ↦ h A hA r a (ha A hA) b (hb A hA) e he

/-- An ensemble in the linear span of a set of ensembles is in the affine span, because all
ensembles have mass one. -/
lemma of_mem_affineSpan_iff {e : X} :
    j e ∈ affineSpan ℝ (j '' A) ↔ j e ∈ Submodule.span ℝ (j '' A) := by
  refine ⟨fun h ↦ affineSpan_subset_span h, fun h ↦ ?_⟩
  obtain ⟨c, hcA, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 h
  have h1 : ∑ a ∈ c.support, c a = 1 := by
    have := congrArg m hc
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] using this
  have := affineCombination_mem_affineSpan_image h1
    (s' := A) (p := (j : X → LinearExtension ℝ X)) (fun a ha haA ↦ absurd (hcA ha) haA)
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    show ∑ a ∈ c.support, c a • j a = j e from hc] at this

/-- An affine set contains every ensemble that is a finite affine combination of its elements:
combinations of two ensembles are enough. -/
theorem IsAffineSet.mem_of_mem_span (hA : IsAffineSet A) {e : X}
    (he : j e ∈ Submodule.span ℝ (j '' A)) : e ∈ A := by
  obtain ⟨c, hcA, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 he
  replace hc : ∑ a ∈ c.support, c a • j a = j e := hc
  have h1 : ∑ a ∈ c.support, c a = 1 := by simpa [map_sum] using congrArg m hc
  have hconv := hA.isConvexSet
  by_cases hneg : ∃ a ∈ c.support, c a < 0
  · obtain ⟨hP, hN, h⟩ := sum_smul_of_eq_finMix (fun a : X ↦ a) h1 hneg
    rw [hc] at h
    refine hA (1 + ∑ a ∈ c.support with c a < 0, -c a) _
      (finMix_mem hconv (fun a ha ↦ (Finset.mem_filter.1 ha).2.le) hP
        fun a ha _ ↦ hcA (Finset.mem_filter.1 ha).1) _
      (finMix_mem hconv (fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]) hN
        fun a ha _ ↦ hcA (Finset.mem_filter.1 ha).1) e ?_
    rw [h]
    module
  · push Not at hneg
    have h := of_finMix c (fun a : X ↦ a) _ hneg (h1 ▸ one_pos)
    have hmem := finMix_mem hconv hneg (h1 ▸ one_pos) (e := fun a : X ↦ a) fun a ha _ ↦ hcA ha
    refine hA 1 _ hmem _ hmem e ?_
    rw [h, ← hc]
    simp [h1]

/-- **The affine hull** `ahull A`, the smallest affine set that contains `A`: the ensembles that are
finite affine combinations of elements of `A`. -/
def affineHull : ClosureOperator (Set X) :=
  .ofPred (fun A ↦ {e | j e ∈ affineSpan ℝ (j '' A)}) IsAffineSet
    (fun _ _ ha ↦ subset_affineSpan ℝ _ (mem_image_of_mem _ ha))
    (fun A r a ha b hb e he ↦ by
      change j e ∈ affineSpan ℝ (j '' A)
      rw [of_mem_affineSpan_iff, ← he]
      exact add_mem (Submodule.smul_mem _ _ (of_mem_affineSpan_iff.1 ha))
        (Submodule.smul_mem _ _ (of_mem_affineSpan_iff.1 hb)))
    (fun _ _ hAB hB _ he ↦ hB.mem_of_mem_span
      (Submodule.span_mono (image_mono hAB) (of_mem_affineSpan_iff.1 he)))

lemma mem_affineHull_iff_affineSpan {e : X} : e ∈ affineHull A ↔ j e ∈ affineSpan ℝ (j '' A) :=
  Iff.rfl

/-- All ensembles have mass one, so an ensemble is in the affine hull if it is in the linear
span. -/
lemma mem_affineHull_iff {e : X} : e ∈ affineHull A ↔ j e ∈ Submodule.span ℝ (j '' A) :=
  of_mem_affineSpan_iff

lemma subset_affineHull (A : Set X) : A ⊆ affineHull A := affineHull.le_closure A

lemma isAffineSet_affineHull (A : Set X) : IsAffineSet (affineHull A) :=
  (affineHull (X := X)).isClosed_closure A

lemma affineHull_min (h : A ⊆ B) (hB : IsAffineSet B) : affineHull A ⊆ B :=
  (affineHull (X := X)).closure_min h hB

/-- A set is affine if and only if it is its own affine hull. -/
theorem affineHull_eq_self : affineHull A = A ↔ IsAffineSet A :=
  ((affineHull (X := X)).isClosed_iff).symm

@[simp] lemma affineHull_empty : affineHull (∅ : Set X) = ∅ :=
  affineHull_eq_self.2 fun _ _ h ↦ h.elim

variable (X) in
lemma isAffineSet_univ : IsAffineSet (univ : Set X) := fun _ _ _ _ _ _ _ ↦ trivial

@[simp] lemma affineHull_univ : affineHull (univ : Set X) = univ :=
  affineHull_eq_self.2 (isAffineSet_univ X)

lemma convexHull_subset_affineHull (A : Set X) : convexHull ℝ A ⊆ affineHull A :=
  convexHull_min (subset_affineHull A) (isAffineSet_affineHull A).isConvexSet

/-- A set and its hull have the same affine hull. -/
@[simp] theorem affineHull_convexHull (A : Set X) : affineHull (convexHull ℝ A) = affineHull A :=
  (affineHull_min (convexHull_subset_affineHull A) (isAffineSet_affineHull A)).antisymm
    (affineHull.monotone subset_convexHull_self)

/-- The span of the affine hull in the linear extension. -/
@[simp] lemma span_affineHull (A : Set X) :
    Submodule.span ℝ (j '' affineHull A) = Submodule.span ℝ (j '' A) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (image_mono (subset_affineHull A)))
  rintro _ ⟨e, he, rfl⟩
  exact mem_affineHull_iff.1 he

/-- The affine hull is everything if and only if the set spans the linear extension. -/
lemma affineHull_eq_univ_iff :
    affineHull A = univ ↔ Submodule.span ℝ (j '' A) = ⊤ := by
  constructor
  · intro h
    rw [← span_affineHull, h, image_univ, LinearExtension.span_range_of]
  · exact fun h ↦ eq_univ_of_forall fun e ↦ mem_affineHull_iff.2 (h ▸ trivial)

/-- The affine subsets, ordered by inclusion, form a complete lattice. The infimum is the
intersection and the supremum the affine hull of the union (`EnsembleSpace.coe_sInf_closeds`,
`EnsembleSpace.coe_sSup_closeds`). -/
instance : CompleteLattice (affineHull (X := X)).Closeds := completeLatticeCloseds _

variable [IsCancellativeConvexSpace ℝ X]

@[simp] lemma affineHull_singleton (a : X) : affineHull {a} = {a} := by
  refine affineHull_eq_self.2 fun r b hb c hc e he ↦ ?_
  obtain rfl : b = a := hb
  obtain rfl : c = b := hc
  refine LinearExtension.of_injective (R := ℝ) ?_
  rw [← he]
  module

end Convex

section Topology

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] {A B : Set X}

/-- **The closed affine hull** `cahull A`: the smallest closed affine set that contains `A`. -/
def closedAffineHull : ClosureOperator (Set X) :=
  .ofCompletePred (fun A ↦ IsAffineSet A ∧ IsClosed A) fun _ h ↦
    ⟨.sInter fun A hA ↦ (h A hA).1, isClosed_sInter fun A hA ↦ (h A hA).2⟩

lemma subset_closedAffineHull (A : Set X) : A ⊆ closedAffineHull A :=
  closedAffineHull.le_closure A

lemma isAffineSet_closedAffineHull (A : Set X) : IsAffineSet (closedAffineHull A) :=
  ((closedAffineHull (X := X)).isClosed_closure A).1

lemma isClosed_closedAffineHull (A : Set X) : IsClosed (closedAffineHull A) :=
  ((closedAffineHull (X := X)).isClosed_closure A).2

lemma closedAffineHull_min (h : A ⊆ B) (hB : IsAffineSet B) (hc : IsClosed B) :
    closedAffineHull A ⊆ B :=
  (closedAffineHull (X := X)).closure_min h ⟨hB, hc⟩

/-- A set is closed and affine if and only if it is its own closed affine hull. -/
theorem closedAffineHull_eq_self : closedAffineHull A = A ↔ IsAffineSet A ∧ IsClosed A :=
  ((closedAffineHull (X := X)).isClosed_iff).symm

/-- **The affine hull is contained in the closed affine hull.** -/
theorem affineHull_subset_closedAffineHull (A : Set X) : affineHull A ⊆ closedAffineHull A :=
  affineHull_min (subset_closedAffineHull A) (isAffineSet_closedAffineHull A)

/-- The closure of the affine hull is contained in the closed affine hull. It need not be equal to
it: `EnsembleSpace.DiscreteClassical.closure_affineHull_ne`. -/
theorem closure_affineHull_subset (A : Set X) : closure (affineHull A) ⊆ closedAffineHull A :=
  closure_minimal (affineHull_subset_closedAffineHull A) (isClosed_closedAffineHull A)

/-- The closed affine subsets, ordered by inclusion, form a complete lattice. -/
instance : CompleteLattice (closedAffineHull (X := X)).Closeds := completeLatticeCloseds _

end Topology

end EnsembleSpace
