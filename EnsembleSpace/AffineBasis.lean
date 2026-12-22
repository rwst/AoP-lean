/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.AffineHull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Affine independence, affine bases and the affine dimension

A set of ensembles is *affinely independent* if none of them is an affine combination of the others.
An *affine basis* is an affinely independent set whose affine hull is the whole space (chapter
*Ensemble spaces* of *Assumptions of Physics*). All ensembles have mass one in the linear extension
`W`, so affine independence of ensembles is linear independence in `W`
(`EnsembleSpace.isAffinelyIndependent_iff`), and the affine bases are the linear bases of `W` that
consist of ensembles. The existence of bases, the exchange of their elements and the equality of
their cardinalities are therefore statements of linear algebra. They need neither an internal point
nor the entropy.

The *affine dimension* of a set `A` is the dimension of the space of directions of `A`, which for
the whole space is the space `V` of differences of ensembles. It is one less than the cardinality of
an affine basis (`EnsembleSpace.IsAffinelyIndependent.affineDim_add_one`).

## Main definitions

* `EnsembleSpace.IsAffinelyIndependent A`, `EnsembleSpace.IsAffineBasis B`;
* `EnsembleSpace.affineDim A`: the affine dimension, a cardinal number;
* `EnsembleSpace.IsLine L`: a one-dimensional affine set.

## Main results

* `EnsembleSpace.IsAffinelyIndependent.exists_subset_subset`: an independent set in `A` is contained
  in an independent set in `A` with the same affine hull as `A`;
* `EnsembleSpace.exists_isAffineBasis`: every ensemble space has an affine basis;
* `EnsembleSpace.IsAffineBasis.exists_insert`, `EnsembleSpace.IsAffineBasis.exists_union`: exchange
  of one element, and of finitely many;
* `EnsembleSpace.IsAffinelyIndependent.mk_le_mk`, `EnsembleSpace.IsAffineBasis.mk_eq_mk`;
* `EnsembleSpace.existsUnique_isLine`: two ensembles are on exactly one line;
* `EnsembleSpace.embed_image_affineHull`, `EnsembleSpace.isAffinelyIndependent_iff_embed`,
  `EnsembleSpace.affineHull_eq_univ_iff_embed`, `EnsembleSpace.isAffineBasis_iff_embed`: the
  corresponding notions in the space `V`, with one of the ensembles as the origin;
* `EnsembleSpace.affineDim_univ`: the affine dimension of the space is the dimension of `V`.
-/

@[expose] public noncomputable section

open Convexity Set
open Cardinal hiding univ

namespace EnsembleSpace

open Differences

universe u

variable {X : Type u} [ConvexSpace ℝ X] {A B S T : Set X}

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

/-! ### Affine independence -/

/-- No ensemble of `A` is an affine combination of the others. -/
def IsAffinelyIndependent (A : Set X) : Prop := ∀ a ∈ A, a ∉ affineHull (A \ {a})

/-- Affine independence of ensembles is linear independence in the linear extension. -/
theorem isAffinelyIndependent_iff : IsAffinelyIndependent A ↔ LinearIndepOn ℝ (j : X → _) A := by
  rw [LinearIndepOn, linearIndependent_iff_notMem_span]
  have himg (a : A) : (fun a : A ↦ j (a : X)) '' (univ \ {a}) = j '' (A \ {(a : X)}) := by
    ext w
    constructor
    · rintro ⟨b, ⟨-, hb⟩, rfl⟩
      exact ⟨b, ⟨b.2, fun h ↦ hb (Subtype.ext h)⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hba⟩, rfl⟩
      exact ⟨⟨b, hb⟩, ⟨trivial, fun h ↦ hba (congrArg Subtype.val h)⟩, rfl⟩
  constructor
  · intro h a
    rw [himg, ← mem_affineHull_iff]
    exact h a a.2
  · intro h a ha
    rw [mem_affineHull_iff, ← himg ⟨a, ha⟩]
    exact h ⟨a, ha⟩

lemma IsAffinelyIndependent.mono (h : IsAffinelyIndependent A) (hBA : B ⊆ A) :
    IsAffinelyIndependent B :=
  isAffinelyIndependent_iff.2 ((isAffinelyIndependent_iff.1 h).mono hBA)

/-- Affine independence is Mathlib's `AffineIndependent` for the images in the linear extension. -/
lemma isAffinelyIndependent_iff_affineIndependent :
    IsAffinelyIndependent A ↔ AffineIndependent ℝ fun a : A ↦ j (a : X) := by
  rw [isAffinelyIndependent_iff, LinearIndepOn, linearIndependent_iff', affineIndependent_iff]
  refine forall₂_congr fun s w ↦ ⟨fun h _ ↦ h, fun h h₀ ↦ h ?_ h₀⟩
  simpa [map_sum] using congrArg m h₀

/-- An affinely independent subset `S` of `A` is contained in an affinely independent subset of `A`
that has the same affine hull as `A`. -/
theorem IsAffinelyIndependent.exists_subset_subset (hS : IsAffinelyIndependent S) (hSA : S ⊆ A) :
    ∃ C, S ⊆ C ∧ C ⊆ A ∧ IsAffinelyIndependent C ∧ affineHull C = affineHull A := by
  obtain ⟨C, hCA, hSC, hspan, hC⟩ :=
    exists_linearIndepOn_extension (isAffinelyIndependent_iff.1 hS) hSA
  refine ⟨C, hSC, hCA, isAffinelyIndependent_iff.2 hC, (affineHull.monotone hCA).antisymm ?_⟩
  exact affineHull_min (fun a ha ↦ mem_affineHull_iff.2 (hspan ⟨a, ha, rfl⟩))
    (isAffineSet_affineHull C)

/-! ### Affine bases -/

/-- **An affine basis**: an affinely independent set whose affine hull is the whole space. -/
structure IsAffineBasis (B : Set X) : Prop where
  isAffinelyIndependent : IsAffinelyIndependent B
  affineHull_eq : affineHull B = univ

/-- The affine bases are the linear bases of the linear extension that consist of ensembles. -/
def IsAffineBasis.toBasis (hB : IsAffineBasis B) : Module.Basis B ℝ (LinearExtension ℝ X) :=
  .mk (show LinearIndependent ℝ fun b : B ↦ j (b : X) from isAffinelyIndependent_iff.1 hB.1) <| by
    rw [← affineHull_eq_univ_iff.1 hB.2, ← image_eq_range]

@[simp] lemma IsAffineBasis.toBasis_apply (hB : IsAffineBasis B) (b : B) :
    hB.toBasis b = j (b : X) := Module.Basis.mk_apply _ _ b

/-- An affinely independent set can be extended to an affine basis. -/
theorem IsAffinelyIndependent.exists_isAffineBasis (hS : IsAffinelyIndependent S) :
    ∃ B, S ⊆ B ∧ IsAffineBasis B := by
  obtain ⟨B, hSB, -, hB, h⟩ := hS.exists_subset_subset (subset_univ S)
  exact ⟨B, hSB, hB, by rw [h, affineHull_univ]⟩

lemma isAffinelyIndependent_empty : IsAffinelyIndependent (∅ : Set X) := fun _ h ↦ h.elim

variable (X) in
/-- **Every ensemble space has an affine basis.** -/
theorem exists_isAffineBasis : ∃ B : Set X, IsAffineBasis B :=
  isAffinelyIndependent_empty.exists_isAffineBasis.imp fun _ h ↦ h.2

/-- **Exchange of one element.** If `a` is not an affine combination of the elements of `T`, then an
element of the basis `B` outside `T` can be replaced by `a`. -/
theorem IsAffineBasis.exists_insert_of_notMem (hB : IsAffineBasis B) {a : X}
    (ha : a ∉ affineHull T) : ∃ e ∈ B, e ∉ T ∧ IsAffineBasis (insert a (B \ {e})) := by
  have hli := isAffinelyIndependent_iff.1 hB.1
  -- an element `e` that occurs in the expansion of `a`
  obtain ⟨c, hcB, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (mem_affineHull_iff.1 (hB.2 ▸ mem_univ a : a ∈ affineHull B))
  obtain ⟨e, heB, heT, hae⟩ : ∃ e ∈ B, e ∉ T ∧ a ∉ affineHull (B \ {e}) := by
    by_contra! h
    refine ha (mem_affineHull_iff.2 ((Finsupp.mem_span_image_iff_linearCombination ℝ).2
      ⟨c, fun e he ↦ by_contra fun heT ↦ ?_, hc⟩))
    obtain ⟨c', hc'B, hc'⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
      (mem_affineHull_iff.1 (h e (hcB he) heT))
    have hcc' : c' = c := linearIndepOn_iffₛ.1 hli c'
      (Finsupp.supported_mono sdiff_subset hc'B) c hcB (hc'.trans hc.symm)
    exact (hc'B (hcc' ▸ he)).2 rfl
  have hae' := mt mem_affineHull_iff.2 hae
  have hspan : j a ∈ Submodule.span ℝ (insert (j e) (j '' (B \ {e}))) := by
    rw [← image_insert_eq, insert_sdiff_singleton, insert_eq_of_mem heB,
      affineHull_eq_univ_iff.1 hB.2]
    trivial
  refine ⟨e, heB, heT, isAffinelyIndependent_iff.2 ((hli.mono sdiff_subset).insert hae'), ?_⟩
  refine eq_univ_of_univ_subset (hB.2 ▸ affineHull_min (fun b hb ↦ ?_) (isAffineSet_affineHull _))
  by_cases hbe : b = e
  · rw [hbe, mem_affineHull_iff, image_insert_eq]
    exact mem_span_insert_exchange hspan hae'
  · exact subset_affineHull _ (.inr ⟨hb, hbe⟩)

/-- **Every basis can be changed to include an arbitrary ensemble.** -/
theorem IsAffineBasis.exists_insert (hB : IsAffineBasis B) (a : X) :
    ∃ e ∈ B, IsAffineBasis (insert a (B \ {e})) := by
  obtain ⟨e, he, -, h⟩ := hB.exists_insert_of_notMem (T := ∅) (a := a) (by simp)
  exact ⟨e, he, h⟩

/-- **Every basis can be changed to include a finite affinely independent set** `S`, by removing as
many elements as `S` has. -/
theorem IsAffineBasis.exists_union (hB : IsAffineBasis B) (hf : S.Finite)
    (hS : IsAffinelyIndependent S) :
    ∃ A ⊆ B, A.Finite ∧ A.ncard = S.ncard ∧ IsAffineBasis (S ∪ (B \ A)) := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅, empty_subset B, finite_empty, rfl, by simpa using hB⟩
  | @insert a S haS hf ih =>
    obtain ⟨A, hAB, hA, hcard, hSA⟩ := ih (hS.mono (subset_insert a S))
    have ha : a ∉ affineHull S := by simpa [haS] using hS a (mem_insert a S)
    obtain ⟨e, he, heS, h⟩ := hSA.exists_insert_of_notMem ha
    obtain ⟨heB, heA⟩ := he.resolve_left heS
    refine ⟨insert e A, insert_subset heB hAB, hA.insert e, ?_, ?_⟩
    · rw [ncard_insert_of_notMem heA hA, ncard_insert_of_notMem haS hf, hcard]
    · convert h using 1
      ext x
      simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ((h | h) | ⟨h, h'⟩)
        · exact .inl h
        · exact .inr ⟨.inl h, fun hx ↦ heS (hx ▸ h)⟩
        · exact .inr ⟨.inr ⟨h, fun hx ↦ h' (.inr hx)⟩, fun hx ↦ h' (.inl hx)⟩
      · rintro (h | ⟨h | ⟨h, h'⟩, h''⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨h, by rintro (hx | hx); exacts [h'' hx, h' hx]⟩

/-- An affinely independent set has at most as many elements as a set whose affine hull is the whole
space. -/
theorem IsAffinelyIndependent.mk_le_mk (hS : IsAffinelyIndependent S)
    (hT : affineHull T = univ) : #S ≤ #T := by
  have h := rank_span_le (R := ℝ) (j '' T)
  rw [affineHull_eq_univ_iff.1 hT, rank_top] at h
  exact (isAffinelyIndependent_iff.1 hS).cardinal_le_rank.trans (h.trans mk_image_le)

/-- **All affine bases have the same cardinality.** -/
theorem IsAffineBasis.mk_eq_mk (hB : IsAffineBasis B) (hT : IsAffineBasis T) : #B = #T :=
  (hB.1.mk_le_mk hT.2).antisymm (hT.1.mk_le_mk hB.2)

/-! ### The affine dimension -/

/-- **The affine dimension** of a set of ensembles: the dimension of the space spanned by the
differences of its elements. For a nonempty affinely independent set it is the cardinality minus one
(`EnsembleSpace.IsAffinelyIndependent.affineDim_add_one`). -/
def affineDim (A : Set X) : Cardinal.{u} := Module.rank ℝ (vectorSpan ℝ (j '' A))

lemma vectorSpan_affineHull (A : Set X) :
    vectorSpan ℝ (j '' affineHull A) = vectorSpan ℝ (j '' A) := by
  refine le_antisymm ?_ (vectorSpan_mono ℝ (image_mono (subset_affineHull A)))
  rw [← direction_affineSpan ℝ (j '' A), ← direction_affineSpan ℝ (j '' affineHull A)]
  refine AffineSubspace.direction_le (affineSpan_le.2 ?_)
  rintro _ ⟨e, he, rfl⟩
  exact he

@[simp] lemma affineDim_affineHull (A : Set X) : affineDim (affineHull A) = affineDim A := by
  rw [affineDim, vectorSpan_affineHull, affineDim]

lemma affineDim_mono (h : A ⊆ B) : affineDim A ≤ affineDim B :=
  Submodule.rank_mono (vectorSpan_mono ℝ (image_mono h))

/-- An ensemble `e` is in the affine hull of `A ∋ a` if and only if the difference `e - a` is a
combination of differences of elements of `A`. -/
lemma mem_affineHull_iff_vectorSpan {a e : X} (ha : a ∈ A) :
    e ∈ affineHull A ↔ j e - j a ∈ vectorSpan ℝ (j '' A) := by
  rw [mem_affineHull_iff_affineSpan, ← direction_affineSpan, ← vsub_eq_sub,
    AffineSubspace.vsub_right_mem_direction_iff_mem
      (subset_affineSpan ℝ _ (mem_image_of_mem _ ha))]

/-- **The affine dimension is the cardinality of an affine basis minus one.** -/
theorem IsAffinelyIndependent.affineDim_add_one (hA : IsAffinelyIndependent A)
    (hne : A.Nonempty) : affineDim A + 1 = #A := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨a, ha⟩ : A)).1
    (isAffinelyIndependent_iff_affineIndependent.1 hA)
  have hspan : vectorSpan ℝ (j '' A) = Submodule.span ℝ (range fun i : {x : A // x ≠ ⟨a, ha⟩} ↦
      (j ((i : A) : X) -ᵥ j a : LinearExtension ℝ X)) := by
    rw [image_eq_range, vectorSpan_range_eq_span_range_vsub_right_ne ℝ _ (⟨a, ha⟩ : A)]
  rw [affineDim, hspan, rank_span hli, mk_range_eq _ hli.injective, ← mk_option,
    mk_congr (Equiv.optionSubtypeNe (⟨a, ha⟩ : A))]

/-- A subset of the same finite dimension has the same affine hull. -/
theorem affineHull_eq_of_affineDim_le (hAB : A ⊆ B) (hne : A.Nonempty)
    (hB : affineDim B < ℵ₀) (h : affineDim B ≤ affineDim A) : affineHull A = affineHull B := by
  obtain ⟨a, ha⟩ := hne
  have : FiniteDimensional ℝ (vectorSpan ℝ (j '' B)) := Module.rank_lt_aleph0_iff.1 hB
  have hle : vectorSpan ℝ (j '' A) ≤ vectorSpan ℝ (j '' B) := vectorSpan_mono ℝ (image_mono hAB)
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (toNat_le_toNat h ((affineDim_mono hAB).trans_lt hB))
  ext e
  rw [mem_affineHull_iff_vectorSpan ha, mem_affineHull_iff_vectorSpan (hAB ha), heq]

/-! ### Lines -/

/-- **A line**: a one-dimensional affine set. -/
structure IsLine (L : Set X) : Prop where
  isAffineSet : IsAffineSet L
  affineDim_eq : affineDim L = 1

section Cancellative

variable [IsCancellativeConvexSpace ℝ X]

lemma isAffinelyIndependent_pair {a b : X} (hab : a ≠ b) : IsAffinelyIndependent {a, b} := by
  rintro c (rfl | rfl)
  · simp [hab]
  · rw [pair_comm]
    simp [hab.symm]

lemma isLine_affineHull_pair {a b : X} (hab : a ≠ b) : IsLine (affineHull {a, b}) := by
  refine ⟨isAffineSet_affineHull _, ?_⟩
  have h := (isAffinelyIndependent_pair hab).affineDim_add_one (insert_nonempty a {b})
  rw [mk_insert (by simpa using hab), mk_singleton] at h
  rw [affineDim_affineHull]
  exact add_one_inj.1 h

/-- A line is the affine hull of any two of its points. -/
lemma IsLine.eq_affineHull {L : Set X} (hL : IsLine L) {a b : X} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : L = affineHull {a, b} := by
  rw [affineHull_eq_of_affineDim_le (pair_subset ha hb) (insert_nonempty a {b})
    (hL.2 ▸ one_lt_aleph0) (by rw [hL.2, ← affineDim_affineHull, (isLine_affineHull_pair hab).2]),
    affineHull_eq_self.2 hL.1]

/-- **There is only one line that contains two distinct ensembles.** -/
theorem existsUnique_isLine {a b : X} (hab : a ≠ b) : ∃! L, IsLine L ∧ a ∈ L ∧ b ∈ L :=
  ⟨affineHull {a, b}, ⟨isLine_affineHull_pair hab, subset_affineHull _ (.inl rfl),
    subset_affineHull _ (.inr rfl)⟩, fun _ h ↦ h.1.eq_affineHull h.2.1 h.2.2 hab⟩

end Cancellative

/-! ### Affine notions in the space of differences -/

/-- The span of the images of `A` in `V` does not change if the origin is left out. -/
lemma map_val_span_embed (a : X) (A : Set X) (ha : a ∈ A) :
    (Submodule.span ℝ (embed a '' (A \ {a}))).map val = vectorSpan ℝ (j '' A) := by
  have h : Submodule.span ℝ (embed a '' (A \ {a})) = Submodule.span ℝ (embed a '' A) := by
    conv_rhs => rw [← insert_eq_of_mem ha, ← insert_sdiff_singleton, image_insert_eq]
    rw [show embed a a = 0 from diff_self a, Submodule.span_insert_zero]
  rw [h, Submodule.map_span, vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem _ ha),
    image_image, image_image]
  rfl

lemma mem_affineHull_iff_embed {a e : X} (ha : a ∈ A) :
    e ∈ affineHull A ↔ embed a e ∈ Submodule.span ℝ (embed a '' (A \ {a})) := by
  rw [mem_affineHull_iff_vectorSpan ha, ← map_val_span_embed a A ha]
  refine ⟨?_, fun h ↦ Submodule.mem_map_of_mem h⟩
  rintro ⟨v, hv, h⟩
  rwa [show v = embed a e from val_injective h] at hv

/-- **The affine hull in `V`**: with an ensemble `a ∈ A` as the origin, the image of the affine hull
of `A` is the part of the linear span of the images of the other elements of `A` that consists of
images of ensembles. It is not needed that `a` is an internal point. -/
theorem embed_image_affineHull {a : X} (ha : a ∈ A) :
    embed a '' affineHull A =
      (Submodule.span ℝ (embed a '' (A \ {a})) : Set (Differences X)) ∩ range (embed a) := by
  ext v
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨(mem_affineHull_iff_embed ha).1 he, e, rfl⟩
  · rintro ⟨hv, e, rfl⟩
    exact ⟨e, (mem_affineHull_iff_embed ha).2 hv, rfl⟩

/-- **Affine independence in `V`**: with `a ∈ A` as the origin, `A` is affinely independent if and
only if the images of its other elements are linearly independent. -/
theorem isAffinelyIndependent_iff_embed {a : X} (ha : a ∈ A) :
    IsAffinelyIndependent A ↔ LinearIndepOn ℝ (embed a) (A \ {a}) := by
  rw [isAffinelyIndependent_iff_affineIndependent,
    affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨a, ha⟩ : A)]
  let f : ↥(A \ {a}) ≃ {x : A // x ≠ ⟨a, ha⟩} :=
    { toFun x := ⟨⟨x, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
      invFun x := ⟨x, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← linearIndependent_equiv f, LinearIndepOn,
    ← (val : Differences X →ₗ[ℝ] _).linearIndependent_iff (LinearMap.ker_eq_bot.2 val_injective)]
  rfl

/-- The span of all differences. -/
lemma vectorSpan_range_of : vectorSpan ℝ (range (j : X → LinearExtension ℝ X)) =
    diffSubmodule X := by
  rw [vectorSpan, diffSubmodule]
  congr 1
  ext w
  simp [mem_vsub]

/-- **The affine hull of `A` is the whole space if and only if `A` spans `V`**, with `a ∈ A` as the
origin. -/
theorem affineHull_eq_univ_iff_embed {a : X} (ha : a ∈ A) :
    affineHull A = univ ↔ Submodule.span ℝ (embed a '' (A \ {a})) = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_univ_of_forall fun e ↦ (mem_affineHull_iff_embed ha).2 ?_⟩
  · refine Submodule.map_injective_of_injective val_injective ?_
    rw [map_val_span_embed a A ha, ← vectorSpan_affineHull, h, image_univ, vectorSpan_range_of,
      Submodule.map_top]
    exact (Submodule.range_subtype (diffSubmodule X)).symm
  · rw [h]; trivial

/-- **Affine bases are bases of `V`**, with one of their elements as the origin. -/
theorem isAffineBasis_iff_embed {a : X} (ha : a ∈ B) :
    IsAffineBasis B ↔ LinearIndepOn ℝ (embed a) (B \ {a}) ∧
      Submodule.span ℝ (embed a '' (B \ {a})) = ⊤ := by
  rw [← isAffinelyIndependent_iff_embed ha, ← affineHull_eq_univ_iff_embed ha]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable (X) in
/-- **The affine dimension of the ensemble space is the dimension of `V`.** -/
theorem affineDim_univ : affineDim (univ : Set X) = Module.rank ℝ (Differences X) := by
  rw [affineDim, image_univ, vectorSpan_range_of]
  rfl

/-- The cardinality of an affine basis is the dimension of the linear extension. -/
lemma IsAffineBasis.mk_eq_rank (hB : IsAffineBasis B) :
    #B = Module.rank ℝ (LinearExtension ℝ X) := hB.toBasis.mk_eq_rank''

lemma IsAffineBasis.nonempty [Nonempty X] (hB : IsAffineBasis B) : B.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := hB.2
  rw [h, affineHull_empty] at this
  exact empty_ne_univ this

variable (X) in
/-- The linear extension has one dimension more than the ensemble space. -/
theorem affineDim_univ_add_one [Nonempty X] :
    affineDim (univ : Set X) + 1 = Module.rank ℝ (LinearExtension ℝ X) := by
  obtain ⟨B, hB⟩ := exists_isAffineBasis X
  rw [← hB.mk_eq_rank, ← hB.1.affineDim_add_one hB.nonempty, ← affineDim_affineHull B, hB.2]

variable (X) in
/-- An ensemble space is finite-dimensional if and only if its linear extension is. -/
theorem affineDim_univ_lt_aleph0_iff [Nonempty X] :
    affineDim (univ : Set X) < ℵ₀ ↔ FiniteDimensional ℝ (LinearExtension ℝ X) := by
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, ← affineDim_univ_add_one X,
    add_lt_aleph0_iff]
  simp [one_lt_aleph0]

end EnsembleSpace
