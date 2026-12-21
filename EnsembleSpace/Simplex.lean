/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ChoquetSimplex
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.RingTheory.Artinian.Module

/-!
# Finite-dimensional simplexes are the separately monodecomposable spaces

The book (chapter *Ensemble spaces*, conjecture `em-es-conjSimplexMonodecomposable`) conjectures
that a finite-dimensional separately monodecomposable convex space is a simplex. This is true, and
the converse holds too (`EnsembleSpace.isSimplex_univ_iff`): so the simplexes can be defined without
affine independence.

**Proof.** The ensembles `x` with `x ≤ t e` for some `t` are the components of `e`; the vectors `w`
with `-t e ≤ w ≤ t e` form a linear subspace `F_e` of the linear extension
(`EnsembleSpace.faceSpan`), the span of the smallest face that contains `e`. If `e = p a + p̄ b`
with `a` and `b` separate, then `F_a < F_e`, because `b` is in `F_e` but not in `F_a`. So the
recursive splitting of `e` into separate ensembles ends after finitely many steps, with extreme
points, and the space is the hull of its extreme points. These are linearly independent in the
linear extension: a relation between them would write a mixture `u` of extreme points `x_j` with a
component `x_i`, `i ≠ j`; but `x_i` is separate from every `x_j`, hence from `u`. No compactness is
needed.

Conversely, for a simplex the barycentric coordinates define a lattice order, so the simplex is
monodecomposable by the argument for Choquet simplexes, and `e = c_i x_i + c̄_i y` is a separate
decomposition if `0 < c_i < 1`.

## Main definitions

* `EnsembleSpace.affineHull A`: the ensembles that are affine combinations of ensembles in `A`.
* `EnsembleSpace.IsAffinelyIndependent A`: no element of `A` is in the affine hull of the others.
* `EnsembleSpace.IsSimplex Δ`: `Δ` is the hull of a finite nonempty affinely independent set.

## Main results

* `EnsembleSpace.isAffinelyIndependent_iff`: affine independence is linear independence in the
  linear extension, because all ensembles have mass one.
* `EnsembleSpace.convexHull_setOf_isExtremePoint`: a finite-dimensional separately decomposable
  space is the hull of its extreme points.
* `EnsembleSpace.linearIndependent_isExtremePoint`: if mixtures preserve separateness, the extreme
  points are linearly independent; the dimension need not be finite.
* `EnsembleSpace.isSimplex_univ`: the conjecture.
* `EnsembleSpace.isLatticeOrdered_of_convexHull_eq_univ`, `EnsembleSpace.isSimplex_univ_iff`: the
  converse.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

/-! ### Affine hull and simplexes -/

/-- The affine hull: the ensembles that are affine combinations of ensembles in `A`. -/
def affineHull (A : Set X) : Set X := {e | j e ∈ affineSpan ℝ (j '' A)}

/-- No ensemble of `A` is an affine combination of the others. -/
def IsAffinelyIndependent (A : Set X) : Prop := ∀ a ∈ A, a ∉ affineHull (A \ {a})

/-- A simplex: the hull of a finite nonempty set of affinely independent ensembles. -/
def IsSimplex (Δ : Set X) : Prop :=
  ∃ A : Set X, A.Finite ∧ A.Nonempty ∧ IsAffinelyIndependent A ∧ Δ = convexHull ℝ A

/-- All ensembles have mass one, so an ensemble in the linear span is in the affine span. -/
lemma mem_affineHull_iff {A : Set X} {e : X} :
    e ∈ affineHull A ↔ j e ∈ Submodule.span ℝ (j '' A) := by
  refine ⟨fun h ↦ affineSpan_subset_span h, fun h ↦ ?_⟩
  obtain ⟨c, hcA, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 h
  have h1 : ∑ a ∈ c.support, c a = 1 := by
    have := congrArg m hc
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] using this
  have := affineCombination_mem_affineSpan_image h1
    (s' := A) (p := (j : X → LinearExtension ℝ X)) (fun a ha haA ↦ absurd (hcA ha) haA)
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    show ∑ a ∈ c.support, c a • j a = j e from hc] at this

/-- Affine independence of ensembles is linear independence in the linear extension. -/
theorem isAffinelyIndependent_iff {A : Set X} :
    IsAffinelyIndependent A ↔ LinearIndependent ℝ fun a : A ↦ j (a : X) := by
  rw [linearIndependent_iff_notMem_span]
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

/-! ### The space is the hull of its extreme points -/

/-- The span of the smallest face that contains `e`: the vectors `w` with `-t e ≤ w ≤ t e` for some
`t ≥ 0`. -/
def faceSpan (e : X) : Submodule ℝ (LinearExtension ℝ X) where
  carrier := {w | ∃ t : ℝ, 0 ≤ t ∧ t • j e - w ∈ ensembleCone X ∧ t • j e + w ∈ ensembleCone X}
  zero_mem' := ⟨0, le_rfl, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨s, hs, h₁, h₂⟩ ⟨t, ht, h₃, h₄⟩
    refine ⟨s + t, add_nonneg hs ht, ?_, ?_⟩
    · convert add_mem h₁ h₃ using 1
      module
    · convert add_mem h₂ h₄ using 1
      module
  smul_mem' := by
    rintro r w ⟨t, ht, h₁, h₂⟩
    refine ⟨|r| * t, by positivity, ?_⟩
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, mul_smul, ← smul_sub, ← smul_add]
      exact ⟨smul_mem_ensembleCone hr h₁, smul_mem_ensembleCone hr h₂⟩
    · rw [abs_of_nonpos hr]
      constructor
      · convert smul_mem_ensembleCone (neg_nonneg.2 hr) h₂ using 1
        module
      · convert smul_mem_ensembleCone (neg_nonneg.2 hr) h₁ using 1
        module

/-- An ensemble is in the span of the smallest face of `e` if and only if it is a component of
`e`. -/
lemma of_mem_faceSpan_iff [IsCancellativeConvexSpace ℝ X] {a e : X} :
    j a ∈ faceSpan e ↔ IsComponent a e := by
  constructor
  · rintro ⟨t, -, h, -⟩
    exact isComponent_of_smul_sub_smul_mem one_pos (by rwa [one_smul ℝ (j a)])
  · intro h
    obtain ⟨t, ht, h⟩ := isComponent_iff.1 h
    refine ⟨t⁻¹, by positivity, ?_, ?_⟩
    · convert smul_mem_ensembleCone (inv_pos.2 ht).le h using 1
      rw [smul_sub, inv_smul_smul₀ ht.ne']
    · exact add_mem (smul_of_mem_ensembleCone (by positivity) e) (of_mem_ensembleCone a)

/-- The smallest face of a component is contained in the smallest face. -/
lemma faceSpan_le [IsCancellativeConvexSpace ℝ X] {a e : X} (h : IsComponent a e) :
    faceSpan a ≤ faceSpan e := by
  obtain ⟨s, hs, h⟩ := isComponent_iff.1 h
  rintro w ⟨t, ht, h₁, h₂⟩
  have h₃ := smul_mem_ensembleCone (t := t * s⁻¹) (by positivity) h
  have h₄ : (t * s⁻¹) • (j e - s • j a) = (t * s⁻¹) • j e - t • j a := by
    rw [smul_sub, smul_smul, inv_mul_cancel_right₀ hs.ne']
  rw [h₄] at h₃
  refine ⟨t * s⁻¹, by positivity, ?_, ?_⟩
  · convert add_mem h₃ h₁ using 1
    abel
  · convert add_mem h₃ h₂ using 1
    abel

/-- The smallest face of an ensemble separate from another component is strictly smaller. -/
lemma faceSpan_lt [IsCancellativeConvexSpace ℝ X] {a b e : X} (ha : IsComponent a e)
    (hb : IsComponent b e) (hab : Separate a b) : faceSpan a < faceSpan e := by
  refine lt_of_le_of_ne (faceSpan_le ha) fun h ↦ hab ?_
  exact (of_mem_faceSpan_iff.1 (h ▸ of_mem_faceSpan_iff.2 hb)).hasCommonComponent.symm

lemma mix_mem {A : Set X} (hA : IsConvexSet ℝ A) {a b : X} (ha : a ∈ A) (hb : b ∈ A) (p : I) :
    mix p a b ∈ A := hA.convexCombPair_mem ha hb _ _ _

/-- In a finite-dimensional separately decomposable space, every ensemble is a finite mixture of
extreme points. -/
theorem convexHull_setOf_isExtremePoint [IsCancellativeConvexSpace ℝ X]
    [FiniteDimensional ℝ (LinearExtension ℝ X)] (h : SeparatelyDecomposable X) :
    convexHull ℝ {e : X | IsExtremePoint e} = univ := by
  refine eq_univ_of_forall fun e ↦ ?_
  induction hF : faceSpan e using WellFoundedLT.induction generalizing e with
  | ind F ih =>
    subst hF
    by_cases he : IsExtremePoint e
    · exact subset_convexHull_self he
    obtain ⟨p, hp₀, hp₁, a, b, hab, rfl⟩ := h e
      (not_not.1 (mt isExtremePoint_iff_not_isDecomposable.2 he))
    have ha := isComponent_mix_left hp₀ a b
    have hb := isComponent_mix_right hp₁ a b
    exact mix_mem .convexHull (ih _ (faceSpan_lt ha hb hab) a rfl)
      (ih _ (faceSpan_lt hb ha hab.symm) b rfl) p

/-! ### The extreme points are independent -/

/-- If mixtures preserve separateness, `x` is separate from the mixtures of ensembles separate from
`x`: if `t x ≤ Σᵢ rᵢ aᵢ` with `t > 0`, `rᵢ ≥ 0`, then `x` is not separate from all `aᵢ`. -/
lemma PreservesSeparateness.not_sum_sub_mem [IsCancellativeConvexSpace ℝ X]
    (h : PreservesSeparateness X) {ι : Type*} {s : Finset ι} {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i)
    {a : ι → X} {x : X} (hx : ∀ i ∈ s, Separate x (a i)) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ s, r i • j (a i) - t • j x ∉ ensembleCone X := by
  -- the sum is `r · u` with `u` separate from `x`, or zero
  have key : ∑ i ∈ s, r i • j (a i) = 0 ∨
      ∃ q : ℝ, 0 < q ∧ ∃ u : X, Separate x u ∧ ∑ i ∈ s, r i • j (a i) = q • j u := by
    refine Finset.sum_induction _
      (fun w ↦ w = 0 ∨ ∃ q : ℝ, 0 < q ∧ ∃ u : X, Separate x u ∧ w = q • j u) ?_ (.inl rfl) ?_
    · rintro v w (rfl | ⟨q, hq, u, hu, rfl⟩) (rfl | ⟨q', hq', u', hu', rfl⟩)
      · exact .inl (add_zero _)
      · exact .inr ⟨q', hq', u', hu', zero_add _⟩
      · exact .inr ⟨q, hq, u, hu, add_zero _⟩
      · exact .inr ⟨q + q', by positivity, _, h x u u' hu hu' _,
          WeightedEnsemble.smul_of_add_smul_of hq.le hq'.le (by positivity) u u'⟩
    · intro i hi
      rcases (hr i hi).eq_or_lt with h0 | h0
      · exact .inl (by rw [← h0, zero_smul])
      · exact .inr ⟨r i, h0, a i, hx i hi, rfl⟩
  intro hmem
  rcases key with h0 | ⟨q, hq, u, hu, h0⟩
  · rw [h0] at hmem
    have := mass_nonneg_of_mem_ensembleCone hmem
    simp only [zero_sub, map_neg, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one] at this
    linarith
  · rw [h0] at hmem
    exact hu (isComponent_of_smul_sub_smul_mem ht hmem).hasCommonComponent

/-- If mixtures preserve separateness, the extreme points are linearly independent in the linear
extension, that is, affinely independent. -/
theorem linearIndependent_isExtremePoint [IsCancellativeConvexSpace ℝ X]
    (h : PreservesSeparateness X) :
    LinearIndependent ℝ fun e : {e : X | IsExtremePoint e} ↦ j (e : X) := by
  classical
  have key (s : Finset {e : X | IsExtremePoint e}) (g : {e : X | IsExtremePoint e} → ℝ)
      (hg : ∑ e ∈ s, g e • j (e : X) = 0) (i) (hi : i ∈ s) : g i ≤ 0 := by
    by_contra! hgi
    refine h.not_sum_sub_mem (s := s.erase i) (r := fun e ↦ max (-g e) 0) (a := (↑))
      (fun _ _ ↦ le_max_right _ _)
      (fun e he ↦ i.2.separate e.2 fun hie ↦ (Finset.mem_erase.1 he).1 (Subtype.ext hie).symm)
      hgi ?_
    have hsum : ∑ e ∈ s.erase i, max (-g e) 0 • j (e : X) - g i • j (i : X) =
        ∑ e ∈ s.erase i, max (g e) 0 • j (e : X) := by
      have h₁ : ∑ e ∈ s.erase i, g e • j (e : X) =
          ∑ e ∈ s.erase i, max (g e) 0 • j (e : X) - ∑ e ∈ s.erase i, max (-g e) 0 • j (e : X) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [← sub_smul, max_zero_sub_max_neg_zero_eq_self]
      rw [← Finset.add_sum_erase _ _ hi, h₁] at hg
      linear_combination (norm := module) -hg
    rw [hsum]
    exact sum_mem fun e _ ↦ smul_of_mem_ensembleCone (le_max_right _ _) _
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ le_antisymm (key s g hg i hi) ?_
  have := key s (fun e ↦ -g e) (by simp [Finset.sum_neg_distrib, hg]) i hi
  linarith

/-- The book's conjecture `em-es-conjSimplexMonodecomposable`: a finite-dimensional separately
monodecomposable space is a simplex. -/
theorem isSimplex_univ [Nonempty X] [IsCancellativeConvexSpace ℝ X]
    [FiniteDimensional ℝ (LinearExtension ℝ X)] (hs : SeparatelyDecomposable X)
    (hm : Monodecomposable X) : IsSimplex (univ : Set X) := by
  have hli := linearIndependent_isExtremePoint (monodecomposable_iff.1 hm)
  have hhull := convexHull_setOf_isExtremePoint hs
  refine ⟨{e | IsExtremePoint e}, Set.finite_coe_iff.1 hli.finite_of_isNoetherian, ?_,
    isAffinelyIndependent_iff.2 hli, hhull.symm⟩
  rw [← convexHull_nonempty (R := ℝ), hhull]
  exact univ_nonempty

/-! ### The converse -/

section Converse

variable {A : Set X}

/-- A property of ensembles that is preserved by mixing and holds on `A` holds on the hull. -/
lemma forall_of_convexHull_eq_univ (hhull : convexHull ℝ A = univ) {P : X → Prop}
    (hP : ∀ a ∈ A, P a) (hmix : ∀ (p : I) (a b : X), P a → P b → P (mix p a b)) (e : X) : P e := by
  have hC : IsConvexSet ℝ {e | P e} := IsConvexSet.of_convexCombPair_mem
    fun s t hs ht hst a ha b hb ↦ by
      rw [mix_eq_convexCombPair]
      exact hmix _ a b ha hb
  exact convexHull_min (s := A) (C := {e | P e}) hP hC (hhull ▸ mem_univ e)

/-- The affinely independent vertices of a simplex as a basis of the linear extension. The
coordinates are the barycentric coordinates. -/
def vertexBasis (hA : LinearIndependent ℝ fun a : A ↦ j (a : X))
    (hhull : convexHull ℝ A = univ) : Module.Basis A ℝ (LinearExtension ℝ X) :=
  .mk hA <| by
    rw [← LinearExtension.span_range_of ℝ X, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    refine forall_of_convexHull_eq_univ hhull
      (P := fun e ↦ j e ∈ Submodule.span ℝ (range fun a : A ↦ j (a : X)))
      (fun a ha ↦ Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩) (fun p a b ha hb ↦ ?_) e
    rw [of_mix]
    exact add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)

variable (hA : LinearIndependent ℝ fun a : A ↦ j (a : X)) (hhull : convexHull ℝ A = univ)

lemma vertexBasis_repr_of (a : A) :
    (vertexBasis hA hhull).repr (j (a : X)) = Finsupp.single a 1 := by
  rw [← (vertexBasis hA hhull).repr_self a, vertexBasis, Module.Basis.mk_apply]

/-- The weighted ensembles are the vectors with nonnegative barycentric coordinates. -/
lemma mem_ensembleCone_iff_repr {w : LinearExtension ℝ X} :
    w ∈ ensembleCone X ↔ ∀ a, 0 ≤ (vertexBasis hA hhull).repr w a := by
  classical
  constructor
  · intro hw a
    rcases eq_zero_or_exists_of_mem_ensembleCone hw with rfl | ⟨r, hr, e, rfl⟩
    · simp
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine mul_nonneg hr.le (forall_of_convexHull_eq_univ hhull
      (P := fun e ↦ 0 ≤ (vertexBasis hA hhull).repr (j e) a) (fun b hb ↦ ?_)
      (fun p b c hb hc ↦ ?_) e)
    · rw [vertexBasis_repr_of hA hhull ⟨b, hb⟩, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [of_mix, map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg p.2.1 hb) (mul_nonneg (σ p).2.1 hc)
  · intro h
    rw [← (vertexBasis hA hhull).linearCombination_repr w, Finsupp.linearCombination_apply]
    refine sum_mem fun a _ ↦ ?_
    change (vertexBasis hA hhull).repr w a • vertexBasis hA hhull a ∈ _
    rw [show vertexBasis hA hhull a = j (a : X) from Module.Basis.mk_apply _ _ a]
    exact smul_of_mem_ensembleCone (h a) (a : X)

include hA hhull in
/-- The barycentric coordinates make the hull of an affinely independent set a lattice. -/
theorem isLatticeOrdered_of_convexHull_eq_univ : IsLatticeOrdered X := by
  intro u v
  set b := vertexBasis hA hhull
  refine ⟨b.repr.symm (b.repr u ⊓ b.repr v), ?_, ?_, fun z ↦ ?_⟩ <;>
    simp only [mem_ensembleCone_iff_repr hA hhull, map_sub, Finsupp.sub_apply, sub_nonneg]
  · exact fun a ↦ by simp [b]
  · exact fun a ↦ by simp [b]
  · exact fun h₁ h₂ a ↦ by simpa [b] using ⟨h₁ a, h₂ a⟩

variable [IsCancellativeConvexSpace ℝ X]

include hA hhull in
/-- The vertices of a simplex are extreme points. -/
lemma isExtremePoint_of_mem (a : A) : IsExtremePoint (a : X) := by
  classical
  intro e he
  set b := vertexBasis hA hhull
  obtain ⟨t, ht, h⟩ := isComponent_iff.1 he
  rw [mem_ensembleCone_iff_repr hA hhull] at h
  have he0 := (mem_ensembleCone_iff_repr hA hhull).1 (of_mem_ensembleCone e)
  have hw : j e = b.repr (j e) a • j (a : X) := b.repr.injective <| Finsupp.ext fun c ↦ by
    have hc := h c
    have hc0 := he0 c
    simp only [map_sub, map_smul, vertexBasis_repr_of hA hhull, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, b] at hc ⊢
    split_ifs at hc ⊢ with hac
    · rw [hac, mul_one]
    · nlinarith
  have hm := congrArg m hw
  rw [map_smul, LinearExtension.mass_of, LinearExtension.mass_of, smul_eq_mul, mul_one] at hm
  rw [← hm, one_smul] at hw
  exact LinearExtension.of_injective hw

include hA hhull in
/-- A simplex is separately decomposable: split off a vertex with a weight in `(0, 1)`. -/
theorem separatelyDecomposable_of_convexHull_eq_univ : SeparatelyDecomposable X := by
  classical
  intro e he
  set b := vertexBasis hA hhull with hb
  have he0 := (mem_ensembleCone_iff_repr hA hhull).1 (of_mem_ensembleCone e)
  obtain ⟨a, ha⟩ : ∃ a, b.repr (j e) a ≠ 0 := by
    by_contra! h
    have : j e = 0 := b.repr.injective (by rw [map_zero]; exact Finsupp.ext h)
    simpa using congrArg m this
  set c := b.repr (j e) a with hc
  have hc0 : 0 < c := lt_of_le_of_ne (he0 a) (Ne.symm ha)
  -- what remains after removing the vertex `a`
  have hw : j e - c • j (a : X) ∈ ensembleCone X := by
    rw [mem_ensembleCone_iff_repr hA hhull]
    intro d
    simp only [map_sub, map_smul, vertexBasis_repr_of hA hhull, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with had
    · rw [← had, mul_one, hc, hb, sub_self]
    · simpa using he0 d
  rcases eq_zero_or_exists_of_mem_ensembleCone hw with h0 | ⟨r, hr, y, hy⟩
  · -- `e` is the vertex `a`, which is not decomposable
    have hm := congrArg m h0
    simp only [map_sub, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one, map_zero,
      sub_eq_zero] at hm
    rw [← hm, one_smul, sub_eq_zero] at h0
    rw [LinearExtension.of_injective h0] at he
    exact absurd he (isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_of_mem hA hhull a))
  have hm := congrArg m hy
  simp only [map_sub, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one] at hm
  refine ⟨⟨c, hc0.le, by linarith⟩, hc0, by change c < 1; linarith, a, y, fun h ↦ ?_,
    LinearExtension.of_injective (R := ℝ) ?_⟩
  · obtain ⟨d, hda, hdy⟩ := hasCommonComponent_iff.1 h
    rw [isExtremePoint_of_mem hA hhull a d hda] at hdy
    obtain ⟨t, ht, h⟩ := isComponent_iff.1 hdy
    have h₁ := (mem_ensembleCone_iff_repr hA hhull).1 h a
    have h₂ := congrArg (fun w ↦ b.repr w a) hy
    simp only [map_sub, map_smul, vertexBasis_repr_of hA hhull, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ite_true, mul_one, b] at h₁ h₂
    have h₃ : (vertexBasis hA hhull).repr (j y) a = 0 := by
      have : r * (vertexBasis hA hhull).repr (j y) a = 0 := by rw [← h₂, hc, hb, sub_self]
      exact (mul_eq_zero.1 this).resolve_left hr.ne'
    linarith
  · rw [of_mix, coe_symm_eq]
    change j e = c • j (a : X) + (1 - c) • j y
    rw [hm, ← hy]
    abel

end Converse

/-- A finite-dimensional space is a simplex if and only if it is separately decomposable and
monodecomposable. -/
theorem isSimplex_univ_iff [Nonempty X] [IsCancellativeConvexSpace ℝ X]
    [FiniteDimensional ℝ (LinearExtension ℝ X)] :
    IsSimplex (univ : Set X) ↔ SeparatelyDecomposable X ∧ Monodecomposable X := by
  refine ⟨?_, fun h ↦ isSimplex_univ h.1 h.2⟩
  rintro ⟨A, -, -, hA, hhull⟩
  rw [isAffinelyIndependent_iff] at hA
  exact ⟨separatelyDecomposable_of_convexHull_eq_univ hA hhull.symm, monodecomposable_iff.2
    (isLatticeOrdered_of_convexHull_eq_univ hA hhull.symm).preservesSeparateness⟩

end EnsembleSpace
