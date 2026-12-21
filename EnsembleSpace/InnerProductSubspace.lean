/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Order.Concept
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Subspaces of an inner product space from orthogonality

The book's section *Orthogonal and separate subspaces* (chapter *Ensemble spaces*) starts with an
inner product space `V`. Orthogonality is an irreflexive symmetric relation on the nonzero vectors.
The complement of a set `U` of nonzero vectors, for this relation, is `Uᗮ` without zero, and its
closure is `Uᗮᗮ` without zero. So the lattice of the orthogonally closed subspaces can be recovered
from the pairwise orthogonality of vectors.

Here `Uᗮ` is the orthogonal complement of the span of `U`.

## Main definitions

* `InnerProductSpace.NonzeroOrthogonal 𝕜 V`: orthogonality of nonzero vectors.

## Main results

* `InnerProductSpace.image_upperPolar`: `Uᴿ = Uᗮ \ {0}`;
* `InnerProductSpace.image_extentClosure`: `Uᴿᴿ = Uᗮᗮ \ {0}`;
* `InnerProductSpace.isExtent_iff`: the subspaces of the relation are the sets `K \ {0}` with
  `Kᗮᗮ = K`.
-/

@[expose] public section

open Order Set
open scoped InnerProductSpace

namespace InnerProductSpace

variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Orthogonality of nonzero vectors. -/
def NonzeroOrthogonal (a b : {v : V // v ≠ 0}) : Prop := ⟪(a : V), (b : V)⟫_𝕜 = 0

instance : Std.Symm (NonzeroOrthogonal 𝕜 V) := ⟨fun _ _ ↦ inner_eq_zero_symm.1⟩

instance : Std.Irrefl (NonzeroOrthogonal 𝕜 V) := ⟨fun a h ↦ a.2 (inner_self_eq_zero.1 h)⟩

variable {V}

/-- **The complement of a set `U` of nonzero vectors is `Uᗮ \ {0}`.** -/
theorem image_upperPolar (U : Set {v : V // v ≠ 0}) :
    (↑) '' upperPolar (NonzeroOrthogonal 𝕜 V) U =
      ((Submodule.span 𝕜 ((↑) '' U : Set V))ᗮ : Set V) \ {0} := by
  ext x
  have hx' : x ∈ (Submodule.span 𝕜 ((↑) '' U : Set V))ᗮ ↔ ∀ b ∈ U, ⟪(b : V), x⟫_𝕜 = 0 := by
    refine ⟨fun h b hb ↦ (Submodule.mem_orthogonal _ x).1 h b
      (Submodule.subset_span ⟨b, hb, rfl⟩), fun h ↦ (Submodule.mem_orthogonal _ x).2 fun u hu ↦ ?_⟩
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨b, hb, rfl⟩ := hu
      exact h b hb
    | zero => exact inner_zero_left x
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r u _ hu => rw [inner_smul_left, hu, mul_zero]
  simp only [mem_image, mem_sdiff, SetLike.mem_coe, mem_singleton_iff, hx']
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun b hb ↦ ha hb, a.2⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, hx⟩, fun b hb ↦ h b hb, rfl⟩

variable {𝕜} in
/-- `Kᗮᗮᗮ = Kᗮ`. -/
lemma triorthogonal (K : Submodule 𝕜 V) : Kᗮᗮᗮ = Kᗮ :=
  (Submodule.orthogonal_le K.le_orthogonal_orthogonal).antisymm Kᗮ.le_orthogonal_orthogonal

variable {𝕜} in
/-- The span of `K \ {0}` is `K`. -/
lemma span_sdiff_zero (K : Submodule 𝕜 V) : Submodule.span 𝕜 ((K : Set V) \ {0}) = K := by
  rw [Submodule.span_sdiff_singleton_zero, Submodule.span_eq]

/-- **The closure of a set `U` of nonzero vectors is `Uᗮᗮ \ {0}`.** -/
theorem image_extentClosure (U : Set {v : V // v ≠ 0}) :
    (↑) '' extentClosure (NonzeroOrthogonal 𝕜 V) U =
      ((Submodule.span 𝕜 ((↑) '' U : Set V))ᗮᗮ : Set V) \ {0} := by
  rw [extentClosure_apply, lowerPolar_eq_upperPolar, image_upperPolar, image_upperPolar,
    span_sdiff_zero]

/-- **The subspaces defined by pairwise orthogonality** of nonzero vectors are the orthogonally
closed subspaces of `V`, without zero. -/
theorem isExtent_iff {U : Set {v : V // v ≠ 0}} :
    IsExtent (NonzeroOrthogonal 𝕜 V) U ↔
      ∃ K : Submodule 𝕜 V, Kᗮᗮ = K ∧ (↑) '' U = (K : Set V) \ {0} := by
  have himg : Function.Injective (image ((↑) : {v : V // v ≠ 0} → V)) :=
    image_injective.2 Subtype.val_injective
  have h := image_extentClosure 𝕜 U
  rw [extentClosure_apply] at h
  rw [Order.isExtent_iff]
  refine ⟨fun hU ↦ ⟨(Submodule.span 𝕜 ((↑) '' U : Set V))ᗮᗮ, triorthogonal _, by rwa [hU] at h⟩, ?_⟩
  rintro ⟨K, hK, hU⟩
  refine himg ?_
  rw [h, hU, span_sdiff_zero, hK]

end InnerProductSpace
