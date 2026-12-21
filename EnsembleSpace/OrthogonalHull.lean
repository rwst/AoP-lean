/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Hull
public import EnsembleSpace.Orthogonality
public import EnsembleSpace.OrthogonalSubspace

/-!
# Orthogonal sets of ensembles and their hulls

Two sets of ensembles are orthogonal (separate) if every element of one is orthogonal to (separate
from) every element of the other. If two sets are orthogonal, then so are their hulls
(`pm-es-orthoSetHulls`). The reason is that `Aᗮ`, the set of the ensembles that are orthogonal to
all elements of `A`, is convex and closed: convex because mixtures preserve orthogonality, closed
because `a` and `b` are orthogonal if and only if their mixing entropy, a continuous function, is
one bit.

## Main definitions

* `EnsembleSpace.OrthogonalSets A B`, `EnsembleSpace.SeparateSets A B`.

## Main results

* `EnsembleSpace.isConvexSet_orthogonalSet`, `EnsembleSpace.isClosed_orthogonalSet`;
* `EnsembleSpace.OrthogonalSets.separateSets`;
* `EnsembleSpace.OrthogonalSets.convexHull`, `EnsembleSpace.OrthogonalSets.sigmaHull`,
  `EnsembleSpace.OrthogonalSets.closedHull`.
-/

@[expose] public section

open Convexity Real Set unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-- Two sets of ensembles are separate if all their elements are. -/
def SeparateSets (A B : Set X) : Prop := ∀ a ∈ A, ∀ b ∈ B, Separate a b

variable [TopologicalSpace X] [EnsembleSpace X] {A B : Set X}

/-- **Two sets of ensembles are orthogonal** if all their elements are. -/
def OrthogonalSets (A B : Set X) : Prop := ∀ a ∈ A, ∀ b ∈ B, Orthogonal a b

lemma orthogonalSets_iff_subset : OrthogonalSets A B ↔ B ⊆ orthogonalSet A :=
  ⟨fun h b hb a ha ↦ h a ha b hb, fun h a ha _ hb ↦ h hb a ha⟩

lemma OrthogonalSets.symm (h : OrthogonalSets A B) : OrthogonalSets B A :=
  fun b hb a ha ↦ (h a ha b hb).symm

lemma OrthogonalSets.mono {A' B' : Set X} (h : OrthogonalSets A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    OrthogonalSets A' B' := fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- **Orthogonal sets are separate.** -/
theorem OrthogonalSets.separateSets (h : OrthogonalSets A B) : SeparateSets A B :=
  fun a ha b hb ↦ (h a ha b hb).separate

/-- The set `Aᗮ` is convex. -/
theorem isConvexSet_orthogonalSet (A : Set X) : IsConvexSet ℝ (orthogonalSet A) := by
  refine isConvexSet_iff_mix_mem.2 fun p b hb c hc a ha ↦ ?_
  rcases p.2.1.eq_or_lt with h₀ | h₀
  · obtain rfl : p = 0 := Subtype.ext h₀.symm
    simpa using hc a ha
  rcases p.2.2.eq_or_lt with h₁ | h₁
  · obtain rfl : p = 1 := Subtype.ext h₁
    simpa using hb a ha
  exact (isOrthogonalFor_mix_iff p a b c h₀ h₁).1 ⟨hb a ha, hc a ha⟩

/-- The set `Aᗮ` is closed. -/
theorem isClosed_orthogonalSet (A : Set X) : IsClosed (orthogonalSet A) := by
  have h : orthogonalSet A = ⋂ a ∈ A, (fun b ↦ mixingEntropy a b) ⁻¹' {log 2} := by
    ext b
    simp [mem_orthogonalSet, mixingEntropy_eq_log_two_iff]
  rw [h]
  exact isClosed_biInter fun a _ ↦ isClosed_singleton.preimage
    (continuous_mixingEntropy.comp (.prodMk_right a))

/-- **The closed hulls of orthogonal sets are orthogonal.** -/
theorem OrthogonalSets.closedHull (h : OrthogonalSets A B) :
    OrthogonalSets (closedHull A) (closedHull B) := by
  have key {A B : Set X} (h : OrthogonalSets A B) : OrthogonalSets A (EnsembleSpace.closedHull B) :=
    orthogonalSets_iff_subset.2 <| closedHull_min (orthogonalSets_iff_subset.1 h)
      (isConvexSet_orthogonalSet A) (isClosed_orthogonalSet A)
  exact (key (key h).symm).symm

/-- **The `σ`-hulls of orthogonal sets are orthogonal.** -/
theorem OrthogonalSets.sigmaHull (h : OrthogonalSets A B) :
    OrthogonalSets (sigmaHull A) (sigmaHull B) :=
  h.closedHull.mono (sigmaHull_subset_closedHull A) (sigmaHull_subset_closedHull B)

/-- **The convex hulls of orthogonal sets are orthogonal.** -/
theorem OrthogonalSets.convexHull (h : OrthogonalSets A B) :
    OrthogonalSets (convexHull ℝ A) (convexHull ℝ B) :=
  h.sigmaHull.mono (convexHull_subset_sigmaHull A) (convexHull_subset_sigmaHull B)

/-- An orthogonal subspace is convex. -/
lemma IsOrthogonalSubspace.isConvexSet {U : Set X} (hU : IsOrthogonalSubspace U) :
    IsConvexSet ℝ U := by
  rw [← hU]
  exact isConvexSet_orthogonalSet _

/-- An orthogonal subspace is closed. -/
lemma IsOrthogonalSubspace.isClosed {U : Set X} (hU : IsOrthogonalSubspace U) : IsClosed U := by
  rw [← hU]
  exact isClosed_orthogonalSet _

end EnsembleSpace
