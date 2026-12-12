/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic

/-!
# Convex subsets of ensemble spaces

A nonempty subset `s` of an ensemble space that is closed under mixtures (`IsConvexSet ℝ s`) is
itself an ensemble space, with the subspace topology, the mixtures of the ambient space and the
restricted entropy. Orthogonality in `s` is orthogonality in the ambient space, since it is defined
by the entropy of mixtures. This produces the restricted models of the notes on ensemble space
completeness (`book-problems/ES4/ES4-op1.tex`, Examples 4 and 5) from a standard space.

## Main definitions

* `EnsembleSpace.subtype s hs`: the ensemble space structure on `s`. It is not an instance, since
  the convex structure `ConvexSpace.subtype s hs` it lives on depends on the proof `hs`.

## Main results

* `EnsembleSpace.val_mix_subtype`: mixing in `s` is mixing in the ambient space;
* `EnsembleSpace.entropy_subtype`, `EnsembleSpace.orthogonal_subtype_iff`: the entropy and
  orthogonality of `s` are those of the ambient space.
-/

@[expose] public noncomputable section

open Convexity unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] (s : Set X) (hs : IsConvexSet ℝ s)

/-- Mixing in a convex subset is mixing in the ambient space. -/
lemma val_mix_subtype (p : I) (a b : s) :
    letI := ConvexSpace.subtype s hs
    ((mix p a b : s) : X) = mix p (a : X) b :=
  subtypeVal_convexCombPair s hs _ _ _ _ _ a b

lemma isOrthogonalFor_subtype_iff (S : X → ℝ) (a b : s) :
    letI := ConvexSpace.subtype s hs
    IsOrthogonalFor (fun x : s ↦ S x) a b ↔ IsOrthogonalFor S a b := by
  simp only [IsOrthogonalFor, val_mix_subtype]

variable [TopologicalSpace X] [EnsembleSpace X]

/-- A nonempty convex subset of an ensemble space, with the subspace topology and the restricted
entropy, is an ensemble space. -/
abbrev subtype [Nonempty s] :
    letI := ConvexSpace.subtype s hs
    EnsembleSpace s :=
  letI := ConvexSpace.subtype s hs
  { nonempty := ‹_›
    continuous_mix := continuous_induced_rng.2 <| by
      simp only [Function.comp_def, val_mix_subtype]
      exact continuous_mix.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))))
    entropy := fun a ↦ entropy (a : X)
    continuous_entropy := continuous_entropy.comp continuous_subtypeVal
    entropy_mix_ge := fun p a b ↦ by
      simp only [val_mix_subtype]
      exact entropy_mix_ge p (a : X) b
    eq_of_entropy_mix_eq := fun p a b h ↦ by
      simp only [val_mix_subtype] at h
      rcases eq_of_entropy_mix_eq p (a : X) b h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    entropy_mix_le := fun p a b ↦ by
      simp only [val_mix_subtype]
      exact entropy_mix_le p (a : X) b
    isOrthogonalFor_of_eq := fun p a b hp₀ hp₁ h ↦ by
      simp only [val_mix_subtype] at h
      exact (isOrthogonalFor_subtype_iff s hs _ a b).2 (isOrthogonalFor_of_eq p (a : X) b hp₀ hp₁ h)
    isOrthogonalFor_mix_iff := fun p a b c hp₀ hp₁ ↦ by
      simp only [isOrthogonalFor_subtype_iff s hs entropy, val_mix_subtype]
      exact isOrthogonalFor_mix_iff p (a : X) b c hp₀ hp₁ }

lemma entropy_subtype [Nonempty s] (a : s) :
    letI := ConvexSpace.subtype s hs
    letI := EnsembleSpace.subtype s hs
    entropy a = entropy (a : X) :=
  rfl

lemma orthogonal_subtype_iff [Nonempty s] (a b : s) :
    letI := ConvexSpace.subtype s hs
    letI := EnsembleSpace.subtype s hs
    Orthogonal a b ↔ Orthogonal (a : X) b :=
  isOrthogonalFor_subtype_iff s hs entropy a b

end EnsembleSpace
