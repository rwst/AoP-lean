/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Geometry.Convex.Set

/-!
# Pulling back a convex structure along an injective map

Let `f : Y → X` be an injective map into a convex space whose range is a convex set. Then `Y` has a
convex structure for which `f` is affine. This is `Convexity.ConvexSpace.subtype` for a type that is
not a subtype.

## Main definitions

* `Convexity.ConvexSpace.ofInjective`: the convex structure on `Y`.

## Main results

* `Convexity.isAffineMap_ofInjective`: `f` is affine for it.
-/

public section

open Set

namespace Convexity

variable {R X Y : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] [ConvexSpace R X]

private lemma exists_eq_iConvexComb {f : Y → X} (hs : IsConvexSet R (range f))
    (w : StdSimplex R Y) : ∃ y, f y = w.iConvexComb f :=
  hs.iConvexComb_mem fun y _ ↦ mem_range_self y

/-- The convex structure on `Y` for which the injective map `f : Y → X`, whose range is a convex
set, is affine. -/
@[implicit_reducible]
noncomputable def ConvexSpace.ofInjective (f : Y → X) (hf : Function.Injective f)
    (hs : IsConvexSet R (range f)) : ConvexSpace R Y := .mk
  (fun w ↦ (exists_eq_iConvexComb hs w).choose)
  (fun y ↦ hf (by rw [(exists_eq_iConvexComb hs _).choose_spec]; simp))
  (fun w ↦ hf (by
    rw [(exists_eq_iConvexComb hs _).choose_spec, (exists_eq_iConvexComb hs _).choose_spec]
    simp [iConvexComb_assoc, (exists_eq_iConvexComb hs _).choose_spec]))

theorem isAffineMap_ofInjective (f : Y → X) (hf : Function.Injective f)
    (hs : IsConvexSet R (range f)) :
    letI := ConvexSpace.ofInjective f hf hs
    IsAffineMap R f :=
  letI := ConvexSpace.ofInjective f hf hs
  ⟨fun w ↦ (exists_eq_iConvexComb hs w).choose_spec⟩

end Convexity
