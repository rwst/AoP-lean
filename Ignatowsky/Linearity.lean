/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Homogeneity makes the transformations linear

Space-time is homogeneous if the difference of the images of two events depends only on the
difference of the events. A continuous change of frames with this property is a linear map followed
by a translation. This replaces the assumption of linearity in `Ignatowsky.KinematicalGroup`.
-/

@[expose] public section

namespace Ignatowsky

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] [T2Space W]

/-- A continuous map between homogeneous spaces is affine. -/
theorem exists_linear_of_homogeneous {f : V → W} (hf : Continuous f)
    (h : ∀ a p q, f (p + a) - f p = f (q + a) - f q) :
    ∃ L : V →L[ℝ] W, ∀ p, f p = L p + f 0 := by
  let g : V →+ W :=
    { toFun := fun p => f p - f 0
      map_zero' := sub_self _
      map_add' := fun p q => by
        have := h q p 0
        rw [zero_add] at this
        rw [← this]; abel }
  exact ⟨g.toRealLinearMap (hf.sub continuous_const), fun p => (sub_add_cancel _ _).symm⟩

end Ignatowsky
