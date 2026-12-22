/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives of curves in a Hilbert space, coordinate by coordinate

Let the coordinates `⟨bᵢ, x(t)⟩` of a curve in a Hilbert space be differentiable, with the
derivatives `⟨bᵢ, y(t)⟩`, for a Hilbert basis `b`. In general `x` need not be differentiable. It is,
with the derivative `y`, if `y` is continuous in the norm: then `x(t) = x(0) + ∫₀ᵗ y(s) ds`, because
both sides have the same coordinates.

## Main results

* `HilbertBasis.hasDerivAt_of_forall_inner`
-/

@[expose] public section

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A curve with differentiable coordinates is differentiable**, if the vectors `y t` of the
derivatives of the coordinates depend continuously on `t`. -/
theorem HilbertBasis.hasDerivAt_of_forall_inner [CompleteSpace E] (b : HilbertBasis ι ℂ E)
    {x y : ℝ → E} (hx : ∀ i t, HasDerivAt (fun s => ⟪b i, x s⟫_ℂ) ⟪b i, y t⟫_ℂ t)
    (hy : Continuous y) (t : ℝ) : HasDerivAt x (y t) t := by
  let z : ℝ → E := fun t => x 0 + ∫ s in (0 : ℝ)..t, y s
  have hz : ∀ t, HasDerivAt z (y t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _)
      hy.aestronglyMeasurable.stronglyMeasurableAtFilter hy.continuousAt).const_add _
  have h1 : x = z := by
    refine funext fun t => b.repr.injective (lp.ext (funext fun i => ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, ← sub_eq_zero]
    have h2 : ∀ s, HasDerivAt (fun s => ⟪b i, x s⟫_ℂ - ⟪b i, z s⟫_ℂ) 0 s := fun s => by
      have h3 := ((innerSL ℂ (b i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
      exact ((hx i s).sub h3).congr_deriv (sub_self _)
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) t 0
    refine h3.trans ?_
    simp [z]
  rw [h1]
  exact hz t
