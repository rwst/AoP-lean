/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.CooperModel

/-!
# Cooper's theorem

Let `S` be a C₀-semigroup of isometries on a real Hilbert space `X`. By the Wold decomposition,
`X` is the orthogonal sum of the unitary part `⋂ t, range (S t)`, on which every `S t` is onto,
and the pure part. **Cooper's theorem**: on the pure part, `S` is unitarily equivalent to the
right shift on `L²((0, ∞); W)` for a Hilbert space `W`, namely the wandering subspace
`(range T)ᗮ` of the cogenerator `T = I - 2 ∫₀^∞ e^{-t} S t dt`.

The proof combines three facts. The pure part of `S` is `ℓ²(ℕ; W)` with `T` acting as the
unilateral shift (`cogeneratorShiftEquiv`, from the Wold decomposition of `T`). The model
`L²((0, ∞); W)` is `ℓ²(ℕ; W)` as well, through the Laguerre basis, with its cogenerator acting
as the unilateral shift (`CooperModel.laguerreShiftEquiv`,
`CooperModel.modelCogenerator_laguerreShiftEquiv`). And a unitary that intertwines two
cogenerators intertwines the semigroups (`apply_eq_of_cogenerator_comm`). No `H^∞` functional
calculus is used.

## Main results

* `StronglyContinuousSemigroup.cooperEquiv`: the unitary from the pure part onto
  `L²((0, ∞); W)`.
* `StronglyContinuousSemigroup.cooperEquiv_apply`: it carries `S t` to the right shift by `t`.

## References

* J. L. B. Cooper, *One-parameter semigroups of isometric operators in Hilbert space*,
  Ann. of Math. 48 (1947), 827–842.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Section III.9.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal lp

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open CooperModel ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Cooper's theorem**, the equivalence: the pure part of a C₀-semigroup of isometries is
`L²((0, ∞); W)`, `W` the wandering subspace of the cogenerator. -/
noncomputable def cooperEquiv {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) :
    woldPurePart (fun t : ℝ≥0 => S t) ≃ₗᵢ[ℝ]
      halfLineLp (wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one)) :=
  (cogeneratorShiftEquiv hS).symm.trans laguerreShiftEquiv

/-- **Cooper's theorem.** On its pure part, a C₀-semigroup of isometries is unitarily equivalent
to the right shift on `L²((0, ∞); W)`. -/
theorem cooperEquiv_apply {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) (t : ℝ≥0) (x : woldPurePart fun t : ℝ≥0 => S t) :
    cooperEquiv hS ⟨S t x, (isIsometrySemigroup hS).map_mem_woldPurePart x.2 t⟩ =
      rightShiftSemigroup _ t (cooperEquiv hS x) := by
  have hP : ∀ t : ℝ≥0, ∀ x ∈ woldPurePart (fun t : ℝ≥0 => S t),
      S t x ∈ woldPurePart (fun t : ℝ≥0 => S t) :=
    fun t x hx => (isIsometrySemigroup hS).map_mem_woldPurePart hx t
  have hSP := norm_restrict_apply hS hP
  have key := apply_eq_of_cogenerator_comm (S := S.restrict hP)
    (hasGrowthBound_of_norm_map hSP) zero_lt_one
    (hasGrowthBound_of_norm_map norm_rightShiftSemigroup) zero_lt_one (cooperEquiv hS) ?_ t x
  · have hx : S.restrict hP t x = ⟨S t x, (isIsometrySemigroup hS).map_mem_woldPurePart x.2 t⟩ :=
      Subtype.ext (coe_restrict_apply S hP t x)
    rw [← hx]
    exact key
  · intro y
    obtain ⟨f, rfl⟩ := (cogeneratorShiftEquiv hS).surjective y
    have hTP : (S.restrict hP).cogenerator (hasGrowthBound_of_norm_map hSP) zero_lt_one
        (cogeneratorShiftEquiv hS f) = cogeneratorShiftEquiv hS (lp.rightShift ℝ _ 2 f) :=
      Subtype.ext (by
        rw [coe_cogenerator_restrict_apply S hP (hasGrowthBound_of_norm_map hS) zero_lt_one]
        exact cogenerator_cogeneratorShiftEquiv hS f)
    rw [hTP]
    simp only [cooperEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    exact (modelCogenerator_laguerreShiftEquiv f).symm

end TauCeti.Semigroups.StronglyContinuousSemigroup
