/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# The positive part of a Hermitian matrix

For a Hermitian matrix `A` with eigenvalues `aᵢ`, the sum `∑ᵢ aᵢ⁺` of its positive eigenvalues is
both the least trace of a positive semidefinite matrix above `A` and the largest value of
`Tr (E A)` over effects `0 ≤ E ≤ 1`. The extremal matrices come from the functional calculus:
`A⁺ = cfc (·⁺) A` and the spectral projector `cfc 1_{(0, ∞)} A` onto the positive eigenspace.

## Main statements

* `Matrix.trace_eq_sum_inner`: the trace in any orthonormal basis of `𝕜ⁿ`;
* `Matrix.IsHermitian.sum_posPart_eigenvalues_le`: `A ≤ B` and `0 ≤ B` give `∑ᵢ aᵢ⁺ ≤ Tr B`;
* `Matrix.IsHermitian.re_trace_mul_le_sum_posPart`: `Tr (E A) ≤ ∑ᵢ aᵢ⁺` for `0 ≤ E ≤ 1`;
* `Matrix.IsHermitian.cfc_posPart_sub_cfc_negPart`: `A = A⁺ - A⁻`;
* `Matrix.IsHermitian.re_trace_cfc_indicator_mul`: the projector onto the positive eigenspace
  attains `Tr (E A) = ∑ᵢ aᵢ⁺`;
* `Matrix.posSemidef_of_isStarProjection`: projectors are positive semidefinite.
-/

public section

open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- A star projection, `P = Pᴴ = P²`, is positive semidefinite. -/
theorem posSemidef_of_isStarProjection {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have h : Pᴴ * P = P := by
    rw [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  simpa [h] using posSemidef_conjTranspose_mul_self P

variable [DecidableEq n]

/-- The trace of a matrix in an orthonormal basis of `𝕜ⁿ`. -/
theorem trace_eq_sum_inner (M : Matrix n n 𝕜) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    M.trace = ∑ i, ⟪b i, M.toEuclideanLin (b i)⟫_𝕜 := by
  rw [← LinearMap.trace_eq_sum_inner, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun n 𝕜)]
  simp [trace, toLpLin_apply, EuclideanSpace.inner_single_left]

theorem PosSemidef.re_inner_toEuclideanLin_nonneg {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (u : EuclideanSpace 𝕜 n) : 0 ≤ RCLike.re ⟪u, B.toEuclideanLin u⟫_𝕜 := by
  simpa using (isPositive_toEuclideanLin_iff.2 hB).re_inner_nonneg_right u

variable {A : Matrix n n 𝕜}

theorem IsHermitian.inner_toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (i : n) :
    ⟪hA.eigenvectorBasis i, A.toEuclideanLin (hA.eigenvectorBasis i)⟫_𝕜 = hA.eigenvalues i := by
  rw [hA.toEuclideanLin_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 i]
  simp

/-- If `A ≤ B` and `0 ≤ B`, the positive eigenvalues of `A` sum to at most `Tr B`. -/
theorem IsHermitian.sum_posPart_eigenvalues_le (hA : A.IsHermitian) {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (hAB : (B - A).PosSemidef) :
    ∑ i, (hA.eigenvalues i)⁺ ≤ RCLike.re B.trace := by
  rw [B.trace_eq_sum_inner hA.eigenvectorBasis, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ sup_le ?_ (hB.re_inner_toEuclideanLin_nonneg _)
  have h := hAB.re_inner_toEuclideanLin_nonneg (hA.eigenvectorBasis i)
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub,
    hA.inner_toEuclideanLin_eigenvectorBasis, RCLike.ofReal_re] at h
  linarith

/-- For an effect `0 ≤ E ≤ 1`, `Tr (E A)` is at most the sum of the positive eigenvalues of `A`. -/
theorem IsHermitian.re_trace_mul_le_sum_posPart (hA : A.IsHermitian) {E : Matrix n n 𝕜}
    (hE : E.PosSemidef) (hE₁ : (1 - E).PosSemidef) :
    RCLike.re (E * A).trace ≤ ∑ i, (hA.eigenvalues i)⁺ := by
  rw [(E * A).trace_eq_sum_inner hA.eigenvectorBasis, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h₀ := hE.re_inner_toEuclideanLin_nonneg (hA.eigenvectorBasis i)
  have h₁ := hE₁.re_inner_toEuclideanLin_nonneg (hA.eigenvectorBasis i)
  have h1 : (1 : Matrix n n 𝕜).toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvectorBasis i := by
    simp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, h1, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 i] at h₁
  norm_num at h₁
  have hEA : (E * A).toEuclideanLin (hA.eigenvectorBasis i) =
      E.toEuclideanLin (A.toEuclideanLin (hA.eigenvectorBasis i)) := by
    simp [toLpLin_apply, mulVec_mulVec]
  rw [hEA, hA.toEuclideanLin_eigenvectorBasis, map_smul, inner_smul_right, RCLike.re_ofReal_mul]
  rcases le_total 0 (hA.eigenvalues i) with h | h
  · rw [posPart_eq_self.2 h]
    nlinarith
  · rw [posPart_eq_zero.2 h]
    nlinarith

/-- A function with nonnegative values gives a positive semidefinite matrix. -/
theorem posSemidef_cfc (A : Matrix n n 𝕜) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (cfc f A).PosSemidef :=
  nonneg_iff_posSemidef.1 (cfc_nonneg fun x _ ↦ hf x)

/-- `A = A⁺ - A⁻`. -/
theorem IsHermitian.cfc_posPart_sub_cfc_negPart (hA : A.IsHermitian) :
    cfc (fun x : ℝ ↦ x⁺) A - cfc (fun x : ℝ ↦ x⁻) A = A := by
  rw [← cfc_sub (fun x : ℝ ↦ x⁺) (fun x : ℝ ↦ x⁻) A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  simp only [posPart_sub_negPart]
  exact cfc_id' ℝ A hA.isSelfAdjoint

/-- The projector onto the positive eigenspace of `A` attains `Tr (E A) = ∑ᵢ aᵢ⁺`. -/
theorem IsHermitian.re_trace_cfc_indicator_mul (hA : A.IsHermitian) :
    RCLike.re (cfc ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) A * A).trace =
      ∑ i, (hA.eigenvalues i)⁺ := by
  rw [hA.cfc_mul, hA.trace_cfc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_re]
  by_cases h : 0 < hA.eigenvalues i
  · simp [h, posPart_eq_self.2 h.le]
  · simp [h, posPart_eq_zero.2 (not_lt.1 h)]

/-- The spectral projector onto the positive eigenspace is a star projection. -/
theorem isStarProjection_cfc_indicator_Ioi (A : Matrix n n 𝕜) :
    IsStarProjection (cfc ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) A) :=
  TauCeti.isStarProjection_cfc_indicator A _

end Matrix
