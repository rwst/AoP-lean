/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Jacobi's formula

The derivative of the determinant of a matrix `M(t)` is `Tr (adj(M) M')`.

## Main statements

* `Matrix.hasDerivAt_det`: Jacobi's formula, for matrices with differentiable entries.
-/

public section

namespace Matrix

/-- **Jacobi's formula**: the derivative of `det (M t)` is `Tr (adj (M t) M'(t))`. -/
theorem hasDerivAt_det {𝕜 R n : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing R]
    [NormedAlgebra 𝕜 R] [Fintype n] [DecidableEq n] {M : 𝕜 → Matrix n n R} {M' : Matrix n n R}
    {t : 𝕜} (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).adjugate * M').trace t := by
  simp only [det_apply']
  refine (HasDerivAt.fun_sum fun σ _ ↦ (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ ↦ h (σ i) i).const_mul _).congr_deriv ?_
  -- the column `k` of `M` is replaced by the one of `M'`
  have hk (k : n) : ((M t).adjugate * M') k k =
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : R) *
        ((∏ j ∈ Finset.univ.erase k, M t (σ j) j) * M' (σ k) k) := by
    have h₁ : ((M t).adjugate * M') k k = cramer (M t) (fun i ↦ M' i k) k := by
      rw [cramer_eq_adjugate_mulVec]
      rfl
    rw [h₁, cramer_apply, det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), updateCol_self, mul_comm (M' _ _)]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [updateCol_ne (Finset.ne_of_mem_erase hj)]
  simp only [trace, diag_apply, hk, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_comm

end Matrix
