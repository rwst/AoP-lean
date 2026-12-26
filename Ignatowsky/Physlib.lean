/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Ignatowsky.SpaceTime
public import Physlib.Relativity.LorentzGroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparison with the Lorentz group of physlib

physlib defines the Lorentz group by the condition `Λ η Λᵀ η = 1` on matrices. In units with
`c = 1`, the group `lorentzGroup` of this directory consists of the transformations whose matrix is
in physlib's group and which keep the direction of time.
-/

@[expose] public section

open Matrix

namespace Ignatowsky

variable {d : ℕ}

/-- The standard basis of space-time, time first. -/
noncomputable def stdBasis (d : ℕ) :
    Module.Basis (Fin 1 ⊕ Fin d) ℝ (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (Module.Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- The matrix of a transformation of space-time. -/
noncomputable def matrix
    (L : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  LinearMap.toMatrix (stdBasis d) (stdBasis d) (L : _ →ₗ[ℝ] _)

theorem repr_inl (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin 1) :
    (stdBasis d).repr p (Sum.inl i) = p.1 := by
  simp [stdBasis]

theorem repr_inr (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (stdBasis d).repr p (Sum.inr i) = p.2 i := by
  simp [stdBasis]

/-- The quadratic form `t² - |x|²` in terms of physlib's matrix `η`. -/
theorem form_eq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    p.1 ^ 2 - 1 * ‖p.2‖ ^ 2 =
      (stdBasis d).repr p ⬝ᵥ (minkowskiMatrix *ᵥ ((stdBasis d).repr p : _ → ℝ)) := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    minkowskiMatrix.mulVec_inl_0, minkowskiMatrix.mulVec_inr_i, repr_inl, repr_inr, mul_neg,
    Finset.sum_neg_distrib, ← sq]
  ring

theorem repr_apply
    (L : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ((stdBasis d).repr (L p) : _ → ℝ) = matrix L *ᵥ ((stdBasis d).repr p : _ → ℝ) := by
  rw [matrix, LinearMap.toMatrix_mulVec_repr]
  rfl

/-- `L` preserves `t² - |x|²` if and only if its matrix is in physlib's Lorentz group. -/
theorem pres_one_iff
    (L : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d))) :
    Pres 1 L ↔ matrix L ∈ LorentzGroup d := by
  rw [LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self]
  have hq : ∀ p, (L p).1 ^ 2 - 1 * ‖(L p).2‖ ^ 2 = ((stdBasis d).repr p : _ → ℝ) ⬝ᵥ
      (((matrix L)ᵀ * minkowskiMatrix * matrix L) *ᵥ ((stdBasis d).repr p : _ → ℝ)) := by
    intro p
    rw [form_eq, repr_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ _ᵀ,
      Matrix.vecMul_transpose]
  constructor
  · intro h
    have key : ∀ x : Fin 1 ⊕ Fin d → ℝ,
        x ⬝ᵥ (((matrix L)ᵀ * minkowskiMatrix * matrix L) *ᵥ x) = x ⬝ᵥ (minkowskiMatrix *ᵥ x) := by
      intro x
      have h1 := h ((stdBasis d).equivFun.symm x)
      rw [hq, form_eq] at h1
      have h2 : ((stdBasis d).repr ((stdBasis d).equivFun.symm x) : _ → ℝ) = x :=
        (stdBasis d).equivFun.apply_symm_apply x
      rwa [h2] at h1
    have hs1 : ((matrix L)ᵀ * minkowskiMatrix * matrix L)ᵀ =
        (matrix L)ᵀ * minkowskiMatrix * matrix L := by
      rw [transpose_mul, transpose_mul, transpose_transpose, minkowskiMatrix.eq_transpose,
        Matrix.mul_assoc]
    ext i j
    have h1 := key (Pi.single i 1 + Pi.single j 1)
    have h2 := key (Pi.single i 1)
    have h3 := key (Pi.single j 1)
    have h4 := congrFun (congrFun hs1 i) j
    have h5 := congrFun (congrFun (minkowskiMatrix.eq_transpose (d := d)) i) j
    simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct,
      col_apply, transpose_apply] at h1 h2 h3 h4 h5
    linarith
  · intro h p
    rw [hq, h, form_eq]

/-- In units with `c = 1`, `lorentzGroup` is physlib's Lorentz group, restricted to the
transformations that keep the direction of time. -/
theorem mem_lorentzGroup_one_iff
    (L : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d))) :
    L ∈ lorentzGroup (EuclideanSpace ℝ (Fin d)) 1 ↔
      matrix L ∈ LorentzGroup d ∧ 0 < matrix L (Sum.inl 0) (Sum.inl 0) := by
  have h : matrix L (Sum.inl 0) (Sum.inl 0) = (L e₀).1 := by
    rw [matrix, LinearMap.toMatrix_apply, repr_inl]
    have : stdBasis d (Sum.inl 0) = e₀ := by ext <;> simp [stdBasis, e₀]
    rw [this]; rfl
  rw [mem_lorentzGroup, h, ← pres_one_iff]
  norm_num

end Ignatowsky
