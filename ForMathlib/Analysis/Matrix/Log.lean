/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import ForMathlib.Analysis.Matrix.PositivePart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trace inequalities for the logarithm of positive definite matrices

Over `𝕜 = ℝ` or `ℂ`, for positive definite `A` and `B`:

* the logarithm is operator monotone. Mathlib proves this in complex C⋆-algebras (`CFC.log_le_log`),
  and the embedding of `𝕜` in `ℂ` carries it over. We state it as an inequality between traces;
* the symmetric relative entropy `Tr ((A - B) (log A - log B))` bounds how much the mean
  `Tr (H (A - B))` of an observable `H` can change. The proof compares double sums over the
  eigenvalues `aᵢ` of `A` and `bⱼ` of `B` and uses that the logarithmic mean
  `(a - b) / (log a - log b)` is at most `(a + b) / 2`.

## Main statements

* `Real.two_mul_sub_sq_le_mul_log_sub_log`: logarithmic mean and arithmetic mean;
* `Matrix.PosSemidef.re_trace_mul_nonneg`: `0 ≤ Tr (A B)` for `0 ≤ A, B`;
* `Matrix.PosDef.re_trace_mul_cfc_log_le`: `Tr (C log A) ≤ Tr (C log B)` for `A ≤ B` and `0 ≤ C`;
* `Matrix.PosDef.cfc_log_smul`: `log (c A) = log c + log A`;
* `Matrix.PosDef.re_trace_mul_cfc_log_le_add`: the monotonicity for `B ≤ c A`;
* `Matrix.PosDef.two_mul_re_trace_mul_sub_le`:
  `2 Tr (H (A - B)) ≤ Tr ((A - B) (log A - log B)) + Tr (H² (A + B)) / 2`.
-/

public section

open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Real

/-- The logarithmic mean is at most the arithmetic mean:
`2 (a - b)² ≤ (a + b) (a - b) (log a - log b)`. -/
theorem two_mul_sub_sq_le_mul_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 ≤ (a + b) * ((a - b) * (log a - log b)) := by
  wlog h : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge h)
    linarith
  have h₁ := le_log_one_add_of_nonneg (x := a / b - 1) (by rw [sub_nonneg, one_le_div hb]; exact h)
  rw [add_sub_cancel, log_div ha.ne' hb.ne',
    show 2 * (a / b - 1) / (a / b - 1 + 2) = 2 * (a - b) / (a + b) by field_simp; ring,
    div_le_iff₀ (by positivity)] at h₁
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 h)]

end Real

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- The trace of a product of positive semidefinite matrices is non-negative. -/
theorem PosSemidef.re_trace_mul_nonneg {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  rw [(A * B).trace_eq_sum_inner hB.1.eigenvectorBasis, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h : (A * B).toEuclideanLin (hB.1.eigenvectorBasis i) =
      (hB.1.eigenvalues i : 𝕜) • A.toEuclideanLin (hB.1.eigenvectorBasis i) := by
    rw [← map_smul, ← hB.1.toEuclideanLin_eigenvectorBasis]
    simp [toLpLin_apply, mulVec_mulVec]
  rw [h, inner_smul_right, RCLike.re_ofReal_mul]
  exact mul_nonneg (hB.eigenvalues_nonneg i) (hA.re_inner_toEuclideanLin_nonneg _)

variable [DecidableEq n]

/-! ### Monotonicity of the logarithm -/

/-- The entries of a matrix over `𝕜`, as complex numbers. -/
private noncomputable def complexify : Matrix n n 𝕜 →⋆ₐ[ℝ] Matrix n n ℂ where
  toAlgHom := (TauCeti.toComplexStarAlgHom 𝕜).toAlgHom.mapMatrix
  map_star' A := by
    ext i j
    simp [star_apply, mul_comm]

private lemma re_trace_complexify (A : Matrix n n 𝕜) :
    RCLike.re (complexify A).trace = RCLike.re A.trace := by
  simp [complexify, trace]

private lemma PosSemidef.complexify {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (complexify A).PosSemidef := by
  rw [← nonneg_iff_posSemidef] at hA ⊢
  exact map_nonneg (Matrix.complexify (𝕜 := 𝕜) (n := n)) hA

private lemma PosDef.complexify {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (complexify A).PosDef :=
  hA.posSemidef.complexify.posDef_iff_isUnit.2 (hA.isUnit.map Matrix.complexify)

private lemma continuous_complexify : Continuous (complexify (𝕜 := 𝕜) (n := n)) :=
  (complexify (𝕜 := 𝕜) (n := n)).toAlgHom.toLinearMap.continuous_of_finiteDimensional

private lemma complexify_cfc (f : ℝ → ℝ) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    complexify (cfc f A) = cfc f (complexify A) :=
  StarAlgHom.map_cfc complexify f A (A.finite_real_spectrum.continuousOn _)
    continuous_complexify hA.isSelfAdjoint (hA.isSelfAdjoint.map _)

open scoped Matrix.Norms.L2Operator in
/-- **The logarithm is operator monotone**, in trace form and over `𝕜 = ℝ` or `ℂ`: if
`0 < A ≤ B` and `0 ≤ C`, then `Tr (C log A) ≤ Tr (C log B)`. -/
theorem PosDef.re_trace_mul_cfc_log_le {A B C : Matrix n n 𝕜} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) (hC : C.PosSemidef) :
    RCLike.re (C * cfc Real.log A).trace ≤ RCLike.re (C * cfc Real.log B).trace := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef hAB
  have h : CFC.log (Matrix.complexify A) ≤ CFC.log (Matrix.complexify B) :=
    CFC.log_le_log (by rw [le_iff, ← map_sub]; exact hAB.complexify)
      hA.complexify.isStrictlyPositive
  have h' := hC.complexify.re_trace_mul_nonneg (le_iff.1 h)
  rw [CFC.log, CFC.log, ← complexify_cfc _ hA.1, ← complexify_cfc _ hB.1, ← map_sub, ← map_mul,
    re_trace_complexify, mul_sub, trace_sub, map_sub] at h'
  linarith

/-- `log (c A) = log c + log A` for `c > 0` and positive definite `A`. -/
theorem PosDef.cfc_log_smul {A : Matrix n n 𝕜} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • A) = Real.log c • 1 + cfc Real.log A := by
  have hA' := hA.1.isSelfAdjoint
  rw [← cfc_comp_smul c Real.log A ((A.finite_real_spectrum.image _).continuousOn _) hA',
    ← cfc_const_one ℝ A hA', ← cfc_smul (Real.log c) (fun _ ↦ (1 : ℝ)) A continuousOn_const,
    ← cfc_add (a := A) _ _ continuousOn_const (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne']

/-- If `B ≤ c A` for positive definite `A` and `B`, then `Tr (C log B) ≤ Tr (C log A) + log c Tr C`
for `0 ≤ C`. -/
theorem PosDef.re_trace_mul_cfc_log_le_add {A B C : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 < c) (h : (c • A - B).PosSemidef) (hC : C.PosSemidef) :
    RCLike.re (C * cfc Real.log B).trace ≤
      RCLike.re (C * cfc Real.log A).trace + Real.log c * RCLike.re C.trace := by
  refine (hB.re_trace_mul_cfc_log_le h hC).trans_eq ?_
  rw [hA.cfc_log_smul hc, mul_add, mul_smul_comm, mul_one, trace_add, trace_smul, map_add,
    RCLike.smul_re, add_comm]

/-! ### A lower bound for the symmetric relative entropy -/

private lemma re_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w k : 𝕜) :
    2 * ((a - b) * RCLike.re (w * k)) ≤
      (a - b) * (Real.log a - Real.log b) * ‖w‖ ^ 2 + (a + b) / 2 * ‖k‖ ^ 2 := by
  have h₁ := Real.two_mul_sub_sq_le_mul_log_sub_log ha hb
  have h₂ : (a - b) * RCLike.re (w * k) ≤ |a - b| * (‖w‖ * ‖k‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (RCLike.abs_re_le_norm _) (abs_nonneg _)
  have hs : 0 < a + b := add_pos ha hb
  have h₃ : 2 * (|a - b| * (‖w‖ * ‖k‖)) ≤
      2 * (a - b) ^ 2 / (a + b) * ‖w‖ ^ 2 + (a + b) / 2 * ‖k‖ ^ 2 := by
    have := sq_nonneg (2 * |a - b| * ‖w‖ - (a + b) * ‖k‖)
    rw [← sub_nonneg]
    have e : 2 * (a - b) ^ 2 / (a + b) * ‖w‖ ^ 2 + (a + b) / 2 * ‖k‖ ^ 2 -
        2 * (|a - b| * (‖w‖ * ‖k‖)) =
        (2 * |a - b| * ‖w‖ - (a + b) * ‖k‖) ^ 2 / (2 * (a + b)) := by
      rw [← sq_abs (a - b)]
      field_simp
      ring
    rw [e]
    positivity
  have h₄ : 2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * (Real.log a - Real.log b) := by
    rw [div_le_iff₀ hs]
    linarith
  linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖w‖)]

/-- For positive definite `A` and `B` and Hermitian `H`,
`2 Tr (H (A - B)) ≤ Tr ((A - B) (log A - log B)) + Tr (H² (A + B)) / 2`.

In the eigenbases `uᵢ` of `A` and `vⱼ` of `B` all four traces are double sums over `i` and `j`, and
the inequality holds term by term, because the logarithmic mean of two numbers is at most their
arithmetic mean. -/
theorem PosDef.two_mul_re_trace_mul_sub_le {A B H : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hH : H.IsHermitian) :
    2 * RCLike.re (H * (A - B)).trace ≤
      RCLike.re ((A - B) * (cfc Real.log A - cfc Real.log B)).trace +
        RCLike.re (H * H * (A + B)).trace / 2 := by
  set u := hA.1.eigenvectorBasis
  set v := hB.1.eigenvectorBasis
  set a := hA.1.eigenvalues
  set b := hB.1.eigenvalues
  set w : n → n → 𝕜 := fun i j ↦ ⟪v j, u i⟫_𝕜 with hw
  set k : n → n → 𝕜 := fun i j ↦ ⟪u i, H.toEuclideanLin (v j)⟫_𝕜 with hk
  have hsymm (x y : EuclideanSpace 𝕜 n) :
      ⟪H.toEuclideanLin x, y⟫_𝕜 = ⟪x, H.toEuclideanLin y⟫_𝕜 :=
    isSymmetric_toEuclideanLin_iff.2 hH x y
  have hmul (M N : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
      (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
    simp [toLpLin_apply, mulVec_mulVec]
  have hAu (i : n) : A.toEuclideanLin (u i) = (a i : 𝕜) • u i :=
    hA.1.toEuclideanLin_eigenvectorBasis i
  have hBv (j : n) : B.toEuclideanLin (v j) = (b j : 𝕜) • v j :=
    hB.1.toEuclideanLin_eigenvectorBasis j
  -- the traces with `H`
  have h₁ : RCLike.re (H * A).trace = ∑ i, ∑ j, a i * RCLike.re (w i j * k i j) := by
    rw [trace_eq_sum_inner _ u, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul, hAu, map_smul, inner_smul_right, RCLike.re_ofReal_mul, ← Finset.mul_sum, ← map_sum,
      ← hsymm, ← v.sum_inner_mul_inner]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm, mul_comm]
  have h₂ : RCLike.re (H * B).trace = ∑ i, ∑ j, b j * RCLike.re (w i j * k i j) := by
    rw [trace_eq_sum_inner _ v, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul, hBv, map_smul, inner_smul_right, RCLike.re_ofReal_mul, ← Finset.mul_sum, ← map_sum,
      ← u.sum_inner_mul_inner]
  -- the traces with `H²`
  have h₃ : RCLike.re (H * H * A).trace = ∑ i, ∑ j, a i * ‖k i j‖ ^ 2 := by
    rw [trace_eq_sum_inner _ u, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul, hmul, hAu, map_smul, map_smul, inner_smul_right, RCLike.re_ofReal_mul,
      ← Finset.mul_sum, ← hsymm, inner_self_eq_norm_sq, ← v.sum_sq_norm_inner_left]
    simp only [hk, hsymm]
  have h₄ : RCLike.re (H * H * B).trace = ∑ i, ∑ j, b j * ‖k i j‖ ^ 2 := by
    rw [trace_eq_sum_inner _ v, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul, hmul, hBv, map_smul, map_smul, inner_smul_right, RCLike.re_ofReal_mul,
      ← Finset.mul_sum, ← hsymm, inner_self_eq_norm_sq, ← u.sum_sq_norm_inner_right]
  -- the symmetric relative entropy
  have h₅ : RCLike.re ((A - B) * (cfc Real.log A - cfc Real.log B)).trace =
      ∑ i, ∑ j, (a i - b j) * (Real.log (a i) - Real.log (b j)) * ‖w i j‖ ^ 2 := by
    have e (f g : ℝ → ℝ) : RCLike.re (cfc f A * cfc g B).trace =
        ∑ i, ∑ j, f (a i) * g (b j) * ‖w i j‖ ^ 2 := by
      rw [hA.1.re_trace_cfc_mul_cfc hB.1]
      simp only [hw, norm_inner_symm (v _)]
      rfl
    have e₁ := e (fun x ↦ x * Real.log x) (fun _ ↦ 1)
    have e₂ := e (fun x ↦ x) Real.log
    have e₃ := e Real.log (fun x ↦ x)
    have e₄ := e (fun _ ↦ 1) (fun x ↦ x * Real.log x)
    rw [cfc_const_one ℝ B hB.1.isSelfAdjoint, mul_one, ← hA.1.mul_cfc] at e₁
    rw [cfc_id' ℝ A hA.1.isSelfAdjoint] at e₂
    rw [cfc_id' ℝ B hB.1.isSelfAdjoint, trace_mul_comm] at e₃
    rw [cfc_const_one ℝ A hA.1.isSelfAdjoint, one_mul, ← hB.1.mul_cfc] at e₄
    rw [show (A - B) * (cfc Real.log A - cfc Real.log B) = A * cfc Real.log A - A * cfc Real.log B -
      (B * cfc Real.log A - B * cfc Real.log B) by noncomm_ring]
    simp only [trace_sub, map_sub, e₁, e₂, e₃, e₄, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h₅, mul_sub, trace_sub, map_sub, h₁, h₂, mul_add, trace_add, map_add, h₃, h₄,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  linarith [re_mul_le (hA.eigenvalues_pos i) (hB.eigenvalues_pos j) (w i j) (k i j)]

end Matrix
