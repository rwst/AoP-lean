/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.SpecialFunctions.Log.LogGap
public import TauCeti.Analysis.Matrix.Entropy
import ForMathlib.Analysis.Matrix.JacobiFormula
import ForMathlib.Analysis.Matrix.PositivePart
import ForMathlib.MeasureTheory.Integral.Minkowski
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The midpoint gap of `log det` is the square of a metric

For positive definite matrices `A`, `B` over `𝕜 = ℝ` or `ℂ` let

`log det ((A + B) / 2) - (log det A + log det B) / 2`

be the midpoint gap of `log det`. Its square root satisfies the triangle inequality (S. Sra,
*Positive definite matrices and the S-divergence*, 2016). The proof has four steps.

* The gap does not change under `X ↦ R X Rᴴ` with an invertible `R`. So we may take the middle
  matrix to be `1`.
* For fixed `A` and `B` choose the unitary `U` for which `det (A + U B Uᴴ)` is largest. It exists,
  since the unitary group is compact. Replacing `B` by `U B Uᴴ` increases the gap of `A` and `B` and
  keeps the gaps of `A` and `1` and of `1` and `B`.
* At the maximum `A` and `U B Uᴴ` commute (`Matrix.PosDef.commute_of_forall_det_le`). Otherwise
  `C = [U B Uᴴ, adj (A + U B Uᴴ)] ≠ 0`, and the determinant would increase along the unitary matrices
  `(1 - t C)⁻¹ (1 + t C)`. The derivative at `t = 0` follows from Jacobi's formula.
* Commuting matrices have a common basis of eigenvectors. There the gap is a sum of midpoint gaps of
  the logarithm of the eigenvalues, and the claim follows from the one for numbers
  (`Real.sqrt_logGap_le_add`) by Minkowski's inequality.

The midpoint gap of the von Neumann entropy is the integral of the gap of `log det` at `A + t` and
`B + t` over `t > 0`. So its square root satisfies the triangle inequality as well. This deduction is
due to D. Virosztek, *The metric property of the quantum Jensen–Shannon divergence*, 2021, and S. Sra,
*Metrics induced by Jensen–Shannon and related divergences on positive definite matrices*, 2021.

## Main definitions

* `Matrix.logDetGap`: the midpoint gap of `log det`.

## Main statements

* `Matrix.IsHermitian.exists_basis_of_commute`: a common basis of eigenvectors;
* `Matrix.PosDef.sqrt_logDetGap_le_add`: Sra's theorem;
* `Matrix.PosSemidef.integral_logDetGap_add`: the integral formula for the von Neumann entropy;
* `Matrix.PosSemidef.sqrt_vonNeumannEntropy_gap_le_add`: Virosztek's theorem.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n 𝕜}

/-! ### Determinants in a basis of eigenvectors -/

/-- Two commuting Hermitian matrices have a common basis of eigenvectors. -/
theorem IsHermitian.exists_basis_of_commute (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : Commute A B) : ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι 𝕜 (EuclideanSpace 𝕜 n))
      (a β : ι → ℝ), (∀ i, A.toEuclideanLin (b i) = (a i : 𝕜) • b i) ∧
        ∀ i, B.toEuclideanLin (b i) = (β i : 𝕜) • b i := by
  have hA' := isSymmetric_toEuclideanLin_iff.2 hA
  have hB' := isSymmetric_toEuclideanLin_iff.2 hB
  have hAB : Commute A.toEuclideanLin B.toEuclideanLin := by
    refine LinearMap.ext fun x ↦ ?_
    have := congrArg (fun M : Matrix n n 𝕜 ↦ M.toEuclideanLin x) h.eq
    simpa [toLpLin_apply, mulVec_mulVec] using this
  -- the joint eigenspaces
  let V : 𝕜 × 𝕜 → Submodule 𝕜 (EuclideanSpace 𝕜 n) := fun i ↦
    End.eigenspace A.toEuclideanLin i.2 ⊓ End.eigenspace B.toEuclideanLin i.1
  have hi : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hA' hB' hAB
  let b : Basis (Σ i, Fin (finrank 𝕜 (V i))) 𝕜 (EuclideanSpace 𝕜 n) :=
    hi.collectedBasis fun i ↦ finBasis 𝕜 (V i)
  have hb (i) : b i ∈ V i.1 := hi.collectedBasis_mem _ i
  have : Finite (Σ i, Fin (finrank 𝕜 (V i))) := Module.Finite.finite_basis b
  have hreal {T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n} (hT : T.IsSymmetric)
      {c : 𝕜} {x : EuclideanSpace 𝕜 n} (hx : x ∈ End.eigenspace T c) (h₀ : x ≠ 0) :
      T x = (RCLike.re c : 𝕜) • x := by
    have : End.HasEigenvalue T c := End.hasEigenvalue_of_hasEigenvector ⟨hx, h₀⟩
    rw [RCLike.conj_eq_iff_re.1 (hT.conj_eigenvalue_eq_self this)]
    exact End.mem_eigenspace_iff.1 hx
  exact ⟨_, Fintype.ofFinite _, b, fun i ↦ RCLike.re i.1.2, fun i ↦ RCLike.re i.1.1,
    fun i ↦ hreal hA' (Submodule.mem_inf.1 (hb i)).1 (b.ne_zero i),
    fun i ↦ hreal hB' (Submodule.mem_inf.1 (hb i)).2 (b.ne_zero i)⟩

variable {ι : Type*} [Fintype ι] {b : Basis ι 𝕜 (EuclideanSpace 𝕜 n)} {a β : ι → ℝ}

/-- The determinant is the product of the eigenvalues. -/
lemma det_eq_prod_of_basis (h : ∀ i, A.toEuclideanLin (b i) = (a i : 𝕜) • b i) :
    A.det = ((∏ i, a i : ℝ) : 𝕜) := by
  classical
  have h₂ : LinearMap.toMatrix b b A.toEuclideanLin = diagonal fun i ↦ (a i : 𝕜) := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self, diagonal_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  rw [← LinearMap.det_toLpLin 2 A, ← LinearMap.det_toMatrix b, h₂, det_diagonal]
  push_cast
  rfl

lemma PosDef.pos_of_basis (hA : A.PosDef) (h : ∀ i, A.toEuclideanLin (b i) = (a i : 𝕜) • b i)
    (i : ι) : 0 < a i := by
  have h₀ : a i ≠ 0 := fun h₀ ↦ by
    refine hA.det_pos.ne' ?_
    rw [det_eq_prod_of_basis h, Finset.prod_eq_zero (Finset.mem_univ i) h₀, RCLike.ofReal_zero]
  refine lt_of_le_of_ne ?_ h₀.symm
  have := hA.posSemidef.re_inner_toEuclideanLin_nonneg (b i)
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re] at this
  exact nonneg_of_mul_nonneg_left this (by have := b.ne_zero i; positivity)

/-! ### The midpoint gap of `log det` -/

/-- The midpoint gap `log det ((A + B) / 2) - (log det A + log det B) / 2` of `log det`. -/
@[expose] noncomputable def logDetGap (A B : Matrix n n 𝕜) : ℝ :=
  Real.log (RCLike.re ((2⁻¹ : ℝ) • (A + B)).det) -
    (Real.log (RCLike.re A.det) + Real.log (RCLike.re B.det)) / 2

lemma logDetGap_comm (A B : Matrix n n 𝕜) : logDetGap A B = logDetGap B A := by
  rw [logDetGap, logDetGap, add_comm A, add_comm (Real.log _)]

lemma PosDef.re_det_pos (hA : A.PosDef) : 0 < RCLike.re A.det := (RCLike.pos_iff.1 hA.det_pos).1

lemma PosDef.ofReal_re_det (hA : A.PosDef) : ((RCLike.re A.det : ℝ) : 𝕜) = A.det :=
  RCLike.conj_eq_iff_re.1 (RCLike.conj_eq_iff_im.2 (RCLike.pos_iff.1 hA.det_pos).2)

omit [Fintype n] [DecidableEq n] in
lemma PosDef.half_add (hA : A.PosDef) (hB : B.PosDef) : ((2⁻¹ : ℝ) • (A + B)).PosDef :=
  (hA.add hB).smul (by norm_num)

/-- In a common basis of eigenvectors the gap is the sum of the gaps of `log` over the
eigenvalues. -/
lemma PosDef.logDetGap_eq_sum (hA : A.PosDef) (hB : B.PosDef)
    (ha : ∀ i, A.toEuclideanLin (b i) = (a i : 𝕜) • b i)
    (hβ : ∀ i, B.toEuclideanLin (b i) = (β i : 𝕜) • b i) :
    logDetGap A B = ∑ i, Real.logGap (a i) (β i) := by
  have hm (i : ι) : ((2⁻¹ : ℝ) • (A + B)).toEuclideanLin (b i) =
      (((a i + β i) / 2 : ℝ) : 𝕜) • b i := by
    have h₁ : ((2⁻¹ : ℝ) • (A + B)) = ((2⁻¹ : ℝ) : 𝕜) • (A + B) :=
      (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _)
    rw [h₁, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, ha, hβ, ← add_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  have hpa := hA.pos_of_basis ha
  have hpβ := hB.pos_of_basis hβ
  rw [logDetGap, det_eq_prod_of_basis ha, det_eq_prod_of_basis hβ, det_eq_prod_of_basis hm]
  simp only [RCLike.ofReal_re, Real.logGap]
  rw [Real.log_prod fun i _ ↦ (hpa i).ne', Real.log_prod fun i _ ↦ (hpβ i).ne',
    Real.log_prod fun i _ ↦ by linarith [hpa i, hpβ i], Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_add_distrib]

lemma toEuclideanLin_one_apply (x : EuclideanSpace 𝕜 n) :
    (1 : Matrix n n 𝕜).toEuclideanLin x = ((1 : ℝ) : 𝕜) • x := by
  simp

/-! ### Invariance -/

lemma re_det_conj (R : Matrix n n 𝕜) (A : Matrix n n 𝕜) :
    RCLike.re (R * A * Rᴴ).det = ‖R.det‖ ^ 2 * RCLike.re A.det := by
  have : (R * A * Rᴴ).det = ((‖R.det‖ ^ 2 : ℝ) : 𝕜) * A.det := by
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, RCLike.star_def, RCLike.mul_conj]
    push_cast
    ring
  rw [this, RCLike.re_ofReal_mul]

/-- The gap does not change under `X ↦ R X Rᴴ`. -/
lemma PosDef.logDetGap_conj (hA : A.PosDef) (hB : B.PosDef) {R : Matrix n n 𝕜} (hR : IsUnit R) :
    logDetGap (R * A * Rᴴ) (R * B * Rᴴ) = logDetGap A B := by
  have hR₀ : ‖R.det‖ ^ 2 ≠ 0 := by
    simpa using ((isUnit_iff_isUnit_det R).1 hR).ne_zero
  have h : (2⁻¹ : ℝ) • (R * A * Rᴴ + R * B * Rᴴ) = R * ((2⁻¹ : ℝ) • (A + B)) * Rᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  rw [logDetGap, h, re_det_conj, re_det_conj, re_det_conj, Real.log_mul hR₀ hA.re_det_pos.ne',
    Real.log_mul hR₀ hB.re_det_pos.ne', Real.log_mul hR₀ (hA.half_add hB).re_det_pos.ne', logDetGap]
  ring

/-- A positive definite matrix can be transformed into `1`. -/
lemma PosDef.exists_conj_eq_one (hA : A.PosDef) :
    ∃ R : Matrix n n 𝕜, IsUnit R ∧ R * A * Rᴴ = 1 := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (nonneg_iff_posSemidef.2 hA.posSemidef)
  rw [star_eq_conjTranspose] at hS
  have hSu : IsUnit S.det := by
    have := (isUnit_iff_isUnit_det A).1 hA.isUnit
    rw [hS, det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨(S⁻¹)ᴴ, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact (isUnit_nonsing_inv_det S hSu).star
  · rw [hS, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc,
      mul_nonsing_inv S hSu, conjTranspose_one, mul_one]

lemma PosDef.logDetGap_nonneg (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ logDetGap A B := by
  obtain ⟨R, hR, hR₁⟩ := hA.exists_conj_eq_one
  have hB' : (R * B * Rᴴ).PosDef := (IsUnit.posDef_star_right_conjugate_iff hR).2 hB
  obtain ⟨ι, _, b, a, β, ha, hβ⟩ :=
    (isHermitian_one (n := n) (α := 𝕜)).exists_basis_of_commute hB'.1 (Commute.one_left _)
  rw [← hA.logDetGap_conj hB hR, hR₁, PosDef.one.logDetGap_eq_sum hB' ha hβ]
  exact Finset.sum_nonneg fun i _ ↦
    Real.logGap_nonneg (PosDef.one.pos_of_basis ha i) (hB'.pos_of_basis hβ i)

/-! ### The unitary matrix with the largest determinant -/

/-- If no unitary `W` makes `det (A + W B Wᴴ)` larger than `det (A + B)`, then `A` and `B`
commute. -/
theorem PosDef.commute_of_forall_det_le (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ W ∈ unitaryGroup n 𝕜, RCLike.re (A + W * B * Wᴴ).det ≤ RCLike.re (A + B).det) :
    Commute A B := by
  set M := A + B with hM
  have hMp : M.PosDef := hA.add hB
  set C := B * M.adjugate - M.adjugate * B with hC
  have hCH : Cᴴ = -C := by
    rw [hC, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, adjugate_conjTranspose,
      hMp.1.eq, hB.1.eq, neg_sub]
  -- `P t = 1 - t C` and its adjoint `Q t = 1 + t C`
  let P (t : ℝ) : Matrix n n 𝕜 := 1 - t • C
  let Q (t : ℝ) : Matrix n n 𝕜 := 1 + t • C
  have hPH (t : ℝ) : (P t)ᴴ = Q t := by simp [P, Q, hCH, conjTranspose_smul]
  have hQH (t : ℝ) : (Q t)ᴴ = P t := by rw [← hPH, conjTranspose_conjTranspose]
  have hPQ (t : ℝ) : P t * Q t = Q t * P t := by
    simp only [P, Q, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
    abel
  have hpos (t : ℝ) : (P t * Q t).PosDef := by
    have : P t * Q t = 1 + (t • C)ᴴ * (t • C) := by
      rw [conjTranspose_smul, hCH, star_trivial]
      simp only [P, Q, sub_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        smul_neg, neg_mul]
      abel
    rw [this]
    exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)
  have hPu (t : ℝ) : IsUnit (P t).det := by
    have := (isUnit_iff_isUnit_det _).1 (hpos t).isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hQu (t : ℝ) : IsUnit (Q t).det := by
    have := (isUnit_iff_isUnit_det _).1 (hpos t).isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  -- the Cayley transform `W t` is unitary
  let W (t : ℝ) : Matrix n n 𝕜 := (P t)⁻¹ * Q t
  have hWH (t : ℝ) : (W t)ᴴ = P t * (Q t)⁻¹ := by
    simp only [W, conjTranspose_mul, hQH, conjTranspose_nonsing_inv, hPH]
  have hW (t : ℝ) : W t ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hWH]
    calc (P t)⁻¹ * Q t * (P t * (Q t)⁻¹) = (P t)⁻¹ * (Q t * P t) * (Q t)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← hPQ, ← Matrix.mul_assoc, nonsing_inv_mul _ (hPu t), Matrix.one_mul,
            mul_nonsing_inv _ (hQu t)]
  -- the maximality, multiplied by `det (P t) det (Q t)`
  have key (t : ℝ) : (P t * A * Q t + Q t * B * P t).det =
      (P t * Q t).det * (A + W t * B * (W t)ᴴ).det := by
    rw [det_mul, mul_right_comm, ← det_mul, ← det_mul]
    congr 1
    have h₁ : Q t * B * P t = P t * (W t * B * (P t * (Q t)⁻¹)) * Q t := by
      calc Q t * B * P t = P t * (P t)⁻¹ * Q t * B * P t * ((Q t)⁻¹ * Q t) := by
            rw [nonsing_inv_mul _ (hQu t), mul_one, mul_nonsing_inv _ (hPu t), one_mul]
        _ = _ := by simp only [W, Matrix.mul_assoc]
    rw [hWH, h₁, Matrix.mul_add (P t), Matrix.add_mul _ _ (Q t)]
  let g (t : ℝ) : ℝ :=
    RCLike.re M.det * RCLike.re (P t * Q t).det - RCLike.re (P t * A * Q t + Q t * B * P t).det
  have hg₀ : g 0 = 0 := by simp [g, P, Q, hM]
  have hg (t : ℝ) : g 0 ≤ g t := by
    rw [hg₀]
    simp only [g, key]
    rw [← (hpos t).ofReal_re_det, RCLike.re_ofReal_mul, RCLike.ofReal_re, mul_comm, ← mul_sub]
    exact mul_nonneg (hpos t).re_det_pos.le (sub_nonneg.2 (h _ (hW t)))
  -- the derivative of `g` at `0`
  have hd (N : ℝ → Matrix n n 𝕜) (X Y : Matrix n n 𝕜) (hN : ∀ t, N t = N 0 + t • X + (t * t) • Y) :
      HasDerivAt (fun t ↦ RCLike.re (N t).det) (RCLike.re ((N 0).adjugate * X).trace) 0 := by
    refine (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_det fun i j ↦ ?_)
    have h₁ : (fun t ↦ N t i j) = fun t : ℝ ↦ N 0 i j + t • X i j + (t * t) • Y i j := by
      ext t
      rw [hN t]
      rfl
    rw [h₁]
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const (X i j)).const_add (N 0 i j)).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const (Y i j))).congr_deriv ?_
    simp
  have hd₁ : HasDerivAt (fun t ↦ RCLike.re (P t * Q t).det) 0 0 := by
    refine (hd (fun t ↦ P t * Q t) 0 (-(C * C)) fun t ↦ ?_).congr_deriv (by simp)
    simp only [P, Q, zero_smul, smul_zero, add_zero, sub_zero, sub_mul, mul_add, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_neg, ← smul_smul]
    abel
  have hd₂ := hd (fun t ↦ P t * A * Q t + Q t * B * P t) (A * C - C * A + C * B - B * C)
    (-(C * A * C) - C * B * C) fun t ↦ by
      simp only [P, Q, zero_smul, add_zero, sub_zero, one_mul, mul_one, sub_mul, add_mul, mul_add,
        mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_neg, ← smul_smul]
      abel
  have hder := (hd₁.const_mul (RCLike.re M.det)).sub hd₂
  have h₀ := IsLocalMin.hasDerivAt_eq_zero (f := g) (Eventually.of_forall hg) hder
  -- it is twice the trace of `Cᴴ C`
  have htr : (((1 : Matrix n n 𝕜) * A * 1 + 1 * B * 1).adjugate *
      (A * C - C * A + C * B - B * C)).trace = -(2 * (Cᴴ * C).trace) := by
    rw [one_mul, mul_one, one_mul, mul_one, ← hM, hCH]
    have hA' : A = M - B := by rw [hM, add_sub_cancel_right]
    have h₁ : M.adjugate * (A * C - C * A + C * B - B * C) =
        (M.adjugate * M) * C - M.adjugate * C * M - 2 • (M.adjugate * B * C) +
          2 • (M.adjugate * C * B) := by
      rw [hA']
      noncomm_ring
    have h₂ : (M.adjugate * C * M).trace = ((M.adjugate * M) * C).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate, adjugate_mul]
    have h₃ : (M.adjugate * C * B).trace = (B * M.adjugate * C).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    rw [h₁, trace_add, trace_sub, trace_sub, h₂, trace_smul, trace_smul, h₃, sub_self, neg_mul,
      trace_neg]
    nth_rw 3 [hC]
    rw [sub_mul, trace_sub]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hC₀ : C = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
    have hn := (posSemidef_conjTranspose_mul_self C).trace_nonneg
    rw [RCLike.nonneg_iff] at hn
    have hre : RCLike.re (Cᴴ * C).trace = 0 := by
      simp only [P, Q, zero_smul, sub_zero, add_zero, htr] at h₀
      rw [mul_zero, zero_sub, neg_eq_zero, map_neg, neg_eq_zero,
        ← RCLike.ofReal_ofNat, RCLike.re_ofReal_mul] at h₀
      linarith
    exact RCLike.ext (by simpa using hre) (by simpa using hn.2)
  -- `B` commutes with `adj M`, hence with `M`
  have hBM : B * M.adjugate = M.adjugate * B := sub_eq_zero.1 hC₀
  have hBM' : M.det • (M * B) = M.det • (B * M) := by
    calc M.det • (M * B) = M * B * (M.adjugate * M) := by rw [adjugate_mul, Matrix.mul_smul, mul_one]
      _ = M * (B * M.adjugate) * M := by simp only [Matrix.mul_assoc]
      _ = M * M.adjugate * (B * M) := by rw [hBM]; simp only [Matrix.mul_assoc]
      _ = M.det • (B * M) := by rw [mul_adjugate, Matrix.smul_mul, one_mul]
  have hMB : M * B = B * M := smul_right_injective _ hMp.det_pos.ne' hBM'
  rw [hM, add_mul, mul_add] at hMB
  exact add_right_cancel hMB

/-- Some unitary `U` makes `U B Uᴴ` commute with `A` and does not decrease the gap. -/
theorem PosDef.exists_commute_logDetGap_le (hA : A.PosDef) (hB : B.PosDef) :
    ∃ U ∈ unitaryGroup n 𝕜, Commute A (U * B * Uᴴ) ∧ logDetGap A B ≤ logDetGap A (U * B * Uᴴ) := by
  have hc : Continuous fun W : Matrix n n 𝕜 ↦ RCLike.re (A + W * B * Wᴴ).det :=
    RCLike.continuous_re.comp (Continuous.matrix_det (by fun_prop))
  obtain ⟨U, hU, hmax⟩ := (TauCeti.Matrix.isCompact_unitaryGroup (n := n) (𝕜 := 𝕜)).exists_isMaxOn
    ⟨1, one_mem _⟩ hc.continuousOn
  have hUu : IsUnit U := Unitary.isUnit_coe (U := ⟨U, hU⟩)
  have hB' : (U * B * Uᴴ).PosDef := (IsUnit.posDef_star_right_conjugate_iff hUu).2 hB
  refine ⟨U, hU, hA.commute_of_forall_det_le hB' fun W hW ↦ ?_, ?_⟩
  · have := hmax (mul_mem hW hU)
    simpa only [mem_ofPred_eq, conjTranspose_mul, Matrix.mul_assoc] using this
  · have h₁ : RCLike.re (A + B).det ≤ RCLike.re (A + U * B * Uᴴ).det := by
      simpa using hmax (one_mem (unitaryGroup n 𝕜))
    have h₂ : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU)
    have h₃ (X : Matrix n n 𝕜) : RCLike.re ((2⁻¹ : ℝ) • X).det =
        2⁻¹ ^ Fintype.card n * RCLike.re X.det := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), det_smul, ← RCLike.ofReal_pow,
        RCLike.re_ofReal_mul]
    rw [logDetGap, logDetGap, re_det_conj, h₂, one_pow, one_mul, h₃, h₃]
    have := (hA.add hB).re_det_pos
    gcongr

/-! ### The triangle inequality -/

private lemma PosDef.sqrt_logDetGap_le_add_one (hA : A.PosDef) (hB : B.PosDef) :
    √(logDetGap A B) ≤ √(logDetGap A 1) + √(logDetGap 1 B) := by
  obtain ⟨U, hU, hcomm, hle⟩ := hA.exists_commute_logDetGap_le hB
  have hUu : IsUnit U := Unitary.isUnit_coe (U := ⟨U, hU⟩)
  have hB' : (U * B * Uᴴ).PosDef := (IsUnit.posDef_star_right_conjugate_iff hUu).2 hB
  have h₁ : logDetGap 1 (U * B * Uᴴ) = logDetGap 1 B := by
    have := PosDef.one.logDetGap_conj hB hUu
    rwa [mul_one, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU] at this
  obtain ⟨ι, _, b, a, β, ha, hβ⟩ := hA.1.exists_basis_of_commute hB'.1 hcomm
  have h₁' (i : ι) := toEuclideanLin_one_apply (𝕜 := 𝕜) (n := n) (b i)
  have hpa := hA.pos_of_basis ha
  have hpβ := hB'.pos_of_basis hβ
  refine (Real.sqrt_le_sqrt hle).trans ?_
  rw [← h₁, hA.logDetGap_eq_sum hB' ha hβ, hA.logDetGap_eq_sum PosDef.one ha h₁',
    PosDef.one.logDetGap_eq_sum hB' h₁' hβ]
  simp only [← tsum_fintype (L := .unconditional ι)]
  exact Real.sqrt_tsum_le_add .of_finite .of_finite (fun i ↦ Real.logGap_nonneg (hpa i) one_pos)
    (fun i ↦ Real.logGap_nonneg one_pos (hpβ i)) fun i ↦
      Real.sqrt_logGap_le_add (hpa i) one_pos (hpβ i)

/-- **Sra's theorem**: the square root of the midpoint gap of `log det` satisfies the triangle
inequality. -/
theorem PosDef.sqrt_logDetGap_le_add (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    √(logDetGap A C) ≤ √(logDetGap A B) + √(logDetGap B C) := by
  obtain ⟨R, hR, hR₁⟩ := hB.exists_conj_eq_one
  rw [← hA.logDetGap_conj hC hR, ← hA.logDetGap_conj hB hR, ← hB.logDetGap_conj hC hR, hR₁]
  exact ((IsUnit.posDef_star_right_conjugate_iff hR).2 hA).sqrt_logDetGap_le_add_one
    ((IsUnit.posDef_star_right_conjugate_iff hR).2 hC)

/-! ### The von Neumann entropy -/

omit [Fintype n] in
lemma PosSemidef.add_smul_one (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : Matrix n n 𝕜)).PosDef :=
  .posSemidef_add hA (PosDef.one.smul ht)

lemma IsHermitian.log_re_det_add (hA : A.IsHermitian) {t : ℝ}
    (h : ∀ i, hA.eigenvalues i + t ≠ 0) :
    Real.log (RCLike.re (A + t • (1 : Matrix n n 𝕜)).det) =
      ∑ i, Real.log (hA.eigenvalues i + t) := by
  have h₁ (i : n) : (A + t • (1 : Matrix n n 𝕜)).toEuclideanLin (hA.eigenvectorBasis.toBasis i) =
      ((hA.eigenvalues i + t : ℝ) : 𝕜) • hA.eigenvectorBasis.toBasis i := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toEuclideanLin_one_apply, OrthonormalBasis.coe_toBasis,
      IsHermitian.toEuclideanLin_eigenvectorBasis hA]
    simp [add_smul]
  rw [det_eq_prod_of_basis h₁, RCLike.ofReal_re, Real.log_prod fun i _ ↦ h i]

/-- The eigenvalues of `(A + B) / 2`, of `A` and of `B`, with the weights `1`, `-½`, `-½`. -/
private lemma PosSemidef.logDetGap_add_eq (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hM : ((2⁻¹ : ℝ) • (A + B)).PosSemidef) {t : ℝ} (ht : 0 < t) :
    logDetGap (A + t • (1 : Matrix n n 𝕜)) (B + t • (1 : Matrix n n 𝕜)) =
      ∑ i : n ⊕ n ⊕ n, Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -2⁻¹) fun _ ↦ -2⁻¹) i *
        Real.log (Sum.elim hM.1.eigenvalues (Sum.elim hA.1.eigenvalues hB.1.eigenvalues) i + t) := by
  have h : (2⁻¹ : ℝ) • (A + t • (1 : Matrix n n 𝕜) + (B + t • (1 : Matrix n n 𝕜))) =
      (2⁻¹ : ℝ) • (A + B) + t • (1 : Matrix n n 𝕜) := by
    module
  have hp {X : Matrix n n 𝕜} (hX : X.PosSemidef) (i : n) : hX.1.eigenvalues i + t ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hX.eigenvalues_nonneg i) ht).ne'
  rw [logDetGap, h, hA.1.log_re_det_add (hp hA), hB.1.log_re_det_add (hp hB),
    hM.1.log_re_det_add (hp hM)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum]
  ring

private lemma PosSemidef.gap_hyp (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hM : ((2⁻¹ : ℝ) • (A + B)).PosSemidef) :
    ∑ i : n ⊕ n ⊕ n, Sum.elim (fun _ ↦ (1 : ℝ)) (Sum.elim (fun _ ↦ -2⁻¹) fun _ ↦ -2⁻¹) i = 0 ∧
    ∑ i : n ⊕ n ⊕ n, Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -2⁻¹) fun _ ↦ -2⁻¹) i *
      Sum.elim hM.1.eigenvalues (Sum.elim hA.1.eigenvalues hB.1.eigenvalues) i = 0 ∧
    (∀ i, 0 ≤ Sum.elim hM.1.eigenvalues (Sum.elim hA.1.eigenvalues hB.1.eigenvalues) i) ∧
    ∀ t > 0, 0 ≤ ∑ i : n ⊕ n ⊕ n, Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -2⁻¹) fun _ ↦ -2⁻¹) i *
      Real.log (Sum.elim hM.1.eigenvalues (Sum.elim hA.1.eigenvalues hB.1.eigenvalues) i + t) := by
  have htr {X : Matrix n n 𝕜} (hX : X.PosSemidef) : ∑ i, hX.1.eigenvalues i = RCLike.re X.trace := by
    rw [hX.1.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  refine ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const]
    simp
    ring
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum]
    rw [htr hM, htr hA, htr hB, trace_smul, RCLike.smul_re, trace_add, map_add]
    ring
  · rintro (i | i | i)
    exacts [hM.eigenvalues_nonneg i, hA.eigenvalues_nonneg i, hB.eigenvalues_nonneg i]
  · rw [← hA.logDetGap_add_eq hB hM ht]
    exact (hA.add_smul_one ht).logDetGap_nonneg (hB.add_smul_one ht)

omit [Fintype n] [DecidableEq n] in
private lemma PosSemidef.half_add (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((2⁻¹ : ℝ) • (A + B)).PosSemidef :=
  (hA.add hB).smul (by norm_num)

lemma PosSemidef.integrableOn_logDetGap_add (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IntegrableOn (fun t : ℝ ↦ logDetGap (A + t • (1 : Matrix n n 𝕜)) (B + t • (1 : Matrix n n 𝕜)))
      (Ioi 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hA.gap_hyp hB (hA.half_add hB)
  refine (Real.integrableOn_sum_mul_log_add h₁ h₂ h₃ h₄).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact (hA.logDetGap_add_eq hB (hA.half_add hB) ht).symm

/-- The midpoint gap of the von Neumann entropy is an integral of midpoint gaps of `log det`. -/
theorem PosSemidef.integral_logDetGap_add (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∫ t in Ioi (0 : ℝ), logDetGap (A + t • (1 : Matrix n n 𝕜)) (B + t • (1 : Matrix n n 𝕜)) =
      ((2⁻¹ : ℝ) • (A + B)).vonNeumannEntropy - 2⁻¹ * A.vonNeumannEntropy -
        2⁻¹ * B.vonNeumannEntropy := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hA.gap_hyp hB (hA.half_add hB)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    hA.logDetGap_add_eq hB (hA.half_add hB) ht, Real.integral_sum_mul_log_add h₁ h₂ h₃ h₄,
    hA.1.vonNeumannEntropy_eq_sum_negMulLog, hB.1.vonNeumannEntropy_eq_sum_negMulLog,
    (hA.half_add hB).1.vonNeumannEntropy_eq_sum_negMulLog]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum]
  ring

/-- **Virosztek's theorem**: the square root of the midpoint gap of the von Neumann entropy, the
quantum Jensen–Shannon divergence, satisfies the triangle inequality. -/
theorem PosSemidef.sqrt_vonNeumannEntropy_gap_le_add (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) :
    √(((2⁻¹ : ℝ) • (A + C)).vonNeumannEntropy - 2⁻¹ * A.vonNeumannEntropy -
        2⁻¹ * C.vonNeumannEntropy) ≤
      √(((2⁻¹ : ℝ) • (A + B)).vonNeumannEntropy - 2⁻¹ * A.vonNeumannEntropy -
        2⁻¹ * B.vonNeumannEntropy) +
      √(((2⁻¹ : ℝ) • (B + C)).vonNeumannEntropy - 2⁻¹ * B.vonNeumannEntropy -
        2⁻¹ * C.vonNeumannEntropy) := by
  rw [← hA.integral_logDetGap_add hC, ← hA.integral_logDetGap_add hB, ← hB.integral_logDetGap_add hC]
  have h {X Y : Matrix n n 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦
        logDetGap (X + t • (1 : Matrix n n 𝕜)) (Y + t • (1 : Matrix n n 𝕜)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      (hX.add_smul_one ht).logDetGap_nonneg (hY.add_smul_one ht)
  exact sqrt_integral_le_add (hA.integrableOn_logDetGap_add hB) (hB.integrableOn_logDetGap_add hC)
    (h hA hB) (h hB hC) <| ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      (hA.add_smul_one ht).sqrt_logDetGap_le_add (hB.add_smul_one ht) (hC.add_smul_one ht)

end Matrix
