/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.NoncommutativeScheffe
public import ForPhyslib.QuantumMechanics.VonNeumannEntropy
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Matrix.Entropy
import ForPhyslib.QuantumMechanics.EntropyContinuity
import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture

/-!
# Density matrices as density operators

## i. Overview

Let `v` be a finite orthonormal family of vectors of a Hilbert space `E` of any dimension. A matrix
`M` with the same index set gives the operator `∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ|` of finite rank. If `M` is a
density matrix, this is a density operator with the same von Neumann entropy: both are the Shannon
entropy of the eigenvalues of `M`, because the operator is `∑ₖ λₖ |wₖ⟩⟨wₖ|` with the orthonormal
vectors `wₖ = ∑ᵢ (uₖ)ᵢ vᵢ`, where `uₖ` are the eigenvectors of `M`.

## ii. Key results

- `QuantumMechanics.ofMatrix`: the operator `∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ|`.
- `QuantumMechanics.isDensityOperator_ofMatrix`: it is a density operator if `M` is a density
  matrix.
- `QuantumMechanics.vonNeumannEntropy_ofMatrix`: it has the entropy of the matrix.
- `QuantumMechanics.cutoff`: the density matrix of a density operator between finitely many vectors
  of a Hilbert basis, where the missing probability is added to one of them.
- `QuantumMechanics.tendsto_inner_ofMatrix_cutoff`: the cutoffs converge to the operator.
- `QuantumMechanics.trace_mul_ofMatrix`: the probability of "yes" in a test.

## iii. Table of contents

- A. The operator of a matrix
- B. Density matrices
- C. Cutting a density operator off to a matrix
- D. Yes/no tests
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open InnerProductSpace PhyslibAlpha.ProbabilisticTheory Real QuantumMechanics.Wigner

namespace QuantumMechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : Type*} [Fintype n]

/-! ## A. The operator of a matrix -/

/-- The operator `∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ|`. -/
def ofMatrix (v : n → E) (M : Matrix n n ℂ) : E →L[ℂ] E :=
  ∑ i, ∑ j, M i j • rankOne ℂ (v i) (v j)

lemma ofMatrix_add (v : n → E) (M N : Matrix n n ℂ) :
    ofMatrix v (M + N) = ofMatrix v M + ofMatrix v N := by
  simp only [ofMatrix, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma ofMatrix_smul (v : n → E) (c : ℝ) (M : Matrix n n ℂ) :
    ofMatrix v (c • M) = c • ofMatrix v M := by
  simp only [ofMatrix, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

variable [DecidableEq n] {v : n → E} {M : Matrix n n ℂ}

/-- The vectors `wₖ = ∑ᵢ (uₖ)ᵢ vᵢ` for the eigenvectors `uₖ` of `M`. -/
def eigenvectorIn (v : n → E) (hM : M.IsHermitian) (k : n) : E :=
  ∑ i, hM.eigenvectorBasis k i • v i

lemma orthonormal_eigenvectorIn (hv : Orthonormal ℂ v) (hM : M.IsHermitian) :
    Orthonormal ℂ (eigenvectorIn v hM) := by
  have h := hM.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h ⊢
  intro k l
  rw [← h k l, eigenvectorIn, eigenvectorIn, hv.inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm]

lemma apply_eq_sum_eigenvalues (hM : M.IsHermitian) (i j : n) :
    M i j = ∑ k, (hM.eigenvalues k : ℂ) *
      (hM.eigenvectorBasis k i * conj (hM.eigenvectorBasis k j)) := by
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  simp only [Function.comp_apply, RCLike.star_def, Complex.coe_algebraMap]
  ring

/-- `∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ| = ∑ₖ λₖ |wₖ⟩⟨wₖ|` for a Hermitian matrix `M`. -/
lemma ofMatrix_eq_sum_smul_proj (hM : M.IsHermitian) :
    ofMatrix v M = ∑ k, (hM.eigenvalues k : ℂ) • proj (eigenvectorIn v hM k) := by
  have h (k : n) : proj (eigenvectorIn v hM k) = ∑ i, ∑ j, (hM.eigenvectorBasis k i *
      conj (hM.eigenvectorBasis k j)) • rankOne ℂ (v i) (v j) := by
    rw [proj, eigenvectorIn]
    simp only [map_sum, map_smul, map_smulₛₗ, sum_apply, smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  calc ofMatrix v M = ∑ i, ∑ j, ∑ k, ((hM.eigenvalues k : ℂ) * (hM.eigenvectorBasis k i *
        conj (hM.eigenvectorBasis k j))) • rankOne ℂ (v i) (v j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [apply_eq_sum_eigenvalues hM, Finset.sum_smul]
    _ = ∑ k, ∑ i, ∑ j, ((hM.eigenvalues k : ℂ) * (hM.eigenvectorBasis k i *
        conj (hM.eigenvectorBasis k j))) • rankOne ℂ (v i) (v j) :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by simp only [h, Finset.smul_sum, smul_smul]

/-! ## B. Density matrices -/

lemma hasSum_eigenvalues (hM : M.PosSemidef) (h1 : M.trace = 1) :
    HasSum hM.1.eigenvalues 1 := by
  have h := hM.1.trace_eq_sum_eigenvalues
  rw [h1] at h
  have h' : ∑ i, hM.1.eigenvalues i = 1 := by
    have h2 := congrArg Complex.re h
    simpa using h2.symm
  exact h' ▸ hasSum_fintype _

/-- The operator of a density matrix is a density operator. -/
theorem isDensityOperator_ofMatrix (hv : Orthonormal ℂ v) (hM : M.PosSemidef)
    (h1 : M.trace = 1) [CompleteSpace E] : IsDensityOperator (ofMatrix v M) := by
  rw [ofMatrix_eq_sum_smul_proj hM.1, ← tsum_fintype (L := .unconditional _)]
  exact isDensityOperator_tsum_smul_proj (orthonormal_eigenvectorIn hv hM.1) hM.eigenvalues_nonneg
    (hasSum_eigenvalues hM h1)

/-- The operator of a density matrix has the entropy of the matrix. -/
theorem vonNeumannEntropy_ofMatrix (hv : Orthonormal ℂ v) (hM : M.PosSemidef)
    (h1 : M.trace = 1) [CompleteSpace E] :
    vonNeumannEntropy (ofMatrix v M) = ENNReal.ofReal M.vonNeumannEntropy := by
  have hs := hasSum_eigenvalues hM h1
  rw [ofMatrix_eq_sum_smul_proj hM.1, ← tsum_fintype (L := .unconditional _),
    vonNeumannEntropy_tsum_smul_proj (orthonormal_eigenvectorIn hv hM.1) hM.eigenvalues_nonneg hs,
    hM.1.vonNeumannEntropy_eq_sum_negMulLog, tsum_fintype (L := .unconditional _),
    ENNReal.ofReal_sum_of_nonneg fun i _ => negMulLog_nonneg (hM.eigenvalues_nonneg i)
      (le_hasSum hs i fun j _ => hM.eigenvalues_nonneg j)]

/-! ## C. Cutting a density operator off to a matrix -/

section Cutoff

variable [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E) {F : Finset ι} (i₀ : F)

/-- The matrix of `ρ` between the vectors `bᵢ`, `i ∈ F`, of a Hilbert basis. The probability that
is missing in the trace is added to the state `b_{i₀}`. So this is a density matrix, and its entries
depend on `ρ` in an affine way. -/
def cutoff [DecidableEq ι] (ρ : E →L[ℂ] E) : Matrix F F ℂ :=
  .gram ℂ (fun i : F => CFC.sqrt ρ (b i)) +
    .diagonal (Pi.single i₀ ((1 - finiteTrace b F ρ : ℝ) : ℂ))

variable {ρ : E →L[ℂ] E}

lemma finiteTrace_le_one (hρ : IsDensityOperator ρ) (F : Finset ι) :
    finiteTrace b F ρ ≤ 1 := by
  have h := hρ.posTrace_eq_one
  rw [ContinuousLinearMap.posTrace_eq_tsum hρ.nonneg b] at h
  have h0 (k : ι) : 0 ≤ (⟪b k, ρ (b k)⟫_ℂ).re :=
    ContinuousLinearMap.re_inner_apply_nonneg hρ.nonneg _
  have := sum_le_tsum (f := fun k => ENNReal.ofReal (⟪b k, ρ (b k)⟫_ℂ).re) F
  rw [h, ← ENNReal.ofReal_sum_of_nonneg fun k _ => h0 k, ENNReal.ofReal_le_one] at this
  exact this

lemma tendsto_finiteTrace (hρ : IsDensityOperator ρ) :
    Filter.Tendsto (fun F : Finset ι => finiteTrace b F ρ) Filter.atTop (nhds 1) := by
  have h := hρ.posTrace_eq_one
  rw [ContinuousLinearMap.posTrace_eq_tsum hρ.nonneg b] at h
  have h0 (k : ι) : 0 ≤ (⟪b k, ρ (b k)⟫_ℂ).re :=
    ContinuousLinearMap.re_inner_apply_nonneg hρ.nonneg _
  have hs := (summable_iff_tsum_ofReal_ne_top h0).2 (by rw [h]; exact ENNReal.one_ne_top)
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.ofReal_eq_one] at h
  exact h ▸ hs.hasSum

lemma gram_sqrt_apply (hρ : 0 ≤ ρ) (x y : E) :
    ⟪CFC.sqrt ρ x, CFC.sqrt ρ y⟫_ℂ = ⟪x, ρ y⟫_ℂ := by
  have hs : (CFC.sqrt ρ).adjoint = CFC.sqrt ρ :=
    (CFC.sqrt_nonneg ρ).isSelfAdjoint.star_eq
  have h := ContinuousLinearMap.adjoint_inner_right (CFC.sqrt ρ) x (CFC.sqrt ρ y)
  rw [hs, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self ρ hρ] at h
  exact h.symm

variable [DecidableEq ι]

lemma cutoff_apply (hρ : 0 ≤ ρ) (i j : F) : cutoff b i₀ ρ i j = ⟪b i, ρ (b j)⟫_ℂ +
    Matrix.diagonal (Pi.single i₀ ((1 - finiteTrace b F ρ : ℝ) : ℂ)) i j := by
  rw [cutoff, Matrix.add_apply, Matrix.gram_apply, gram_sqrt_apply hρ]

/-- The cutoff respects convex combinations. -/
lemma cutoff_smul_add_smul {τ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q = 1) :
    cutoff b i₀ (p • ρ + q • τ) = p • cutoff b i₀ ρ + q • cutoff b i₀ τ := by
  have h : finiteTrace b F (p • ρ + q • τ) = p * finiteTrace b F ρ + q * finiteTrace b F τ := by
    simp only [finiteTrace, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [← Complex.coe_smul, inner_add_right, inner_smul_right]
  have hd (x y : ℝ) (i j : F) :
      Matrix.diagonal (Pi.single i₀ ((1 - (p * x + q * y) : ℝ) : ℂ)) i j =
        p * Matrix.diagonal (Pi.single i₀ ((1 - x : ℝ) : ℂ)) i j +
          q * Matrix.diagonal (Pi.single i₀ ((1 - y : ℝ) : ℂ)) i j := by
    rw [show 1 - (p * x + q * y) = p * (1 - x) + q * (1 - y) by linear_combination -hpq]
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [hi]
    · simp [hij]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, cutoff_apply b i₀ hρ,
    cutoff_apply b i₀ hτ, cutoff_apply b i₀ (add_nonneg (smul_nonneg hp hρ) (smul_nonneg hq hτ)),
    h, hd, add_apply, inner_add_right, ← Complex.coe_smul p ρ, ← Complex.coe_smul q τ, smul_apply,
    smul_apply, inner_smul_right, inner_smul_right, Complex.real_smul, Complex.real_smul]
  ring

lemma posSemidef_cutoff (hρ : IsDensityOperator ρ) : (cutoff b i₀ ρ).PosSemidef := by
  refine (Matrix.posSemidef_gram ℂ _).add (.diagonal fun i => ?_)
  rcases eq_or_ne i i₀ with rfl | h
  · rw [Pi.single_eq_same, Pi.zero_apply]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (finiteTrace_le_one b hρ F))
  · rw [Pi.single_eq_of_ne h]
    exact le_rfl

lemma trace_cutoff (hρ : IsDensityOperator ρ) : (cutoff b i₀ ρ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, cutoff_apply b i₀ hρ.nonneg, Matrix.diagonal_apply_eq,
    Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  rw [finiteTrace, Finset.sum_coe_sort F fun k => ⟪b k, ρ (b k)⟫_ℂ, Complex.ofReal_sub,
    Complex.ofReal_sum]
  simp only [ofReal_re_inner_apply hρ.nonneg, Complex.ofReal_one]
  ring

/-- The cutoff as an operator is `PρP + (1 - tr PρP) |b_{i₀}⟩⟨b_{i₀}|`. -/
lemma ofMatrix_cutoff (hρ : 0 ≤ ρ) : ofMatrix (fun i : F => b i) (cutoff b i₀ ρ) =
    finiteProj b F * ρ * finiteProj b F + ((1 - finiteTrace b F ρ : ℝ) : ℂ) • proj (b i₀) := by
  simp only [ofMatrix, cutoff_apply b i₀ hρ, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [finiteProj_mul_mul_finiteProj, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort F]
  · rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun j _ => ?_) (by simp),
      Finset.sum_eq_single i₀ (fun j _ hj => ?_) (by simp), Matrix.diagonal_apply_eq,
      Pi.single_eq_same, proj]
    · rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]
    · rw [Matrix.diagonal_apply, Pi.single_eq_of_ne hi, ite_self, zero_smul]

omit [CompleteSpace E] [DecidableEq ι] in
lemma tendsto_finiteProj_apply (x : E) :
    Filter.Tendsto (fun F : Finset ι => finiteProj b F x) Filter.atTop (nhds x) := by
  simp only [finiteProj_apply]
  have h := b.hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply] at h
  exact h

/-- The cutoffs converge to the density operator, matrix entry by matrix entry. -/
theorem tendsto_inner_ofMatrix_cutoff (hρ : IsDensityOperator ρ) (i₀ : ι) (x y : E) :
    Filter.Tendsto (fun F : Finset ι => ⟪x, ofMatrix (fun i : ↥(insert i₀ F) => b i)
      (cutoff b ⟨i₀, Finset.mem_insert_self i₀ F⟩ ρ) y⟫_ℂ) Filter.atTop (nhds ⟪x, ρ y⟫_ℂ) := by
  have hF : Filter.Tendsto (fun F : Finset ι => insert i₀ F) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun F => Finset.subset_insert i₀ F) Filter.tendsto_id
  simp only [ofMatrix_cutoff b _ hρ.nonneg, add_apply, inner_add_right, smul_apply,
    inner_smul_right, mul_apply_eq_comp, ← inner_finiteProj_left]
  have h₁ := ((tendsto_finiteProj_apply b x).inner (𝕜 := ℂ)
    ((ρ.continuous.tendsto y).comp (tendsto_finiteProj_apply b y))).comp hF
  have h₂ := ((Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_finiteTrace b hρ).const_sub 1)).comp hF
  simpa using h₁.add (h₂.mul_const ⟪x, proj (b i₀) y⟫_ℂ)

end Cutoff

/-! ## D. Yes/no tests -/

section Tests

variable [CompleteSpace E]

/-- `tr A |x⟩⟨y| = ⟨y, A x⟩`. -/
lemma trace_mul_rankOne (A : E →L[ℂ] E) (x y : E)
    (h : IsTraceClass (A * rankOne ℂ x y)) : trace (A * rankOne ℂ x y) h = ⟪y, A x⟫_ℂ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  rw [trace_eq_of_hilbertBasis h b, ← (b.hasSum_inner_mul_inner y (A x)).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [mul_apply_eq_comp, rankOne_apply, map_smul, inner_smul_right]

omit [DecidableEq n] in
/-- The matrix `⟨vᵢ, A vⱼ⟩` of an operator gives the same traces with matrices as the operator. -/
lemma trace_mul_ofMatrix (A : E →L[ℂ] E) (v : n → E) (M : Matrix n n ℂ)
    (h : IsTraceClass (A * ofMatrix v M)) :
    trace (A * ofMatrix v M) h = (Matrix.of (fun i j => ⟪v i, A (v j)⟫_ℂ) * M).trace := by
  set T : TraceClass E :=
    ∑ i, ∑ j, M i j •
      TraceClass.ofOperator (rankOne ℂ (v i) (v j)) (TraceClass.isTraceClass_rankOne _ _)
  have hT : T.1 = ofMatrix v M := by
    change TraceClass.toOperator T = _
    simp only [T, map_sum, map_smul, ofMatrix]
    rfl
  have h1 : trace (A * ofMatrix v M) h = TraceClass.tracePairing A T := by
    rw [TraceClass.tracePairing_apply]
    exact trace_eq_of_eq (by rw [hT]) _ _
  rw [h1]
  simp only [T, map_sum, map_smul, TraceClass.tracePairing_apply]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm, Matrix.of_apply]
  exact congrArg (· * M i j) (trace_mul_rankOne A (v i) (v j) _)

omit [Fintype n] [DecidableEq n] in
/-- The matrix of a positive operator between finitely many vectors is positive. -/
lemma posSemidef_of_inner {A : E →L[ℂ] E} (hA : 0 ≤ A) (v : n → E) :
    (Matrix.of fun i j => ⟪v i, A (v j)⟫_ℂ).PosSemidef := by
  have h : (Matrix.of fun i j => ⟪v i, A (v j)⟫_ℂ) = .gram ℂ fun i => CFC.sqrt A (v i) :=
    Matrix.ext fun i j => by rw [Matrix.gram_apply, gram_sqrt_apply hA, Matrix.of_apply]
  exact h ▸ Matrix.posSemidef_gram ℂ _

omit [Fintype n] in
/-- The matrix of an effect `A ≤ 1` between orthonormal vectors is at most one. -/
lemma posSemidef_one_sub_of_inner {A : E →L[ℂ] E} (hA : A ≤ 1) (hv : Orthonormal ℂ v) :
    (1 - Matrix.of fun i j => ⟪v i, A (v j)⟫_ℂ).PosSemidef := by
  have h := posSemidef_of_inner (sub_nonneg.2 hA) v
  have e : (Matrix.of fun i j => ⟪v i, (1 - A) (v j)⟫_ℂ) =
      1 - Matrix.of fun i j => ⟪v i, A (v j)⟫_ℂ := Matrix.ext fun i j => by
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, sub_apply, inner_sub_right,
      one_apply_eq_self, orthonormal_iff_ite.1 hv, Matrix.one_apply]
  exact e ▸ h

end Tests

end QuantumMechanics
