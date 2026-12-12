/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Equality cases of the entropy inequalities for finite matrices

TauCeti proves the concavity of the von Neumann entropy `S(ρ) = -Tr (ρ log ρ)` and its
subadditivity `S(A + B) ≤ S(A) + S(B)` on positive semidefinite matrices. This file adds the cases
of equality, which the quantum model of an ensemble space needs for the strictness of concavity
and for orthogonality:

* equality in Klein's inequality `Tr ρ - Tr σ ≤ Tr (ρ (log ρ - log σ))` holds only for `ρ = σ`;
* hence the von Neumann entropy is strictly concave on the positive semidefinite matrices;
* `S(A + B) = S(A) + S(B)` holds exactly when `A B = 0`, that is, when `A` and `B` have orthogonal
  supports.

All proofs work in the eigenbases `uᵢ` of `A` (eigenvalues `aᵢ`) and `vⱼ` of `B` (eigenvalues
`bⱼ`), with the doubly stochastic overlaps `wᵢⱼ = ‖⟪uᵢ, vⱼ⟫‖²`. The traces in question are double
sums `∑ᵢ ∑ⱼ f(aᵢ, bⱼ) wᵢⱼ` of nonnegative terms, so equality forces `aᵢ = bⱼ` whenever `wᵢⱼ ≠ 0`,
which means that `uᵢ` is an eigenvector of `B` with eigenvalue `aᵢ`
(`Matrix.IsHermitian.toEuclideanLin_eq_smul_iff`).

## Main results

* `Matrix.IsHermitian.toEuclideanLin_eq_smul_iff`: `u` is an eigenvector of a Hermitian `B` with
  eigenvalue `c` exactly when it overlaps only eigenvectors of `B` with eigenvalue `c`;
* `Matrix.PosSemidef.eq_of_re_trace_mul_sub_eq`, `Matrix.PosSemidef.relativeEntropy_eq_zero_iff`:
  the equality case of Klein's inequality;
* `Matrix.strictConcaveOn_vonNeumannEntropy`: strict concavity;
* `Matrix.PosSemidef.vonNeumannEntropy_add_eq_iff`: `S(A + B) = S(A) + S(B)` if and only if
  `A B = 0`.
-/

public section

noncomputable section

open Real
open scoped InnerProductSpace ComplexOrder

namespace Real

/-- The equality case of the scalar Klein inequality `Real.sub_le_mul_log_sub_mul_log`: for
`0 ≤ a, b` with `a = 0` whenever `b = 0`, `a log a - a log b = a - b` only for `a = b`. -/
theorem eq_of_mul_log_sub_mul_log_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) (h : a * log a - a * log b = a - b) : a = b := by
  rcases hb.eq_or_lt with rfl | hb
  · exact hab rfl
  rcases ha.eq_or_lt with rfl | ha
  · simp at h
    linarith
  by_contra hne
  have ht : b / a ≠ 1 := fun h' ↦ hne ((div_eq_one_iff_eq ha.ne').1 h').symm
  have key := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) ht) ha
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at key
  linarith

/-- If `0 < x` and `log x = x - 1`, then `x = 1`. -/
theorem eq_one_of_log_eq_sub_one {x : ℝ} (hx : 0 < x) (h : log x = x - 1) : x = 1 := by
  by_contra hne
  exact (log_lt_sub_one_of_pos hx hne).ne h

end Real

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Eigenvectors and overlaps -/

/-- A vector `u` is an eigenvector of a Hermitian matrix `B` with eigenvalue `c` exactly when it
overlaps only those eigenvectors of `B` whose eigenvalue is `c`. -/
theorem IsHermitian.toEuclideanLin_eq_smul_iff {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (u : EuclideanSpace 𝕜 n) (c : ℝ) :
    B.toEuclideanLin u = (c : 𝕜) • u ↔
      ∀ j, ⟪u, hB.eigenvectorBasis j⟫_𝕜 ≠ 0 → hB.eigenvalues j = c := by
  constructor
  · intro h j hj
    have hsymm := isSymmetric_toEuclideanLin_iff.mpr hB u (hB.eigenvectorBasis j)
    rw [h, hB.toEuclideanLin_eigenvectorBasis, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal] at hsymm
    exact_mod_cast (mul_right_cancel₀ hj hsymm).symm
  · intro h
    conv_lhs => rw [← hB.eigenvectorBasis.sum_repr' u]
    conv_rhs => rw [← hB.eigenvectorBasis.sum_repr' u]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hB.toEuclideanLin_eigenvectorBasis, smul_comm]
    by_cases hj : ⟪u, hB.eigenvectorBasis j⟫_𝕜 = 0
    · simp [inner_eq_zero_symm.1 hj]
    · rw [h j hj]

/-- Two matrices agreeing on an orthonormal basis are equal. -/
theorem eq_of_toEuclideanLin_eq (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    {M N : Matrix n n 𝕜} (h : ∀ i, M.toEuclideanLin (b i) = N.toEuclideanLin (b i)) : M = N :=
  toEuclideanLin.injective (b.toBasis.ext fun i ↦ by simpa using h i)

theorem toEuclideanLin_mul_apply (M N : Matrix n n 𝕜) (u : EuclideanSpace 𝕜 n) :
    (M * N).toEuclideanLin u = M.toEuclideanLin (N.toEuclideanLin u) := by
  simp [toLpLin_apply, mulVec_mulVec]

/-- The overlaps of the eigenvectors of `A` with all eigenvectors of `B` sum to one. -/
theorem IsHermitian.sum_sq_norm_inner_eigenvectorBasis {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : n) :
    ∑ j, ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 := by
  rw [OrthonormalBasis.sum_sq_norm_inner_left, hA.eigenvectorBasis.orthonormal.1 i, one_pow]

/-- If every eigenvector of `A` with nonzero eigenvalue `aᵢ` is an eigenvector of `C` with the same
eigenvalue, then `Tr (A g(C)) = Tr (A g(A))` for every function `g`. -/
theorem IsHermitian.re_trace_mul_cfc_eq {A C : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hC : C.IsHermitian)
    (h : ∀ i, hA.eigenvalues i ≠ 0 →
      C.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i)
    (g : ℝ → ℝ) :
    RCLike.re (A * cfc g C).trace = RCLike.re (A * cfc g A).trace := by
  have hAC : A * cfc g C = cfc (fun x : ℝ ↦ x) A * cfc g C := by
    rw [cfc_id' ℝ A hA.isSelfAdjoint]
  rw [hAC, hA.re_trace_cfc_mul_cfc hC, hA.mul_cfc, hA.trace_cfc]
  simp only [map_sum, RCLike.ofReal_re]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i = 0
  · simp [hi]
  have hj := (hC.toEuclideanLin_eq_smul_iff _ _).1 (h i hi)
  calc ∑ j, hA.eigenvalues i * g (hC.eigenvalues j) *
        ‖⟪hA.eigenvectorBasis i, hC.eigenvectorBasis j⟫_𝕜‖ ^ 2
      = ∑ j, hA.eigenvalues i * g (hA.eigenvalues i) *
        ‖⟪hA.eigenvectorBasis i, hC.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : ⟪hA.eigenvectorBasis i, hC.eigenvectorBasis j⟫_𝕜 = 0
        · simp [hij]
        · rw [hj j hij]
    _ = hA.eigenvalues i * g (hA.eigenvalues i) := by
        rw [← Finset.mul_sum, hA.sum_sq_norm_inner_eigenvectorBasis hC, mul_one]

/-! ### Equality in Klein's inequality -/

variable {ρ σ : Matrix n n 𝕜}

/-- **Equality in Klein's inequality.** For positive semidefinite `ρ` and `σ` with the kernel of
`σ` inside the kernel of `ρ`, `Tr (ρ (log ρ - log σ)) = Tr ρ - Tr σ` only for `ρ = σ`. -/
theorem PosSemidef.eq_of_re_trace_mul_sub_eq (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (heq : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      RCLike.re (ρ.trace - σ.trace)) :
    ρ = σ := by
  set a := hρ.1.eigenvalues
  set b := hσ.1.eigenvalues
  set w : n → n → ℝ := fun i j ↦ ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  -- Klein's inequality is a double sum of nonnegative terms, which vanishes.
  have hD : ρ * (cfc Real.log ρ - cfc Real.log σ) =
      cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
        cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by
    rw [mul_sub, hρ.1.mul_cfc, cfc_const_one ℝ σ hσ.1.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.1.isSelfAdjoint]
  have hρtr : RCLike.re ρ.trace = ∑ i, ∑ j, a i * 1 * w i j := by
    simpa only [cfc_const_one ℝ σ hσ.1.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.1.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1 (fun x ↦ x) (fun _ ↦ 1)
  have hσtr : RCLike.re σ.trace = ∑ i, ∑ j, 1 * b j * w i j := by
    simpa only [cfc_const_one ℝ ρ hρ.1.isSelfAdjoint, one_mul,
      cfc_id' ℝ σ hσ.1.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1 (fun _ ↦ 1) (fun x ↦ x)
  have hsum : ∑ i, ∑ j, (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) * w i j =
      0 := by
    rw [hD, trace_sub, map_sub, map_sub, IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1,
      IsHermitian.re_trace_cfc_mul_cfc hρ.1 hσ.1, hρtr, hσtr] at heq
    simp only [a, b, w] at heq ⊢
    refine Eq.trans ?_ (sub_eq_zero.2 heq)
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnonneg (i j : n) :
      0 ≤ (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) * w i j := by
    by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
    · simp [w, hij]
    have key := Real.sub_le_mul_log_sub_mul_log (hρ.eigenvalues_nonneg i)
      (hσ.eigenvalues_nonneg j) (hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 h hij)
    exact mul_nonneg (by linarith) (by positivity)
  have hzero := (Fintype.sum_eq_zero_iff_of_nonneg fun i ↦
    Finset.sum_nonneg fun j _ ↦ hnonneg i j).1 hsum
  -- Every eigenvector of `ρ` is an eigenvector of `σ` with the same eigenvalue.
  refine eq_of_toEuclideanLin_eq hρ.1.eigenvectorBasis fun i ↦ ?_
  rw [hρ.1.toEuclideanLin_eigenvectorBasis, eq_comm, hσ.1.toEuclideanLin_eq_smul_iff]
  intro j hij
  have hj := (Fintype.sum_eq_zero_iff_of_nonneg (hnonneg i)).1 (congrFun hzero i)
  have hw : w i j ≠ 0 := by simpa [w] using hij
  have := (mul_eq_zero.1 (congrFun hj j)).resolve_right hw
  exact (Real.eq_of_mul_log_sub_mul_log_eq_sub (hρ.eigenvalues_nonneg i)
    (hσ.eigenvalues_nonneg j) (hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 h hij)
    (by linarith)).symm

/-- **Equality in the positivity of relative entropy.** Two positive semidefinite matrices of
equal trace, in particular two density matrices, have relative entropy zero only if they are
equal. -/
theorem PosSemidef.relativeEntropy_eq_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htr : ρ.trace = σ.trace) : relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ relativeEntropy_self ρ⟩
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le h, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
    exact hρ.eq_of_re_trace_mul_sub_eq hσ h (by simp [h0, htr])
  · rw [relativeEntropy_of_not_ker_le h] at h0
    exact absurd h0 EReal.top_ne_zero

/-! ### Strict concavity -/

/-- **Strict concavity of the von Neumann entropy** on the positive semidefinite matrices. -/
theorem strictConcaveOn_vonNeumannEntropy :
    StrictConcaveOn ℝ {ρ : Matrix n n 𝕜 | ρ.PosSemidef} vonNeumannEntropy := by
  refine ⟨concaveOn_vonNeumannEntropy.1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  refine (concaveOn_vonNeumannEntropy.2 hx hy ha.le hb.le hab).lt_of_ne fun heq ↦ hxy ?_
  simp only [Set.mem_ofPred_eq] at hx hy
  set ρ := a • x + b • y
  have hρ : ρ.PosSemidef := (hx.smul ha.le).add (hy.smul hb.le)
  -- Klein's inequality for a summand `z` of the mixture, relative to the mixture `ρ`.
  have hker {z : Matrix n n 𝕜} (hz : z.PosSemidef) {c : ℝ} (hc : 0 < c)
      (hρz : (ρ - c • z).PosSemidef) : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker z.mulVecLin :=
    fun v hv ↦ by
      have h := (hz.smul hc.le).mulVec_eq_zero_of_posSemidef_sub hρz hv
      rw [smul_mulVec, smul_eq_zero] at h
      exact h.resolve_left hc.ne'
  have klein {z : Matrix n n 𝕜} (hz : z.PosSemidef) (hk : LinearMap.ker ρ.mulVecLin ≤
      LinearMap.ker z.mulVecLin) :
      RCLike.re z.trace - RCLike.re ρ.trace ≤
        RCLike.re (z * (cfc Real.log z - cfc Real.log ρ)).trace := by
    have h := hz.re_trace_sub_trace_le_relativeEntropy hρ
    rwa [relativeEntropy_of_ker_le hk, EReal.coe_le_coe_iff, map_sub] at h
  have hkx := hker hx ha (by simpa [ρ] using hy.smul hb.le)
  have hky := hker hy hb (by simpa [ρ] using hx.smul ha.le)
  have hDx := klein hx hkx
  have hDy := klein hy hky
  -- The weighted sum of the two Klein gaps is `S(ρ) - a S(x) - b S(y) = 0`.
  have hsplit (z : Matrix n n 𝕜) (hz : z.PosSemidef) :
      RCLike.re (z * (cfc Real.log z - cfc Real.log ρ)).trace =
        -z.vonNeumannEntropy - RCLike.re (z * cfc Real.log ρ).trace := by
    rw [hz.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, mul_sub, trace_sub, map_sub, neg_neg]
  have hS := hρ.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have htr : RCLike.re ρ.trace = a * RCLike.re x.trace + b * RCLike.re y.trace := by
    simp [ρ, trace_add, trace_smul, RCLike.smul_re]
  have hlog : RCLike.re (ρ * cfc Real.log ρ).trace =
      a * RCLike.re (x * cfc Real.log ρ).trace + b * RCLike.re (y * cfc Real.log ρ).trace := by
    simp only [ρ, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
  rw [hsplit x hx] at hDx
  rw [hsplit y hy] at hDy
  simp only [smul_eq_mul] at heq
  have hab' : b = 1 - a := by linarith
  subst hab'
  -- Both Klein inequalities are equalities.
  have hex : RCLike.re (x * (cfc Real.log x - cfc Real.log ρ)).trace =
      RCLike.re (x.trace - ρ.trace) := by
    rw [hsplit x hx, map_sub]
    nlinarith [mul_le_mul_of_nonneg_left hDx ha.le, mul_le_mul_of_nonneg_left hDy hb.le]
  have hxρ := hx.eq_of_re_trace_mul_sub_eq hρ hkx hex
  -- From `x = a x + (1 - a) y` and `a < 1` we get `x = y`.
  have h1 : (1 - a) • (x - y) = 0 := by
    rw [smul_sub]
    calc (1 - a) • x - (1 - a) • y = x - (a • x + (1 - a) • y) := by
          rw [sub_smul, one_smul]; abel
      _ = 0 := sub_eq_zero.2 hxρ
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hb.ne')

/-! ### Subadditivity: the case of equality -/

/-- **Equality in the trace inequality for the logarithm.** If `0 ≤ A ≤ B` and
`Tr (A log A) = Tr (A log B)`, then `B` acts as `A` on the support of `A`: `(B - A) A = 0`. -/
theorem PosSemidef.sub_mul_eq_zero_of_re_trace_mul_cfc_log_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (heq : RCLike.re (A * cfc Real.log A).trace = RCLike.re (A * cfc Real.log B).trace) :
    (B - A) * A = 0 := by
  have hB : B.PosSemidef := by simpa using hA.add hBA
  have hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun x hx ↦
    hA.mulVec_eq_zero_of_posSemidef_sub hBA hx
  set a := hA.1.eigenvalues
  set b := hB.1.eigenvalues
  set w : n → n → ℝ := fun i j ↦ ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have hw (i : n) : ∑ j, w i j = 1 := hA.1.sum_sq_norm_inner_eigenvectorBasis hB.1 i
  have hbpos {i j : n} (hi : a i ≠ 0)
      (hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 ≠ 0) : 0 < b j :=
    (hB.eigenvalues_nonneg j).lt_of_ne fun h ↦
      hi (hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij h.symm)
  -- The trace difference as a double sum.
  have hAB : A * cfc Real.log B = cfc (fun x : ℝ ↦ x) A * cfc Real.log B := by
    rw [cfc_id' ℝ A hA.1.isSelfAdjoint]
  rw [hAB, hA.1.mul_cfc, ← mul_one (cfc _ A), ← cfc_const_one ℝ B hB.1.isSelfAdjoint,
    IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1, IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1,
    ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
  -- The gaps in `log (a / b) ≤ a / b - 1`, weighted by `a wᵢⱼ`, are nonnegative.
  set g : n → n → ℝ := fun i j ↦ w i j * a i * (a i * (b j)⁻¹ - 1 - (Real.log (a i) -
    Real.log (b j)))
  have hg (i j : n) : 0 ≤ g i j := by
    by_cases hi : a i = 0
    · simp [g, hi]
    by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
    · simp [g, w, hij]
    have hb := hbpos hi hij
    have ha : 0 < a i := (hA.eigenvalues_nonneg i).lt_of_ne' hi
    have key := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', div_eq_mul_inv] at key
    exact mul_nonneg (mul_nonneg (by positivity) ha.le) (by linarith)
  have hrow (i : n) : ∑ j, a i * Real.log (a i) * 1 * w i j - ∑ j, a i * Real.log (b j) * w i j =
      a i * (a i * ∑ j, (b j)⁻¹ * w i j - ∑ j, w i j) - ∑ j, g i j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g]
    ring
  have hR (i : n) : a i * (a i * ∑ j, (b j)⁻¹ * w i j - ∑ j, w i j) ≤ 0 := by
    rw [hw i]
    exact mul_nonpos_of_nonneg_of_nonpos (hA.eigenvalues_nonneg i)
      (by linarith [hA.eigenvalues_mul_sum_inv_mul_le_one hBA hB.1 i])
  change ∑ i, (∑ j, a i * Real.log (a i) * 1 * w i j - ∑ j, a i * Real.log (b j) * w i j) = 0
    at heq
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib] at heq
  have hG : ∑ i, ∑ j, g i j = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg i j)
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hR i]
  have hzero := (Fintype.sum_eq_zero_iff_of_nonneg fun i ↦
    Finset.sum_nonneg fun j _ ↦ hg i j).1 hG
  -- On the support of `A`, the eigenvectors of `A` are eigenvectors of `B`.
  refine eq_of_toEuclideanLin_eq hA.1.eigenvectorBasis fun i ↦ ?_
  rw [toEuclideanLin_mul_apply, hA.1.toEuclideanLin_eigenvectorBasis, map_smul, map_sub,
    LinearMap.sub_apply, hA.1.toEuclideanLin_eigenvectorBasis, map_zero, LinearMap.zero_apply]
  by_cases hi : a i = 0
  · simp [a, hi] at *
  have hBu : B.toEuclideanLin (hA.1.eigenvectorBasis i) =
      (a i : 𝕜) • hA.1.eigenvectorBasis i := by
    rw [hB.1.toEuclideanLin_eq_smul_iff]
    intro j hij
    have hb := hbpos hi hij
    have ha : 0 < a i := (hA.eigenvalues_nonneg i).lt_of_ne' hi
    have hgij := (Fintype.sum_eq_zero_iff_of_nonneg (hg i)).1 (congrFun hzero i)
    have hwij : w i j ≠ 0 := by simpa [w] using hij
    have h0 := congrFun hgij j
    simp only [g, Pi.zero_apply, mul_eq_zero, hwij, hi, false_or] at h0
    have h1 : Real.log (a i * (b j)⁻¹) = a i * (b j)⁻¹ - 1 := by
      rw [Real.log_mul ha.ne' (inv_ne_zero hb.ne'), Real.log_inv]
      linarith
    have h2 := Real.eq_one_of_log_eq_sub_one (by positivity) h1
    field_simp at h2
    exact h2.symm
  rw [hBu, sub_self, smul_zero]

/-- If `A B = 0` for positive semidefinite `A` and `B`, then `S(A + B) = S(A) + S(B)`. -/
theorem PosSemidef.vonNeumannEntropy_add_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A * B = 0) :
    (A + B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy := by
  have h' : B * A = 0 := by
    simpa [conjTranspose_mul, hA.1.eq, hB.1.eq] using congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) h
  have hAB : (A + B).IsHermitian := hA.1.add hB.1
  -- On the support of one summand the sum acts as that summand.
  have hsupp {X Y : Matrix n n 𝕜} (hX : X.IsHermitian) (hYX : Y * X = 0) (hXY : (X + Y).IsHermitian)
      (i : n) (hi : hX.eigenvalues i ≠ 0) :
      (X + Y).toEuclideanLin (hX.eigenvectorBasis i) =
        (hX.eigenvalues i : 𝕜) • hX.eigenvectorBasis i := by
    have hY : Y.toEuclideanLin (hX.eigenvectorBasis i) = 0 := by
      have h1 : hX.eigenvectorBasis i =
          ((hX.eigenvalues i)⁻¹ : 𝕜) • X.toEuclideanLin (hX.eigenvectorBasis i) := by
        rw [hX.toEuclideanLin_eigenvectorBasis, smul_smul, ← RCLike.ofReal_inv,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ hi, RCLike.ofReal_one, one_smul]
      rw [h1, map_smul, ← toEuclideanLin_mul_apply, hYX, map_zero, LinearMap.zero_apply,
        smul_zero]
    rw [map_add, LinearMap.add_apply, hY, add_zero, hX.toEuclideanLin_eigenvectorBasis]
  have hlA := hA.1.re_trace_mul_cfc_eq hAB (hsupp hA.1 h' hAB) Real.log
  have hlB := hB.1.re_trace_mul_cfc_eq hAB
    (fun i hi ↦ by rw [add_comm]; exact hsupp hB.1 h (add_comm A B ▸ hAB) i hi) Real.log
  rw [hA.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hB.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hAB.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, add_mul, trace_add, map_add, hlA, hlB]
  ring

/-- `B A = 0` follows from `(B + C) A = 0` for positive semidefinite `B` and `C`. -/
theorem PosSemidef.mul_eq_zero_of_add_mul_eq_zero {A B C : Matrix n n 𝕜} (hB : B.PosSemidef)
    (hC : C.PosSemidef) (h : (B + C) * A = 0) : B * A = 0 := by
  refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
  have hx : (B + C) *ᵥ (A *ᵥ x) = 0 := by rw [mulVec_mulVec, h, zero_mulVec]
  have := hB.mulVec_eq_zero_of_posSemidef_sub (B := B + C) (by simpa using hC) hx
  simpa [mulVec_mulVec] using this

/-- **Equality in subadditivity.** For positive semidefinite `A` and `B`,
`S(A + B) = S(A) + S(B)` if and only if `A B = 0`, that is, the supports of `A` and `B` are
orthogonal. -/
theorem PosSemidef.vonNeumannEntropy_add_eq_iff {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (A + B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy ↔ A * B = 0 := by
  refine ⟨fun heq ↦ ?_, hA.vonNeumannEntropy_add_of_mul_eq_zero hB⟩
  have hlA := hA.re_trace_mul_cfc_log_le (B := A + B) (by simpa using hB)
  have hlB := hB.re_trace_mul_cfc_log_le (B := A + B) (by simpa using hA)
  rw [hA.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hB.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    (hA.1.add hB.1).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, add_mul, trace_add,
    map_add] at heq
  have hBA := hA.sub_mul_eq_zero_of_re_trace_mul_cfc_log_eq (B := A + B) (by simpa using hB)
    (by linarith)
  rw [add_sub_cancel_left] at hBA
  simpa [conjTranspose_mul, hA.1.eq, hB.1.eq] using congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) hBA

end Matrix
