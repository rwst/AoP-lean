/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Quantum.OrthonormalStates
public import EnsembleSpace.StatisticalProperty
import EnsembleSpace.BoundedQuantity
import EnsembleSpace.DiscreteClassical.Expectation
import EnsembleSpace.DiscreteClassical.MixingDistance
import EnsembleSpace.Quantum.MixtureComplete
import ForPhyslib.QuantumMechanics.FiniteMixtures
import PhyslibAlpha.ProbabilisticTheory.WStarAlgebra.Concrete

/-!
# Statistical quantities of the quantum ensemble spaces are expectations

From the section *Statistical quantities* of the chapter *Ensemble spaces* of *Assumptions of
Physics*, quantum case. The expectation of a bounded observable, a bounded self-adjoint operator
`O`, in the state `ρ` is `tr(ρ O)`, a real number. The statistical quantities with values in
`[lo, hi]` are exactly the expectations of the observables with `lo ≤ O ≤ hi` in the order of the
self-adjoint operators. For `lo = -M` and `hi = M` this is the condition `‖O‖ ≤ M` of the book. The
observable is unique.

**Every statistical quantity is bounded** here, so the statistical quantities are exactly the
expectations of the bounded observables. The book assumes the bound.

**Proof.** The book extends an affine function to the self-adjoint trace-class operators by its
values at the normalized positive and negative parts, and uses that it is defined on all density
operators. An ensemble space has only those of finite entropy. Here the extension uses differences
of ensembles (`EnsembleSpace.exists_strongDual_add_const`): `F(ρ) = φ(ρ) + c`, with a continuous
real-linear functional `φ` on the trace class. It is the real part of `tr(A ρ)` for a bounded
operator `A`, so `F` is the expectation of `O = (A + A†) / 2 + c`. The values of `F` at the pure
states are the numbers `⟨ψ, O ψ⟩`, hence the bounds of `O`. For a continuous `F` that is not known
to be bounded, the values at the pure states are bounded because the space is mixture complete and
pure states have entropy zero. Every density operator is a classical mixture of orthonormal states,
so the discrete classical case gives the same bound for all.

## Main definitions

* `EnsembleSpace.Quantum.expectation O ρ`.

## Main results

* `EnsembleSpace.Quantum.expectation_eq_ofReal_re`: the expectation of an observable is real;
* `EnsembleSpace.Quantum.isStatisticalQuantity_re_expectation`;
* `EnsembleSpace.Quantum.exists_eq_expectation_of_affine`;
* `EnsembleSpace.Quantum.isStatisticalQuantity_and_mem_Icc_iff`,
  `EnsembleSpace.Quantum.isStatisticalQuantity_and_abs_le_iff`: the statement of the book;
* `EnsembleSpace.Quantum.exists_abs_le_of_isStatisticalQuantity`,
  `EnsembleSpace.Quantum.isStatisticalQuantity_iff`: no bound is needed;
* `EnsembleSpace.Quantum.eq_of_expectation_eq`: the observable is unique;
* `EnsembleSpace.Quantum.exists_isStatisticalQuantity_ne`: bounded statistical quantities separate
  ensembles.
-/

@[expose] public noncomputable section

open Convexity Filter PhyslibAlpha.ProbabilisticTheory QuantumMechanics Set Topology unitInterval
open EnsembleSpace.DiscreteClassical (Distribution weightedEntropy)
open scoped ComplexOrder InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Expectations -/

/-- The expectation `tr(O ρ) = tr(ρ O)` of the operator `O` in the state `ρ`. -/
def expectation (O : E →L[ℂ] E) (ρ : DensityOperator E) : ℂ :=
  trace (O * ρ.1) (isTraceClass_mul_left O ρ.isDensityOperator.isTraceClass)

/-- The expectation as the trace `tr(ρ O)`. -/
lemma expectation_eq_trace_mul (O : E →L[ℂ] E) (ρ : DensityOperator E) :
    expectation O ρ = trace (ρ.1 * O)
      (isTraceClass_mul_mul (A := 1) (B := O) ρ.isDensityOperator.isTraceClass) :=
  trace_mul_cycle ρ.isDensityOperator.isTraceClass

private lemma expectation_eq_tracePairing (O : E →L[ℂ] E) (ρ : DensityOperator E) :
    expectation O ρ = TraceClass.tracePairing O ρ.toTraceClass := rfl

/-- The expectation respects mixing. -/
lemma expectation_mix (O : E →L[ℂ] E) (p : I) (ρ τ : DensityOperator E) :
    expectation O (mix p ρ τ) = (p : ℝ) * expectation O ρ + (σ p : ℝ) * expectation O τ := by
  have h : (mix p ρ τ).toTraceClass =
      ((p : ℝ) : ℂ) • ρ.toTraceClass + ((1 - p : ℝ) : ℂ) • τ.toTraceClass :=
    Subtype.ext (val_mix' p ρ τ)
  rw [expectation_eq_tracePairing, h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    coe_symm_eq]
  rfl

/-- In a mixture `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` the expectation is `∑ᵢ pᵢ ⟨ψᵢ, O ψᵢ⟩`. -/
lemma hasSum_expectation (O : E →L[ℂ] E) {ι : Type*} {ψ : ι → E} {p : ι → ℝ}
    (hψ : Orthonormal ℂ ψ) (hp : Summable p) {ρ : DensityOperator E}
    (hρ : ∑' i, (p i : ℂ) • Wigner.proj (ψ i) = ρ.1) :
    HasSum (fun i ↦ (p i : ℂ) * ⟪ψ i, O (ψ i)⟫_ℂ) (expectation O ρ) := by
  have h := (hasSum_ofOperator_smul_proj hψ.1 hp ρ.isDensityOperator.isTraceClass
    (hρ ▸ (summable_smul_proj hψ hp).hasSum)).mapL (TraceClass.tracePairing O)
  refine h.congr_fun fun i ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg _ (TraceClass.tracePairing_rankOne O (ψ i) (ψ i)).symm

/-- The expectation in a pure state is `⟨ψ, O ψ⟩`. -/
@[simp] lemma expectation_pureState (O : E →L[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    expectation O (pureState ψ hψ) = ⟪ψ, O ψ⟫_ℂ :=
  TraceClass.tracePairing_rankOne O ψ ψ

/-- The expectation of an observable is real. -/
lemma expectation_eq_ofReal_re {O : E →L[ℂ] E} (hO : IsSelfAdjoint O) (ρ : DensityOperator E) :
    ((expectation O ρ).re : ℂ) = expectation O ρ := by
  obtain ⟨ι, _, ψ, p, hψ, -, hp₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
  have h := hasSum_expectation O hψ hp₁.summable hρ
  refine (Complex.hasSum_ofReal.2 (Complex.hasSum_re h)).unique ?_
  convert h using 2 with i
  have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hO).coe_re_inner_self_apply (ψ i)
  rw [Complex.re_ofReal_mul, Complex.ofReal_mul]
  exact congrArg _ this

/-! ### Bounds of an observable -/

/-- `lo ≤ O` for the order of the self-adjoint operators, by the values `⟨ψ, O ψ⟩`. -/
lemma algebraMap_le_iff {O : E →L[ℂ] E} (hO : IsSelfAdjoint O) {lo : ℝ} :
    algebraMap ℝ (E →L[ℂ] E) lo ≤ O ↔ ∀ ψ : E, ‖ψ‖ = 1 → lo ≤ (⟪ψ, O ψ⟫_ℂ).re := by
  have h (x : E) : (O - algebraMap ℝ (E →L[ℂ] E) lo).reApplyInnerSelf x =
      (⟪x, O x⟫_ℂ).re - lo * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    simp [Algebra.algebraMap_eq_smul_one, inner_sub_right, inner_smul_right_eq_smul,
      inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def',
    and_iff_right (hO.sub (IsSelfAdjoint.algebraMap _ (.all lo)))]
  simp only [h]
  refine ⟨fun H ψ hψ ↦ by simpa [hψ] using H ψ, fun H x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h₁ := H (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← mul_assoc, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity),
    ← pow_two] at h₁
  exact sub_nonneg.2 h₁

/-- `O ≤ hi` for the order of the self-adjoint operators, by the values `⟨ψ, O ψ⟩`. -/
lemma le_algebraMap_iff {O : E →L[ℂ] E} (hO : IsSelfAdjoint O) {hi : ℝ} :
    O ≤ algebraMap ℝ (E →L[ℂ] E) hi ↔ ∀ ψ : E, ‖ψ‖ = 1 → (⟪ψ, O ψ⟫_ℂ).re ≤ hi := by
  rw [← neg_le_neg_iff, ← map_neg, algebraMap_le_iff hO.neg]
  simp

/-- An operator with `lo ≤ O` for the order of the operators is self-adjoint. -/
lemma isSelfAdjoint_of_algebraMap_le {O : E →L[ℂ] E} {lo : ℝ}
    (h : algebraMap ℝ (E →L[ℂ] E) lo ≤ O) : IsSelfAdjoint O := by
  have := (IsSelfAdjoint.of_nonneg (sub_nonneg.2 h)).add
    (IsSelfAdjoint.algebraMap (E →L[ℂ] E) (.all lo))
  rwa [sub_add_cancel] at this

/-- `-M ≤ O ≤ M` is the bound `‖O‖ ≤ M` for an observable. -/
lemma algebraMap_neg_le_and_le_iff {O : E →L[ℂ] E} {M : ℝ} (hM : 0 ≤ M) :
    algebraMap ℝ (E →L[ℂ] E) (-M) ≤ O ∧ O ≤ algebraMap ℝ (E →L[ℂ] E) M ↔
      IsSelfAdjoint O ∧ ‖O‖ ≤ M := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hO := isSelfAdjoint_of_algebraMap_le h₁
    refine ⟨hO, ?_⟩
    rw [algebraMap_le_iff_le_spectrum] at h₁
    rw [le_algebraMap_iff_spectrum_le] at h₂
    have := norm_cfc_le (f := fun x : ℝ ↦ x) (a := O) hM fun x hx ↦ abs_le.2 ⟨h₁ x hx, h₂ x hx⟩
    rwa [cfc_id' ℝ O] at this
  · rintro ⟨hO, h⟩
    rw [algebraMap_le_iff hO, le_algebraMap_iff hO]
    have key (ψ : E) (hψ : ‖ψ‖ = 1) : |(⟪ψ, O ψ⟫_ℂ).re| ≤ M := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hψ, one_mul]
      exact (O.le_opNorm ψ).trans (by rwa [hψ, mul_one])
    exact ⟨fun ψ hψ ↦ (abs_le.1 (key ψ hψ)).1, fun ψ hψ ↦ (abs_le.1 (key ψ hψ)).2⟩

/-- The expectation lies between the bounds of the observable. -/
lemma re_expectation_mem_Icc {O : E →L[ℂ] E} {lo hi : ℝ} (h₁ : algebraMap ℝ (E →L[ℂ] E) lo ≤ O)
    (h₂ : O ≤ algebraMap ℝ (E →L[ℂ] E) hi) (ρ : DensityOperator E) :
    (expectation O ρ).re ∈ Icc lo hi := by
  have hO := isSelfAdjoint_of_algebraMap_le h₁
  rw [algebraMap_le_iff hO] at h₁
  rw [le_algebraMap_iff hO] at h₂
  obtain ⟨ι, _, ψ, p, hψ, hp₀, hp₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
  have h := Complex.hasSum_re (hasSum_expectation O hψ hp₁.summable hρ)
  simp only [Complex.re_ofReal_mul] at h
  have hc (c : ℝ) : HasSum (fun i ↦ p i * c) c := by simpa using hp₁.mul_right c
  exact ⟨hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (h₁ _ (hψ.1 i)) (hp₀ i)) (hc lo) h,
    hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (h₂ _ (hψ.1 i)) (hp₀ i)) h (hc hi)⟩

/-- **The observable is determined by its expectations.** -/
theorem eq_of_expectation_eq {O O' : E →L[ℂ] E}
    (h : ∀ ρ : DensityOperator E, expectation O ρ = expectation O' ρ) : O = O' := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map O.toLinearMap O'.toLinearMap).1 ?_)
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := by simp [hx]
  have h₁ := h (pureState (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by simp [norm_smul, hx]))
  rw [expectation_pureState, expectation_pureState, map_smul, map_smul, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h₁
  have h₂ := congrArg (starRingEnd ℂ) (mul_left_cancel₀ hx' (mul_left_cancel₀ hx' h₁))
  simpa using h₂

/-! ### Statistical quantities -/

variable [TopologicalSpace.SeparableSpace E] [Nontrivial E]

omit [TopologicalSpace.SeparableSpace E] [Nontrivial E] in
/-- The expectation of a bounded observable is a statistical quantity. -/
theorem isStatisticalQuantity_re_expectation (O : E →L[ℂ] E) :
    IsStatisticalQuantity fun ρ : DensityOperator E ↦ (expectation O ρ).re where
  continuous := by
    have h : Continuous fun ρ : DensityOperator E ↦ TraceClass.tracePairing O ρ.toTraceClass :=
      (TraceClass.tracePairing O).continuous.comp continuous_toTraceClass
    exact Complex.continuous_re.comp h
  map_mix p ρ τ := by
    rw [expectation_mix, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- **An affine function with values in `[lo, hi]` is the expectation of an observable with
`lo ≤ O ≤ hi`.** Its continuity is not needed. -/
theorem exists_eq_expectation_of_affine {F : DensityOperator E → ℝ}
    (hF : ∀ (p : I) (ρ τ : DensityOperator E), F (mix p ρ τ) = p * F ρ + σ p * F τ) {lo hi : ℝ}
    (hI : ∀ ρ, F ρ ∈ Icc lo hi) :
    ∃ O : E →L[ℂ] E, algebraMap ℝ (E →L[ℂ] E) lo ≤ O ∧ O ≤ algebraMap ℝ (E →L[ℂ] E) hi ∧
      ∀ ρ, (F ρ : ℂ) = expectation O ρ := by
  obtain ⟨φ, c, hφ⟩ := exists_strongDual_add_const (T := DensityOperator.toTraceClass (E := E))
    (fun p ρ τ ↦ Subtype.ext (val_mix p ρ τ)) (K := 1 / 2)
    (fun ρ τ ↦ by rw [mixingDistance_eq_norm]; linarith) hF (fun ρ ↦ (hI ρ).1) fun ρ ↦ (hI ρ).2
  -- `φ` is the real part of `tr(A ·)`
  obtain ⟨A, hA⟩ := TraceClass.tracePairingEquiv.surjective (φ.extendRCLike (𝕜 := ℂ))
  have hFA (ρ : DensityOperator E) : F ρ = (expectation A ρ).re + c := by
    rw [hφ, expectation_eq_tracePairing, ← TraceClass.tracePairingEquiv_apply, hA]
    exact congrArg (· + c) (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ _).symm
  set O : E →L[ℂ] E := ((2⁻¹ : ℝ) : ℂ) • (A + star A) + algebraMap ℝ (E →L[ℂ] E) c with hOdef
  have hO : IsSelfAdjoint O :=
    (IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.add_star_self A)).add
      (IsSelfAdjoint.algebraMap _ (.all c))
  have hOψ (ψ : E) (hψ : ‖ψ‖ = 1) : (⟪ψ, O ψ⟫_ℂ).re = (⟪ψ, A ψ⟫_ℂ).re + c := by
    have h₁ : (⟪ψ, star A ψ⟫_ℂ).re = (⟪ψ, A ψ⟫_ℂ).re := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact inner_re_symm (𝕜 := ℂ) _ _
    have h₂ : O ψ = ((2⁻¹ : ℝ) : ℂ) • (A ψ + star A ψ) + (c : ℂ) • ψ := by
      simp [hOdef, Algebra.algebraMap_eq_smul_one]
    rw [h₂, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, h₁, inner_self_eq_norm_sq_to_K,
      hψ]
    simp
    ring
  have hFO (ρ : DensityOperator E) : F ρ = (expectation O ρ).re := by
    obtain ⟨ι, _, ψ, p, hψ, -, hp₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
    have h₁ := Complex.hasSum_re (hasSum_expectation O hψ hp₁.summable hρ)
    have h₂ := (Complex.hasSum_re (hasSum_expectation A hψ hp₁.summable hρ)).add
      (hp₁.mul_right c)
    rw [hFA, ← one_mul c]
    refine h₂.unique (h₁.congr_fun fun i ↦ ?_)
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, hOψ _ (hψ.1 i)]
    ring
  have hψ (ψ : E) (hψ : ‖ψ‖ = 1) : (⟪ψ, O ψ⟫_ℂ).re ∈ Icc lo hi := by
    rw [← expectation_pureState O hψ, ← hFO]
    exact hI _
  exact ⟨O, (algebraMap_le_iff hO).2 fun ψ h ↦ (hψ ψ h).1,
    (le_algebraMap_iff hO).2 fun ψ h ↦ (hψ ψ h).2,
    fun ρ ↦ by rw [hFO, expectation_eq_ofReal_re hO]⟩

/-- **The statistical quantities with values in `[lo, hi]` are exactly the expectations of the
observables with `lo ≤ O ≤ hi`.** -/
theorem isStatisticalQuantity_and_mem_Icc_iff {F : DensityOperator E → ℝ} {lo hi : ℝ} :
    (IsStatisticalQuantity F ∧ ∀ ρ, F ρ ∈ Icc lo hi) ↔
      ∃ O : E →L[ℂ] E, algebraMap ℝ (E →L[ℂ] E) lo ≤ O ∧ O ≤ algebraMap ℝ (E →L[ℂ] E) hi ∧
        ∀ ρ, (F ρ : ℂ) = expectation O ρ := by
  constructor
  · rintro ⟨hF, hI⟩
    exact exists_eq_expectation_of_affine hF.map_mix hI
  · rintro ⟨O, h₁, h₂, h⟩
    obtain rfl : F = fun ρ ↦ (expectation O ρ).re :=
      funext fun ρ ↦ by rw [← h, Complex.ofReal_re]
    exact ⟨isStatisticalQuantity_re_expectation O, re_expectation_mem_Icc h₁ h₂⟩

/-- **The statistical quantities with `|F| ≤ M` are exactly the expectations of the observables with
`‖O‖ ≤ M`.** -/
theorem isStatisticalQuantity_and_abs_le_iff {F : DensityOperator E → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    (IsStatisticalQuantity F ∧ ∀ ρ, |F ρ| ≤ M) ↔
      ∃ O : E →L[ℂ] E, IsSelfAdjoint O ∧ ‖O‖ ≤ M ∧ ∀ ρ, (F ρ : ℂ) = expectation O ρ := by
  simp only [abs_le, ← mem_Icc, isStatisticalQuantity_and_mem_Icc_iff, ← and_assoc,
    algebraMap_neg_le_and_le_iff hM]

/-! ### Every statistical quantity is bounded -/

omit [TopologicalSpace.SeparableSpace E] [Nontrivial E] in
/-- The mixture of orthonormal states depends continuously on the probabilities. -/
lemma continuous_mixOrthonormal {ι : Type*} [Countable ι] [Nonempty ι] {ψ : ι → E}
    (hψ : Orthonormal ℂ ψ) : Continuous (mixOrthonormal hψ) := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun b ↦ mixingDistance b a) (𝓝 a) (𝓝 0) := by
      simpa [Function.comp_def] using (DiscreteClassical.continuous_mixingDistance.comp
        (continuous_id.prodMk (continuous_const (y := a)))).tendsto a
    exact squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun b ↦ mixingDistance_mixOrthonormal_le hψ b a) h
  · simp only [vnEntropy_mixOrthonormal]
    exact DiscreteClassical.continuous_weightedEntropy.tendsto a

omit [TopologicalSpace.SeparableSpace E] [Nontrivial E] in
/-- If the values of a statistical quantity at the pure states lie in `[lo, hi]`, so do all its
values. -/
lemma mem_Icc_of_pureState {F : DensityOperator E → ℝ} (hF : IsStatisticalQuantity F) {lo hi : ℝ}
    (h : ∀ (ψ : E) (hψ : ‖ψ‖ = 1), F (pureState ψ hψ) ∈ Icc lo hi) (ρ : DensityOperator E) :
    F ρ ∈ Icc lo hi := by
  classical
  obtain ⟨ι, _, ψ, f, hψ, hf₀, hf₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact zero_ne_one (hasSum_empty.unique hf₁)
  have hS : Summable fun i ↦ ((1 : ι → Ioc (0 : ℝ) 1) i : ℝ) * Real.negMulLog (f i) := by
    have h₁ := ρ.vonNeumannEntropy_ne_top
    rw [← hρ, vonNeumannEntropy_tsum_smul_proj hψ hf₀ hf₁,
      ← summable_iff_tsum_ofReal_ne_top fun i ↦ Real.negMulLog_nonneg (hf₀ i)
        (le_hasSum hf₁ i fun j _ ↦ hf₀ j)] at h₁
    simpa using h₁
  obtain rfl : ρ = mixOrthonormal hψ (.ofFun f hf₀ hf₁ hS) := DensityOperator.ext hρ.symm
  refine DiscreteClassical.mem_Icc_of_pointMass (F := F ∘ mixOrthonormal hψ)
    ⟨hF.continuous.comp (continuous_mixOrthonormal hψ), fun p a b ↦ ?_⟩ (fun i ↦ ?_) _
  · rw [Function.comp_apply, mixOrthonormal_mix, hF.map_mix]
    rfl
  · have : mixOrthonormal hψ (DiscreteClassical.pointMass i) = pureState (ψ i) (hψ.1 i) := by
      refine DensityOperator.ext ?_
      change ∑' j, ((DiscreteClassical.pointMass i : Distribution (1 : ι → Ioc (0 : ℝ) 1)) j : ℂ) •
        Wigner.proj (ψ j) = Wigner.proj (ψ i)
      rw [tsum_eq_single i fun j hj ↦ by simp [DiscreteClassical.pointMass_apply, hj]]
      simp [DiscreteClassical.pointMass_apply]
    rw [Function.comp_apply, this]
    exact h _ _

/-- **Every statistical quantity of a quantum ensemble space is bounded.** -/
theorem exists_abs_le_of_isStatisticalQuantity {F : DensityOperator E → ℝ}
    (hF : IsStatisticalQuantity F) : ∃ M, ∀ ρ, |F ρ| ≤ M := by
  obtain ⟨M, hM⟩ := (mixtureComplete E).exists_abs_le_of_abs_entropy_le hF 0
  exact ⟨M, fun ρ ↦ abs_le.2 (mem_Icc_of_pureState hF (fun ψ hψ ↦ abs_le.1 (hM _ (by simp))) ρ)⟩

/-- **The statistical quantities of a quantum ensemble space are exactly the expectations of the
bounded observables.** -/
theorem isStatisticalQuantity_iff {F : DensityOperator E → ℝ} :
    IsStatisticalQuantity F ↔
      ∃ O : E →L[ℂ] E, IsSelfAdjoint O ∧ ∀ ρ, (F ρ : ℂ) = expectation O ρ := by
  constructor
  · intro hF
    obtain ⟨M, hM⟩ := exists_abs_le_of_isStatisticalQuantity hF
    obtain ⟨ρ₀⟩ := (inferInstance : Nonempty (DensityOperator E))
    obtain ⟨O, hO, -, h⟩ :=
      (isStatisticalQuantity_and_abs_le_iff ((abs_nonneg _).trans (hM ρ₀))).1 ⟨hF, hM⟩
    exact ⟨O, hO, h⟩
  · rintro ⟨O, -, h⟩
    obtain rfl : F = fun ρ ↦ (expectation O ρ).re :=
      funext fun ρ ↦ by rw [← h, Complex.ofReal_re]
    exact isStatisticalQuantity_re_expectation O

/-- **Bounded statistical quantities separate ensembles.** One with values in `[0, 1]`, the
probability of "yes" in a projective measurement, suffices. -/
theorem exists_isStatisticalQuantity_ne {ρ τ : DensityOperator E} (h : ρ ≠ τ) :
    ∃ F : DensityOperator E → ℝ, IsStatisticalQuantity F ∧ (∀ υ, F υ ∈ Icc 0 1) ∧ F ρ ≠ F τ := by
  obtain ⟨P, hP, hD⟩ := (isGreatest_prob_sub ρ τ).1
  refine ⟨_, isStatisticalQuantity_re_expectation P,
    re_expectation_mem_Icc (by simpa using IsStarProjection.nonneg hP)
      (by simpa using IsStarProjection.le_one hP),
    fun he ↦ h (eq_of_mixingDistance_eq_zero ?_)⟩
  rw [← hD]
  exact sub_eq_zero.2 he

end EnsembleSpace.Quantum
