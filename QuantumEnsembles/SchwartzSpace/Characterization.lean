/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Monomial
public import ForPhyslib.QuantumMechanics.FiniteMixtures
public import QuantumEnsembles.SchwartzSpace.Basic

/-!
# Characterizations of the Schwartz ensembles

Theorem 4 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`), the equivalence
of (a), (b) and (c); (d), (e) and (f) are in `Decomposition`, `DensityMatrix` and `WignerFunction`.
For a density operator `ρ` on `L²(ℝᵈ)` the following are equivalent:

* (a) all moments `M_k(ρ)` of the count operator are finite;
* (b) `ρ` maps `L²(ℝᵈ)` into the Schwartz space;
* (c) for all multi-indices `n`, `m` the operator `Xⁿ Pᵐ ρ` is defined on all of `L²(ℝᵈ)` and is
  trace class.

In (c) one has to say on which domain `Xⁿ Pᵐ` acts. There are two extreme readings, and both are
proved equivalent to (a), so every reading in between is too:

* strong (`IsStrongMonomialMul`): `ρ ψ` is a Schwartz function and `Xⁿ Pᵐ` acts on it as on Schwartz
  functions;
* weak (`IsWeakMonomialMul`): `Xⁿ Pᵐ` is the adjoint of the operator `Pᵐ Xⁿ` on the Schwartz
  functions, its largest domain.

In the weak reading it is even enough that `ρ ψ` is in the domain of every `Xⁿ Pᵐ`; trace class
follows.

**The proofs.** (a) ⇒ (b): by Cauchy–Schwarz for the positive operator `ρ`,
`|⟨h_α, ρ ψ⟩|² ≤ ⟨h_α, ρ h_α⟩ ⟨ψ, ρ ψ⟩`, so the Hermite coefficients of `ρ ψ` decrease rapidly.
(b) ⇒ (a): the functionals `ψ ↦ ν_α^k ⟨h_α, ρ ψ⟩` are bounded in `α` for each `ψ`, hence uniformly
(Banach–Steinhaus), and `∑_α ν_α^{-2d} < ∞`. (b) ⇒ (c): `Xⁿ Pᵐ ρ = ∑_α |Xⁿ Pᵐ h_α⟩⟨ρ h_α|` converges
in trace norm, since `‖Xⁿ Pᵐ h_α‖` grows polynomially and `‖ρ h_α‖` decreases rapidly.
(c) ⇒ (b): `N^k` is a linear combination of the `Pᵐ Xⁿ`.

## Main results

* `isSchwartzDensity_tfae`: the equivalence;
* `isSchwartzDensity_iff_forall_exists_toLp`: (a) ⇔ (b);
* `exists_isTraceClass_isStrongMonomialMul`: `Xⁿ Pᵐ ρ` is trace class; for any operator that is
  continuous on the Schwartz space and has a formal adjoint, `exists_isTraceClass_isSchwartzMul`.
-/

open MeasureTheory QuantumMechanics SchwartzMap InnerProductSpace PhyslibAlpha.ProbabilisticTheory
open scoped ENNReal NNReal SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι]

/-! ### From finite moments to Schwartz functions -/

/-- Cauchy–Schwarz for a positive operator: `|⟨x, ρ y⟩|² ≤ ⟨x, ρ x⟩ ⟨y, ρ y⟩`. -/
lemma norm_inner_apply_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (x y : E) :
    ‖⟪x, ρ y⟫_ℂ‖ ^ 2 ≤ (⟪x, ρ x⟫_ℂ).re * (⟪y, ρ y⟫_ℂ).re := by
  have hs : IsSelfAdjoint (CFC.sqrt ρ) := (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have h : ⟪x, ρ y⟫_ℂ = ⟪CFC.sqrt ρ x, CFC.sqrt ρ y⟫_ℂ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self ρ hρ, mul_apply_eq_comp]
    exact (hs.isSymmetric x (CFC.sqrt ρ y)).symm
  rw [h, ContinuousLinearMap.re_inner_apply_eq_norm_sqrt_sq hρ,
    ContinuousLinearMap.re_inner_apply_eq_norm_sqrt_sq hρ, ← mul_pow]
  gcongr
  exact norm_inner_le_norm _ _

/-- One term of the moment is bounded by the moment. -/
lemma eigenvalue_pow_mul_re_inner_le {ρ : L2 ι →L[ℂ] L2 ι} {k : ℕ} (hk : countMoment k ρ ≠ ⊤)
    (α : ι → ℕ) :
    oscillatorEigenvalue ι α ^ k * (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re ≤
      (countMoment k ρ).toReal := by
  have h0 := pow_nonneg (oscillatorEigenvalue_nonneg (ι := ι) α) k
  refine (ENNReal.ofReal_le_iff_le_toReal hk).1 ?_
  rw [ENNReal.ofReal_mul h0]
  exact le_tsum (fun α => ENNReal.ofReal (oscillatorEigenvalue ι α ^ k) *
    ENNReal.ofReal (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re) α

/-- **(a) ⇒ (b).** A positive operator with finite moments maps `L²(ℝᵈ)` into the Schwartz space. -/
theorem exists_toLp_eq_apply [Nonempty ι] [DecidableEq ι] {ρ : L2 ι →L[ℂ] L2 ι} (hρ : 0 ≤ ρ)
    (h : ∀ k, countMoment k ρ ≠ ⊤) (ψ : L2 ι) :
    ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ := by
  refine (exists_toLp_eq_iff_pow_mul_le _).2 fun k =>
    ⟨√((countMoment (2 * k) ρ).toReal * (⟪ψ, ρ ψ⟫_ℂ).re), fun α => Real.le_sqrt_of_sq_le ?_⟩
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  rw [mul_pow, ← pow_mul']
  calc oscillatorEigenvalue ι α ^ (2 * k) * ‖⟪hermitePiBasis α, ρ ψ⟫_ℂ‖ ^ 2
      ≤ oscillatorEigenvalue ι α ^ (2 * k) *
          ((⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re * (⟪ψ, ρ ψ⟫_ℂ).re) := by
        gcongr
        exact norm_inner_apply_sq_le hρ _ _
    _ = oscillatorEigenvalue ι α ^ (2 * k) *
          (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re * (⟪ψ, ρ ψ⟫_ℂ).re := by ring
    _ ≤ _ := by
        have := ContinuousLinearMap.re_inner_apply_nonneg hρ ψ
        gcongr
        exact eigenvalue_pow_mul_re_inner_le (h _) α

/-! ### From Schwartz functions to finite moments -/

variable [Nonempty ι] [DecidableEq ι]

/-- If a self-adjoint `ρ` maps `L²(ℝᵈ)` into the Schwartz space, then `‖ρ h_α‖` decreases faster
than every power of `ν_α`. -/
lemma exists_pow_mul_norm_apply_hermitePiBasis_le {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSelfAdjoint ρ)
    (h : ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ) (k : ℕ) :
    ∃ C : ℝ, ∀ α, oscillatorEigenvalue ι α ^ k * ‖ρ (hermitePiBasis α)‖ ≤ C := by
  set g : (ι → ℕ) → L2 ι →L[ℂ] ℂ := fun α =>
    ((oscillatorEigenvalue ι α ^ k : ℝ) : ℂ) • innerSL ℂ (ρ (hermitePiBasis α))
  have hν := fun α => pow_nonneg (oscillatorEigenvalue_nonneg (ι := ι) α) k
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun ψ => by
    obtain ⟨C, hC⟩ := (exists_toLp_eq_iff_pow_mul_le (ρ ψ)).1 (h ψ) k
    refine ⟨C, fun α => ?_⟩
    have hs : ⟪ρ (hermitePiBasis α), ψ⟫_ℂ = ⟪hermitePiBasis α, ρ ψ⟫_ℂ :=
      hρ.isSymmetric (hermitePiBasis α) ψ
    change ‖((oscillatorEigenvalue ι α ^ k : ℝ) : ℂ) * ⟪ρ (hermitePiBasis α), ψ⟫_ℂ‖ ≤ C
    rw [norm_mul, Complex.norm_of_nonneg (hν α), hs]
    exact hC α
  refine ⟨C, fun α => ?_⟩
  have := hC α
  rwa [norm_smul, innerSL_apply_norm, Complex.norm_of_nonneg (hν α)] at this

/-- **(b) ⇒ (a).** If a positive operator maps `L²(ℝᵈ)` into the Schwartz space, its moments are
finite. -/
theorem countMoment_ne_top_of_exists_toLp {ρ : L2 ι →L[ℂ] L2 ι} (hρ : 0 ≤ ρ)
    (h : ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ) (k : ℕ) : countMoment k ρ ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_pow_mul_norm_apply_hermitePiBasis_le hρ.isSelfAdjoint h
    (2 * Fintype.card ι + k)
  have hν := fun α => oscillatorEigenvalue_nonneg (ι := ι) α
  have h0 : ∀ α, 0 ≤ oscillatorEigenvalue ι α ^ k *
      (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re := fun α =>
    mul_nonneg (pow_nonneg (hν α) k) (ContinuousLinearMap.re_inner_apply_nonneg hρ _)
  have hs : Summable fun α => oscillatorEigenvalue ι α ^ k *
      (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re := by
    refine summable_of_eigenvalue_pow_mul_le h0 (C := C) fun α => ?_
    refine le_trans ?_ (hC α)
    rw [← mul_assoc, ← pow_add]
    have := hν α
    gcongr
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [hermitePiBasis.orthonormal.1 α, one_mul]
  have he : countMoment k ρ = ENNReal.ofReal (∑' α, oscillatorEigenvalue ι α ^ k *
      (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact tsum_congr fun α => (ENNReal.ofReal_mul (pow_nonneg (hν α) k)).symm
  rw [he]
  exact ENNReal.ofReal_ne_top

/-! ### Products with monomials -/

/-- `T = Xⁿ Pᵐ ρ` in the strong sense: every `ρ ψ` is a Schwartz function, and `T ψ` is `Xⁿ Pᵐ`
applied to it. -/
def IsStrongMonomialMul (n m : ι → ℕ) (ρ T : L2 ι →L[ℂ] L2 ι) : Prop :=
  ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ ∧
    ((posMonomial n * momMonomial m) f).toLp 2 = T ψ

/-- `w = Xⁿ Pᵐ g` in the weak sense: `g` is in the domain of the adjoint of `Pᵐ Xⁿ`, defined on the
Schwartz functions, and `w` is its value. -/
def IsWeakMonomialApply (n m : ι → ℕ) (g w : L2 ι) : Prop :=
  ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
    ⟪f.toLp 2, w⟫_ℂ = ⟪((momMonomial m * posMonomial n) f).toLp 2, g⟫_ℂ

/-- `T = Xⁿ Pᵐ ρ` in the weak sense: every `ρ ψ` is in the largest domain of `Xⁿ Pᵐ`, and `T ψ` is
the value. -/
def IsWeakMonomialMul (n m : ι → ℕ) (ρ T : L2 ι →L[ℂ] L2 ι) : Prop :=
  ∀ ψ, IsWeakMonomialApply n m (ρ ψ) (T ψ)

omit [Nonempty ι] in
lemma IsStrongMonomialMul.isWeakMonomialMul {n m : ι → ℕ} {ρ T : L2 ι →L[ℂ] L2 ι}
    (h : IsStrongMonomialMul n m ρ T) : IsWeakMonomialMul n m ρ T := fun ψ f => by
  obtain ⟨g, hg, hT⟩ := h ψ
  rw [← hT, ← hg, inner_posMonomial_mul_momMonomial]

/-- `T = A ρ` for an operator `A` defined on the Schwartz functions: every `ρ ψ` is a Schwartz
function, and `T ψ` is `A` applied to it. -/
def IsSchwartzMul (A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι) (ρ T : L2 ι →L[ℂ] L2 ι) : Prop :=
  ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ ∧ A f = T ψ

/-- Let `A` be a continuous operator from the Schwartz space to `L²(ℝᵈ)` with a formal adjoint `B`
on the Schwartz space. If a self-adjoint operator `ρ` maps `L²(ℝᵈ)` into the Schwartz space, then
`A ρ` is defined on all of `L²(ℝᵈ)` and trace class. It is the trace-norm convergent sum
`∑_α |A h_α⟩⟨ρ h_α|`. -/
theorem exists_isTraceClass_isSchwartzMul {A B : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : Continuous A)
    (hAB : ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ), ⟪f.toLp 2, A g⟫_ℂ = ⟪B f, g.toLp 2⟫_ℂ)
    {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSelfAdjoint ρ)
    (h : ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ) :
    ∃ T : L2 ι →L[ℂ] L2 ι, IsTraceClass T ∧ IsSchwartzMul A ρ T := by
  -- `‖A h_α‖ ≤ C₁ ν_α^k`
  obtain ⟨k, C₁, hC₁, h₁⟩ := exists_le_oscillatorSeminorm
    ((normSeminorm ℂ (L2 ι)).comp A) hA.norm
  have hv : ∀ α, ‖A (hermitePi α)‖ ≤ C₁ * oscillatorEigenvalue ι α ^ k := fun α =>
    (h₁ (hermitePi α)).trans_eq (by rw [oscillatorSeminorm_hermitePi])
  obtain ⟨C₂, hC₂⟩ := exists_pow_mul_norm_apply_hermitePiBasis_le hρ h (2 * Fintype.card ι + k)
  have hν := fun α => oscillatorEigenvalue_nonneg (ι := ι) α
  -- the sum converges in trace norm
  set t : (ι → ℕ) → TraceClass (L2 ι) := fun α =>
    TraceClass.ofOperator (rankOne ℂ (A (hermitePi α)) (ρ (hermitePiBasis α)))
      (TraceClass.isTraceClass_rankOne _ _)
  have ht : Summable t := by
    refine Summable.of_norm_bounded
      (g := fun α => ‖A (hermitePi α)‖ * ‖ρ (hermitePiBasis α)‖) ?_ fun α =>
        traceNorm_rankOne_le _ _
    refine summable_of_eigenvalue_pow_mul_le (fun α => by positivity) (C := C₁ * C₂) fun α => ?_
    have := hν α
    calc oscillatorEigenvalue ι α ^ (2 * Fintype.card ι) *
          (‖A (hermitePi α)‖ * ‖ρ (hermitePiBasis α)‖)
        ≤ oscillatorEigenvalue ι α ^ (2 * Fintype.card ι) *
            (C₁ * oscillatorEigenvalue ι α ^ k * ‖ρ (hermitePiBasis α)‖) := by
          gcongr
          exact hv α
      _ = C₁ * (oscillatorEigenvalue ι α ^ (2 * Fintype.card ι + k) *
            ‖ρ (hermitePiBasis α)‖) := by ring
      _ ≤ C₁ * C₂ := by gcongr; exact hC₂ α
  refine ⟨(∑' α, t α).1, TraceClass.isTraceClass_coe _, fun ψ => ?_⟩
  obtain ⟨f, hf⟩ := h ψ
  refine ⟨f, hf, eq_of_inner_hermitePiBasis_eq fun β => ?_⟩
  -- compare the coefficients
  have hT : HasSum (fun α => ⟪ρ (hermitePiBasis α), ψ⟫_ℂ * ⟪hermitePiBasis β, A (hermitePi α)⟫_ℂ)
      ⟪hermitePiBasis β, (∑' α, t α).1 ψ⟫_ℂ := by
    have h1 := ht.hasSum.map (AddMonoidHom.mk' (fun T : TraceClass (L2 ι) => T.1) fun _ _ => rfl)
      continuous_traceClass_val
    have h2 := (h1.mapL (ContinuousLinearMap.apply ℂ (L2 ι) ψ)).mapL (innerSL ℂ (hermitePiBasis β))
    refine h2.congr_fun fun α => ?_
    change _ = ⟪hermitePiBasis β,
      rankOne ℂ (A (hermitePi α)) (ρ (hermitePiBasis α)) ψ⟫_ℂ
    rw [rankOne_apply, inner_smul_right]
  refine HasSum.unique ?_ hT
  have hP := hermitePiBasis.hasSum_inner_mul_inner (B (hermitePi β)) (ρ ψ)
  rw [← hf, ← hAB, toLp_hermitePi, hf] at hP
  refine hP.congr_fun fun α => ?_
  rw [mul_comm, ← toLp_hermitePi α, ← hAB, toLp_hermitePi β, toLp_hermitePi α]
  congr 1
  exact hρ.isSymmetric (hermitePiBasis α) ψ

/-- **(b) ⇒ (c).** If a self-adjoint operator `ρ` maps `L²(ℝᵈ)` into the Schwartz space, then
`Xⁿ Pᵐ ρ` is defined on all of `L²(ℝᵈ)` and trace class. -/
theorem exists_isTraceClass_isStrongMonomialMul {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSelfAdjoint ρ)
    (h : ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ) (n m : ι → ℕ) :
    ∃ T : L2 ι →L[ℂ] L2 ι, IsTraceClass T ∧ IsStrongMonomialMul n m ρ T :=
  exists_isTraceClass_isSchwartzMul
    (A := ((toLpCLM ℂ ℂ 2 volume).comp (posMonomial n * momMonomial m)).toLinearMap)
    (B := ((toLpCLM ℂ ℂ 2 volume).comp (momMonomial m * posMonomial n)).toLinearMap)
    ((toLpCLM ℂ ℂ 2 volume).comp (posMonomial n * momMonomial m)).continuous
    (fun f g => (inner_posMonomial_mul_momMonomial n m f g).symm) hρ h

/-- **(c) ⇒ (b).** If `ρ ψ` is in the weak domain of every `Xⁿ Pᵐ`, it is a Schwartz function. -/
theorem exists_toLp_eq_of_isWeakMonomialApply {g : L2 ι}
    (h : ∀ n m : ι → ℕ, ∃ w, IsWeakMonomialApply n m g w) :
    ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = g := by
  refine exists_toLp_eq_of_forall_exists_inner fun k => ?_
  have key : ∀ A ∈ orderedSpan ι, ∃ w : L2 ι, ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ⟪f.toLp 2, w⟫_ℂ = ⟪(A f).toLp 2, g⟫_ℂ := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨⟨m, n⟩, rfl⟩ := hA
      exact h n m
    | zero =>
      refine ⟨0, fun f => ?_⟩
      have h0 : (0 : 𝓢(EuclideanSpace ℝ ι, ℂ)).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)) = 0 :=
        map_zero (toLpCLM ℂ ℂ 2 volume)
      rw [_root_.zero_apply, h0, inner_zero_left, inner_zero_right]
    | add A B _ _ hA hB =>
      obtain ⟨w, hw⟩ := hA
      obtain ⟨w', hw'⟩ := hB
      refine ⟨w + w', fun f => ?_⟩
      rw [inner_add_right, hw, hw', _root_.add_apply, ← inner_add_left]
      exact congrArg (⟪·, g⟫_ℂ) (map_add (toLpCLM ℂ ℂ 2 volume) (A f) (B f)).symm
    | smul c A _ hA =>
      obtain ⟨w, hw⟩ := hA
      refine ⟨starRingEnd ℂ c • w, fun f => ?_⟩
      rw [inner_smul_right, hw, ← inner_smul_left, _root_.smul_apply]
      exact congrArg (⟪·, g⟫_ℂ) (map_smul (toLpCLM ℂ ℂ 2 volume) c (A f)).symm
  obtain ⟨w, hw⟩ := key _ (oscillatorCLM_pow_mem_span (ι := ι) k)
  refine ⟨w, fun α => ?_⟩
  rw [← toLp_hermitePi, hw, toLp_oscillatorCLM_pow_hermitePi, inner_smul_left, map_pow,
    Complex.conj_ofReal, toLp_hermitePi]

/-- **Theorem 4, (a) ⇔ (b) ⇔ (c).** For a density operator `ρ` on `L²(ℝᵈ)` the following are
equivalent:
1. (a) all moments `M_k(ρ)` are finite;
2. (b) `ρ` maps `L²(ℝᵈ)` into the Schwartz space;
3. (c), strong reading: every `Xⁿ Pᵐ ρ` is defined, with `ρ ψ` a Schwartz function for every `ψ`,
  and is trace class;
4. (c), weak reading: every `Xⁿ Pᵐ ρ` is defined, with the largest domain of `Xⁿ Pᵐ`, and is trace
  class;
5. every `ρ ψ` is in the largest domain of every `Xⁿ Pᵐ`. -/
theorem isSchwartzDensity_tfae {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsDensityOperator ρ) :
    [∀ k, countMoment k ρ ≠ ⊤,
      ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ,
      ∀ n m : ι → ℕ, ∃ T, IsTraceClass T ∧ IsStrongMonomialMul n m ρ T,
      ∀ n m : ι → ℕ, ∃ T, IsTraceClass T ∧ IsWeakMonomialMul n m ρ T,
      ∀ (n m : ι → ℕ) (ψ : L2 ι), ∃ w, IsWeakMonomialApply n m (ρ ψ) w].TFAE := by
  tfae_have 1 → 2 := fun h => exists_toLp_eq_apply hρ.nonneg h
  tfae_have 2 → 1 := fun h => countMoment_ne_top_of_exists_toLp hρ.nonneg h
  tfae_have 2 → 3 := fun h => exists_isTraceClass_isStrongMonomialMul hρ.isSelfAdjoint h
  tfae_have 3 → 4 := fun h n m => by
    obtain ⟨T, hT, hs⟩ := h n m
    exact ⟨T, hT, hs.isWeakMonomialMul⟩
  tfae_have 4 → 5 := fun h n m ψ => by
    obtain ⟨T, -, hw⟩ := h n m
    exact ⟨T ψ, hw ψ⟩
  tfae_have 5 → 2 := fun h ψ => exists_toLp_eq_of_isWeakMonomialApply fun n m => h n m ψ
  tfae_finish

/-- **Theorem 4, (a) ⇔ (b)**: a density operator is a Schwartz ensemble iff it maps `L²(ℝᵈ)` into
the Schwartz space. -/
theorem isSchwartzDensity_iff_forall_exists_toLp {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsDensityOperator ρ) :
    IsSchwartzDensity ρ ↔ ∀ ψ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ ψ :=
  ⟨fun h => ((isSchwartzDensity_tfae hρ).out 1 2).1 h.2,
    fun h => ⟨hρ, ((isSchwartzDensity_tfae hρ).out 1 2).2 h⟩⟩

end SchwartzEnsembles
