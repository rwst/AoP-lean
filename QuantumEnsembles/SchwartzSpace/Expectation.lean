/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QuantumEnsembles.SchwartzSpace.Characterization
public import QuantumEnsembles.SchwartzSpace.Observables

/-!
# Expectations of observables on Schwartz ensembles

An observable on the Schwartz space is an operator `A` defined on all Schwartz functions, with
values in `L²(ℝᵈ)` and `⟨φ, A ψ⟩ = ⟨A φ, ψ⟩`. Its expectation in an ensemble `ρ` is defined here as
`E[A | ρ] = ∑_α ⟨A h_α, ρ h_α⟩`, which makes sense for every bounded operator `ρ`. It is the number
that the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`) uses:

* `∑ᵢ pᵢ ⟨ψᵢ, A ψᵢ⟩` for a finite mixture `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` of Schwartz functions
  (`expectation_sum`), so this number does not depend on the decomposition;
* `tr (A ρ)` for a Schwartz ensemble (`IsObservable.exists_isSchwartzMul_trace_eq`), where `A ρ` is
  defined on all of `L²(ℝᵈ)` and trace class;
* `M_k(ρ)` for `A = N^k` (`expectation_countPow`).

The series is dominated by a convergent one whose terms depend on `ρ` only through a bound of one
moment (`IsObservable.exists_dominated`). This gives the bound of the expectation by a moment and,
by dominated convergence, the continuity used in the completion.

## Main definitions

* `IsObservable A`, `expectation A ρ`;
* `countPow ι k`: the observable `N^k`.
-/

open MeasureTheory QuantumMechanics SchwartzMap InnerProductSpace PhyslibAlpha.ProbabilisticTheory
open Filter Topology
open scoped ENNReal NNReal SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι]

/-- **Observables on the Schwartz space**: operators defined on all Schwartz functions, with
`⟨φ, A ψ⟩ = ⟨A φ, ψ⟩`. Continuity follows (`exists_observable_bounds`). -/
def IsObservable (A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι) : Prop :=
  ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ), ⟪f.toLp 2, A g⟫_ℂ = ⟪A f, g.toLp 2⟫_ℂ

/-- The expectation `E[A | ρ] = ∑_α ⟨A h_α, ρ h_α⟩` of an observable. -/
def expectation (A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι) (ρ : L2 ι →L[ℂ] L2 ι) : ℂ :=
  ∑' α, ⟪A (hermitePi α), ρ (hermitePiBasis α)⟫_ℂ

/-! ### Finite mixtures -/

/-- The series for a pure state converges to `⟨ψ, A ψ⟩`. -/
lemma IsObservable.hasSum_proj {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι} (hA : IsObservable A)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    HasSum (fun α => ⟪A (hermitePi α), Wigner.proj (f.toLp 2) (hermitePiBasis α)⟫_ℂ)
      ⟪f.toLp 2, A f⟫_ℂ := by
  refine (hermitePiBasis.hasSum_inner_mul_inner (f.toLp 2) (A f)).congr_fun fun α => ?_
  rw [Wigner.proj, rankOne_apply, inner_smul_right, ← hA, toLp_hermitePi]

/-- **The expectation in a finite mixture** `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` of Schwartz functions is
`∑ᵢ pᵢ ⟨ψᵢ, A ψᵢ⟩`. -/
theorem IsObservable.expectation_sum {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : IsObservable A) {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    expectation A (∑ i ∈ s, (p i : ℂ) • Wigner.proj ((f i).toLp 2)) =
      ∑ i ∈ s, (p i : ℂ) * ⟪(f i).toLp 2, A (f i)⟫_ℂ := by
  refine HasSum.tsum_eq ((hasSum_sum fun i _ => (hA.hasSum_proj (f i)).mul_left (p i : ℂ)).congr_fun
    fun α => ?_)
  rw [_root_.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply, inner_smul_right]

/-! ### The powers of the count operator -/

section CountPow

variable [DecidableEq ι]

variable (ι) in
/-- The observable `N^k`. -/
def countPow (k : ℕ) : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι :=
  ((toLpCLM ℂ ℂ 2 volume).comp (oscillatorCLM ^ k)).toLinearMap

lemma countPow_apply (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    countPow ι k f = ((oscillatorCLM ^ k) f).toLp 2 := rfl

lemma inner_hermitePiBasis_countPow (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (α : ι → ℕ) :
    ⟪hermitePiBasis α, countPow ι k f⟫_ℂ =
      (oscillatorEigenvalue ι α : ℂ) ^ k * ⟪hermitePiBasis α, f.toLp 2⟫_ℂ := by
  rw [countPow_apply, ← hermiteCoeff_apply, hermiteCoeff_oscillatorCLM_pow, hermiteCoeff_apply]

/-- `N^k` is an observable on the Schwartz space. -/
theorem isObservable_countPow (k : ℕ) : IsObservable (countPow ι k) := fun f g => by
  refine (hermitePiBasis.hasSum_inner_mul_inner (f.toLp 2) (countPow ι k g)).unique
    ((hermitePiBasis.hasSum_inner_mul_inner (countPow ι k f) (g.toLp 2)).congr_fun fun α => ?_)
  rw [inner_hermitePiBasis_countPow, ← inner_conj_symm (countPow ι k f) (hermitePiBasis α),
    inner_hermitePiBasis_countPow, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- **The expectation of `N^k` is the moment** `M_k(ρ)`, if this is finite. -/
theorem expectation_countPow {ρ : L2 ι →L[ℂ] L2 ι} (hρ : 0 ≤ ρ) {k : ℕ} (h : countMoment k ρ ≠ ⊤) :
    expectation (countPow ι k) ρ = ((countMoment k ρ).toReal : ℂ) := by
  have h0 : ∀ α, 0 ≤ oscillatorEigenvalue ι α ^ k *
      (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re := fun α =>
    mul_nonneg (pow_nonneg (oscillatorEigenvalue_nonneg α) k)
      (ContinuousLinearMap.re_inner_apply_nonneg hρ _)
  have h1 : countMoment k ρ = ∑' α, ENNReal.ofReal (oscillatorEigenvalue ι α ^ k *
      (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re) :=
    tsum_congr fun α => (ENNReal.ofReal_mul (pow_nonneg (oscillatorEigenvalue_nonneg α) k)).symm
  have hs := (summable_iff_tsum_ofReal_ne_top h0).2 (h1 ▸ h)
  rw [h1, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.toReal_ofReal (tsum_nonneg h0),
    Complex.ofReal_tsum]
  refine tsum_congr fun α => ?_
  rw [countPow_apply, toLp_oscillatorCLM_pow_hermitePi, inner_smul_left, map_pow,
    Complex.conj_ofReal, Complex.ofReal_mul, ofReal_re_inner_apply hρ, Complex.ofReal_pow]

end CountPow

/-! ### The dominating series -/

/-- `‖ρ x‖² ≤ ‖ρ‖ ⟨x, ρ x⟩` for a positive operator. -/
lemma norm_apply_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (x : E) :
    ‖ρ x‖ ^ 2 ≤ ‖ρ‖ * (⟪x, ρ x⟫_ℂ).re := by
  have h0 := ContinuousLinearMap.re_inner_apply_nonneg hρ x
  rcases eq_or_ne (ρ x) 0 with h | h
  · rw [h, norm_zero, zero_pow two_ne_zero]
    simp
  have hpos : 0 < ‖ρ x‖ ^ 2 := by positivity
  have h1 := norm_inner_apply_sq_le hρ (ρ x) x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  have h2 : (⟪ρ x, ρ (ρ x)⟫_ℂ).re ≤ ‖ρ‖ * ‖ρ x‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖ρ x‖ * ‖ρ (ρ x)‖ ≤ ‖ρ x‖ * (‖ρ‖ * ‖ρ x‖) := by gcongr; exact ρ.le_opNorm _
      _ = ‖ρ‖ * ‖ρ x‖ ^ 2 := by ring
  refine le_of_mul_le_mul_left ?_ hpos
  calc ‖ρ x‖ ^ 2 * ‖ρ x‖ ^ 2 = (‖ρ x‖ ^ 2) ^ 2 := by ring
    _ ≤ (⟪ρ x, ρ (ρ x)⟫_ℂ).re * (⟪x, ρ x⟫_ℂ).re := h1
    _ ≤ ‖ρ‖ * ‖ρ x‖ ^ 2 * (⟪x, ρ x⟫_ℂ).re := by gcongr
    _ = _ := by ring

variable [Nonempty ι] [DecidableEq ι]

/-- **The dominating series.** For an observable `A` there are a `k` and a summable `g ≥ 0` such
that `|⟨A h_α, ρ h_α⟩| ≤ √D g_α` for every density operator `ρ` with `M_k(ρ) ≤ D`. -/
theorem IsObservable.exists_dominated {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : IsObservable A) : ∃ (k : ℕ) (g : (ι → ℕ) → ℝ), Summable g ∧ (∀ α, 0 ≤ g α) ∧
      ∀ (ρ : L2 ι →L[ℂ] L2 ι) (D : ℝ≥0), IsDensityOperator ρ → countMoment k ρ ≤ D →
        ∀ α, ‖⟪A (hermitePi α), ρ (hermitePiBasis α)⟫_ℂ‖ ≤ √D * g α := by
  obtain ⟨j, C, hC, h⟩ := exists_norm_le_oscillatorSeminorm A (continuous_of_inner_map_eq A hA)
  set n := 2 * Fintype.card ι
  have hν := fun α => oscillatorEigenvalue_pos (ι := ι) α
  refine ⟨2 * (n + j), fun α => C * (oscillatorEigenvalue ι α ^ n)⁻¹, ?_, fun α => ?_,
    fun ρ D hρ hD α => ?_⟩
  · refine (summable_of_eigenvalue_pow_mul_le (fun α => ?_) (C := 1) fun α => ?_).mul_left C
    · have := hν α; positivity
    · exact (mul_inv_cancel₀ (pow_pos (hν α) _).ne').le
  · have := hν α; positivity
  set ν := oscillatorEigenvalue ι α
  have hν0 : 0 < ν := hν α
  have h1 : ‖A (hermitePi α)‖ ≤ C * ν ^ j := (h _).trans_eq (by rw [oscillatorSeminorm_hermitePi])
  have h2 : ν ^ (n + j) * ‖ρ (hermitePiBasis α)‖ ≤ √D := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := eigenvalue_pow_mul_re_inner_le (ne_top_of_le_ne_top ENNReal.coe_ne_top hD) α
    have h4 : (countMoment (2 * (n + j)) ρ).toReal ≤ D := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hD
    have h5 : ‖ρ (hermitePiBasis α)‖ ^ 2 ≤ (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re :=
      (norm_apply_sq_le hρ.nonneg _).trans (mul_le_of_le_one_left
        (ContinuousLinearMap.re_inner_apply_nonneg hρ.nonneg _) hρ.norm_le_one)
    rw [mul_pow, ← pow_mul']
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (h3.trans h4)
  calc ‖⟪A (hermitePi α), ρ (hermitePiBasis α)⟫_ℂ‖
      ≤ C * ν ^ j * ‖ρ (hermitePiBasis α)‖ := (norm_inner_le_norm _ _).trans (by gcongr)
    _ = C * (ν ^ n)⁻¹ * (ν ^ (n + j) * ‖ρ (hermitePiBasis α)‖) := by
        rw [pow_add]
        field_simp
    _ ≤ C * (ν ^ n)⁻¹ * √D := by gcongr
    _ = √D * (C * (ν ^ n)⁻¹) := mul_comm _ _

/-- **The expectation is bounded by a moment**, for every Schwartz ensemble:
`|E[A | ρ]| ≤ C √M_k(ρ)`, where `C` and `k` depend only on the observable. -/
theorem IsObservable.exists_norm_expectation_le {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : IsObservable A) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ρ : L2 ι →L[ℂ] L2 ι) (D : ℝ≥0),
      IsDensityOperator ρ → countMoment k ρ ≤ D → ‖expectation A ρ‖ ≤ C * √D := by
  obtain ⟨k, g, hg, hg0, h⟩ := hA.exists_dominated
  refine ⟨k, ∑' α, g α, tsum_nonneg hg0, fun ρ D hρ hD => ?_⟩
  rw [mul_comm, ← tsum_mul_left]
  exact tsum_of_norm_bounded (hg.mul_left _).hasSum (h ρ D hρ hD)

/-- **The expectation is the trace of `A ρ`** for every Schwartz ensemble `ρ`: the operator `A ρ` is
defined on all of `L²(ℝᵈ)`, it is trace class, and `tr (A ρ) = E[A | ρ]`. -/
theorem IsObservable.exists_isSchwartzMul_trace_eq {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : IsObservable A) {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSchwartzDensity ρ) :
    ∃ (T : L2 ι →L[ℂ] L2 ι) (hT : IsTraceClass T),
      IsSchwartzMul A ρ T ∧ trace T hT = expectation A ρ := by
  obtain ⟨T, hT, h⟩ := exists_isTraceClass_isSchwartzMul (continuous_of_inner_map_eq A hA) hA
    hρ.1.isSelfAdjoint ((isSchwartzDensity_iff_forall_exists_toLp hρ.1).1 hρ)
  refine ⟨T, hT, h, ?_⟩
  rw [trace_eq_tsum_inner hT hermitePiBasis]
  refine tsum_congr fun α => ?_
  obtain ⟨f, hf, hTf⟩ := h (hermitePiBasis α)
  rw [← hTf, ← hf, ← toLp_hermitePi, hA]

end SchwartzEnsembles
