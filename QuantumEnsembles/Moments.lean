/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QuantumEnsembles.Spread

/-!
# The moments of a generator

Corollary 9 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`).

**Corollary 9.** Let `X ∈ 𝒜` be a generator: symmetric, with self-adjoint closure `X̄`. The
distribution of the values of `X̄` is a random variable all of whose moments are statistical
quantities.

As in the note, `∫ λ²ᵏ dμ_ψ = ‖Xᵏ ψ‖²` for `ψ ∈ V`, so `∫ λ²ᵏ dμ_ρ = M_{Xᵏ}(ρ) < ∞` on every
ensemble, and `λᵏ` is the outcome of a random variable with finite means, so Theorem 7 applies.

## Main definitions

* `spectralRV h T hT`: the distribution of the values of a self-adjoint `T` on the ensembles.

## Main results

* `IsRandomVariable.map`: the outcome `f(λ)` of a random variable is a random variable;
* `IsStateSpace.lintegral_pow_spectralRV`: `∫ λ²ᵏ dμ_ρ = M_{Xᵏ}(ρ)`;
* `IsStateSpace.moments_spectralRV`: **Corollary 9**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces PhyslibAlpha.ProbabilisticTheory
  MeasureTheory
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics (cayleyRealSpectralMeasure
  cayleyRealSpectralMeasure_eq_maximal)
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- The outcome `f(λ)` of a random variable is a random variable. -/
theorem IsRandomVariable.map {μ : Ensembles j X → Measure ℝ} (hμ : IsRandomVariable μ)
    {f : ℝ → ℝ} (hf : Measurable f) : IsRandomVariable fun ρ => (μ ρ).map f := by
  refine ⟨fun ρ => ?_, fun ρ σ τ t h0 h1 hτ => ?_⟩
  · have := hμ.isProbabilityMeasure ρ
    exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  · rw [hμ.map_mix ρ σ τ t h0 h1 hτ, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]
    all_goals exact hf.aemeasurable

/-- **The distribution of the values of a self-adjoint `T`** on the ensembles over `V`:
`μ_ρ = ∑ᵢ pᵢ ⟨ψᵢ, P(·) ψᵢ⟩` for the spectral measure `P` of `T` and `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`. -/
def spectralRV (h : IsStateSpace j X) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    Ensembles j X → Measure ℝ :=
  ensembleMeasure h (cayleyRealSpectralMeasure T hT).diagonalMeasure

section Spectral

variable (h : IsStateSpace j X) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)

lemma spectralRV_hyp :
    (∀ x B, MeasurableSet B → (cayleyRealSpectralMeasure T hT).diagonalMeasure x B =
      ENNReal.ofReal (⟪x, ContinuousLinearMapWOT.toCLM (cayleyRealSpectralMeasure T hT B) x⟫_ℂ).re)
      ∧ (∀ x B, 0 ≤ (⟪x, ContinuousLinearMapWOT.toCLM
        (cayleyRealSpectralMeasure T hT B) x⟫_ℂ).re) ∧
      ContinuousLinearMapWOT.toCLM (cayleyRealSpectralMeasure T hT Set.univ) = 1 :=
  ⟨fun x B hB => (cayleyRealSpectralMeasure T hT).diagonalMeasure_apply x B hB,
    fun x B => (cayleyRealSpectralMeasure T hT).re_inner_nonneg B x,
    by rw [(cayleyRealSpectralMeasure T hT).univ]; rfl⟩

include h in
theorem isRandomVariable_spectralRV : IsRandomVariable (spectralRV h T hT) :=
  isRandomVariable_ensembleMeasure (spectralRV_hyp T hT).1 (spectralRV_hyp T hT).2.1 h
    (spectralRV_hyp T hT).2.2

theorem spectralRV_eq_sum (ρ : Ensembles j X) {κ : Type*} {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {v : κ → V} (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) :
    spectralRV h T hT ρ = Measure.sum fun i =>
      ENNReal.ofReal (p i) • (cayleyRealSpectralMeasure T hT).diagonalMeasure (j (v i)) :=
  ensembleMeasure_eq_sum (spectralRV_hyp T hT).1 (spectralRV_hyp T hT).2.1 h ρ hp hdec

end Spectral

variable {Xg : Module.End ℂ V}

/-- `∫ λ²ᵏ dμ_ψ = ‖Xᵏ ψ‖²` for `ψ ∈ V`, if `X̄` is self-adjoint. -/
theorem IsStateSpace.lintegral_pow_diagonalMeasure (h : IsStateSpace j X)
    (hsym : ∀ v w, ⟪j (Xg v), j w⟫_ℂ = ⟪j v, j (Xg w)⟫_ℂ)
    (hsa : IsSelfAdjoint (closureOp j (j ∘ₗ Xg))) (k : ℕ) (v : V) :
    ∫⁻ x, ENNReal.ofReal (x ^ (2 * k))
        ∂(cayleyRealSpectralMeasure _ hsa).diagonalMeasure (j v) =
      ‖j ((Xg ^ k) v)‖ₑ ^ 2 := by
  have hB : ∀ v w, ⟪(j ∘ₗ Xg) v, j w⟫_ℂ = ⟪j v, (j ∘ₗ Xg) w⟫_ℂ := hsym
  have hmax := cayleyRealSpectralMeasure_eq_maximal _ hsa
  have hy : ∀ i, ∃ hi : j ((Xg ^ i) v) ∈ (maximalSpectralIntegral
      (cayleyRealSpectralMeasure _ hsa)).domain, maximalSpectralIntegral
        (cayleyRealSpectralMeasure _ hsa) ⟨j ((Xg ^ i) v), hi⟩ = j ((Xg ^ (i + 1)) v) := by
    intro i
    rw [hmax, pow_succ', mul_apply_eq_comp]
    exact exists_mem_closureOp h.denseRange hB ((Xg ^ i) v)
  have := ofReal_norm_sq_iterate (cayleyRealSpectralMeasure _ hsa) hy k
  rw [pow_zero, one_apply_eq_self] at this
  rw [← this, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `∫ λ²ᵏ dμ_ρ = M_{Xᵏ}(ρ)` for the distribution `μ` of the values of `X̄`. -/
theorem IsStateSpace.lintegral_pow_spectralRV (h : IsStateSpace j X) (hX : Xg ∈ algebra X)
    (hsym : ∀ v w, ⟪j (Xg v), j w⟫_ℂ = ⟪j v, j (Xg w)⟫_ℂ)
    (hsa : IsSelfAdjoint (closureOp j (j ∘ₗ Xg))) (k : ℕ) (ρ : Ensembles j X) :
    ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂spectralRV h _ hsa ρ = meanSq j (j ∘ₗ Xg ^ k) ρ.1 := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  rw [spectralRV_eq_sum h _ hsa ρ (fun i => (hp i).le) hdec, lintegral_sum_measure,
    h.meanSq_eq_tsum_of_mem (pow_mem hX k) (fun i => (hp i).le) hdec fun i _ => rfl]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, smul_eq_mul, h.lintegral_pow_diagonalMeasure hsym hsa]

/-- **Corollary 9.** If `X ∈ 𝒜` is symmetric with self-adjoint closure `X̄`, then the distribution
`μ` of the values of `X̄` is a random variable, and for every `k` the moment `ρ ↦ ∫ λᵏ dμ_ρ` is
defined on every ensemble and is a statistical quantity: it respects mixing and is continuous. -/
theorem IsStateSpace.moments_spectralRV (h : IsStateSpace j X) (hX : Xg ∈ algebra X)
    (hsym : ∀ v w, ⟪j (Xg v), j w⟫_ℂ = ⟪j v, j (Xg w)⟫_ℂ)
    (hsa : IsSelfAdjoint (closureOp j (j ∘ₗ Xg))) :
    IsRandomVariable (spectralRV h _ hsa) ∧ ∀ k : ℕ,
      (∀ ρ, Integrable (fun x => x ^ k) (spectralRV h _ hsa ρ)) ∧
        RespectsMixing (fun ρ => ∫ x, x ^ k ∂spectralRV h _ hsa ρ) ∧
          Continuous (fun ρ => ∫ x, x ^ k ∂spectralRV h _ hsa ρ) := by
  have hμ := isRandomVariable_spectralRV h _ hsa
  refine ⟨hμ, fun k => ?_⟩
  have hint : ∀ ρ, Integrable (fun x => x ^ k) (spectralRV h _ hsa ρ) := fun ρ => by
    have := hμ.isProbabilityMeasure ρ
    have h2 : Integrable (fun x : ℝ => x ^ (2 * k)) (spectralRV h _ hsa ρ) := by
      refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by rw [pow_mul]; positivity),
        h.lintegral_pow_spectralRV hX hsym hsa]
      exact lt_top_iff_ne_top.2 (ρ.2.meanSq_ne_top _ (pow_mem hX k))
    refine (h2.add (integrable_const 1)).mono' (measurable_id.pow_const k).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, pow_mul', pow_two (x ^ k)]
    nlinarith [abs_nonneg (x ^ k), abs_mul_abs_self (x ^ k)]
  refine ⟨hint, hμ.respectsMixing hint, ?_⟩
  have hm : Measurable fun x : ℝ => x ^ k := measurable_id.pow_const k
  have hc := h.continuous_mean (hμ.map hm) fun ρ => by
    exact (integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      hm.aemeasurable).2 (hint ρ)
  convert hc using 2 with ρ
  exact (integral_map (f := fun x : ℝ => x) hm.aemeasurable
    measurable_id.aestronglyMeasurable).symm

end QuantumEnsembles
