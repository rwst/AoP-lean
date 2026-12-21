/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.DifferenceSpace

/-!
# Integrals of the ensembles over a quantum vector space

Proposition 14 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). A probability measure `μ` on the Borel sets of the ensembles
`D(V)` over a quantum vector space `V` describes a preparation that selects an ensemble at random
and prepares it.

**Proposition 14.** Let `ρ̄ = ∫ ρ dμ`, as an integral of trace class operators. Then
`M_A(ρ̄) = ∫ M_A dμ`, and `ρ̄ ∈ D(V)` if and only if `∫ M_A dμ < ∞` for every `A ∈ 𝒜`. Ensembles
that converge to `ρ̄` in trace norm converge to it in `τ_V` if and only if each `M_A` stays bounded
along them.

**The proof.** `ρ ↦ ρ` is continuous and bounded from `D(V)` to the trace class, and `D(V)` has a
countable base, so the integral exists. `M_A` is the increasing limit of the functions
`tr(Cₙ ρ Cₙ†)` with bounded `Cₙ`, for which integral and trace can be exchanged. Monotone
convergence gives the formula.

## Main definitions

* `IsStateSpace.barycenter μ`: the operator `ρ̄ = ∫ ρ dμ`, in the trace class.

## Main results

* `IsStateSpace.isDensityOperator_barycenter`: `ρ̄` is a density operator;
* `IsStateSpace.meanSq_barycenter`, `IsStateSpace.isEnsemble_barycenter_iff`,
  `IsStateSpace.tendsto_barycenter_iff`: **Proposition 14**.
-/

open Filter MeasureTheory Topology QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- An ensemble as an element of the trace class. -/
def Ensembles.toTraceClass (ρ : Ensembles j X) : TraceClass H := ofOperator ρ.1 ρ.isTraceClass

lemma Ensembles.toTraceClass_coe (ρ : Ensembles j X) : ρ.toTraceClass.1 = ρ.1 := rfl

lemma Ensembles.norm_toTraceClass (ρ : Ensembles j X) : ‖ρ.toTraceClass‖ = 1 :=
  ρ.2.1.traceNorm_eq_one

lemma Ensembles.continuous_toTraceClass :
    Continuous (Ensembles.toTraceClass : Ensembles j X → TraceClass H) :=
  continuous_iff_continuousAt.2 fun ρ => (tendsto_ofOperator_iff (fun σ => σ.isTraceClass)
    ρ.isTraceClass).2 (Ensembles.tendsto_iff.1 tendsto_id).1

/-- `tr(C† C T) = tr(C T C†)` for `T ≥ 0` in the trace class. -/
lemma re_tracePairing_star_mul_self (C : H →L[ℂ] H) {T : TraceClass H} (hT : 0 ≤ T.1) :
    (tracePairing (star C * C) T).re = (posTrace (C * T.1 * star C)).toReal := by
  have h0 : 0 ≤ C * T.1 * star C := star_right_conjugate_nonneg hT C
  have hc : IsTraceClass (C * T.1 * star C) := isTraceClass_mul_mul T.2
  have h1 := trace_mul_cycle (A := star C) (T := C * T.1) (isTraceClass_mul_left C T.2)
  have h2 : tracePairing (star C * C) T = trace (C * T.1 * star C) hc := by
    rw [tracePairing_apply, ← h1]
    congr 1
  rw [h2, trace_eq_posTrace h0 hc, Complex.ofReal_re]

/-- `tr(C T C†)` for `T ≥ 0` in the trace class is a bounded linear functional of `T`. -/
lemma posTrace_conj_eq_ofReal (C : H →L[ℂ] H) {T : TraceClass H} (hT : 0 ≤ T.1) :
    posTrace (C * T.1 * star C) = ENNReal.ofReal (tracePairing (star C * C) T).re := by
  rw [re_tracePairing_star_mul_self C hT, ENNReal.ofReal_toReal
    (posTrace_ne_top (star_right_conjugate_nonneg hT C) (isTraceClass_mul_mul T.2))]

namespace IsStateSpace

/-- **The integral `ρ̄ = ∫ ρ dμ`** of trace class operators. -/
def barycenter [MeasurableSpace (Ensembles j X)] (μ : Measure (Ensembles j X)) : TraceClass H :=
  ∫ ρ, ρ.toTraceClass ∂μ

variable (h : IsStateSpace j X)
include h

/-- `M_A` on density operators is the increasing limit of `tr(Cₙ ρ Cₙ†)` with bounded `Cₙ`. -/
lemma exists_seq_meanSq_eq_iSup {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C : ℕ → H →L[ℂ] H, ∀ ρ, IsDensityOperator ρ →
      Monotone (fun n => posTrace (C n * ρ * star (C n))) ∧
        meanSq j (j ∘ₗ A) ρ = ⨆ n, posTrace (C n * ρ * star (C n)) := by
  obtain ⟨A', hA'⟩ := h.exists_formal_adjoint hA
  refine ⟨fun n => (closureOp j (j ∘ₗ A)).approx (scale n), fun ρ hρ => ?_⟩
  obtain ⟨κ, _, p, ψ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  exact ⟨monotone_posTrace_approx h.denseRange hA' (fun k => (hp k).le) hdec,
    (meanSq_eq_tsum h.denseRange hA' (fun k => (hp k).le) hdec).trans
      (iSup_posTrace_approx h.denseRange hA' (fun k => (hp k).le) hdec).symm⟩

variable [MeasurableSpace (Ensembles j X)] [BorelSpace (Ensembles j X)]
  (μ : Measure (Ensembles j X)) [IsProbabilityMeasure μ]

/-- The integral exists. -/
lemma integrable_toTraceClass :
    Integrable (Ensembles.toTraceClass : Ensembles j X → TraceClass H) μ := by
  have := h.secondCountableTopology_ensembles
  exact Integrable.of_bound Ensembles.continuous_toTraceClass.aestronglyMeasurable 1
    (.of_forall fun ρ => ρ.norm_toTraceClass.le)

/-- `ρ̄` is a density operator. -/
theorem isDensityOperator_barycenter : IsDensityOperator (barycenter μ).1 := by
  let s : Set (TraceClass H) := {T | IsDensityOperator T.1}
  have hconv : Convex ℝ s := fun S hS T hT a b ha hb hab => by
    obtain rfl : b = 1 - a := by linarith
    have h1 := IsDensityOperator.smul_add_smul hS hT ha (sub_nonneg.1 hb)
    rw [Complex.coe_smul, Complex.coe_smul] at h1
    exact h1
  have hclosed : IsClosed s := isClosed_iff_clusterPt.2 fun T hT => by
    have : (𝓝 T ⊓ 𝓟 s).NeBot := hT
    refine isDensityOperator_of_tendsto_traceENorm (l := 𝓝 T ⊓ 𝓟 s) (f := fun S => S.1)
      (mem_inf_of_right (mem_principal_self s)) ?_
    exact (tendsto_ofOperator_iff (fun S : TraceClass H => S.2) T.2).1
      (tendsto_id.mono_left inf_le_left)
  exact hconv.integral_mem hclosed (.of_forall fun ρ => ρ.2.1) (h.integrable_toTraceClass μ)

/-- **Proposition 14**: `M_A(ρ̄) = ∫ M_A dμ`, in `[0, ∞]`. -/
theorem meanSq_barycenter {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    meanSq j (j ∘ₗ A) (barycenter μ).1 = ∫⁻ ρ, meanSq j (j ∘ₗ A) ρ.1 ∂μ := by
  obtain ⟨C, hC⟩ := h.exists_seq_meanSq_eq_iSup hA
  have hb := h.isDensityOperator_barycenter μ
  -- the functions `tr(Cₙ ρ Cₙ†)` of `ρ` are bounded linear functionals `φₙ` of the operator
  let φ : ℕ → TraceClass H →L[ℝ] ℝ := fun n =>
    Complex.reCLM ∘L (tracePairing (star (C n) * C n)).restrictScalars ℝ
  have hφ : ∀ n (T : TraceClass H), 0 ≤ T.1 →
      posTrace (C n * T.1 * star (C n)) = ENNReal.ofReal (φ n T) := fun n T hT =>
    posTrace_conj_eq_ofReal (C n) hT
  have hφ0 : ∀ n (ρ : Ensembles j X), 0 ≤ φ n ρ.toTraceClass := fun n ρ => by
    change 0 ≤ (tracePairing (star (C n) * C n) ρ.toTraceClass).re
    rw [re_tracePairing_star_mul_self (C n) (T := ρ.toTraceClass) ρ.2.1.nonneg]
    exact ENNReal.toReal_nonneg
  have hcont : ∀ n, Continuous fun ρ : Ensembles j X => φ n ρ.toTraceClass := fun n =>
    (φ n).continuous.comp Ensembles.continuous_toTraceClass
  have key : ∀ n, posTrace (C n * (barycenter μ).1 * star (C n)) =
      ∫⁻ ρ : Ensembles j X, posTrace (C n * ρ.1 * star (C n)) ∂μ := fun n => by
    have h1 : φ n (barycenter μ) = ∫ ρ : Ensembles j X, φ n ρ.toTraceClass ∂μ :=
      ((φ n).integral_comp_comm (h.integrable_toTraceClass μ)).symm
    rw [hφ n _ hb.nonneg, h1, ofReal_integral_eq_lintegral_ofReal
      ((φ n).integrable_comp (h.integrable_toTraceClass μ)) (.of_forall fun ρ => hφ0 n ρ)]
    exact lintegral_congr fun ρ => (hφ n ρ.toTraceClass ρ.2.1.nonneg).symm
  have hmeas : ∀ n, Measurable fun ρ : Ensembles j X => posTrace (C n * ρ.1 * star (C n)) :=
    fun n => by
      have h1 : (fun ρ : Ensembles j X => posTrace (C n * ρ.1 * star (C n))) =
          fun ρ => ENNReal.ofReal (φ n ρ.toTraceClass) :=
        funext fun ρ => hφ n ρ.toTraceClass ρ.2.1.nonneg
      rw [h1]
      exact (ENNReal.continuous_ofReal.comp (hcont n)).measurable
  rw [(hC _ hb).2]
  simp only [key]
  rw [← lintegral_iSup hmeas fun m n hmn ρ => (hC ρ.1 ρ.2.1).1 hmn]
  exact lintegral_congr fun ρ => ((hC ρ.1 ρ.2.1).2).symm

/-- **Proposition 14**: `ρ̄` is an ensemble over `V` if and only if `∫ M_A dμ < ∞` for every
`A ∈ 𝒜`. -/
theorem isEnsemble_barycenter_iff : IsEnsemble j X (barycenter μ).1 ↔
    ∀ A ∈ algebra X, ∫⁻ ρ, meanSq j (j ∘ₗ A) ρ.1 ∂μ ≠ ⊤ :=
  ⟨fun hE A hA => h.meanSq_barycenter μ hA ▸ hE.2 A hA, fun hM =>
    ⟨h.isDensityOperator_barycenter μ, fun A hA => (h.meanSq_barycenter μ hA).trans_ne (hM A hA)⟩⟩

/-- **Proposition 14**, approximations. Let the ensembles `uₙ`, for example mixtures that
approximate the integral, converge to `ρ̄` in trace norm. Then `ρ̄ ∈ D(V)` and `uₙ → ρ̄` in `τ_V` if
and only if every `M_A`, `A ∈ 𝒜`, is bounded on the `uₙ`. -/
theorem tendsto_barycenter_iff {u : ℕ → Ensembles j X}
    (hu : Tendsto (fun n => (u n).toTraceClass) atTop (𝓝 (barycenter μ))) :
    (∃ ρ : Ensembles j X, ρ.1 = (barycenter μ).1 ∧ Tendsto u atTop (𝓝 ρ)) ↔
      ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ n, meanSq j (j ∘ₗ A) (u n).1 ≤ D := by
  have hu' : Tendsto (fun n => traceENorm ((u n).1 - (barycenter μ).1)) atTop (𝓝 0) :=
    (tendsto_ofOperator_iff (fun n => (u n).isTraceClass) (barycenter μ).2).1 hu
  constructor
  · rintro ⟨ρ, -, hρ⟩
    exact (h.tendsto_iff_bounded.1 hρ).2
  · intro hM
    refine ⟨⟨(barycenter μ).1, h.isDensityOperator_barycenter μ, fun A hA => ?_⟩, rfl,
      h.tendsto_iff_bounded.2 ⟨hu', hM⟩⟩
    obtain ⟨D, hD⟩ := hM A hA
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (meanSq_le_of_tendsto hu' (.of_forall hD))

end IsStateSpace

end QuantumEnsembles
