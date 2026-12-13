/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.LocallyConvex.HellingerToeplitz
public import Mathlib.Topology.Baire.CompleteMetrizable
public import SchwartzEnsembles.QuantumVectorSpace.Ensemble

/-!
# Observables on a quantum vector space and their expectations

Section 3 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`), the
part before Theorem 5. An *observable on `V`* is a linear `A : V → H` with `⟨v, A w⟩ = ⟨A v, w⟩`. It
is automatically continuous, because `V` is a barrelled space, so `‖A v‖ ≤ ‖B v‖` for some `B ∈ 𝒜`.

For an ensemble `ρ` over `V` the operator `A ρ` is then defined on all of `H` and trace class, and
the expectation is defined here as `E[A | ρ] = tr (A ρ)`. For every decomposition
`ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` into states of `V` it is equal to the absolutely convergent sum
`∑ᵢ pᵢ ⟨vᵢ, A vᵢ⟩`.

## Main definitions

* `IsObservable j A`, `expectation j A ρ`.

## Main results

* `IsObservable.exists_norm_le`: `‖A v‖ ≤ ‖B v‖` for some `B ∈ 𝒜`;
* `IsStateSpace.hasSum_expectation`: the expectation in a decomposition;
* `IsStateSpace.norm_expectation_le`: **(1) of the note**, `|E[A | ρ]| ≤ M_B(ρ)^{1/2}`;
* `IsStateSpace.expectation_adjoint_mul`: `E[A† A | ρ] = M_A(ρ)`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Observables on `V`**: linear maps `A`, defined on all of `V`, with `⟨v, A w⟩ = ⟨A v, w⟩`. -/
def IsObservable (j A : V →ₗ[ℂ] H) : Prop := ∀ v w, ⟪j v, A w⟫_ℂ = ⟪A v, j w⟫_ℂ

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- A quantum vector space is barrelled. -/
theorem IsStateSpace.barrelledSpace (h : IsStateSpace j X) :
    letI := topology (core j) X; BarrelledSpace ℂ V := by
  let u := uniformSpace (core j) X
  have := (withSeminorms (core j) X).isTopologicalAddGroup
  have := (withSeminorms (core j) X).continuousSMul
  have : IsUniformAddGroup V := by
    rw [show u = _ from uniformSpace_core_eq]
    exact .comap (evalAlgebra j X)
  have := h.completeSpace
  have := h.secondCountableTopology
  have : (uniformity V).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let := UniformSpace.pseudoMetricSpace V
  exact BaireSpace.instBarrelledSpace

/-- **An observable on `V` is bounded by an element of the algebra**: `‖A v‖ ≤ ‖B v‖` with
`B ∈ 𝒜`. -/
theorem IsObservable.exists_norm_le {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) : ∃ B ∈ algebra X, ∀ v, ‖A v‖ ≤ ‖j (B v)‖ := by
  let := topology (core j) X
  have hp := withSeminorms (core j) X
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  have := h.barrelledSpace
  have hj : Continuous j := by
    have h1 := continuous_induced_dom (f := evalAlgebra j X) (t := inferInstance)
    rw [← topology_core_eq] at h1
    exact (continuous_apply (1 : algebra X)).comp h1
  have hc := LinearMap.continuous_of_inner_map_eq hj h.denseRange hA
  exact h.exists_norm_bound ((normSeminorm ℂ H).comp A) hc.norm

/-- `A† A` is an observable on `V`, for every `A ∈ 𝒜`. -/
theorem isObservable_adjoint_mul {A A' : Module.End ℂ V}
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) : IsObservable j (j ∘ₗ (A' * A)) :=
  fun v w => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← hadj,
      ← inner_conj_symm (j (A' (A v))), ← hadj, inner_conj_symm]

variable [CompleteSpace H] {ρ : H →L[ℂ] H} {p : κ → ℝ}

open Classical in
/-- **The expectation** `E[B | ρ] = tr (B ρ)`, if `B ρ` is defined on all of `H` and trace class. -/
def expectation (j B : V →ₗ[ℂ] H) (ρ : H →L[ℂ] H) : ℂ :=
  if h : ∃ (T : H →L[ℂ] H) (_ : IsTraceClass T), IsProduct j B ρ T then
    trace h.choose h.choose_spec.choose else 0

namespace IsStateSpace

variable {B : V →ₗ[ℂ] H} {A : Module.End ℂ V}

theorem trace_eq_expectation (h : IsStateSpace j X) (hA : A ∈ algebra X)
    (hB : ∀ v, ‖B v‖ ≤ ‖j (A v)‖) {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (hP : IsProduct j B ρ T) : trace T hT = expectation j B ρ := by
  have hex : ∃ (T : H →L[ℂ] H) (_ : IsTraceClass T), IsProduct j B ρ T := ⟨T, hT, hP⟩
  rw [expectation, dite_eq_left hex]
  exact TraceClass.trace_transport (hP.unique h hA hB hex.choose_spec.choose_spec) hT

/-- **The expectation in a decomposition.** If `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` is an ensemble over `V` with
`pᵢ ≥ 0` and `vᵢ ∈ V`, then `E[B | ρ] = ∑ᵢ pᵢ ⟨vᵢ, B vᵢ⟩`. -/
theorem hasSum_expectation (h : IsStateSpace j X) (hE : IsEnsemble j X ρ) (hA : A ∈ algebra X)
    (hB : ∀ v, ‖B v‖ ≤ ‖j (A v)‖) (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) :
    HasSum (fun i => (p i : ℂ) * ⟪j (v i), B (v i)⟫_ℂ) (expectation j B ρ) := by
  obtain ⟨T, hT, hP, -, hs⟩ := h.exists_isProduct hE.1 hp hdec hE.2 hA hB
  rwa [h.trace_eq_expectation hA hB hT hP] at hs

/-- **(1) of the note.** If `‖B v‖ ≤ ‖A v‖` with `A ∈ 𝒜`, then `|E[B | ρ]| ≤ M_A(ρ)^{1/2}` for every
ensemble `ρ` over `V`. -/
theorem norm_expectation_le (h : IsStateSpace j X) (hE : IsEnsemble j X ρ) (hA : A ∈ algebra X)
    (hB : ∀ v, ‖B v‖ ≤ ‖j (A v)‖) :
    ‖expectation j B ρ‖ ≤ √(meanSq j (j ∘ₗ A) ρ).toReal := by
  obtain ⟨T, hT, hP, hn⟩ := hE.exists_isProduct h hA hB
  rw [← h.trace_eq_expectation hA hB hT hP]
  exact (TraceClass.norm_trace_le hT).trans hn

/-- Every ensemble over `V` is a mixture of countably many orthonormal states of `V`. -/
theorem exists_decomposition (h : IsStateSpace j X) (hE : IsEnsemble j X ρ) :
    ∃ (κ : Type u) (_ : Countable κ) (p : κ → ℝ) (v : κ → V), Orthonormal ℂ (fun i => j (v i)) ∧
      (∀ i, 0 < p i) ∧ (∀ i, ρ (j (v i)) = (p i : ℂ) • j (v i)) ∧
        ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x) := by
  obtain ⟨κ, hκ, p, φ, hφ, hp, hev, hdec⟩ := hE.1.exists_spectral_decomposition
  choose v hv using fun i => h.exists_eq_of_meanSq_ne_top hE.2 (fun i => (hp i).le) hdec (hp i)
  obtain rfl : (fun i => j (v i)) = φ := funext hv
  exact ⟨κ, hκ, p, v, hφ, hp, hev, hdec⟩

/-- `E[A† A | ρ] = M_A(ρ)`. -/
theorem expectation_adjoint_mul (h : IsStateSpace j X) (hE : IsEnsemble j X ρ)
    {A' : Module.End ℂ V} (hA : A ∈ algebra X) (hA' : A' ∈ algebra X)
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) :
    expectation j (j ∘ₗ (A' * A)) ρ = ((meanSq j (j ∘ₗ A) ρ).toReal : ℂ) := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  have hs := h.hasSum_expectation hE (mul_mem hA' hA) (B := j ∘ₗ (A' * A)) (fun v => le_rfl)
    (fun i => (hp i).le) hdec
  have h0 : ∀ i, 0 ≤ p i * ‖j (A (v i))‖ ^ 2 := fun i => by have := (hp i).le; positivity
  have h1 : meanSq j (j ∘ₗ A) ρ = ∑' i, ENNReal.ofReal (p i * ‖j (A (v i))‖ ^ 2) := by
    rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hp i).le) hdec fun _ _ => rfl]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_mul (hp i).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum := (summable_iff_tsum_ofReal_ne_top h0).2 (h1 ▸ hE.2 A hA)
  rw [← hs.tsum_eq, h1, ← ENNReal.ofReal_tsum_of_nonneg h0 hsum,
    ENNReal.toReal_ofReal (tsum_nonneg h0), Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [LinearMap.comp_apply, mul_apply_eq_comp, ← hadj, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

end IsStateSpace

end QuantumEnsembles
