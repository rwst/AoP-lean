/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Momentum
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz
public import SchwartzEnsembles.QuantumVectorSpace.TopologyComparison
import SchwartzEnsembles.Entropy

/-!
# Three ensemble spaces: position and momentum, a Hilbert space, momentum alone

Example 7 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`).

* **Position and momentum.** The Schwartz space satisfies the entropy condition. The ensembles over
  it, with the topology of the averages, are an ensemble space.
* **A Hilbert space.** Every separable Hilbert space `H` with symmetric observables that are defined
  on all of `H` is a quantum vector space, and the observables are bounded. `D_S(H)` with `τ_VS` is
  the standard quantum ensemble space: the density operators of finite entropy with the topology
  `τ_S` of the trace distance and the entropy. In infinite dimension the entropy condition fails.
* **Momentum alone.** The entropy condition fails, because nothing limits the position. The
  ensembles of finite entropy are an ensemble space, but the entropy has to be added to the topology
  of the averages: it is not continuous for that topology.

## Main results

* `entropyCondition_schwartz`, `schwartzEnsembleSpace`: position and momentum;
* `isStateSpace_id`, `IsStateSpace.isHomeomorph_toDensity`, `not_entropyCondition_of_bounded`: a
  Hilbert space;
* `not_entropyCondition_momentum`, `momentumEnsembleSpace`, `not_isEmbedding_toEnsembles_momentum`:
  momentum alone.
-/

open Convexity Filter Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace SchwartzEnsembles TraceClass
open EnsembleSpace.Quantum (DensityOperator vnEntropy)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

/-! ### Position and momentum -/

section Schwartz

variable (n : ℕ) [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0)

omit [NeZero n] in
lemma nontrivial_L2 : Nontrivial (L2 (Fin n)) :=
  nontrivial_of_ne _ 0 ((SchwartzMap.hermitePiBasis (ι := Fin n)).orthonormal.ne_zero 0)

include hħ

/-- **The Schwartz space satisfies the entropy condition**, for the positions and momenta in `n ≥ 1`
dimensions. -/
theorem entropyCondition_schwartz : EntropyCondition (schwartzInclusion n) (obsN n ħ) :=
  (isStateSpace_schwartz n hħ).entropyCondition_iff.2 fun _ hρ =>
    ((isEnsemble_schwartz_iff n hħ).1 hρ).vonNeumannEntropy_ne_top

/-- **The Schwartz ensembles are an ensemble space**, with the topology of the averages. -/
@[implicit_reducible]
def schwartzEnsembleSpace :
    letI := (isStateSpace_schwartz n hħ).convexSpaceEnsembles
    EnsembleSpace (Ensembles (schwartzInclusion n) (obsN n ħ)) :=
  have := nontrivial_L2 n
  (isStateSpace_schwartz n hħ).ensembleSpaceEnsembles (entropyCondition_schwartz n hħ)

end Schwartz

/-! ### A Hilbert space -/

section Hilbert

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- **A separable Hilbert space is a quantum vector space**, for every family of symmetric operators
that are defined on all of it. -/
theorem isStateSpace_id [TopologicalSpace.SeparableSpace H] {X : ι → Module.End ℂ H}
    (hX : ∀ i, (X i).IsSymmetric) : IsStateSpace (LinearMap.id : H →ₗ[ℂ] H) X := by
  have hc : ∀ A ∈ algebra X, Continuous A := fun A hA => by
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨i, rfl⟩ := hA
      exact (hX i).continuous
    | algebraMap r => exact continuous_const_smul r
    | add A B _ _ hA hB => exact hA.add hB
    | mul A B _ _ hA hB => exact hA.comp hB
  have ht : topology (core (LinearMap.id : H →ₗ[ℂ] H)) X =
      (inferInstance : UniformSpace H).toTopologicalSpace := by
    refine le_antisymm (continuous_id_iff_le.1 (?_ : @Continuous H H (topology (core _) X) _ id)) ?_
    · exact IsStateSpace.continuous_inclusion (j := LinearMap.id) (X := X)
    rw [topology_core_eq]
    exact continuous_iff_le_induced.1 (continuous_pi fun A => hc A.1 A.2)
  refine ⟨Function.surjective_id.denseRange, hX, ?_, ?_⟩
  · rw [uniformSpace_eq _ X ht]
    infer_instance
  · rw [ht]
    exact UniformSpace.secondCountable_of_separable H

/-- **For bounded observables `D_S(V)` with `τ_VS` is the standard quantum ensemble space**, the
density operators of finite entropy with the topology `τ_S` of the trace distance and the entropy.
-/
theorem IsStateSpace.isHomeomorph_toDensity (h : IsStateSpace j X)
    (hX : ∀ i, ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖) : IsHomeomorph h.toDensity := by
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨isInducing_iff_nhds.2 fun ρ => ?_,
    h.toDensity_injective⟩, fun ρ => ⟨⟨ρ.1, isEnsemble_of_forall_bounded h.denseRange hX ρ.2.1,
      ρ.2.2⟩, rfl⟩⟩
  refine le_antisymm (h.continuous_toDensity.tendsto ρ).le_comap (tendsto_id'.1 ?_)
  obtain ⟨h1, h2⟩ := Quantum.tendsto_iff.1
    (tendsto_comap (f := h.toDensity) (x := 𝓝 (h.toDensity ρ)))
  refine h.tendsto_finiteEntropyEnsembles_iff.2 ⟨?_, h2⟩
  have h3 : Tendsto (fun τ => h.filterMap 1 (h.toDifference (h.toEnsembles τ)))
      (comap h.toDensity (𝓝 (h.toDensity ρ)))
        (𝓝 (h.filterMap 1 (h.toDifference (h.toEnsembles ρ)))) := by
    refine (tendsto_ofOperator_iff
      (f := fun τ => (h.filterMap 1 (h.toDifference (h.toEnsembles τ))).1)
      (fun τ => (h.filterMap 1 _).2) (h.filterMap 1 _).2).2 ?_
    simp only [filterMap_one_coe]
    exact h.tendsto_traceENorm_iff_mixingDistance.2 h1
  refine h.isEmbedding_toDifference.tendsto_nhds_iff.2 (h.tendsto_differenceSpace_iff.2 fun A => ?_)
  obtain ⟨C, hC, hAC⟩ := exists_bound_of_forall_bounded hX A.2
  rw [tendsto_iff_norm_sub_tendsto_zero] at h3 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun τ => ?_) (by simpa using h3.const_mul (C ^ 2))
  have := h.norm_filterMap_le A 1 hC hAC
    (h.toDifference (h.toEnsembles τ) - h.toDifference (h.toEnsembles ρ))
  rw [map_sub, map_sub] at this
  exact this

/-- **For bounded observables the entropy condition fails**, if the Hilbert space has infinite
dimension. -/
theorem not_entropyCondition_of_bounded (h : IsStateSpace j X) (hH : ¬ FiniteDimensional ℂ H)
    (hX : ∀ i, ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖) : ¬ EntropyCondition j X := fun hc => by
  obtain ⟨i, hi⟩ := exists_not_bounded_of_forall_entropy_ne_top h hH (h.entropyCondition_iff.1 hc)
  obtain ⟨C, hC⟩ := hX i
  obtain ⟨v, hv⟩ := hi C
  exact (hC v).not_gt hv

end Hilbert

/-! ### Momentum alone -/

section Momentum

variable {ħ : ℝ} (hħ : 0 < ħ)

include hħ in
/-- **The momentum alone does not satisfy the entropy condition**: nothing limits the position. -/
theorem not_entropyCondition_momentum :
    ¬ EntropyCondition (momentumSpace ħ) (momentumObs ħ) := fun hc => by
  obtain ⟨ρ, hρ, hS⟩ := exists_isEnsemble_momentum_entropy_eq_top hħ
  exact isStateSpace_momentum.entropyCondition_iff.1 hc ρ hρ hS

include hħ in
lemma nontrivial_L2R : Nontrivial L2R :=
  nontrivial_of_ne _ 0 ((orthonormal_packet (a := 0) hħ one_pos).ne_zero (0, 0))

/-- **The ensembles of finite entropy over the momentum space are an ensemble space**, with the
topology of the averages and the entropy. -/
@[implicit_reducible]
def momentumEnsembleSpace :
    EnsembleSpace (isStateSpace_momentum (ħ := ħ)).FiniteEntropyEnsembles :=
  have := nontrivial_L2R hħ
  inferInstance

include hħ in
/-- For the momentum alone, the topology of the averages does not determine the entropy: `τ_VS` is
not the topology `τ_V`. -/
theorem not_isEmbedding_toEnsembles_momentum :
    ¬ IsEmbedding (isStateSpace_momentum (ħ := ħ)).toEnsembles := fun he =>
  have := nontrivial_L2R hħ
  not_entropyCondition_momentum hħ (isStateSpace_momentum.isEmbedding_toEnsembles_iff.1 he)

end Momentum

end QuantumEnsembles
