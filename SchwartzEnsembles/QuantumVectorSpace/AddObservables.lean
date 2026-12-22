/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.FullGenerator

/-!
# More observables on the same quantum vector space

Let `V` be a quantum vector space with the defining observables `X`, and let `Y` be other symmetric
operators on `V`. If the `Y k` are continuous on `V`, and the `X i` are polynomials of the `Y k`,
then `V` with the defining observables `Y` is a quantum vector space too, with the same topology and
the same ensembles.

This is used to build a quantum vector space with many defining observables from the space of a
single one (`powerSpace`), by adding the observables that act on it continuously. No bound on their
number is needed, since `V` is already complete and second countable.

## Main results

* `continuous_of_forall_exists_norm_le`: an operator `T` is continuous on `V`, if every semi-norm of
  `T v` is bounded by a semi-norm of `v`;
* `topology_eq_of_continuous`: the topologies agree;
* `IsStateSpace.of_continuous`: `V` with the observables `Y` is a quantum vector space;
* `isEnsemble_iff_of_topology_eq`: equal topologies give the same ensembles;
* `IsFullGenerator.of_topology_eq`: and the same full generators.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι κ : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {Y : κ → Module.End ℂ V}

/-- An operator `T` is continuous on `V`, if for every `A ∈ 𝒜` there is a `B ∈ 𝒜` with
`‖A T v‖ ≤ ‖B v‖`. -/
theorem continuous_of_forall_exists_norm_le {T : Module.End ℂ V}
    (hT : ∀ A ∈ algebra X, ∃ B ∈ algebra X, ∀ v, ‖j (A (T v))‖ ≤ ‖j (B v)‖) :
    Continuous[topology (core j) X, topology (core j) X] T := by
  let := topology (core j) X
  have hp := withSeminorms (core j) X
  refine WithSeminorms.continuous_of_isBounded hp hp T fun A => ?_
  obtain ⟨B, hB, hb⟩ := hT A.1 A.2
  refine ⟨{⟨B, hB⟩}, 1, fun v => ?_⟩
  rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily_core_apply,
    seminormFamily_core_apply]
  exact hb v

/-- The defining observables, and all their polynomials, are continuous. -/
lemma continuous_of_mem_algebra {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    Continuous[topology (core j) X, topology (core j) X] A :=
  continuous_of_forall_exists_norm_le fun B hB => ⟨B * A, mul_mem hB hA, fun _ => le_rfl⟩

/-- The topology is finer if there are more observables. -/
lemma topology_le_of_mem_algebra (hX : ∀ i, X i ∈ algebra Y) :
    topology (core j) Y ≤ topology (core j) X := by
  have hle : algebra X ≤ algebra Y := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hX i)
  rw [topology_core_eq (X := X), topology_core_eq (X := Y)]
  let g : (algebra Y → H) → algebra X → H := fun F A => F ⟨A.1, hle A.2⟩
  have hg : Continuous g := continuous_pi fun A => continuous_apply _
  have h1 : ⇑(evalAlgebra j X) = g ∘ evalAlgebra j Y := rfl
  rw [h1, ← induced_compose]
  exact induced_mono (continuous_iff_le_induced.1 hg)

/-- **The topologies agree**, if the `X i` are polynomials of the `Y k`, and the `Y k` are
continuous in the topology that the `X i` define. -/
theorem topology_eq_of_continuous (hX : ∀ i, X i ∈ algebra Y)
    (hY : ∀ k, Continuous[topology (core j) X, topology (core j) X] (Y k)) :
    topology (core j) Y = topology (core j) X := by
  refine le_antisymm (topology_le_of_mem_algebra hX) ?_
  let := topology (core j) X
  have hp := withSeminorms (core j) X
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  have hj : Continuous j := by
    have h1 : Continuous (evalAlgebra j X) := by
      rw [continuous_iff_le_induced, ← topology_core_eq]
    exact (continuous_apply (1 : algebra X)).comp h1
  rw [topology_core_eq (X := Y)]
  refine continuous_iff_le_induced.1 (continuous_pi ?_)
  rintro ⟨A, hA⟩
  refine hj.comp ?_
  change Continuous A
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨k, rfl⟩ := hA
    exact hY k
  | algebraMap r =>
    have h2 : ⇑((algebraMap ℂ (Module.End ℂ V)) r) = fun x => r • x :=
      funext fun x => by rw [Module.algebraMap_end_apply]
    rw [h2]
    exact continuous_const_smul r
  | add A B _ _ hA hB => exact hA.add hB
  | mul A B _ _ hA hB => exact hA.comp hB

/-- A quantum vector space with other defining observables, that define the same topology. -/
theorem IsStateSpace.of_topology_eq (h : IsStateSpace j X)
    (hsymm : ∀ k v w, ⟪j (Y k v), j w⟫_ℂ = ⟪j v, j (Y k w)⟫_ℂ)
    (ht : topology (core j) Y = topology (core j) X) : IsStateSpace j Y where
  denseRange := h.denseRange
  inner_obs := hsymm
  completeSpace := by
    have h1 := h.completeSpace
    have h2 : uniformSpace (core j) Y = uniformSpace (core j) X := by
      let u := uniformSpace (core j) X
      have : IsUniformAddGroup V := by
        rw [show u = _ from uniformSpace_core_eq]
        exact .comap (evalAlgebra j _)
      exact uniformSpace_eq _ _ ht
    rwa [h2]
  secondCountableTopology := by
    rw [ht]
    exact h.secondCountableTopology

/-- **More observables on the same space.** Let `V` be a quantum vector space with the observables
`X`. Let the `Y k` be symmetric and continuous on `V`, such that the `X i` are polynomials of them.
Then `V` is a quantum vector space with the observables `Y`. -/
theorem IsStateSpace.of_continuous (h : IsStateSpace j X)
    (hsymm : ∀ k v w, ⟪j (Y k v), j w⟫_ℂ = ⟪j v, j (Y k w)⟫_ℂ) (hX : ∀ i, X i ∈ algebra Y)
    (hY : ∀ k, Continuous[topology (core j) X, topology (core j) X] (Y k)) : IsStateSpace j Y :=
  h.of_topology_eq hsymm (topology_eq_of_continuous hX hY)

/-- If the observables `Y` define a topology that is not finer than that of `X`, their polynomials
are bounded by polynomials of the `X i`. -/
theorem IsStateSpace.exists_norm_le_of_topology_eq (h : IsStateSpace j X)
    (ht : topology (core j) Y = topology (core j) X) {A : Module.End ℂ V} (hA : A ∈ algebra Y) :
    ∃ B ∈ algebra X, ∀ v, ‖j (A v)‖ ≤ ‖j (B v)‖ := by
  obtain ⟨B, hB, hb⟩ := h.exists_norm_bound (seminormFamily (core j) Y ⟨A, hA⟩) (by
    rw [← ht]
    let := topology (core j) Y
    exact (withSeminorms (core j) Y).continuous_seminorm _)
  exact ⟨B, hB, fun v => by simpa only [seminormFamily_core_apply] using hb v⟩

/-- **The ensembles depend only on the topology**, not on the choice of the defining observables. -/
theorem isEnsemble_iff_of_topology_eq [CompleteSpace H] (hX : IsStateSpace j X)
    (hY : IsStateSpace j Y) (ht : topology (core j) Y = topology (core j) X) {ρ : H →L[ℂ] H} :
    IsEnsemble j Y ρ ↔ IsEnsemble j X ρ := by
  constructor
  · refine fun hρ => ⟨hρ.1, fun A hA => ?_⟩
    obtain ⟨B, hB, hb⟩ := hY.exists_norm_le_of_topology_eq ht.symm hA
    exact ne_top_of_le_ne_top (hρ.2 B hB) (meanSq_mono hb ρ)
  · refine fun hρ => ⟨hρ.1, fun A hA => ?_⟩
    obtain ⟨B, hB, hb⟩ := hX.exists_norm_le_of_topology_eq ht hA
    exact ne_top_of_le_ne_top (hρ.2 B hB) (meanSq_mono hb ρ)

/-- A full generator remains one if the observables are replaced by others that define the same
topology, as long as it is a polynomial of them. -/
theorem IsFullGenerator.of_topology_eq [CompleteSpace H] {Δ : Module.End ℂ V}
    (hΔ : IsFullGenerator j X Δ) (hmem : Δ ∈ algebra Y)
    (ht : topology (core j) Y = topology (core j) X) : IsFullGenerator j Y Δ :=
  { hΔ with mem_algebra := hmem, powersGenerate := ht.trans hΔ.powersGenerate }

end QuantumEnsembles
