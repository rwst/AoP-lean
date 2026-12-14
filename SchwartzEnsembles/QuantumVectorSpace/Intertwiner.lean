/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Growth

/-!
# Maps between quantum vector spaces with the same observables

Let `V` and `V'` be spaces of states in the same Hilbert space `H`, with defining observables `X i`
and `X' i`, and let `L : V → V'` be a linear map that does not change the state in `H` and that
intertwines the observables: `L (X i v) = X' i (L v)`. This is the situation of Proposition 14 of
the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`), where `V'` is the
space of all smooth vectors.

The semi-norms of `V` are then those of `V'`, so the range of `L` is closed. If `L` is onto, then
`V` and `V'` are the same quantum vector space: corresponding elements of the algebras have the same
closures in `H`, and the ensembles are the same.

## Main results

* `topology_eq_induced`: the topology of `V` is induced by the one of `V'`;
* `isClosed_range_of_intertwines`: the range of `L` is closed;
* `closureOp_eq_of_intertwines`, `powersGenerate_of_intertwines`,
  `isEnsemble_iff_of_intertwines`: the transfer, if `L` is onto.
-/

open QuantumVectorSpaces Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V V' H ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {j' : V' →ₗ[ℂ] H}
  {X : ι → Module.End ℂ V} {X' : ι → Module.End ℂ V'} {L : V →ₗ[ℂ] V'}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- Corresponding elements of the two algebras: the same polynomial in the observables. -/
lemma exists_intertwined (hX : ∀ i v, L (X i v) = X' i (L v)) {A : Module.End ℂ V}
    (hA : A ∈ algebra X) : ∃ A' ∈ algebra X', ∀ v, L (A v) = A' (L v) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨X' i, Algebra.subset_adjoin ⟨i, rfl⟩, hX i⟩
  | algebraMap r =>
    exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ _, fun v => by
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' + B', add_mem hA' hB', fun v => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h, h']
  | mul A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' * B', mul_mem hA' hB', fun v => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, h']

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- Every element of the algebra of `V'` corresponds to one of the algebra of `V`. -/
lemma exists_intertwined' (hX : ∀ i v, L (X i v) = X' i (L v)) {A' : Module.End ℂ V'}
    (hA : A' ∈ algebra X') : ∃ A ∈ algebra X, ∀ v, L (A v) = A' (L v) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩, hX i⟩
  | algebraMap r =>
    exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ _, fun v => by
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' + B', add_mem hA' hB', fun v => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h, h']
  | mul A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' * B', mul_mem hA' hB', fun v => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, h']

variable (hj : ∀ v, j' (L v) = j v) (hX : ∀ i v, L (X i v) = X' i (L v))

include hj hX

/-- The uniform structure of `V` is induced by the one of `V'`. -/
lemma uniformSpace_eq_comap :
    uniformSpace (core j) X = (uniformSpace (core j') X').comap L := by
  rw [uniformSpace_core_eq, uniformSpace_core_eq, ← UniformSpace.comap_comap,
    Pi.uniformSpace_eq, Pi.uniformSpace_eq, UniformSpace.comap_iInf, UniformSpace.comap_iInf]
  refine le_antisymm (le_iInf fun A => ?_) (le_iInf fun A => ?_)
  · obtain ⟨A', hA', h⟩ := exists_intertwined' hX A.2
    refine (iInf_le _ ⟨A', hA'⟩).trans_eq ?_
    rw [← UniformSpace.comap_comap, ← UniformSpace.comap_comap]
    congr 1
    exact funext fun v => ((congrArg j' (h v)).symm.trans (hj _)).symm
  · obtain ⟨A', hA', h⟩ := exists_intertwined hX A.2
    refine (iInf_le _ ⟨A', hA'⟩).trans_eq ?_
    rw [← UniformSpace.comap_comap, ← UniformSpace.comap_comap]
    congr 1
    exact funext fun v => (congrArg j' (h v)).symm.trans (hj _)

/-- **The topology of `V` is induced by the one of `V'`.** -/
theorem topology_eq_induced :
    topology (core j) X = (topology (core j') X').induced L :=
  congrArg (fun u : UniformSpace V => u.toTopologicalSpace) (uniformSpace_eq_comap hj hX)

/-- **The range of `L` is closed**, because `V` is complete for the semi-norms of `V'`. -/
theorem isClosed_range_of_intertwines (h : IsStateSpace j X)
    (hT : @T2Space V' (topology (core j') X')) :
    @IsClosed V' (topology (core j') X') (LinearMap.range L : Set V') := by
  let u := uniformSpace (core j) X
  let u' := uniformSpace (core j') X'
  have hi : IsUniformInducing L := ⟨by
    rw [show u = u'.comap L from uniformSpace_eq_comap hj hX]
    rfl⟩
  have hc : CompleteSpace V := h.completeSpace
  have hT' : T2Space V' := hT
  have h1 : IsComplete (Set.range L) := hi.isComplete_range
  rw [LinearMap.coe_range]
  exact h1.isClosed

variable (hL : Function.Surjective L)

include hL

omit hX in
/-- If `L` is onto, corresponding operators have the same closure in `H`. -/
theorem closureOp_eq_of_intertwines {B : Module.End ℂ V} {B' : Module.End ℂ V'}
    (hB : ∀ v, L (B v) = B' (L v)) : closureOp j (j ∘ₗ B) = closureOp j' (j' ∘ₗ B') := by
  have h : LinearMap.range (j.prod (j ∘ₗ B)) = LinearMap.range (j'.prod (j' ∘ₗ B')) := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨L v, Prod.ext (hj v) (by
        change j' (B' (L v)) = j (B v)
        rw [← hB, hj])⟩
    · rintro ⟨v', rfl⟩
      obtain ⟨v, rfl⟩ := hL v'
      exact ⟨v, Prod.ext (hj v).symm (by
        change j (B v) = j' (B' (L v))
        rw [← hB, hj])⟩
  unfold closureOp
  rw [h]

omit hL in
/-- If the powers of `N'` generate the topology of `V'`, then those of the corresponding `N`
generate the topology of `V`. -/
theorem powersGenerate_of_intertwines {N : Module.End ℂ V} {N' : Module.End ℂ V'}
    (hN : ∀ v, L (N v) = N' (L v)) (h : PowersGenerate j' X' N') : PowersGenerate j X N := by
  rw [PowersGenerate, topology_eq_induced hj hX, show topology (core j') X' = _ from h]
  exact (topology_eq_induced (X := fun _ : Unit => N) (X' := fun _ : Unit => N') hj
    fun _ => hN).symm

/-- If `L` is onto, then `V` and `V'` have the same ensembles. -/
theorem isEnsemble_iff_of_intertwines [CompleteSpace H] {ρ : H →L[ℂ] H} :
    IsEnsemble j X ρ ↔ IsEnsemble j' X' ρ := by
  have hM : ∀ {A : Module.End ℂ V} {A' : Module.End ℂ V'}, (∀ v, L (A v) = A' (L v)) →
      meanSq j (j ∘ₗ A) ρ = meanSq j' (j' ∘ₗ A') ρ := fun h => by
    rename_i A A'
    have h1 : ∀ C : H →L[ℂ] H, (∀ v, ‖C (j v)‖ ≤ ‖(j ∘ₗ A) v‖) ↔
        ∀ v', ‖C (j' v')‖ ≤ ‖(j' ∘ₗ A') v'‖ := fun C => by
      refine Iff.trans (forall_congr' fun v => ?_) hL.forall.symm
      rw [hj, LinearMap.comp_apply, LinearMap.comp_apply, ← h, hj]
    unfold meanSq
    simp only [h1]
  refine ⟨fun h => ⟨h.1, fun A' hA' => ?_⟩, fun h => ⟨h.1, fun A hA => ?_⟩⟩
  · obtain ⟨A, hA, hAA⟩ := exists_intertwined' hX hA'
    rw [← hM hAA]
    exact h.2 A hA
  · obtain ⟨A', hA', hAA⟩ := exists_intertwined hX hA
    rw [hM hAA]
    exact h.2 A' hA'

end QuantumEnsembles
