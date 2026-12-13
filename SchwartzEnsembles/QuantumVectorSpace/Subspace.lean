/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.LinearPMapEigenbasis
public import Physlib.QuantumMechanics.Operators.SpectralTheory.Symmetric
public import SchwartzEnsembles.QuantumVectorSpace.Basic

/-!
# Subspaces of a quantum vector space, and generators

General facts for Section 6 of the note "Ensembles for quantum vector spaces"
(`book-problems/QM3/QM3-op1.tex`). Let `V` be a quantum vector space with the defining observables
`X i`, and let `W ⊆ V` be a closed subspace that the `X i` map to itself. If `W` is dense in the
Hilbert completion `H` of `V`, then `W` with the restrictions of the `X i` is a quantum vector space
with the same completion. The elements of its algebra are the restrictions of the elements of the
algebra of `V`, and the topology is the one of `V`.

A *generator* is a symmetric element `B` of the algebra with self-adjoint closure. By the basic
criterion this holds if `B + i` and `B - i` have dense range.

## Main results

* `IsStateSpace.restrict`: closed invariant subspaces that are dense in `H`;
* `closureOp_restrict_eq`: if every `v ∈ V` has approximations `wₙ ∈ W` with `wₙ → v` and
  `B wₙ → B v` in `H`, then `B` and its restriction to `W` have the same closure;
* `isSelfAdjoint_closureOp`: the criterion for generators;
* `isSelfAdjoint_closureOp_of_isEigenbasis`: an operator with an eigenbasis is a generator.
-/

open QuantumVectorSpaces Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι κ : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {W : Submodule ℂ V}

/-! ### Closed invariant subspaces -/

/-- The restrictions of the observables to an invariant subspace `W`. -/
def restrictObs (X : ι → Module.End ℂ V) (hW : ∀ i, ∀ w ∈ W, X i w ∈ W) : ι → Module.End ℂ W :=
  fun i => (X i).restrict (hW i)

/-- The inclusion of `W` into the Hilbert completion of `V`. -/
abbrev restrictIncl (j : V →ₗ[ℂ] H) (W : Submodule ℂ V) : W →ₗ[ℂ] H := j ∘ₗ W.subtype

variable (hW : ∀ i, ∀ w ∈ W, X i w ∈ W)

/-- Every element of the algebra of `V` maps `W` to itself, and its restriction is in the algebra
of `W`. -/
lemma exists_restrict_mem_algebra {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ A' ∈ algebra (restrictObs X hW), ∀ w : W, ((A' w : W) : V) = A w := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨restrictObs X hW i, Algebra.subset_adjoin ⟨i, rfl⟩, fun _ => rfl⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ _, fun _ => rfl⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' + B', add_mem hA' hB', fun w => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, h, h']
  | mul A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' * B', mul_mem hA' hB', fun w => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, h']

/-- Every element of the algebra of `W` is the restriction of an element of the algebra of `V`. -/
lemma exists_extend_mem_algebra {A' : Module.End ℂ W} (hA : A' ∈ algebra (restrictObs X hW)) :
    ∃ A ∈ algebra X, ∀ w : W, ((A' w : W) : V) = A w := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩, fun _ => rfl⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ _, fun _ => rfl⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' + B', add_mem hA' hB', fun w => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, h, h']
  | mul A B _ _ hA hB =>
    obtain ⟨A', hA', h⟩ := hA
    obtain ⟨B', hB', h'⟩ := hB
    refine ⟨A' * B', mul_mem hA' hB', fun w => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, h']

/-- The uniform structure of `W` is the one of `V`. -/
lemma uniformSpace_restrict :
    uniformSpace (core (restrictIncl j W)) (restrictObs X hW) =
      (uniformSpace (core j) X).comap ((↑) : W → V) := by
  rw [uniformSpace_core_eq, uniformSpace_core_eq, ← UniformSpace.comap_comap,
    Pi.uniformSpace_eq, Pi.uniformSpace_eq, UniformSpace.comap_iInf, UniformSpace.comap_iInf]
  refine le_antisymm (le_iInf fun A => ?_) (le_iInf fun A => ?_)
  · obtain ⟨A', hA', h⟩ := exists_restrict_mem_algebra hW A.2
    refine (iInf_le _ ⟨A', hA'⟩).trans_eq ?_
    rw [← UniformSpace.comap_comap, ← UniformSpace.comap_comap]
    congr 1
    exact funext fun w => congrArg j (h w)
  · obtain ⟨A', hA', h⟩ := exists_extend_mem_algebra hW A.2
    refine (iInf_le _ ⟨A', hA'⟩).trans_eq ?_
    rw [← UniformSpace.comap_comap, ← UniformSpace.comap_comap]
    congr 1
    exact funext fun w => congrArg j (h w).symm

/-- The topology of `W` is the one of `V`. -/
lemma topology_restrict :
    topology (core (restrictIncl j W)) (restrictObs X hW) =
      (topology (core j) X).induced ((↑) : W → V) := by
  have h := congrArg (fun u : UniformSpace W => u.toTopologicalSpace)
    (uniformSpace_restrict (j := j) hW)
  exact h

/-- **Closed invariant subspaces.** If `W` is a closed subspace of `V` that the defining
observables map to itself, and `W` is dense in `H`, then `W` is a quantum vector space with Hilbert
completion `H`. -/
theorem IsStateSpace.restrict (h : IsStateSpace j X)
    (hcl : letI := topology (core j) X; IsClosed (W : Set V))
    (hd : DenseRange (restrictIncl j W)) :
    IsStateSpace (restrictIncl j W) (restrictObs X hW) where
  denseRange := hd
  inner_obs i v w := h.inner_obs i v w
  completeSpace := by
    let := uniformSpace (core j) X
    have := h.completeSpace
    rw [uniformSpace_restrict hW]
    exact IsClosed.completeSpace_coe (s := (W : Set V)) (hs := hcl)
  secondCountableTopology := by
    let := topology (core j) X
    have := h.secondCountableTopology
    rw [topology_restrict hW]
    exact inferInstanceAs (SecondCountableTopology (W : Set V))

/-! ### Closures -/

/-- If every `v ∈ V` has approximations `wₙ ∈ W` with `wₙ → v` and `B wₙ → B v`, then `B` and its
restriction to `W` have the same closure. -/
theorem closureOp_restrict_eq {B : V →ₗ[ℂ] H} (h : ∀ v, ∃ w : ℕ → W,
    Tendsto (fun n => j (w n)) atTop (𝓝 (j v)) ∧ Tendsto (fun n => B (w n)) atTop (𝓝 (B v))) :
    closureOp (restrictIncl j W) (B ∘ₗ W.subtype) = closureOp j B := by
  unfold closureOp
  congr 1
  refine le_antisymm (Submodule.topologicalClosure_mono ?_) ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨v, rfl⟩
    exact mem_topologicalClosure_iff.2 (h v)

/-- `W` is dense in `H` if every `v ∈ V` is a limit in `H` of vectors of `W`. -/
lemma denseRange_restrictIncl (hj : DenseRange j)
    (h : ∀ v, ∃ w : ℕ → W, Tendsto (fun n => j (w n)) atTop (𝓝 (j v))) :
    DenseRange (restrictIncl j W) := by
  have hs : Set.range j ⊆ closure (Set.range (restrictIncl j W)) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h v
    exact mem_closure_of_tendsto hw (.of_forall fun n => ⟨w n, rfl⟩)
  exact fun x => closure_minimal hs isClosed_closure (hj x)

/-! ### Generators -/

section SelfAdjoint

variable [CompleteSpace H] {B : V →ₗ[ℂ] H}

omit [CompleteSpace H] in
/-- The closure of a symmetric operator is symmetric. -/
lemma isFormalAdjoint_closureOp (hj : DenseRange j) (hB : ∀ v w, ⟪B v, j w⟫_ℂ = ⟪j v, B w⟫_ℂ) :
    (closureOp j B).IsFormalAdjoint (closureOp j B) := fun x y => by
  obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff hj hB).1 ⟨x.2, rfl⟩
  obtain ⟨v, hv, hv'⟩ := (closureOp_eq_iff hj hB).1 ⟨y.2, rfl⟩
  exact tendsto_nhds_unique (hu'.inner hv) ((hu.inner hv').congr fun n => (hB _ _).symm)

open Complex in
/-- **The criterion for generators.** If `B` is symmetric on `V`, and `B + i` and `B - i` have dense
range in `H`, then the closure of `B` is self-adjoint. -/
theorem isSelfAdjoint_closureOp (hj : DenseRange j) (hB : ∀ v w, ⟪B v, j w⟫_ℂ = ⟪j v, B w⟫_ℂ)
    (hp : DenseRange fun v => B v + I • j v) (hm : DenseRange fun v => B v - I • j v) :
    IsSelfAdjoint (closureOp j B) := by
  have hsymm : (closureOp j B).IsSymmetric := isFormalAdjoint_closureOp hj hB
  have hd : (closureOp j B).HasDenseDomain := dense_domain_closureOp hj hB
  have hcl : (closureOp j B).IsClosed := isClosed_closureOp hj hB
  have hz : ∀ z : ℂ, (DenseRange fun v => B v - z • j v) → (closureOp j B).defectNumber z = 0 := by
    intro z hr
    rw [LinearPMap.defectNumber_eq, rank_zero_iff]
    refine ⟨fun a b => Subtype.ext ?_⟩
    have h0 : ∀ y ∈ (closureOp j B).deficiencySubspace z, y = 0 := fun y hy => by
      refine hr.eq_zero_of_inner_left ℂ fun v => ?_
      obtain ⟨h1, h2⟩ := exists_mem_closureOp hj hB v
      have h3 := (Submodule.mem_orthogonal' _ _).1 hy _
        ⟨⟨j v, Submodule.mem_inf.2 ⟨h1, trivial⟩⟩, rfl⟩
      rw [← h2]
      exact h3
    rw [h0 a a.2, h0 b b.2]
  have h := hsymm.isEssentiallySelfAdjoint_of_defectNumber_eq_zero hd (hz I hm)
    (hz (-I) (by simpa using hp))
  rwa [LinearPMap.isEssentiallySelfAdjoint_def, hcl.closure_eq] at h

open Complex in
/-- A symmetric operator whose closure has a Hilbert basis of eigenvectors, with real eigenvalues,
is a generator. -/
theorem isSelfAdjoint_closureOp_of_isEigenbasis (hj : DenseRange j)
    (hB : ∀ v w, ⟪B v, j w⟫_ℂ = ⟪j v, B w⟫_ℂ) {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}
    (hb : (closureOp j B).IsEigenbasis b ν) : IsSelfAdjoint (closureOp j B) := by
  have hr : ∀ z : ℂ, z.im ≠ 0 → DenseRange fun v => B v - z • j v := by
    intro z hz
    let S : Submodule ℂ H := (LinearMap.range (B - z • j)).topologicalClosure
    have hS : ∀ k, b k ∈ S := fun k => by
      obtain ⟨v, hv, hv'⟩ := mem_topologicalClosure_iff.1 (graph_closureOp hj hB ▸ hb k)
      have hne : (ν k : ℂ) - z ≠ 0 := fun h0 => hz (by
        have := congrArg Complex.im h0
        simpa using this)
      have h1 : ((ν k : ℂ) - z) • b k ∈ S := by
        have h2 := hv'.sub (hv.const_smul z)
        rw [← sub_smul] at h2
        exact mem_closure_of_tendsto h2 (.of_forall fun n => ⟨v n, rfl⟩)
      simpa [smul_smul, inv_mul_cancel₀ hne] using S.smul_mem ((ν k : ℂ) - z)⁻¹ h1
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← b.dense_span]
      exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
        rintro _ ⟨k, rfl⟩
        exact hS k)) (Submodule.isClosed_topologicalClosure _)
    intro x
    have hx : x ∈ S := htop ▸ Submodule.mem_top
    exact hx
  refine isSelfAdjoint_closureOp hj hB ?_ (hr I (by simp))
  simpa using hr (-I) (by simp)

end SelfAdjoint

end QuantumEnsembles
