/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeAlgebra
public import SchwartzEnsembles.QuantumVectorSpace.AddObservables

/-!
# Symmetric polynomials of the defining observables

The definition of a quantum vector space asks that the commutators `[Xᵢ, Xₖ] / iħ` of the defining
observables are linear combinations of them. If this is not so, one can add the symmetric
polynomials of the defining observables: they are closed under `[·, ·] / iħ`, they have a countable
basis, and to add them changes neither the algebra `𝒜` nor the topology.

This is used in Definition 17 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`).

## Main definitions

* `symmetricPolynomials j X`: the real vector space of the symmetric elements of `𝒜`;
* `withPolynomials j X`: the observables `X`, together with a basis of this space.

## Main results

* `countable_polynomialIndex`: countably many observables have countably many polynomials;
* `algebra_withPolynomials`, `topology_withPolynomials`: `𝒜` and the topology are the same;
* `countCondition_withPolynomials_iff`, `isEnsemble_withPolynomials_iff`: so are the count condition
  and the ensembles;
* `isQuantumVectorSpace_withPolynomials`: `V` with the observables `withPolynomials j X` is a
  quantum vector space.
-/

open QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The symmetric elements of the algebra `𝒜` of the observables `X`. They form a real vector
space. -/
def symmetricPolynomials (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) :
    Submodule ℝ (Module.End ℂ V) where
  carrier := {A | A ∈ algebra X ∧ ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A w)⟫_ℂ}
  add_mem' := fun {A B} hA hB => ⟨add_mem hA.1 hB.1, fun v w => by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
      hA.2, hB.2]⟩
  zero_mem' := ⟨zero_mem _, fun v w => by simp⟩
  smul_mem' := fun r A hA => by
    refine ⟨Subalgebra.smul_mem _ hA.1 (r : ℂ), fun v w => ?_⟩
    change ⟪j ((r : ℂ) • A v), j w⟫_ℂ = ⟪j v, j ((r : ℂ) • A w)⟫_ℂ
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hA.2, Complex.conj_ofReal]

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

variable (j X) in
/-- The labels of a basis of the symmetric polynomials. -/
abbrev PolynomialIndex : Type _ := Module.Basis.ofVectorSpaceIndex ℝ (symmetricPolynomials j X)

variable (j X) in
/-- A basis of the symmetric polynomials. -/
abbrev polynomialBasis : Module.Basis (PolynomialIndex j X) ℝ (symmetricPolynomials j X) :=
  .ofVectorSpace ℝ _

variable (j X) in
/-- The defining observables `X`, together with a basis of their symmetric polynomials. -/
def withPolynomials : ι ⊕ PolynomialIndex j X → Module.End ℂ V :=
  Sum.elim X fun k => (polynomialBasis j X k).1

/-- Countably many observables have a countable basis of symmetric polynomials. -/
theorem countable_polynomialIndex [Countable ι] : Countable (PolynomialIndex j X) := by
  have h1 : Module.rank ℂ (algebra X) ≤ Cardinal.aleph0 :=
    (Algebra.rank_adjoin_le _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2
      (Set.countable_range X)) le_rfl)
  have h2 : Module.rank ℝ (algebra X) ≤ Cardinal.aleph0 := by
    rw [rank_real_of_complex]
    exact (mul_le_mul_right h1 2).trans (by simp)
  let g : symmetricPolynomials j X →ₗ[ℝ] algebra X :=
    { toFun := fun A => ⟨A.1, A.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun A B hAB => by
    have h3 : (g A).1 = (g B).1 := by rw [hAB]
    exact Subtype.ext h3
  have h3 := (LinearMap.rank_le_of_injective g hg).trans h2
  rw [← (polynomialBasis j X).mk_eq_rank''] at h3
  exact Cardinal.mk_le_aleph0_iff.1 h3

lemma withPolynomials_mem (hX : ∀ i v w, ⟪j (X i v), j w⟫_ℂ = ⟪j v, j (X i w)⟫_ℂ)
    (i : ι ⊕ PolynomialIndex j X) : withPolynomials j X i ∈ symmetricPolynomials j X := by
  rcases i with i | k
  · exact ⟨Algebra.subset_adjoin ⟨i, rfl⟩, hX i⟩
  · exact (polynomialBasis j X k).2

/-- The algebra of the observables is the same. -/
theorem algebra_withPolynomials : algebra (withPolynomials j X) = algebra X := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨i | k, rfl⟩
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact (polynomialBasis j X k).2.1
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

/-- The topology is the same. -/
theorem topology_withPolynomials :
    topology (core j) (withPolynomials j X) = topology (core j) X :=
  le_antisymm (topology_le_of_mem_algebra fun i => Algebra.subset_adjoin ⟨.inl i, rfl⟩)
    (topology_le_of_mem_algebra fun i => algebra_withPolynomials (j := j) (X := X) ▸
      Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The count condition is the same: it depends only on the algebra of the observables. -/
theorem countCondition_withPolynomials_iff :
    CountCondition j (QuantumEnsembles.withPolynomials j X) ↔ CountCondition j X := by
  constructor <;> rintro ⟨N, κ, b, ν, p, hN⟩ <;>
    refine ⟨N, κ, b, ν, p, { hN with mem_algebra := ?_ }⟩
  · rw [← algebra_withPolynomials (j := j)]
    exact hN.mem_algebra
  · rw [algebra_withPolynomials]
    exact hN.mem_algebra

/-- The ensembles are the same. -/
theorem isEnsemble_withPolynomials_iff [CompleteSpace H] {ρ : H →L[ℂ] H} :
    IsEnsemble j (QuantumEnsembles.withPolynomials j X) ρ ↔ IsEnsemble j X ρ := by
  have h1 := algebra_withPolynomials (j := j) (X := X)
  exact ⟨fun hρ => ⟨hρ.1, fun A hA => hρ.2 A (h1 ▸ hA)⟩,
    fun hρ => ⟨hρ.1, fun A hA => hρ.2 A (h1 ▸ hA)⟩⟩

/-- `V` is a quantum vector space also with the symmetric polynomials as defining observables. -/
theorem IsStateSpace.withPolynomials (h : IsStateSpace j X) :
    IsStateSpace j (withPolynomials j X) :=
  h.of_topology_eq (fun i => (withPolynomials_mem h.inner_obs i).2) topology_withPolynomials

/-- `[A, B] / iħ` is a symmetric polynomial, if `A` and `B` are. -/
lemma commutator_mem {A B : Module.End ℂ V} (hA : A ∈ symmetricPolynomials j X)
    (hB : B ∈ symmetricPolynomials j X) (ħ : ℝ) :
    (Complex.I * ħ)⁻¹ • (A * B - B * A) ∈ symmetricPolynomials j X := by
  refine ⟨Subalgebra.smul_mem _ (sub_mem (mul_mem hA.1 hB.1) (mul_mem hB.1 hA.1)) _, fun v w => ?_⟩
  have h1 : (starRingEnd ℂ) (Complex.I * ħ)⁻¹ = -(Complex.I * ħ)⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, inv_neg]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_sub,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hA.2, hB.2, h1]
  ring

/-- The structure constants of the Lie algebra of the symmetric polynomials: the coefficients of
`[A, B] / iħ` in the basis. -/
def polynomialConst (hX : ∀ i v w, ⟪j (X i v), j w⟫_ℂ = ⟪j v, j (X i w)⟫_ℂ) (ħ : ℝ)
    (i k : ι ⊕ PolynomialIndex j X) : ι ⊕ PolynomialIndex j X →₀ ℂ :=
  (((polynomialBasis j X).repr ⟨_, commutator_mem (withPolynomials_mem hX i)
    (withPolynomials_mem hX k) ħ⟩).mapRange ((↑) : ℝ → ℂ) Complex.ofReal_zero).embDomain
      Function.Embedding.inr

/-- **`V` with the symmetric polynomials of the observables is a quantum vector space**, also if the
commutators of the observables are not linear combinations of them. -/
theorem isQuantumVectorSpace_withPolynomials (h : IsStateSpace j X) {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsQuantumVectorSpace (core j) (withPolynomials j X) ħ (polynomialConst h.inner_obs ħ) where
  isSymmetric := h.withPolynomials.inner_obs
  completeSpace := h.withPolynomials.completeSpace
  secondCountableTopology := h.withPolynomials.secondCountableTopology
  comm i k := by
    have hne : Complex.I * ħ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
    set A : symmetricPolynomials j X := ⟨_, commutator_mem (withPolynomials_mem h.inner_obs i)
      (withPolynomials_mem h.inner_obs k) ħ⟩ with hA
    have h1 : Finsupp.linearCombination ℂ (withPolynomials j X)
        (polynomialConst h.inner_obs ħ i k) = A.1 := by
      rw [polynomialConst, Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun k (z : ℂ) =>
          z • (QuantumEnsembles.withPolynomials j X ∘ Function.Embedding.inr) k)
            fun _ => zero_smul _ _]
      have h2 := congrArg Subtype.val ((polynomialBasis j X).linearCombination_repr A)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] at h2
      rw [← h2]
      rfl
    rw [h1, hA, smul_smul, mul_inv_cancel₀ hne, one_smul]

end QuantumEnsembles
