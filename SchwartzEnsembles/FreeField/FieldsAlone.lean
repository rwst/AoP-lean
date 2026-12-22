/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Real.Pi.Irrational
public import SchwartzEnsembles.QuantumVectorSpace.Compactness
public import SchwartzEnsembles.QuantumVectorSpace.LocallyConvex
public import SchwartzEnsembles.QuantumVectorSpace.InfiniteTrace
public import SchwartzEnsembles.QuantumVectorSpace.UnitaryGroup

/-!
# The fields alone do not give finite entropy

Corollary 3 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Let `𝒯` be a real vector space of test functions of infinite
dimension, with an inner product `(f, g)`. Let `V` be a quantum vector space whose defining
observables are the fields `φ(f)` and `π(f)`, `f ∈ 𝒯`, and let the field translations
`e^{φ(f)/(iħ)}`, `e^{π(f)/(iħ)}` act on `V` with the Weyl relations. Then `tr e^{-A†A} = ∞` for
every polynomial `A` of the fields, so some ensemble over `V` has infinite entropy.

**The proof.** A polynomial `A` contains finitely many fields. There is a test function `f ≠ 0`
orthogonal to all of them. The translations of `f` commute with `A`, and with a suitable factor `s`
they satisfy `U W = e^{-i} W U`. So Theorem 2 (`gibbsSum_eq_top_of_weyl`) applies.

No representation of the Weyl relations is chosen. `SchwartzEnsembles.FreeField.ModeFields` shows
that such spaces `V` exist.

## Main definitions

* `IsFieldSystem ħ j B φ π U W`: the fields over a space of test functions with the inner product
  `B`, and their translations, on `V`.

## Main results

* `IsFieldSystem.commutator`: `[φ(f), π(g)] = i ħ (f, g)` follows from the Weyl relations;
* `IsFieldSystem.isSelfAdjoint_field`, `IsFieldSystem.isSelfAdjoint_momentum`: the fields are
  generators;
* `IsFieldSystem.gibbsSum_eq_top`: `tr e^{-A†A} = ∞` for every polynomial `A` of the fields;
* `IsFieldSystem.not_entropyCondition`: **Corollary 3**;
* `lost_of_not_entropyCondition`: what does not hold for the ensembles over such a space.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Complex
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

universe u

variable {V H E ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup E] [Module ℝ E] {j : V →ₗ[ℂ] H} {ħ : ℝ}

/-- **The fields over a space `E` of test functions**, with the inner product `B`. The fields `φ(f)`
and `π(f)` are linear in `f`. They generate the unitary groups `U f` and `W f`, the field
translations, which map `V` to itself. The groups of the `φ(f)` commute with each other, and so do
those of the `π(f)`. Both together satisfy the Weyl relations
`e^{s φ(f)/(iħ)} e^{t π(g)/(iħ)} = e^{s t (f, g)/(iħ)} e^{t π(g)/(iħ)} e^{s φ(f)/(iħ)}`. -/
structure IsFieldSystem (ħ : ℝ) (j : V →ₗ[ℂ] H) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (φ π : E →ₗ[ℝ] Module.End ℂ V) (U W : E → StronglyContinuousUnitaryGroup H) : Prop where
  field (f : E) : IsGeneratedOn ħ j (φ f) (U f)
  momentum (f : E) : IsGeneratedOn ħ j (π f) (W f)
  field_comm (f g : E) (s t : ℝ) : U f s * U g t = U g t * U f s
  momentum_comm (f g : E) (s t : ℝ) : W f s * W g t = W g t * W f s
  weyl (f g : E) (s t : ℝ) :
    U f s * W g t = cexp ((I * ħ)⁻¹ * (s * (t * B f g) : ℝ)) • (W g t * U f s)

/-- A unitary group element as a linear isometry equivalence. Its inverse is `U (-t)`. -/
def groupEquiv (U : StronglyContinuousUnitaryGroup H) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨U t, U.mem_unitary t⟩

lemma groupEquiv_apply (U : StronglyContinuousUnitaryGroup H) (t : ℝ) (x : H) :
    groupEquiv U t x = U t x := rfl

lemma groupEquiv_symm_apply (U : StronglyContinuousUnitaryGroup H) (t : ℝ) (x : H) :
    (groupEquiv U t).symm x = U (-t) x := by
  rw [LinearIsometryEquiv.symm_apply_eq, groupEquiv_apply]
  change x = (U t * U (-t)) x
  rw [← U.map_add, add_neg_cancel, U.map_zero, one_apply_eq_self]

/-- If `V` is mapped to itself by the group `U`, and `U t` commutes with `A` on `V`, then `U t` is a
symmetry of `A`. -/
lemma isSymmetryOf_groupEquiv {U : StronglyContinuousUnitaryGroup H}
    (hU : ∀ t v, ∃ w, j w = U t (j v)) {A : Module.End ℂ V} {t : ℝ}
    (hA : ∀ v w, j w = U t (j v) → j (A w) = U t (j (A v))) :
    IsSymmetryOf j (j ∘ₗ A) (groupEquiv U t) :=
  .of_map (hU t) (fun v => by simpa only [groupEquiv_symm_apply] using hU (-t) v) hA

/-- `e^{-i}` is not a root of unity, because `π` is irrational. -/
lemma exp_neg_I_pow_ne_one {n : ℕ} (hn : 0 < n) : cexp (-I) ^ n ≠ 1 := by
  rw [← Complex.exp_natCast_mul, Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have h1 : (n : ℝ) = -(m * (2 * Real.pi)) := by
    have h2 := congrArg Complex.im hm
    simp at h2
    linarith
  have h2 : m ≠ 0 := by
    rintro rfl
    simp at h1
    omega
  refine irrational_pi ⟨-(n / (2 * m)), ?_⟩
  have h3 : (m : ℝ) ≠ 0 := by exact_mod_cast h2
  push_cast
  field_simp
  linarith

/-- For finitely many test functions `gᵢ` there is an `f ≠ 0` with `(f, gᵢ) = 0`. -/
lemma exists_ne_zero_forall_eq_zero (hE : ¬ FiniteDimensional ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (s : Finset E) : ∃ f, f ≠ 0 ∧ ∀ g ∈ s, B f g = 0 := by
  let L : E →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun g => B.flip g
  have h1 : ¬ Function.Injective L := fun h => hE (FiniteDimensional.of_injective L h)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at h1
  push Not at h1
  obtain ⟨f, hf, hf0⟩ := h1
  exact ⟨f, hf0, fun g hg => congrFun hf ⟨g, hg⟩⟩

namespace IsFieldSystem

variable {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {φ π : E →ₗ[ℝ] Module.End ℂ V}
  {U W : E → StronglyContinuousUnitaryGroup H}

/-- The fields `φ(f)` are generators. -/
theorem isSelfAdjoint_field (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0) (hj : DenseRange j)
    (f : E) : IsSelfAdjoint (closureOp j (j ∘ₗ φ f)) :=
  (hF.field f).isSelfAdjoint hħ hj

/-- The fields `π(f)` are generators. -/
theorem isSelfAdjoint_momentum (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0)
    (hj : DenseRange j) (f : E) : IsSelfAdjoint (closureOp j (j ∘ₗ π f)) :=
  (hF.momentum f).isSelfAdjoint hħ hj

/-- The translations of `π(g)` shift `φ(f)` by the number `t (f, g)`. -/
theorem field_apply (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0) {f g : E} {t : ℝ} {v w : V}
    (hw : j w = W g t (j v)) :
    j (φ f w) = W g t (j (φ f v)) + ((t * B f g : ℝ) : ℂ) • W g t (j v) := by
  have h0 : (I * (ħ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ))
  have h1 := (hF.field f).hasDerivAt_zero w
  have h2 := ((W g t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hF.field f).hasDerivAt_zero v)
  have he : HasDerivAt (fun s : ℝ => cexp ((I * ħ)⁻¹ * (s * (t * B f g) : ℝ)))
      ((I * ħ)⁻¹ * (t * B f g : ℝ)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (I * (ħ : ℂ))⁻¹ * ((s * (t * B f g) : ℝ) : ℂ))
        ((I * ħ)⁻¹ * (t * B f g : ℝ)) 0 := by
      have h4 := (((hasDerivAt_id (0 : ℝ)).mul_const (t * B f g)).ofReal_comp).const_mul
        (I * (ħ : ℂ))⁻¹
      simpa using h4
    simpa using h3.cexp
  have h3 := h1.unique ((he.smul h2).congr_of_eventuallyEq (.of_forall fun s => by
    have h4 := congrArg (fun S : H →L[ℂ] H => S (j v)) (hF.weyl f g s t)
    change U f s (j w) = _
    rw [hw]
    exact h4))
  refine smul_right_injective _ h0 (h3.trans ?_)
  have h5 : ((W g t).restrictScalars ℝ) ((I * ħ)⁻¹ • j (φ f v)) = (I * ħ)⁻¹ • W g t (j (φ f v)) :=
    map_smul (W g t) _ _
  have h6 : (⇑((W g t).restrictScalars ℝ) ∘ fun s => U f s (j v)) 0 = W g t (j v) := by
    change W g t (U f 0 (j v)) = _
    rw [(U f).map_zero, one_apply_eq_self]
  rw [h5, h6]
  simp only [zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, smul_add, smul_smul]

/-- **The commutation relations** `[φ(f), π(g)] = i ħ (f, g)` follow from the Weyl relations. -/
theorem commutator (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0) (hj : DenseRange j) (f g : E)
    (v : V) : j (φ f (π g v)) - j (π g (φ f v)) = (I * ħ * B f g) • j v := by
  have h0 : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ)
  refine hj.eq_of_inner_right ℂ fun u => ?_
  -- differentiate `⟨φ(f) u, W t v⟩ = ⟨u, W t φ(f) v⟩ + t (f, g) ⟨u, W t v⟩`
  have hd : ∀ x y : V, HasDerivAt (fun t => ⟪j x, W g t (j y)⟫_ℂ)
      ⟪j x, (I * ħ)⁻¹ • j (π g y)⟫_ℂ 0 := fun x y =>
    ((innerSL ℂ (j x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hF.momentum g).hasDerivAt_zero y)
  have h1 := hd (φ f u) v
  have ht : HasDerivAt (fun t : ℝ => ((t * B f g : ℝ) : ℂ)) (B f g : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B f g)).ofReal_comp
  have h2 := h1.unique (((hd u (φ f v)).add (ht.mul (hd u v))).congr_of_eventuallyEq
    (.of_forall fun t => by
      obtain ⟨w, hw⟩ := (hF.momentum g).exists_eq t v
      change ⟪j (φ f u), W g t (j v)⟫_ℂ =
        ⟪j u, W g t (j (φ f v))⟫_ℂ + ((t * B f g : ℝ) : ℂ) * ⟪j u, W g t (j v)⟫_ℂ
      rw [← hw, (hF.field f).inner_apply hħ, hF.field_apply hħ hw, inner_add_right,
        inner_smul_right, hw]))
  simp only [inner_smul_right, zero_mul, ofReal_zero, add_zero, (W g).map_zero,
    one_apply_eq_self] at h2
  rw [(hF.field f).inner_apply hħ] at h2
  rw [inner_sub_right, inner_smul_right]
  field_simp at h2
  linear_combination h2

/-- **A polynomial of the fields contains finitely many test functions** `g`. The translations of a
test function orthogonal to them commute with it. -/
theorem exists_forall_commute (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0)
    (hB : ∀ f g, B f g = B g f) {A : Module.End ℂ V}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range φ ∪ Set.range π)) :
    ∃ s : Finset E, ∀ f, (∀ g ∈ s, B f g = 0) → ∀ t v w,
      (j w = U f t (j v) → j (A w) = U f t (j (A v))) ∧
        (j w = W f t (j v) → j (A w) = W f t (j (A v))) := by
  classical
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    rcases hA with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · refine ⟨{g}, fun f hf t v w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
      · exact (hF.field g).commute_apply hħ (fun s => hF.field_comm f g t s) hw
      · rw [hF.field_apply hħ hw, hB, hf g (Finset.mem_singleton_self g)]
        simp
    · refine ⟨{g}, fun f hf t v w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
      · refine (hF.momentum g).commute_apply hħ (fun s => ?_) hw
        rw [hF.weyl, hf g (Finset.mem_singleton_self g)]
        simp
      · exact (hF.momentum g).commute_apply hħ (fun s => hF.momentum_comm f g t s) hw
  | algebraMap r =>
    refine ⟨∅, fun f _ t v w => ⟨fun hw => ?_, fun hw => ?_⟩⟩ <;>
      simp only [Module.algebraMap_end_apply, map_smul, hw]
  | add A₁ A₂ _ _ h₁ h₂ =>
    obtain ⟨s₁, h₁⟩ := h₁
    obtain ⟨s₂, h₂⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun f hf t v w => ?_⟩
    have k₁ := h₁ f (fun g hg => hf g (Finset.mem_union_left _ hg)) t v w
    have k₂ := h₂ f (fun g hg => hf g (Finset.mem_union_right _ hg)) t v w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · simp only [LinearMap.add_apply, map_add, k₁.1 hw, k₂.1 hw]
    · simp only [LinearMap.add_apply, map_add, k₁.2 hw, k₂.2 hw]
  | mul A₁ A₂ _ _ h₁ h₂ =>
    obtain ⟨s₁, h₁⟩ := h₁
    obtain ⟨s₂, h₂⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun f hf t v w => ?_⟩
    have k₁ := h₁ f (fun g hg => hf g (Finset.mem_union_left _ hg)) t (A₂ v) (A₂ w)
    have k₂ := h₂ f (fun g hg => hf g (Finset.mem_union_right _ hg)) t v w
    exact ⟨fun hw => k₁.1 (k₂.1 hw), fun hw => k₁.2 (k₂.2 hw)⟩

/-- **`tr e^{-A†A} = ∞` for every polynomial `A` of the fields** over a space of test functions of
infinite dimension. -/
theorem gibbsSum_eq_top [Nontrivial H] (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0)
    (hj : DenseRange j) (hE : ¬ FiniteDimensional ℝ E) (hB : ∀ f g, B f g = B g f)
    (hB0 : ∀ f, f ≠ 0 → B f f ≠ 0) {A : Module.End ℂ V}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range φ ∪ Set.range π)) : gibbsSum j (j ∘ₗ A) 1 = ⊤ := by
  obtain ⟨s, hs⟩ := hF.exists_forall_commute hħ hB hA
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_forall_eq_zero hE B s
  have h1 := hs f hf
  -- `A` has an adjoint on `V`
  have hsymm : ∀ i : E ⊕ E, ∀ v w,
      ⟪j (Sum.elim φ π i v), j w⟫_ℂ = ⟪j v, j (Sum.elim φ π i w)⟫_ℂ := by
    rintro (g | g) v w
    · exact (hF.field g).inner_apply hħ v w
    · exact (hF.momentum g).inner_apply hħ v w
  obtain ⟨A', -, hA'⟩ := exists_adjoint (X := Sum.elim φ π) hsymm (A := A)
    (by rwa [algebra, Set.Sum.elim_range])
  have hff := hB0 f hf0
  refine gibbsSum_eq_top_of_weyl (A' := j ∘ₗ A') (U := groupEquiv (U f) 1)
    (W := groupEquiv (W f) (ħ / B f f)) (c := cexp (-I)) hj hA'
    (isSymmetryOf_groupEquiv (hF.field f).exists_eq fun v w => (h1 1 v w).1)
    (isSymmetryOf_groupEquiv (hF.momentum f).exists_eq fun v w => (h1 _ v w).2)
    (fun n hn => exp_neg_I_pow_ne_one hn) (fun x => ?_) zero_le_one
  have h2 := congrArg (fun S : H →L[ℂ] H => S x) (hF.weyl f f 1 (ħ / B f f))
  have h3 : (I * (ħ : ℂ))⁻¹ * ((1 * (ħ / B f f * B f f) : ℝ) : ℂ) = -I := by
    have h4 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
    rw [div_mul_cancel₀ _ hff, one_mul, mul_inv, inv_I]
    field_simp
  rw [h3] at h2
  exact h2

/-- **Corollary 3 (fields alone).** Let the defining observables of `V ≠ 0` be polynomials of the
fields over a space of test functions of infinite dimension, and let the field translations act on
`V` with the Weyl relations. Then the entropy condition fails. -/
theorem not_entropyCondition [Nontrivial H] (hF : IsFieldSystem ħ j B φ π U W) (hħ : ħ ≠ 0)
    (hj : DenseRange j) (hE : ¬ FiniteDimensional ℝ E) (hB : ∀ f g, B f g = B g f)
    (hB0 : ∀ f, f ≠ 0 → B f f ≠ 0) {X : ι → Module.End ℂ V}
    (hX : ∀ i, X i ∈ Algebra.adjoin ℂ (Set.range φ ∪ Set.range π)) :
    ¬ EntropyCondition j X := by
  rintro ⟨A, hA, hZ⟩
  have h1 : algebra X ≤ Algebra.adjoin ℂ (Set.range φ ∪ Set.range π) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hX i)
  exact hZ (hF.gibbsSum_eq_top hħ hj hE hB hB0 (h1 hA))

/-- So some ensemble over `V`, with finite means of all polynomials of the fields, has infinite
entropy. -/
theorem exists_isEnsemble_entropy_eq_top [Nontrivial H] (hF : IsFieldSystem ħ j B φ π U W)
    (hħ : ħ ≠ 0) (hE : ¬ FiniteDimensional ℝ E) (hB : ∀ f g, B f g = B g f)
    (hB0 : ∀ f, f ≠ 0 → B f f ≠ 0) {X : ι → Module.End ℂ V} (h : IsStateSpace j X)
    (hX : ∀ i, X i ∈ Algebra.adjoin ℂ (Set.range φ ∪ Set.range π)) :
    ∃ ρ, IsEnsemble j X ρ ∧ vonNeumannEntropy ρ = ⊤ := by
  have h1 := hF.not_entropyCondition hħ h.denseRange hE hB hB0 hX
  rw [h.entropyCondition_iff] at h1
  push Not at h1
  exact h1

end IsFieldSystem

open Convexity unitInterval ProbabilisticTheory EnsembleSpace in
/-- **What is lost** without the entropy condition, by Theorems 6 and 8 and Proposition 15 of the
note "The ensemble space of a quantum vector space" (`book-problems/QM3/QM3-op3.tex`). By Corollary
3 this applies to every `V` whose observables are the fields alone.

1. Some ensemble, with finite means of all polynomials of the observables, has infinite entropy.
2. The entropy is not a continuous function of the means: every ensemble of finite entropy is the
  limit, in all means, of ensembles whose entropy is larger by one unit in the limit.
3. With the entropy added to the topology, there is no embedding of the ensembles in a locally
  convex vector space that respects mixtures.
4. Around every ensemble there is a closed bounded set that is not compact. -/
theorem lost_of_not_entropyCondition {V ι : Type*} {H : Type u} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} (h : IsStateSpace j X)
    (hc : ¬ EntropyCondition j X) :
    (∃ ρ, IsEnsemble j X ρ ∧ vonNeumannEntropy ρ = ⊤) ∧
      (∀ ρ : h.FiniteEntropyEnsembles, ∃ u : ℕ → h.FiniteEntropyEnsembles,
        Tendsto (fun n => h.toEnsembles (u n)) atTop (𝓝 (h.toEnsembles ρ)) ∧
          Tendsto (fun n => h.finiteEntropy (u n)) atTop (𝓝 (h.finiteEntropy ρ + 1))) ∧
      (¬ ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E)
        (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E) (_ : LocallyConvexSpace ℝ E)
        (f : h.FiniteEntropyEnsembles → E), IsEmbedding f ∧
          ∀ (p : I) ρ τ, f (mix p ρ τ) = (p : ℝ) • f ρ + (1 - p : ℝ) • f τ) ∧
      ∀ ρ : h.FiniteEntropyEnsembles, ∃ K : Set h.FiniteEntropyEnsembles,
        IsClosed K ∧ IsBoundedAround K ρ ∧ ¬ IsCompact K := by
  refine ⟨?_, h.exists_tendsto_toEnsembles_tendsto_entropy hc,
    fun he => hc ((h.entropyCondition_tfae.out 2 1).1 he), fun ρ => ?_⟩
  · rw [h.entropyCondition_iff] at hc
    push Not at hc
    exact hc
  · rw [h.entropyCondition_iff_isCompact ρ] at hc
    push Not at hc
    exact hc

end QuantumEnsembles.FreeField
