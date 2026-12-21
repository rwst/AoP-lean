/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Quantum.CoarsestTopology
public import ForMathlib.Geometry.Convex.Set
public import SchwartzEnsembles.QuantumVectorSpace.DifferenceSpace
public import SchwartzEnsembles.QuantumVectorSpace.FiniteEntropy
public import SchwartzEnsembles.QuantumVectorSpace.MixingDistance
import EnsembleSpace.Quantum.MixingDistance

/-!
# The ensembles over a quantum vector space form an ensemble space

Theorem 6 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `V` be a quantum vector space, `D(V)` the ensembles over `V`
with the topology `τ_V` of the averages, `D_S(V)` the ensembles of finite entropy, and `τ_VS` the
coarsest topology on `D_S(V)` that contains `τ_V` and makes the entropy `S` continuous.

**Theorem 6.**
* (a) `D_S(V)` with `τ_VS` satisfies the axioms of ensemble, mixture and entropy.
* (b) If `tr e^{-A† A} < ∞` for some `A ∈ 𝒜` (the *entropy condition*), then `D_S(V) = D(V)` and
  `τ_VS = τ_V`. If not, `D(V)` contains ensembles of infinite entropy and is not an ensemble space
  for any topology.
* (c) Every topology on `D_S(V)` that satisfies the axioms and in which `M_A` is continuous for
  every `A ∈ 𝒜` contains `τ_VS`.

**The proof.** `D_S(V)` is a convex set of density operators of finite entropy, and `τ_VS` is finer
than the topology `τ_S` of the trace distance and the entropy. So the entropy axioms, and the
continuity of the entropy of a mixture, are those of the standard quantum ensemble space
(`EnsembleSpace.Quantum.EntropicTopology`). Mixing is continuous for `τ_V`, because it is the
restriction of the operations of the topological vector space `W(V)` of Proposition 5. (b) is
Theorem 9 and Corollary 10 (3) of the note "Ensembles for quantum vector spaces". For (c), the
inclusion in the density operators respects mixtures and the entropy, and so is continuous for `τ_S`
(`EnsembleSpace.Quantum.continuous_of_entropy_eq`).

## Main definitions

* `EntropyCondition j X`: `tr e^{-A† A} < ∞` for some `A ∈ 𝒜`;
* `IsStateSpace.convexSpaceEnsembles h`: mixing in `D(V)`;
* `IsStateSpace.FiniteEntropyEnsembles h`: `D_S(V)` with `τ_VS`;
* `IsStateSpace.toEnsembles h`, `IsStateSpace.toDensity h`: its inclusions in `D(V)` and in the
  density operators of finite entropy.

## Main results

* `IsStateSpace.instEnsembleSpace`: **Theorem 6 (a)**;
* `IsStateSpace.finiteEntropySet_eq`, `IsStateSpace.isHomeomorph_toEnsembles`,
  `IsStateSpace.ensembleSpaceEnsembles`, `IsStateSpace.entropyCondition_iff_exists_ensembleSpace`:
  **Theorem 6 (b)**;
* `IsStateSpace.le_of_ensembleSpace`: **Theorem 6 (c)**.
-/

open Convexity Filter Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace
open EnsembleSpace.Quantum (DensityOperator vnEntropy)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι β : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- **The entropy condition**: `tr e^{-A† A} < ∞` for some `A ∈ 𝒜`. -/
def EntropyCondition (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : Prop :=
  ∃ A ∈ algebra X, gibbsSum j (j ∘ₗ A) 1 ≠ ⊤

variable [CompleteSpace H]

/-- The entropy condition holds if and only if all ensembles over `V` have finite entropy
(Theorem 9 of `QM3-op1`). -/
theorem IsStateSpace.entropyCondition_iff (h : IsStateSpace j X) :
    EntropyCondition j X ↔ ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤ :=
  (forall_entropy_ne_top_tfae h).out 2 1

namespace IsStateSpace

variable (h : IsStateSpace j X)
include h

/-! ### The spaces `D(V)` and `D_S(V)` -/

omit h in
lemma Ensembles.op_injective : Function.Injective (Ensembles.op : Ensembles j X → H →L[ℂ] H) :=
  fun _ _ hρτ => Ensembles.ext hρτ

omit h in
lemma range_op : Set.range (Ensembles.op : Ensembles j X → H →L[ℂ] H) = ensembleSet j X :=
  Set.ext fun _ => ⟨fun ⟨ρ, hρ⟩ => hρ ▸ ρ.2, fun hρ => ⟨⟨_, hρ⟩, rfl⟩⟩

/-- Mixing in `D(V)` is the mixing of operators. It is not an instance, since it depends on `h`. -/
@[implicit_reducible]
def convexSpaceEnsembles : ConvexSpace ℝ (Ensembles j X) :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  ConvexSpace.ofInjective Ensembles.op Ensembles.op_injective
    (range_op (j := j) (X := X) ▸ h.convex_ensembleSet)

lemma op_mix (p : I) (ρ τ : Ensembles j X) :
    letI := h.convexSpaceEnsembles
    (mix p ρ τ).op = (p : ℝ) • ρ.op + (1 - p : ℝ) • τ.op := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  let := h.convexSpaceEnsembles
  have hf : IsAffineMap ℝ (Ensembles.op : Ensembles j X → H →L[ℂ] H) :=
    isAffineMap_ofInjective _ _ _
  rw [mix, hf.map_convexCombPair, convexCombPair_eq_sum, coe_symm_eq]

/-- **`D_S(V)`**: the ensembles over `V` of finite entropy, as a type. It is not reducible to a
subtype of the bounded operators, because that has another topology. -/
def FiniteEntropyEnsembles (_ : IsStateSpace j X) : Type _ := finiteEntropySet j X

instance : ConvexSpace ℝ h.FiniteEntropyEnsembles :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  ConvexSpace.subtype _ h.isPartClosed_finiteEntropySet.convex

/-- An ensemble of finite entropy, as an ensemble. -/
def toEnsembles (ρ : h.FiniteEntropyEnsembles) : Ensembles j X := ⟨ρ.1, ρ.2.1⟩

/-- An ensemble of finite entropy, as a density operator. -/
def toDensity (ρ : h.FiniteEntropyEnsembles) : DensityOperator H := ⟨ρ.1, ρ.2.1.1, ρ.2.2⟩

lemma toEnsembles_op (ρ : h.FiniteEntropyEnsembles) : (h.toEnsembles ρ).op = ρ.1 := rfl

lemma toDensity_coe (ρ : h.FiniteEntropyEnsembles) : (h.toDensity ρ).1 = ρ.1 := rfl

lemma toEnsembles_injective : Function.Injective h.toEnsembles := fun _ _ hρτ =>
  Subtype.ext (congrArg Ensembles.op hρτ)

lemma toDensity_injective : Function.Injective h.toDensity := fun _ _ hρτ =>
  Subtype.ext (congrArg (fun ω : DensityOperator H => ω.1) hρτ)

lemma coe_mix (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    (mix p ρ τ).1 = (p : ℝ) • ρ.1 + (1 - p : ℝ) • τ.1 := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  rw [mix]
  erw [subtypeVal_convexCombPair _ h.isPartClosed_finiteEntropySet.convex]
  rw [convexCombPair_eq_sum, coe_symm_eq]

lemma toDensity_mix (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    h.toDensity (mix p ρ τ) = mix p (h.toDensity ρ) (h.toDensity τ) :=
  Quantum.DensityOperator.ext (by
    rw [Quantum.val_mix, coe_symm_eq]
    exact h.coe_mix p ρ τ)

lemma toEnsembles_mix (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    letI := h.convexSpaceEnsembles
    h.toEnsembles (mix p ρ τ) = mix p (h.toEnsembles ρ) (h.toEnsembles τ) :=
  Ensembles.ext (by rw [h.op_mix]; exact h.coe_mix p ρ τ)

/-- Mixing in `D(V)` is continuous for `τ_V`. -/
theorem continuous_mix_ensembles :
    letI := h.convexSpaceEnsembles
    Continuous fun q : I × Ensembles j X × Ensembles j X => mix q.1 q.2.1 q.2.2 := by
  let := h.convexSpaceEnsembles
  rw [h.isEmbedding_toDifference.continuous_iff]
  have h1 : (h.toDifference ∘ fun q : I × Ensembles j X × Ensembles j X => mix q.1 q.2.1 q.2.2) =
      fun q => (q.1 : ℝ) • h.toDifference q.2.1 + (1 - q.1 : ℝ) • h.toDifference q.2.2 :=
    funext fun q => Subtype.ext (h.op_mix q.1 q.2.1 q.2.2)
  rw [h1]
  have := h.isEmbedding_toDifference.continuous
  fun_prop

/-! ### The topology `τ_VS` -/

/-- The entropy of an ensemble of finite entropy, in nats. -/
def finiteEntropy (ρ : h.FiniteEntropyEnsembles) : ℝ := (vonNeumannEntropy ρ.1).toReal

lemma finiteEntropy_eq (ρ : h.FiniteEntropyEnsembles) :
    h.finiteEntropy ρ = vnEntropy (h.toDensity ρ) := rfl

/-- **The topology `τ_VS`** on `D_S(V)`: the coarsest one that contains `τ_V` and makes the entropy
continuous. -/
instance : TopologicalSpace h.FiniteEntropyEnsembles :=
  .induced h.toEnsembles inferInstance ⊓ .induced h.finiteEntropy inferInstance

lemma continuous_toEnsembles : Continuous h.toEnsembles :=
  continuous_iff_le_induced.2 inf_le_left

lemma continuous_finiteEntropy : Continuous h.finiteEntropy :=
  continuous_iff_le_induced.2 inf_le_right

lemma isEmbedding_toEnsembles_prod :
    IsEmbedding fun ρ : h.FiniteEntropyEnsembles => (h.toEnsembles ρ, h.finiteEntropy ρ) := by
  refine ⟨⟨?_⟩, fun _ _ hρτ => h.toEnsembles_injective (congrArg Prod.fst hρτ)⟩
  rw [instTopologicalSpaceProd, induced_inf, induced_compose, induced_compose]
  rfl

/-- Convergence in `τ_VS` is convergence in `τ_V` and of the entropy. -/
lemma tendsto_finiteEntropyEnsembles_iff {l : Filter β} {u : β → h.FiniteEntropyEnsembles}
    {ρ : h.FiniteEntropyEnsembles} : Tendsto u l (𝓝 ρ) ↔
      Tendsto (fun a => h.toEnsembles (u a)) l (𝓝 (h.toEnsembles ρ)) ∧
        Tendsto (fun a => h.finiteEntropy (u a)) l (𝓝 (h.finiteEntropy ρ)) := by
  rw [h.isEmbedding_toEnsembles_prod.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff']
  rfl

/-- Convergence in trace norm is convergence of the mixing distance of the density operators. -/
lemma tendsto_traceENorm_iff_mixingDistance {l : Filter β} {u : β → h.FiniteEntropyEnsembles}
    {ρ : h.FiniteEntropyEnsembles} : Tendsto (fun a => traceENorm ((u a).1 - ρ.1)) l (𝓝 0) ↔
      Tendsto (fun a => mixingDistance (h.toDensity (u a)) (h.toDensity ρ)) l (𝓝 0) := by
  have e : ∀ a, mixingDistance (h.toDensity (u a)) (h.toDensity ρ) = traceDistance (u a).1 ρ.1 :=
    fun a => Quantum.mixingDistance_eq_traceDistance _ _
  rw [tendsto_congr e]
  exact (tendsto_traceDistance_zero_iff (fun a => (u a).2.1.1.isTraceClass)
    ρ.2.1.1.isTraceClass).symm

/-- `τ_VS` contains the topology `τ_S` of the trace distance and the entropy. -/
theorem continuous_toDensity : Continuous h.toDensity := by
  refine continuous_iff_continuousAt.2 fun ρ => ?_
  obtain ⟨h1, h2⟩ := h.tendsto_finiteEntropyEnsembles_iff.1 (tendsto_id (x := 𝓝 ρ))
  exact Quantum.tendsto_iff.2
    ⟨h.tendsto_traceENorm_iff_mixingDistance.1 (Ensembles.tendsto_iff.1 h1).1, h2⟩

instance : T0Space h.FiniteEntropyEnsembles :=
  have := h.isEmbedding_toDifference.t0Space
  h.isEmbedding_toEnsembles_prod.t0Space

instance : SecondCountableTopology h.FiniteEntropyEnsembles :=
  have := h.secondCountableTopology_ensembles
  h.isEmbedding_toEnsembles_prod.secondCountableTopology

/-- `τ_VS` is metrizable. -/
instance : TopologicalSpace.MetrizableSpace h.FiniteEntropyEnsembles :=
  have := h.metrizableSpace_ensembles
  h.isEmbedding_toEnsembles_prod.metrizableSpace

/-- A pure ensemble over `V`. -/
def pureEnsemble (v : V) (hv : ‖j v‖ = 1) : h.FiniteEntropyEnsembles :=
  ⟨Wigner.proj (j v), (isEnsemble_proj_iff h hv).2 ⟨v, rfl⟩, by simp [vonNeumannEntropy_proj hv]⟩

instance [Nontrivial H] : Nonempty h.FiniteEntropyEnsembles := by
  obtain ⟨v, hv⟩ := h.exists_norm_eq_one
  exact ⟨h.pureEnsemble v hv⟩

/-- Mixing in `D_S(V)` is continuous for `τ_VS`. -/
theorem continuous_mix_finiteEntropyEnsembles : Continuous fun q : I × h.FiniteEntropyEnsembles ×
    h.FiniteEntropyEnsembles => mix q.1 q.2.1 q.2.2 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton h.FiniteEntropyEnsembles :=
      ⟨fun ρ τ => Subtype.ext (Subsingleton.elim ρ.1 τ.1)⟩
    exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  have := h.separableSpace
  let := h.convexSpaceEnsembles
  have hc := h.continuous_toEnsembles
  have hd := h.continuous_toDensity
  have h1 : Continuous fun q : I × h.FiniteEntropyEnsembles × h.FiniteEntropyEnsembles =>
      h.toEnsembles (mix q.1 q.2.1 q.2.2) :=
    (h.continuous_mix_ensembles.comp (continuous_fst.prodMk
      ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
        (hc.comp (continuous_snd.comp continuous_snd))))).congr fun q =>
          (h.toEnsembles_mix q.1 q.2.1 q.2.2).symm
  have h2 : Continuous fun q : I × h.FiniteEntropyEnsembles × h.FiniteEntropyEnsembles =>
      h.finiteEntropy (mix q.1 q.2.1 q.2.2) :=
    (Quantum.continuous_vnEntropy.comp (continuous_mix.comp (continuous_fst.prodMk
      ((hd.comp (continuous_fst.comp continuous_snd)).prodMk
        (hd.comp (continuous_snd.comp continuous_snd)))))).congr fun q =>
          (congrArg vnEntropy (h.toDensity_mix q.1 q.2.1 q.2.2)).symm
  exact h.isEmbedding_toEnsembles_prod.continuous_iff.2 (h1.prodMk h2)

/-! ### Theorem 6 (a) -/

/-- **Theorem 6 (a).** `D_S(V)` with `τ_VS` satisfies the axioms of ensemble, mixture and entropy.
-/
instance instEnsembleSpace [Nontrivial H] : EnsembleSpace h.FiniteEntropyEnsembles :=
  have := h.separableSpace
  EnsembleSpace.ofInjective h.toDensity h.toDensity_injective h.toDensity_mix
    h.continuous_mix_finiteEntropyEnsembles h.continuous_finiteEntropy

lemma entropy_eq_finiteEntropy [Nontrivial H] (ρ : h.FiniteEntropyEnsembles) :
    entropy ρ = h.finiteEntropy ρ := rfl

/-- Two ensembles over `V` are orthogonal exactly when `ρ τ = 0`: the eigenstates of `ρ` and of `τ`
with non-zero weights are orthogonal. -/
theorem orthogonal_iff [Nontrivial H] {ρ τ : h.FiniteEntropyEnsembles} :
    Orthogonal ρ τ ↔ ρ.1 * τ.1 = 0 :=
  (isOrthogonalFor_comp_iff h.toDensity_mix vnEntropy ρ τ).trans Quantum.isOrthogonalFor_iff

/-! ### Theorem 6 (b) -/

/-- Under the entropy condition every ensemble over `V` has finite entropy: `D_S(V) = D(V)`. -/
theorem finiteEntropySet_eq (hc : EntropyCondition j X) : finiteEntropySet j X = ensembleSet j X :=
  Set.ext fun ρ => ⟨And.left, fun hρ => ⟨hρ, h.entropyCondition_iff.1 hc ρ hρ⟩⟩

/-- Under the entropy condition the entropy is continuous for `τ_V`. -/
theorem continuous_entropy_ensembles (hc : EntropyCondition j X) :
    Continuous fun ρ : Ensembles j X => (vonNeumannEntropy ρ.1).toReal := by
  have hS := h.entropyCondition_iff.1 hc
  have := h.secondCountableTopology_ensembles
  refine continuous_iff_seqContinuous.2 fun u ρ hu => ?_
  obtain ⟨h1, h2⟩ := h.tendsto_iff_bounded.1 hu
  exact (ENNReal.tendsto_toReal (hS _ ρ.2)).comp
    (tendsto_entropy_of_forall_entropy_ne_top h hS (fun n => (u n).2) ρ.2.1 h1 h2)

lemma toEnsembles_surjective (hc : EntropyCondition j X) : Function.Surjective h.toEnsembles :=
  fun ρ => ⟨⟨ρ.1, ρ.2, h.entropyCondition_iff.1 hc _ ρ.2⟩, rfl⟩

/-- **Theorem 6 (b)**: under the entropy condition `τ_VS = τ_V`. -/
theorem isEmbedding_toEnsembles (hc : EntropyCondition j X) : IsEmbedding h.toEnsembles := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 h.continuous_toEnsembles) ?_⟩,
    h.toEnsembles_injective⟩
  refine le_inf le_rfl (continuous_iff_le_induced.1 ?_)
  let : TopologicalSpace h.FiniteEntropyEnsembles := .induced h.toEnsembles inferInstance
  exact (h.continuous_entropy_ensembles hc).comp (continuous_induced_dom (f := h.toEnsembles))

/-- **Theorem 6 (b)**: under the entropy condition `D_S(V) = D(V)` and `τ_VS = τ_V`. -/
theorem isHomeomorph_toEnsembles (hc : EntropyCondition j X) : IsHomeomorph h.toEnsembles :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨h.isEmbedding_toEnsembles hc, h.toEnsembles_surjective hc⟩

omit h in
/-- If all ensembles over `V` have finite entropy, they are density operators of finite entropy. -/
def densityOfFinite (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) (ρ : Ensembles j X) :
    DensityOperator H := ⟨ρ.1, ρ.2.1, hS _ ρ.2⟩

/-- **Theorem 6 (b)**: under the entropy condition `D(V)` with `τ_V`, the topology of averages, is
an ensemble space. -/
@[implicit_reducible]
def ensembleSpaceEnsembles [Nontrivial H] (hc : EntropyCondition j X) :
    letI := h.convexSpaceEnsembles
    EnsembleSpace (Ensembles j X) :=
  letI := h.convexSpaceEnsembles
  have := h.separableSpace
  have := h.secondCountableTopology_ensembles
  have := h.isEmbedding_toDifference.t0Space
  have : Nonempty (Ensembles j X) := let ⟨ρ, hρ⟩ := h.exists_isEnsemble; ⟨⟨ρ, hρ⟩⟩
  EnsembleSpace.ofInjective (densityOfFinite (h.entropyCondition_iff.1 hc))
    (fun _ _ hρτ => Ensembles.ext (congrArg (fun ω : DensityOperator H => ω.1) hρτ))
    (fun p ρ τ => Quantum.DensityOperator.ext (by
      rw [Quantum.val_mix, coe_symm_eq]
      exact h.op_mix p ρ τ))
    h.continuous_mix_ensembles (h.continuous_entropy_ensembles hc)

/-- **Theorem 6 (b)**: `D(V)` is an ensemble space for some topology, with the von Neumann entropy,
if and only if `V` satisfies the entropy condition. Otherwise the entropy is not finite on `D(V)`.
-/
theorem entropyCondition_iff_exists_ensembleSpace [Nontrivial H] : EntropyCondition j X ↔
    letI := h.convexSpaceEnsembles
    ∃ (_ : TopologicalSpace (Ensembles j X)) (E : EnsembleSpace (Ensembles j X)),
      ∀ ρ, vonNeumannEntropy ρ.1 = ENNReal.ofReal (E.entropy ρ) := by
  let := h.convexSpaceEnsembles
  refine ⟨fun hc => ⟨inferInstance, h.ensembleSpaceEnsembles hc, fun ρ =>
    (ENNReal.ofReal_toReal (h.entropyCondition_iff.1 hc _ ρ.2)).symm⟩, ?_⟩
  rintro ⟨t, E, hE⟩
  exact h.entropyCondition_iff.2 fun ρ hρ => (hE ⟨ρ, hρ⟩).trans_ne ENNReal.ofReal_ne_top

/-! ### Theorem 6 (c) -/

/-- **Theorem 6 (c).** Every topology on `D_S(V)` that satisfies the axioms, with the von Neumann
entropy, and in which `M_A` is continuous for every `A ∈ 𝒜`, contains `τ_VS`. The continuity of the
trace distance follows from the axioms. -/
theorem le_of_ensembleSpace [Nontrivial H] (t : TopologicalSpace h.FiniteEntropyEnsembles)
    (E : @EnsembleSpace h.FiniteEntropyEnsembles _ t) (hE : ∀ ρ, E.entropy ρ = h.finiteEntropy ρ)
    (hM : ∀ A ∈ algebra X, @Continuous _ _ t _ fun ρ => meanSq j (j ∘ₗ A) (h.toEnsembles ρ).1) :
    t ≤ instTopologicalSpaceFiniteEntropyEnsembles h := by
  have := h.separableSpace
  have h1 : @Continuous _ _ t _ h.toDensity := @Quantum.continuous_of_entropy_eq H _ _ _ _ _
    h.FiniteEntropyEnsembles _ t E h.toDensity h.toDensity_mix fun ρ => (hE ρ).symm
  refine le_of_nhds_le_nhds fun ρ => ?_
  have h2 := Quantum.tendsto_iff.1 (h1.tendsto ρ)
  exact tendsto_id'.1 (h.tendsto_finiteEntropyEnsembles_iff.2 ⟨Ensembles.tendsto_iff.2
    ⟨h.tendsto_traceENorm_iff_mixingDistance.2 h2.1, fun A hA => (hM A hA).tendsto ρ⟩, h2.2⟩)

end IsStateSpace

end QuantumEnsembles
