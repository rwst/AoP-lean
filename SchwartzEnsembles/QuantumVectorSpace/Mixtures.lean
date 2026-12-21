/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Boundedness
public import EnsembleSpace.Quantum.MixtureComplete
public import SchwartzEnsembles.QuantumVectorSpace.TopologyComparison
import EnsembleSpace.HalvingMixture
import SchwartzEnsembles.QuantumVectorSpace.Averages

/-!
# Infinite mixtures of the ensembles over a quantum vector space

Proposition 9 (b), Theorem 11 and Example 12 of the note "The ensemble space of a quantum vector
space" (`book-problems/QM3/QM3-op3.tex`). Let `D_S(V)` with `τ_VS` be the ensemble space of the
ensembles of finite entropy over a quantum vector space `V`.

**Proposition 9 (b).** `U ⊆ D_S(V)` is bounded for `τ_VS` around some, and then around every,
ensemble if and only if `S` and every `M_A`, `A ∈ 𝒜`, are bounded on `U`. Under the entropy
condition it is enough that every `M_A` is bounded.

**Theorem 11.** `D_S(V)` is mixture complete: every infinite mixture whose partial mixtures form a
bounded set converges. A mixture `Σᵢ pᵢ ρᵢ` converges if and only if `Σᵢ pᵢ M_A(ρᵢ) < ∞` for every
`A ∈ 𝒜` and the entropies of the partial mixtures are bounded. Under the entropy condition the
second requirement follows from the first. If the mixture converges, so does every submixture, every
reordering converges to the same ensemble, and the entropies and all averages of observables
converge.

**Example 12, and the comparison with `ES4`.** The definition of mixture completeness in `ES4` asks
only that the entropies of the partial mixtures are bounded. `D_S(V)` has this property if and only
if all defining observables are bounded. Otherwise there are states `ψₖ ∈ V` with `‖A ψₖ‖² ≥ 2ᵏ`,
and the partial mixtures of `Σₖ 2⁻ᵏ |ψₖ⟩⟨ψₖ|` have entropies of at most two bits, but unbounded
means `M_A`.

**The proof.** The operator `m = Σᵢ pᵢ ρᵢ` exists as a series in trace norm, and
`M_A(m) = Σᵢ pᵢ M_A(ρᵢ)`. So the first requirement says that `m` is an ensemble over `V`. The
entropies converge by Theorem 19 of `ES4`.

## Main results

* `IsStateSpace.isBoundedAround_iff`, `IsStateSpace.isBoundedAround_iff_of_entropyCondition`:
  **Proposition 9 (b)**;
* `IsStateSpace.hasMixture_iff`: a mixture converges to the sum of the series in trace norm;
* `IsStateSpace.exists_hasMixture_iff`, `IsStateSpace.boundedMixtureComplete`,
  `IsStateSpace.exists_hasMixture_iff_of_entropyCondition`: **Theorem 11**;
* `IsStateSpace.exists_hasMixture_comp`, `IsStateSpace.hasMixture_comp_equiv`,
  `IsStateSpace.tendsto_finiteEntropy_partialMix`, `IsStateSpace.tendsto_expectation_partialMix`:
  **Theorem 11**, submixtures, reorderings, the entropy and the averages;
* `IsStateSpace.exists_entropy_le_and_le_mean`, `IsStateSpace.mixtureComplete_iff`: **Example 12**.
-/

open Convexity Filter Finset Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace TraceClass

@[expose] public noncomputable section

namespace QuantumEnsembles.IsStateSpace

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  (h : IsStateSpace j X)
include h

/-! ### Proposition 9 (b): bounded sets -/

/-- The means `M_A` are continuous for `τ_VS`. -/
lemma continuous_mean_finiteEntropyEnsembles {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    Continuous (h.mean A) :=
  continuous_iff_continuousAt.2 fun ρ => (h.tendsto_toEnsembles_iff.1
    (h.tendsto_finiteEntropyEnsembles_iff.1 (tendsto_id (x := 𝓝 ρ))).1).2 A hA

lemma finiteEntropy_nonneg (ρ : h.FiniteEntropyEnsembles) : 0 ≤ h.finiteEntropy ρ :=
  ENNReal.toReal_nonneg

/-- **Proposition 9 (b).** A set `U ⊆ D_S(V)` is bounded around `ρ` for `τ_VS` if and only if `S`
and every `M_A`, `A ∈ 𝒜`, are bounded on `U`. The right side does not depend on `ρ`. -/
theorem isBoundedAround_iff [Nontrivial H] {U : Set h.FiniteEntropyEnsembles}
    {ρ : h.FiniteEntropyEnsembles} : IsBoundedAround U ρ ↔
      BddAbove (h.finiteEntropy '' U) ∧ ∀ A ∈ algebra X, BddAbove (h.mean A '' U) := by
  constructor
  · refine fun hU => ⟨hU.bddAbove_entropy, fun A hA => ?_⟩
    obtain ⟨p, hp, hpU⟩ := hU (h.mean A ⁻¹' Set.Iio (h.mean A ρ + 1))
      (isOpen_Iio.preimage (h.continuous_mean_finiteEntropyEnsembles hA)) (by simp)
    have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 hp
    refine ⟨(h.mean A ρ + 1) / (1 - p), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 : h.mean A (mix p ρ u) < h.mean A ρ + 1 := hpU u hu
    rw [h.mean_mix hA] at h1
    rw [le_div_iff₀ hp1]
    linarith [mul_nonneg p.2.1 (h.mean_nonneg A ρ)]
  · rintro ⟨hS, hM⟩
    rw [isBoundedAround_iff_tendsto continuous_mix]
    set l : Filter (I × h.FiniteEntropyEnsembles) := 𝓝 1 ×ˢ 𝓟 U
    have hσ : Tendsto (fun q : I × h.FiniteEntropyEnsembles => (σ q.1 : ℝ)) l (𝓝 0) := by
      have h1 : Tendsto (fun p : I => (σ p : ℝ)) (𝓝 1) (𝓝 0) := by
        have := (continuous_subtypeVal.comp continuous_symm).tendsto (1 : I)
        rw [Function.comp_apply, symm_one, Set.Icc.coe_zero] at this
        exact this
      exact h1.comp tendsto_fst
    have hmem : ∀ᶠ q in l, q.2 ∈ U := tendsto_snd (mem_principal_self U)
    -- a quantity that is bounded on `U` contributes nothing in the limit
    have key : ∀ f : h.FiniteEntropyEnsembles → ℝ, (∀ τ, 0 ≤ f τ) → BddAbove (f '' U) →
        Tendsto (fun q : I × h.FiniteEntropyEnsembles => (σ q.1 : ℝ) * f q.2) l (𝓝 0) := by
      rintro f hf ⟨c, hc⟩
      refine squeeze_zero' (.of_forall fun q => mul_nonneg (σ q.1).2.1 (hf _))
        (hmem.mono fun q hq => mul_le_mul_of_nonneg_left (hc ⟨_, hq, rfl⟩) (σ q.1).2.1) ?_
      simpa using hσ.mul_const c
    have hmix : (fun q : I × h.FiniteEntropyEnsembles => mix q.1 ρ q.2) =
        fun q => mix (σ q.1) q.2 ρ := funext fun q => mix_symm _ _ _
    rw [hmix]
    refine h.tendsto_finiteEntropyEnsembles_iff.2 ⟨h.tendsto_toEnsembles_iff.2
      ⟨h.tendsto_mixingDistance_mix hσ _ ρ, fun A hA => ?_⟩, ?_⟩
    · simpa using h.tendsto_mean_mix _ ρ hσ hA (key _ (h.mean_nonneg A) (hM A hA))
    · simpa using h.tendsto_finiteEntropy_mix hσ _ ρ (key _ h.finiteEntropy_nonneg hS)

/-- **Proposition 9 (b)**: a set that is bounded around some ensemble is bounded around every
ensemble. -/
theorem isBoundedAround_of_isBoundedAround [Nontrivial H] {U : Set h.FiniteEntropyEnsembles}
    {ρ : h.FiniteEntropyEnsembles} (hU : IsBoundedAround U ρ) (τ : h.FiniteEntropyEnsembles) :
    IsBoundedAround U τ := h.isBoundedAround_iff.2 (h.isBoundedAround_iff.1 hU)

/-- **Proposition 9 (b)**, under the entropy condition: `U` is bounded if and only if every `M_A` is
bounded on `U`. -/
theorem isBoundedAround_iff_of_entropyCondition [Nontrivial H] (hc : EntropyCondition j X)
    {U : Set h.FiniteEntropyEnsembles} {ρ : h.FiniteEntropyEnsembles} :
    IsBoundedAround U ρ ↔ ∀ A ∈ algebra X, BddAbove (h.mean A '' U) := by
  refine h.isBoundedAround_iff.trans ⟨And.right, fun hM => ⟨?_, hM⟩⟩
  obtain ⟨A, hA, hZ⟩ := hc
  obtain ⟨c, hcU⟩ := hM A hA
  refine ⟨c + Real.log (gibbsSum j (j ∘ₗ A) 1).toReal, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have h1 : h.mean A τ ≤ c := hcU ⟨τ, hτ, rfl⟩
  exact (τ.2.1.toReal_entropy_le h hA hZ).trans (by gcongr; exact h1)

/-! ### Theorem 11: convergence of mixtures -/

variable (p : Weights) (e : ℕ → h.FiniteEntropyEnsembles)

/-- The density operator of an infinite mixture of ensembles, `m = Σᵢ pᵢ ρᵢ`. -/
def mixOperator : H →L[ℂ] H := (Quantum.mixTraceClass p (h.toDensity ∘ e)).1

lemma toDensity_partialMix (n : ℕ) :
    h.toDensity (p.partialMix e n) = p.partialMix (h.toDensity ∘ e) n := by
  refine Quantum.DensityOperator.ext ?_
  have h1 := map_finMix_smul (F := fun ρ : h.FiniteEntropyEnsembles => ρ.1)
    (fun t ρ τ => by rw [h.coe_mix, coe_symm_eq]) e (nonempty_range_add_one (n := n))
    fun i _ => p.pos i
  have h2 := map_finMix_smul (F := fun ρ : Quantum.DensityOperator H => ρ.1)
    (fun t ρ τ => Quantum.val_mix t ρ τ) (h.toDensity ∘ e) (nonempty_range_add_one (n := n))
    fun i _ => p.pos i
  exact h1.trans h2.symm

/-- The mean of `A† A` in a partial mixture. -/
lemma mean_partialMix {A : Module.End ℂ V} (hA : A ∈ algebra X) (n : ℕ) :
    h.mean A (p.partialMix e n) = (p.P n)⁻¹ * ∑ i ∈ range (n + 1), p i * h.mean A (e i) :=
  map_finMix (fun t ρ τ => by rw [h.mean_mix hA, coe_symm_eq]) e nonempty_range_add_one
    fun i _ => p.pos i

/-- `M_A(m) = Σᵢ pᵢ M_A(ρᵢ)`, in `[0, ∞]`. -/
lemma meanSq_mixOperator {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    meanSq j (j ∘ₗ A) (h.mixOperator p e) = ∑' i, ENNReal.ofReal (p i * h.mean A (e i)) := by
  obtain ⟨A', hA'⟩ := h.exists_formal_adjoint hA
  have hs := (Quantum.hasSum_mixTraceClass p (h.toDensity ∘ e)).mapL TraceClass.toOperator
  refine (meanSq_eq_tsum_meanSq h.denseRange hA' p.nonneg (fun i => (e i).2.1.1)
    fun x => hs.mapL (ContinuousLinearMap.apply ℂ H x)).trans (tsum_congr fun i => ?_)
  rw [ENNReal.ofReal_mul (p.nonneg i), mean, ENNReal.ofReal_toReal ((e i).2.1.2 A hA)]

/-- The operator `m = Σᵢ pᵢ ρᵢ` is an ensemble over `V` if and only if `Σᵢ pᵢ M_A(ρᵢ) < ∞` for every
`A ∈ 𝒜`. -/
theorem isEnsemble_mixOperator_iff : IsEnsemble j X (h.mixOperator p e) ↔
    ∀ A ∈ algebra X, Summable fun i => p i * h.mean A (e i) := by
  have key : ∀ A ∈ algebra X, meanSq j (j ∘ₗ A) (h.mixOperator p e) ≠ ⊤ ↔
      Summable fun i => p i * h.mean A (e i) := fun A hA => by
    rw [h.meanSq_mixOperator p e hA, ← summable_iff_tsum_ofReal_ne_top fun i =>
      mul_nonneg (p.nonneg i) (h.mean_nonneg A (e i))]
  exact ⟨fun hE A hA => (key A hA).1 (hE.2 A hA), fun hs =>
    ⟨Quantum.isDensityOperator_mixTraceClass p _, fun A hA => (key A hA).2 (hs A hA)⟩⟩

variable {p e}

/-- **Theorem 11**, the limit: an infinite mixture converges to `m ∈ D_S(V)` for `τ_VS` if and only
if `m = Σᵢ pᵢ ρᵢ` in trace norm. -/
theorem hasMixture_iff {m : h.FiniteEntropyEnsembles} :
    p.HasMixture e m ↔ m.1 = h.mixOperator p e := by
  have hs := Quantum.hasSum_mixTraceClass p (h.toDensity ∘ e)
  constructor
  · intro hm
    have h1 : p.HasMixture (h.toDensity ∘ e) (h.toDensity m) :=
      ((h.continuous_toDensity.tendsto m).comp hm).congr fun n => h.toDensity_partialMix p e n
    exact congrArg Subtype.val ((Quantum.hasMixture_iff.1 h1).unique hs)
  · intro hm
    have hlim := Quantum.tendsto_traceENorm_partialMix p (h.toDensity ∘ e)
    have hS := Quantum.tendsto_vonNeumannEntropy_partialMix p (h.toDensity ∘ e)
    change Tendsto _ atTop (𝓝 (vonNeumannEntropy (h.mixOperator p e))) at hS
    change Tendsto (fun n => traceENorm (_ - h.mixOperator p e)) atTop (𝓝 0) at hlim
    rw [← hm] at hS hlim
    simp only [← h.toDensity_partialMix] at hS hlim
    refine h.tendsto_finiteEntropyEnsembles_iff.2 ⟨h.tendsto_iff_bounded.2 ⟨hlim, fun A hA => ?_⟩,
      (ENNReal.tendsto_toReal m.2.2).comp hS⟩
    -- the means of the partial mixtures are bounded
    have hsum := (h.isEnsemble_mixOperator_iff p e).1 (hm ▸ m.2.1) A hA
    have hnn : ∀ i, 0 ≤ p i * h.mean A (e i) := fun i =>
      mul_nonneg (p.nonneg i) (h.mean_nonneg A (e i))
    refine ⟨((p 0)⁻¹ * ∑' i, p i * h.mean A (e i)).toNNReal, fun n => ?_⟩
    change meanSq j (j ∘ₗ A) (p.partialMix e n).1 ≤ _
    rw [← ENNReal.ofReal_toReal ((p.partialMix e n).2.1.2 A hA)]
    refine ENNReal.ofReal_le_ofReal ?_
    change h.mean A (p.partialMix e n) ≤ _
    rw [h.mean_partialMix p e hA]
    have hP0 : p 0 ≤ p.P n := single_le_sum (fun i _ => p.nonneg i) (by simp)
    exact mul_le_mul (inv_anti₀ (p.pos 0) hP0) (hsum.sum_le_tsum _ fun i _ => hnn i)
      (sum_nonneg fun i _ => hnn i) (inv_nonneg.2 (p.nonneg 0))

variable (p e)

/-- An infinite mixture converges if and only if `Σᵢ pᵢ ρᵢ` is an ensemble over `V` of finite
entropy. -/
theorem exists_hasMixture_iff_mixOperator : (∃ m, p.HasMixture e m) ↔
    IsEnsemble j X (h.mixOperator p e) ∧ vonNeumannEntropy (h.mixOperator p e) ≠ ⊤ :=
  ⟨fun ⟨m, hm⟩ => h.hasMixture_iff.1 hm ▸ m.2, fun hm => ⟨⟨_, hm⟩, h.hasMixture_iff.2 rfl⟩⟩

/-- **Theorem 11.** An infinite mixture `Σᵢ pᵢ ρᵢ` converges for `τ_VS` if and only if
`Σᵢ pᵢ M_A(ρᵢ) < ∞` for every `A ∈ 𝒜` and the entropies of the partial mixtures are bounded. -/
theorem exists_hasMixture_iff : (∃ m, p.HasMixture e m) ↔
    (∀ A ∈ algebra X, Summable fun i => p i * h.mean A (e i)) ∧
      BddAbove (Set.range fun n => h.finiteEntropy (p.partialMix e n)) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨(h.isEnsemble_mixOperator_iff p e).1 (h.hasMixture_iff.1 hm ▸ m.2.1),
      ((h.continuous_finiteEntropy.tendsto m).comp hm).bddAbove_range⟩
  · rintro ⟨h1, h2⟩
    refine (h.exists_hasMixture_iff_mixOperator p e).2 ⟨(h.isEnsemble_mixOperator_iff p e).2 h1,
      Quantum.vonNeumannEntropy_mixTraceClass_ne_top p _ ?_⟩
    simp only [← h.toDensity_partialMix]
    exact h2

/-- **Theorem 11**, under the entropy condition: the mixture converges if and only if
`Σᵢ pᵢ M_A(ρᵢ) < ∞` for every `A ∈ 𝒜`. -/
theorem exists_hasMixture_iff_of_entropyCondition (hc : EntropyCondition j X) :
    (∃ m, p.HasMixture e m) ↔ ∀ A ∈ algebra X, Summable fun i => p i * h.mean A (e i) := by
  rw [h.exists_hasMixture_iff_mixOperator, ← h.isEnsemble_mixOperator_iff]
  exact ⟨And.left, fun hE => ⟨hE, h.entropyCondition_iff.1 hc _ hE⟩⟩

/-- **Theorem 11.** For every quantum vector space `V` the ensemble space `D_S(V)` with `τ_VS` is
mixture complete (Definition 10). -/
theorem boundedMixtureComplete [Nontrivial H] :
    BoundedMixtureComplete h.FiniteEntropyEnsembles := by
  rintro p e ⟨ρ, hρ⟩
  obtain ⟨hS, hM⟩ := h.isBoundedAround_iff.1 hρ
  refine (h.exists_hasMixture_iff p e).2 ⟨fun A hA => ?_, by rwa [← Set.range_comp] at hS⟩
  obtain ⟨c, hc⟩ := hM A hA
  have hnn : ∀ i, 0 ≤ p i * h.mean A (e i) := fun i =>
    mul_nonneg (p.nonneg i) (h.mean_nonneg A (e i))
  refine summable_of_sum_range_le (c := c) hnn fun n => ?_
  have h1 : h.mean A (p.partialMix e n) ≤ c := hc ⟨_, ⟨n, rfl⟩, rfl⟩
  have h0 := h.mean_nonneg A (p.partialMix e n)
  calc ∑ i ∈ range n, p i * h.mean A (e i) ≤ ∑ i ∈ range (n + 1), p i * h.mean A (e i) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 n.le_succ) fun i _ _ => hnn i
    _ = p.P n * h.mean A (p.partialMix e n) := by
        rw [h.mean_partialMix p e hA, mul_inv_cancel_left₀ (p.P_pos n).ne']
    _ ≤ h.mean A (p.partialMix e n) := mul_le_of_le_one_left h0 (p.P_le_one n)
    _ ≤ c := h1

variable {p e} {m : h.FiniteEntropyEnsembles}

/-- A mixture that converges for `τ_VS` converges for `τ_S`. -/
lemma hasMixture_toDensity (hm : p.HasMixture e m) :
    p.HasMixture (h.toDensity ∘ e) (h.toDensity m) :=
  ((h.continuous_toDensity.tendsto m).comp hm).congr fun n => h.toDensity_partialMix p e n

/-- **Theorem 11**: every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp [Nontrivial H] (hm : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' := by
  have := h.separableSpace
  obtain ⟨h1, -⟩ := (h.exists_hasMixture_iff p e).1 ⟨m, hm⟩
  obtain ⟨ω, hω⟩ := Quantum.exists_hasMixture_comp (h.hasMixture_toDensity hm) f
  refine (h.exists_hasMixture_iff _ _).2 ⟨fun A hA => ?_, ?_⟩
  · have h2 := ((h1 A hA).comp_injective f.injective).mul_left (∑' i, p (f i))⁻¹
    exact h2.congr fun i => (mul_assoc _ _ _).symm
  · have h2 := (Weights.HasMixture.tendsto_entropy _ hω).bddAbove_range
    have h3 : ∀ n, h.finiteEntropy ((p.comp f).partialMix (e ∘ f) n) =
        entropy ((p.comp f).partialMix ((h.toDensity ∘ e) ∘ f) n) := fun n =>
      congrArg Quantum.vnEntropy (h.toDensity_partialMix (p.comp f) (e ∘ f) n)
    simpa only [h3] using h2

/-- **Theorem 11**: every reordering of a convergent mixture converges to the same ensemble. -/
theorem hasMixture_comp_equiv [Nontrivial H] (hm : p.HasMixture e m) (τ : ℕ ≃ ℕ) :
    (p.comp τ.toEmbedding).HasMixture (e ∘ τ) m := by
  have := h.separableSpace
  obtain ⟨m', hm'⟩ := h.exists_hasMixture_comp hm τ.toEmbedding
  have h1 := Quantum.hasMixture_comp_equiv (h.hasMixture_toDensity hm) τ
  have h2 : m' = m := h.toDensity_injective (tendsto_nhds_unique (h.hasMixture_toDensity hm') h1)
  exact h2 ▸ hm'

/-- **Theorem 11**: the entropies of the partial mixtures converge to the entropy of the mixture. -/
theorem tendsto_finiteEntropy_partialMix (hm : p.HasMixture e m) :
    Tendsto (fun n => h.finiteEntropy (p.partialMix e n)) atTop (𝓝 (h.finiteEntropy m)) :=
  (h.continuous_finiteEntropy.tendsto m).comp hm

/-- **Theorem 11**: the averages of every observable on `V` in the partial mixtures converge to its
average in the mixture. -/
theorem tendsto_expectation_partialMix (hm : p.HasMixture e m) {A : V →ₗ[ℂ] H}
    (hA : IsObservable j A) :
    Tendsto (fun n => expectation j A (p.partialMix e n).1) atTop (𝓝 (expectation j A m.1)) :=
  (((h.continuous_expectation hA).comp h.continuous_toEnsembles).tendsto m).comp hm

/-- The average of an observable on `V` respects mixing. -/
lemma expectation_mix {A : V →ₗ[ℂ] H} (hA : IsObservable j A) (t : I)
    (ρ τ : h.FiniteEntropyEnsembles) : expectation j A (mix t ρ τ).1 =
      (t : ℝ) • expectation j A ρ.1 + (1 - t : ℝ) • expectation j A τ.1 := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
  obtain ⟨S, hS, hPS, -⟩ := ρ.2.1.exists_isProduct h hB hAB
  obtain ⟨T, hT, hPT, -⟩ := τ.2.1.exists_isProduct h hB hAB
  have h1 := (hPS.smul (t : ℝ)).add (hPT.smul (1 - t : ℝ))
  rw [← h.coe_mix, ← Complex.coe_smul, ← Complex.coe_smul] at h1
  have hS' := isTraceClass_smul (t : ℂ) hS
  have hT' := isTraceClass_smul ((1 - t : ℝ) : ℂ) hT
  rw [← trace_eq_expectation h hB hAB (isTraceClass_add hS' hT') h1, trace_add hS' hT',
    trace_smul _ hS, trace_smul _ hT, trace_eq_expectation h hB hAB hS hPS,
    trace_eq_expectation h hB hAB hT hPT]
  rfl

/-- The average of an observable on `V` in a partial mixture. -/
lemma expectation_partialMix (p : Weights) (e : ℕ → h.FiniteEntropyEnsembles) {A : V →ₗ[ℂ] H}
    (hA : IsObservable j A) (n : ℕ) : expectation j A (p.partialMix e n).1 =
      (p.P n)⁻¹ • ∑ i ∈ range (n + 1), p i • expectation j A (e i).1 :=
  map_finMix_smul (F := fun ρ : h.FiniteEntropyEnsembles => expectation j A ρ.1)
    (fun t ρ τ => by rw [h.expectation_mix hA, coe_symm_eq]) e nonempty_range_add_one
      fun i _ => p.pos i

/-! ### Example 12, and the comparison with bounded entropies -/

/-- **Example 12, for every `V` with an unbounded observable.** There are states `ψₖ` in `V` such
that the partial mixtures of `Σₖ 2^{-(k+1)} |ψₖ⟩⟨ψₖ|` have entropies of at most `2 log 2`, two bits,
but the means `M_A` of the partial mixtures are not bounded. -/
theorem exists_entropy_le_and_le_mean [Nontrivial H] {A : Module.End ℂ V} (hA : A ∈ algebra X)
    (hAu : ∀ C : ℝ, ∃ v, C * ‖j v‖ < ‖j (A v)‖) :
    ∃ (v : ℕ → V) (hv : ∀ k, ‖j (v k)‖ = 1), ∀ n,
      h.finiteEntropy (Weights.halving.partialMix (fun k => h.pureEnsemble (v k) (hv k)) n) ≤
        2 * Real.log 2 ∧
      (n + 1 : ℝ) ≤
        h.mean A (Weights.halving.partialMix (fun k => h.pureEnsemble (v k) (hv k)) n) := by
  choose v hv hvA using fun k : ℕ => h.exists_le_norm_sq hA hAu (2 ^ (k + 1))
  have h0 : ∀ k, entropy (h.pureEnsemble (v k) (hv k)) = 0 := fun k =>
    h.finiteEntropy_pureEnsemble (v k) (hv k)
  refine ⟨v, hv, fun n => ⟨Weights.entropy_partialMix_halving_le h0 n, ?_⟩⟩
  rw [h.mean_partialMix _ _ hA]
  have h1 : ∀ i, 1 ≤ Weights.halving i * h.mean A (h.pureEnsemble (v i) (hv i)) := fun i => by
    rw [h.mean_pureEnsemble hA, Weights.halving_apply]
    calc (1 : ℝ) = (1 / 2) ^ (i + 1) * 2 ^ (i + 1) := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact hvA i
  have h2 : (n + 1 : ℝ) ≤ ∑ i ∈ range (n + 1),
      Weights.halving i * h.mean A (h.pureEnsemble (v i) (hv i)) := by
    simpa using card_nsmul_le_sum (range (n + 1)) _ 1 fun i _ => h1 i
  exact h2.trans (le_mul_of_one_le_left (by linarith [n.cast_nonneg (α := ℝ)])
    ((one_le_inv₀ (Weights.halving.P_pos n)).2 (Weights.halving.P_le_one n)))

/-- **The comparison with the definition of `ES4`.** Every infinite mixture in `D_S(V)` whose
partial mixtures have bounded entropy converges, if and only if all defining observables are
bounded. In particular this fails if `V` has infinite dimension and satisfies the entropy condition.
-/
theorem mixtureComplete_iff [Nontrivial H] : MixtureComplete h.FiniteEntropyEnsembles ↔
    ∀ i, ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖ := by
  constructor
  · intro hmc i
    by_contra! hu
    have hA : X i ∈ algebra X := Algebra.subset_adjoin ⟨i, rfl⟩
    obtain ⟨v, hv, h1⟩ := h.exists_entropy_le_and_le_mean hA hu
    obtain ⟨m, hm⟩ := hmc Weights.halving (fun k => h.pureEnsemble (v k) (hv k))
      ⟨2 * Real.log 2, by rintro _ ⟨n, rfl⟩; exact (h1 n).1⟩
      ⟨0, by rintro _ ⟨n, rfl⟩; exact h.finiteEntropy_nonneg _⟩
    obtain ⟨c, hc⟩ :=
      (((h.continuous_mean_finiteEntropyEnsembles hA).tendsto m).comp hm).bddAbove_range
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have h2 : h.mean (X i) (Weights.halving.partialMix
      (fun k => h.pureEnsemble (v k) (hv k)) n) ≤ c := hc ⟨n, rfl⟩
    linarith [(h1 n).2]
  · intro hX p e hS _
    refine h.boundedMixtureComplete p e ⟨e 0, h.isBoundedAround_iff.2 ⟨?_, fun A hA => ?_⟩⟩
    · rw [← Set.range_comp]
      exact hS
    · obtain ⟨C, -, hC⟩ := exists_bound_of_forall_bounded hX hA
      refine ⟨C ^ 2, ?_⟩
      rintro _ ⟨τ, -, rfl⟩
      have h1 := h.mean_le (B := 1) hA (one_mem _) (fun v => hC v) τ
      have h2 : h.mean 1 τ = 1 := by
        obtain ⟨κ, _, q, v, hv, hq, -, hdec⟩ := h.exists_decomposition τ.2.1
        have h3 := h.hasSum_weight_mul_norm_sq τ.2.1 (one_mem _) (fun i => (hq i).le) hdec
        have h4 := tsum_weight_mul_enorm_sq τ.2.1.1 (fun i => (hq i).le) hdec
        rw [mean, h.meanSq_eq_tsum_of_mem (one_mem _) (fun i => (hq i).le) hdec fun _ _ => rfl]
        exact (congrArg ENNReal.toReal h4).trans ENNReal.toReal_one
      rwa [h2, mul_one] at h1

/-- **Example 12**: under the entropy condition the definition of `ES4` fails for every `V` of
infinite dimension. -/
theorem not_mixtureComplete [Nontrivial H] (hc : EntropyCondition j X)
    (hH : ¬ FiniteDimensional ℂ H) :
    ¬ MixtureComplete h.FiniteEntropyEnsembles := fun hmc => by
  obtain ⟨i, hi⟩ := exists_not_bounded_of_forall_entropy_ne_top h hH (h.entropyCondition_iff.1 hc)
  obtain ⟨C, hC⟩ := h.mixtureComplete_iff.1 hmc i
  obtain ⟨v, hv⟩ := hi C
  exact absurd (hC v) (not_le.2 hv)

end QuantumEnsembles.IsStateSpace
