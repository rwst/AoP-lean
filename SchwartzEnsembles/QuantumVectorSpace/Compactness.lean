/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MaximumEntropy
public import SchwartzEnsembles.QuantumVectorSpace.Mixtures
import ForPhyslib.QuantumMechanics.EnergyCompactness

/-!
# Compact sets of ensembles over a quantum vector space

Proposition 15 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`).

**Proposition 15.** Let `V` satisfy the entropy condition. A subset of `D(V)` is compact for `τ_V`
if and only if it is closed and bounded. In particular, for given numbers `c_A` the ensembles with
`M_A ≤ c_A` for all `A ∈ 𝒜` form a compact convex set, and if there are any, exactly one of them has
the largest entropy. Conversely, if every closed bounded subset of `D_S(V)` with `τ_VS` is compact,
then `V` satisfies the entropy condition.

**The converse.** Without the entropy condition there is a sequence in `D_S(V)` that converges in
`τ_V` to some `ρ`, while its entropies converge to `S(ρ) + 1`. The sequence is bounded, and no
subsequence converges in `τ_VS`.

**The proof.** Let `tr e^{-A† A} < ∞`. Then `A† A` has finitely many eigenvalues below every bound,
and a sequence of density operators with bounded `M_A` has a subsequence that converges in trace
norm. If every `M_A` is bounded, it converges in `τ_V`.

## Main results

* `IsStateSpace.exists_subseq_tendsto_ensembles`: convergent subsequences;
* `IsStateSpace.isCompact_ensembles_iff`: **Proposition 15**, for `D(V)` with `τ_V`;
* `IsStateSpace.isCompact_iff_isBoundedAround`: **Proposition 15**, with the bounded sets of the
  book;
* `IsStateSpace.entropyCondition_iff_isCompact`: the entropy condition holds if and only if all
  closed bounded sets of `D_S(V)` are compact;
* `IsStateSpace.isCompact_setOf_mean_le`, `IsStateSpace.isMixConvex_setOf_mean_le`,
  `IsStateSpace.existsUnique_finiteEntropy_max`: **Proposition 15**, the largest entropy.
-/

open Convexity Filter Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace
open scoped ENNReal NNReal

public section

namespace QuantumEnsembles.IsStateSpace

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  (h : IsStateSpace j X)
include h

/-- **Convergent subsequences.** Under the entropy condition, a sequence of ensembles over `V` with
bounded means `M_A`, `A ∈ 𝒜`, has a subsequence that converges in `τ_V`. -/
theorem exists_subseq_tendsto_ensembles (hc : EntropyCondition j X) {u : ℕ → Ensembles j X}
    (hM : ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ n, meanSq j (j ∘ₗ A) (u n).1 ≤ D) :
    ∃ (φ : ℕ → ℕ) (ρ : Ensembles j X), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 ρ) := by
  obtain ⟨A, hA, hZ⟩ := hc
  obtain ⟨A', hA'⟩ := h.exists_formal_adjoint hA
  obtain ⟨_, b, ω, hb⟩ := exists_isGramEigenbasis_of_gibbsSum_ne_top h.denseRange hA' zero_le_one hZ
  rw [gibbsSum_eq_partitionFn h.denseRange hA' zero_le_one hb] at hZ
  obtain ⟨D, hD⟩ := hM A hA
  obtain ⟨φ, τ, hφ, hτ, hlim⟩ := exists_subseq_tendsto_of_energy_le (b := b)
    (finite_setOf_le zero_le_one hZ) D.2 (fun n => (u n).2.1) fun n => by
      rw [energy_eq_meanSq h.denseRange hA' hb (u n).2.1]
      simpa using hD n
  have hτ' : IsEnsemble j X τ := isEnsemble_of_tendsto
    (fun n => (u (φ n)).2.1) hlim fun B hB => (hM B hB).imp fun _ h1 n => h1 (φ n)
  exact ⟨φ, ⟨τ, hτ'⟩, hφ, h.tendsto_iff_bounded.2 ⟨hlim, fun B hB =>
    (hM B hB).imp fun _ h1 n => h1 (φ n)⟩⟩

/-- **Proposition 15.** Under the entropy condition, a set of ensembles over `V` is compact for
`τ_V` if and only if it is closed and every `M_A`, `A ∈ 𝒜`, is bounded on it. -/
theorem isCompact_ensembles_iff (hc : EntropyCondition j X) {K : Set (Ensembles j X)} :
    IsCompact K ↔ IsClosed K ∧
      ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ ρ ∈ K, meanSq j (j ∘ₗ A) ρ.1 ≤ D := by
  have := h.metrizableSpace_ensembles
  constructor
  · refine fun hK => ⟨hK.isClosed, fun A hA => ?_⟩
    have hcont : Continuous fun ρ : Ensembles j X => (meanSq j (j ∘ₗ A) ρ.1).toReal :=
      continuous_iff_continuousAt.2 fun ρ => (ENNReal.tendsto_toReal (ρ.2.2 A hA)).comp
        ((Ensembles.tendsto_iff.1 (tendsto_id (x := 𝓝 ρ))).2 A hA)
    obtain ⟨D, hD⟩ := hK.bddAbove_image hcont.continuousOn
    refine ⟨D.toNNReal, fun ρ hρ => ?_⟩
    rw [← ENNReal.ofReal_toReal (ρ.2.2 A hA)]
    exact ENNReal.ofReal_le_ofReal (hD ⟨ρ, hρ, rfl⟩)
  · rintro ⟨hcl, hM⟩
    refine isCompact_iff_isSeqCompact.2 fun u hu => ?_
    obtain ⟨φ, ρ, hφ, hlim⟩ := h.exists_subseq_tendsto_ensembles hc (u := u) fun A hA =>
      (hM A hA).imp fun _ h1 n => h1 _ (hu n)
    exact ⟨ρ, hcl.mem_of_tendsto hlim (.of_forall fun n => hu (φ n)), φ, hφ, hlim⟩

/-- **Proposition 15**, with the bounded sets of the book. Under the entropy condition, a set of
ensembles is compact if and only if it is closed and bounded around some, and then every, ensemble.
-/
theorem isCompact_iff_isBoundedAround [Nontrivial H] (hc : EntropyCondition j X)
    {K : Set h.FiniteEntropyEnsembles} (ρ : h.FiniteEntropyEnsembles) :
    IsCompact K ↔ IsClosed K ∧ IsBoundedAround K ρ := by
  refine ⟨fun hK => ⟨hK.isClosed, isBoundedAround_of_isCompact continuous_mix hK ρ⟩, ?_⟩
  rintro ⟨hcl, hb⟩
  rw [(h.isEmbedding_toEnsembles hc).isCompact_iff, h.isCompact_ensembles_iff hc]
  refine ⟨(h.isHomeomorph_toEnsembles hc).isClosedMap _ hcl, fun A hA => ?_⟩
  obtain ⟨D, hD⟩ := (h.isBoundedAround_iff_of_entropyCondition hc).1 hb A hA
  refine ⟨D.toNNReal, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [h.toEnsembles_op, ← ENNReal.ofReal_toReal (τ.2.1.2 A hA)]
  exact ENNReal.ofReal_le_ofReal (hD ⟨τ, hτ, rfl⟩)

/-- **The entropy condition is necessary for the compactness**: `V` satisfies it if and only if
every closed set of `D_S(V)` that is bounded around `ρ` is compact for `τ_VS`. -/
theorem entropyCondition_iff_isCompact [Nontrivial H] (ρ : h.FiniteEntropyEnsembles) :
    EntropyCondition j X ↔
      ∀ K : Set h.FiniteEntropyEnsembles, IsClosed K → IsBoundedAround K ρ → IsCompact K := by
  refine ⟨fun hc K hcl hb => (h.isCompact_iff_isBoundedAround hc ρ).2 ⟨hcl, hb⟩, fun hK => ?_⟩
  by_contra hc
  obtain ⟨u, h1, h2⟩ := h.exists_tendsto_toEnsembles_tendsto_entropy hc ρ
  -- the closure of the sequence is bounded
  have hcl : ∀ {f : h.FiniteEntropyEnsembles → ℝ}, Continuous f → BddAbove (Set.range (f ∘ u)) →
      BddAbove (f '' closure (Set.range u)) := by
    rintro f hf ⟨D, hD⟩
    refine ⟨D, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact closure_minimal (t := {τ | f τ ≤ D}) (by rintro _ ⟨n, rfl⟩; exact hD ⟨n, rfl⟩)
      (isClosed_le hf continuous_const) hτ
  have hbd : IsBoundedAround (closure (Set.range u)) ρ := h.isBoundedAround_iff.2
    ⟨hcl h.continuous_finiteEntropy h2.bddAbove_range, fun A hA =>
      hcl (h.continuous_mean_finiteEntropyEnsembles hA)
        ((h.tendsto_toEnsembles_iff.1 h1).2 A hA).bddAbove_range⟩
  -- a limit of a subsequence is `ρ`, but has the entropy `S(ρ) + 1`
  obtain ⟨τ, -, φ, hφ, hτ⟩ := (hK _ isClosed_closure hbd).tendsto_subseq
    (x := u) fun n => subset_closure ⟨n, rfl⟩
  have := h.metrizableSpace_ensembles
  obtain rfl : τ = ρ := h.toEnsembles_injective (tendsto_nhds_unique
    ((h.continuous_toEnsembles.tendsto τ).comp hτ) (h1.comp hφ.tendsto_atTop))
  linarith [tendsto_nhds_unique ((h.continuous_finiteEntropy.tendsto τ).comp hτ)
    (h2.comp hφ.tendsto_atTop)]

/-! ### The largest entropy -/

/-- The ensembles with `M_A ≤ c_A` for all `A ∈ 𝒜` form a convex set. -/
theorem isMixConvex_setOf_mean_le (c : Module.End ℂ V → ℝ) :
    IsMixConvex {ρ : h.FiniteEntropyEnsembles | ∀ A ∈ algebra X, h.mean A ρ ≤ c A} :=
  fun p ρ τ hρ hτ A hA => by
    rw [h.mean_mix hA]
    have h1 := mul_le_mul_of_nonneg_left (hρ A hA) p.2.1
    have h2 := mul_le_mul_of_nonneg_left (hτ A hA) (sub_nonneg.2 p.2.2)
    linarith

/-- **Proposition 15.** Under the entropy condition, the ensembles with `M_A ≤ c_A` for all `A ∈ 𝒜`
form a compact set. -/
theorem isCompact_setOf_mean_le [Nontrivial H] (hc : EntropyCondition j X)
    (c : Module.End ℂ V → ℝ) :
    IsCompact {ρ : h.FiniteEntropyEnsembles | ∀ A ∈ algebra X, h.mean A ρ ≤ c A} := by
  obtain ⟨ρ⟩ := (inferInstance : Nonempty h.FiniteEntropyEnsembles)
  refine (h.isCompact_iff_isBoundedAround hc ρ).2 ⟨?_,
    (h.isBoundedAround_iff_of_entropyCondition hc).2 fun A hA => ⟨c A, ?_⟩⟩
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun hA =>
      isClosed_le (h.continuous_mean_finiteEntropyEnsembles hA) continuous_const
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hτ A hA

/-- **Proposition 15, the largest entropy.** Under the entropy condition, if there are ensembles
with `M_A ≤ c_A` for all `A ∈ 𝒜`, then exactly one of them has the largest entropy. -/
theorem existsUnique_finiteEntropy_max [Nontrivial H] (hc : EntropyCondition j X)
    (c : Module.End ℂ V → ℝ)
    (hne : {ρ : h.FiniteEntropyEnsembles | ∀ A ∈ algebra X, h.mean A ρ ≤ c A}.Nonempty) :
    ∃! ρ : h.FiniteEntropyEnsembles, (∀ A ∈ algebra X, h.mean A ρ ≤ c A) ∧
      ∀ τ : h.FiniteEntropyEnsembles, (∀ A ∈ algebra X, h.mean A τ ≤ c A) →
        h.finiteEntropy τ ≤ h.finiteEntropy ρ :=
  existsUnique_forall_entropy_le (h.isCompact_setOf_mean_le hc c)
    (h.isMixConvex_setOf_mean_le c) hne

end QuantumEnsembles.IsStateSpace
