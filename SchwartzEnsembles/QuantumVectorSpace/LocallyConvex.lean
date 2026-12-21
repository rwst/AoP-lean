/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.NonLocallyConvex
public import SchwartzEnsembles.QuantumVectorSpace.TopologyComparison

/-!
# When the ensembles over a quantum vector space embed in a locally convex space

Theorem 8 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `D_S(V)` with `τ_VS` be the ensemble space of the ensembles
of finite entropy over a quantum vector space `V`.

**Theorem 8.** The following are equivalent.
* (a) `V` satisfies the entropy condition.
* (b) `D_S(V)` has a mixture-preserving embedding in a locally convex vector space.
* (c) Some ensemble in `D_S(V)` has arbitrarily small convex neighbourhoods.

**The proof.** (a) ⇒ (b): the embedding is the inclusion in the space `W(V)` of Proposition 5. (b) ⇒
(c) is clear, and gives the convex neighbourhoods at every ensemble.

(c) ⇒ (a): let the entropy condition fail, and let `K` be a convex neighbourhood of `ρ₀`. Then the
entropy is not bounded on `K`. There are `B ∈ 𝒜` and `0 < δ ≤ 1` such that `K` contains
`t |v⟩⟨v| + (1 - t) ρ₀` whenever `t (‖B v‖² + 1) ≤ δ`. There are finite mixtures
`τ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` of states in `V` whose entropy is larger than any multiple of `M_B(τ) + 1`.
Take the portions `tᵢ = δ / (‖B vᵢ‖² + 1)` and mix the states `tᵢ |vᵢ⟩⟨vᵢ| + (1 - tᵢ) ρ₀ ∈ K` with
weights proportional to `pᵢ / tᵢ`. The result is `t τ + (1 - t) ρ₀` with `t = δ / (M_B(τ) + 1)`. It
is in `K`, and its entropy is at least `t S(τ)`. The note takes the same portion of many states
below one energy `E` instead, and counts them; with unequal portions no count is needed.

## Main results

* `IsStateSpace.not_bddAbove_finiteEntropy_of_isMixConvex`: without the entropy condition, the
  entropy is unbounded on every convex neighbourhood;
* `IsStateSpace.entropyCondition_tfae`: **Theorem 8**.
-/

open Convexity Filter Set Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace

@[expose] public noncomputable section

namespace QuantumEnsembles.IsStateSpace

universe u

variable {V ι : Type*} {H : Type u} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  (h : IsStateSpace j X)
include h

/-- A neighbourhood of `ρ₀` for `τ_VS` contains `t |v⟩⟨v| + (1 - t) ρ₀` whenever `t (‖B v‖² + 1)` is
small, for a suitable `B ∈ 𝒜`. -/
lemma exists_forall_mix_pureEnsemble_mem {ρ₀ : h.FiniteEntropyEnsembles}
    {K : Set h.FiniteEntropyEnsembles} (hK : K ∈ 𝓝 ρ₀) : ∃ B ∈ algebra X, ∃ δ > (0 : ℝ),
      ∀ (v : V) (hv : ‖j v‖ = 1) (t : I), t * (‖j (B v)‖ ^ 2 + 1) ≤ δ →
        mix t (h.pureEnsemble v hv) ρ₀ ∈ K := by
  obtain ⟨B, hB, -, hmono, hdom⟩ := h.exists_seq_dominating
  by_contra! H0
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  choose v hv t ht hKt using fun k : ℕ => H0 (B k) (hB k) _ (hpos k)
  have hqB : Tendsto (fun k => (t k : ℝ) * (h.mean (B k) (h.pureEnsemble (v k) (hv k)) + 1)) atTop
      (𝓝 0) := by
    simp only [h.mean_pureEnsemble (hB _)]
    exact squeeze_zero (fun k => mul_nonneg (t k).2.1 (by positivity)) ht
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : Tendsto (fun k => (t k : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (t k).2.1) (fun k => le_mul_of_one_le_right (t k).2.1
      (by linarith [h.mean_nonneg (B k) (h.pureEnsemble (v k) (hv k))])) hqB
  have hS := h.tendsto_finiteEntropy_mix hq (fun k => h.pureEnsemble (v k) (hv k)) ρ₀ (c := 0)
    (by simp [h.finiteEntropy_pureEnsemble])
  rw [add_zero] at hS
  have hlim := h.tendsto_finiteEntropyEnsembles_iff.2
    ⟨h.tendsto_toEnsembles_mix hB hmono hdom hqB ρ₀, hS⟩
  obtain ⟨k, hk⟩ := (hlim.eventually hK).exists
  exact hKt k hk

/-- **Without the entropy condition the entropy is unbounded on every convex neighbourhood** of
every ensemble, for `τ_VS`. -/
theorem not_bddAbove_finiteEntropy_of_isMixConvex (hc : ¬ EntropyCondition j X)
    {ρ₀ : h.FiniteEntropyEnsembles} {K : Set h.FiniteEntropyEnsembles} (hK : K ∈ 𝓝 ρ₀)
    (hconv : IsMixConvex K) : ¬ BddAbove (h.finiteEntropy '' K) := by
  rintro ⟨b, hb⟩
  have hS0 : ∀ ρ, 0 ≤ h.finiteEntropy ρ := fun ρ => ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := (hS0 ρ₀).trans (hb ⟨ρ₀, mem_of_mem_nhds hK, rfl⟩)
  obtain ⟨B, hB, δ₀, hδ₀, hKB⟩ := h.exists_forall_mix_pureEnsemble_mem hK
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨n, v, p, τ, hv, hp, hp1, hτ, hM, hS⟩ := h.exists_finite_mixture_entropy_ge hc hB
    (c := (b + 1) / δ) (by positivity) ((b + 1) / δ)
  -- the portions `tᵢ` and the weights `pᵢ / tᵢ`
  let t : Fin n → I := fun i => ⟨δ / (‖j (B (v i))‖ ^ 2 + 1), by positivity,
    (div_le_one (by positivity)).2 (hδ1.trans (by linarith [sq_nonneg ‖j (B (v i))‖]))⟩
  have ht : ∀ i, (t i : ℝ) = δ / (‖j (B (v i))‖ ^ 2 + 1) := fun _ => rfl
  let q : Fin n → ℝ := fun i => p i * (‖j (B (v i))‖ ^ 2 + 1) / δ
  have hq : ∀ i, 0 < q i := fun i => by have := hp i; positivity
  have hqt : ∀ i, q i * t i = p i := fun i => by
    rw [ht]
    change p i * (‖j (B (v i))‖ ^ 2 + 1) / δ * (δ / (‖j (B (v i))‖ ^ 2 + 1)) = p i
    field_simp
  have hZ : ∑ i, q i = (h.mean B τ + 1) / δ := by
    rw [hM, ← Finset.sum_div]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hp1]
  have hM0 := h.mean_nonneg B τ
  have hZ0 : 0 < ∑ i, q i := by rw [hZ]; positivity
  have hZ1 : 1 ≤ ∑ i, q i := by rw [hZ, one_le_div hδ]; linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    rw [h0, Finset.sum_empty] at hZ0
    exact hZ0.false
  let s : I := ⟨(∑ i, q i)⁻¹, (inv_pos.2 hZ0).le, inv_le_one_of_one_le₀ hZ1⟩
  -- the mixture of the states in `K`
  have hmem := hconv.finMix_mem (e := fun i => mix (t i) (h.pureEnsemble (v i) (hv i)) ρ₀) hne
    (fun i _ => hq i) fun i _ => hKB (v i) (hv i) (t i) (by
      rw [ht, div_mul_cancel₀ _ (by positivity)]
      exact min_le_left _ _)
  have hmix : finMix q (fun i => mix (t i) (h.pureEnsemble (v i) (hv i)) ρ₀) Finset.univ
      (fun i hi => (hq i).le) (Finset.sum_pos (fun i _ => hq i) hne) = mix s τ ρ₀ := by
    refine Subtype.ext ((map_finMix_smul (F := fun ρ : h.FiniteEntropyEnsembles => ρ.1)
      (fun t ρ τ => by rw [h.coe_mix, coe_symm_eq]) _ hne fun i _ => hq i).trans ?_)
    rw [h.coe_mix, hτ]
    have h1 : ∀ i, q i • (mix (t i) (h.pureEnsemble (v i) (hv i)) ρ₀).1 =
        (p i : ℂ) • Wigner.proj (j (v i)) + (q i - p i) • ρ₀.1 := fun i => by
      rw [h.coe_mix, smul_add, smul_smul, smul_smul, hqt, mul_sub, mul_one, hqt, Complex.coe_smul]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_smul,
      Finset.sum_sub_distrib, hp1, smul_add, smul_smul]
    change _ = (∑ i, q i)⁻¹ • _ + (1 - (∑ i, q i)⁻¹) • ρ₀.1
    rw [mul_sub, mul_one, inv_mul_cancel₀ hZ0.ne']
  rw [hmix] at hmem
  -- its entropy
  have h2 : h.finiteEntropy (mix s τ ρ₀) ≤ b := hb ⟨_, hmem, rfl⟩
  have h3 := Quantum.vnEntropy_mix_ge s (h.toDensity τ) (h.toDensity ρ₀)
  rw [← toDensity_mix, coe_symm_eq] at h3
  have h4 : (s : ℝ) * h.finiteEntropy τ ≤ h.finiteEntropy (mix s τ ρ₀) :=
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 s.2.2) (hS0 ρ₀))).trans h3
  have h5 : b + 1 ≤ (s : ℝ) * h.finiteEntropy τ := by
    have hs : (s : ℝ) = δ / (h.mean B τ + 1) := by
      change (∑ i, q i)⁻¹ = _
      rw [hZ, inv_div]
    calc b + 1 = s * ((b + 1) / δ * h.mean B τ + (b + 1) / δ) := by rw [hs]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hS s.2.1
  linarith

omit [CompleteSpace H] h in
/-- A space with a mixture-preserving embedding in a locally convex vector space has arbitrarily
small convex neighbourhoods at every point. -/
lemma exists_isMixConvex_of_isEmbedding {Y E : Type*} [ConvexSpace ℝ Y] [TopologicalSpace Y]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : Y → E} (hf : IsEmbedding f)
    (hmix : ∀ (p : I) a b, f (mix p a b) = (p : ℝ) • f a + (1 - p : ℝ) • f b) (a : Y) {O : Set Y}
    (hO : O ∈ 𝓝 a) : ∃ K ∈ 𝓝 a, IsMixConvex K ∧ K ⊆ O := by
  rw [hf.isInducing.nhds_eq_comap] at hO
  obtain ⟨C, hC, hCO⟩ := hO
  obtain ⟨C', hC', hconv, hC'C⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ E).1 inferInstance _ C hC
  refine ⟨f ⁻¹' C', hf.continuous.continuousAt hC', fun p x y hx hy => ?_,
    (preimage_mono hC'C).trans hCO⟩
  rw [mem_preimage, hmix]
  exact hconv hx hy p.2.1 (sub_nonneg.2 p.2.2) (by ring)

/-- The inclusion of `D_S(V)` in the vector space `W(V)`. -/
def toDifferenceSpace (ρ : h.FiniteEntropyEnsembles) : h.DifferenceSpace :=
  h.toDifference (h.toEnsembles ρ)

lemma toDifferenceSpace_mix (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    h.toDifferenceSpace (mix p ρ τ) =
      (p : ℝ) • h.toDifferenceSpace ρ + (1 - p : ℝ) • h.toDifferenceSpace τ :=
  Subtype.ext (h.coe_mix p ρ τ)

/-- **Theorem 8.** For a quantum vector space `V` the following are equivalent:
* (a) `V` satisfies the entropy condition;
* (b) `D_S(V)` with `τ_VS` has a mixture-preserving embedding in a locally convex vector space;
* (c) some ensemble in `D_S(V)` has, for `τ_VS`, arbitrarily small convex neighbourhoods;
* (c') every ensemble in `D_S(V)` has arbitrarily small convex neighbourhoods. -/
theorem entropyCondition_tfae [Nontrivial H] : [EntropyCondition j X,
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E)
      (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E) (_ : LocallyConvexSpace ℝ E)
      (f : h.FiniteEntropyEnsembles → E), IsEmbedding f ∧
        ∀ (p : I) ρ τ, f (mix p ρ τ) = (p : ℝ) • f ρ + (1 - p : ℝ) • f τ,
    ∃ ρ : h.FiniteEntropyEnsembles, ∀ O ∈ 𝓝 ρ, ∃ K ∈ 𝓝 ρ, IsMixConvex K ∧ K ⊆ O,
    ∀ ρ : h.FiniteEntropyEnsembles, ∀ O ∈ 𝓝 ρ, ∃ K ∈ 𝓝 ρ, IsMixConvex K ∧ K ⊆ O].TFAE := by
  tfae_have 1 → 2 := fun hc => ⟨h.DifferenceSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h.toDifferenceSpace,
    h.isEmbedding_toDifference.comp (h.isEmbedding_toEnsembles hc), h.toDifferenceSpace_mix⟩
  tfae_have 2 → 4 := fun ⟨E, _, _, _, _, _, _, f, hf, hmix⟩ ρ _ hO =>
    exists_isMixConvex_of_isEmbedding hf hmix ρ hO
  tfae_have 4 → 3 := fun h1 => ⟨_, h1 (Classical.arbitrary _)⟩
  tfae_have 3 → 1 := by
    rintro ⟨ρ, hρ⟩
    by_contra hc
    obtain ⟨K, hK, hconv, hKO⟩ := hρ (h.finiteEntropy ⁻¹' Iio (h.finiteEntropy ρ + 1))
      (h.continuous_finiteEntropy.continuousAt (Iio_mem_nhds (by linarith)))
    refine h.not_bddAbove_finiteEntropy_of_isMixConvex hc hK hconv ⟨h.finiteEntropy ρ + 1, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact (hKO hτ).le
  tfae_finish

end QuantumEnsembles.IsStateSpace
