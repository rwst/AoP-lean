/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Mixtures
public import SchwartzEnsembles.QuantumVectorSpace.SchwartzGenerators
import EnsembleSpace.HalvingMixture
import SchwartzEnsembles.QuantumVectorSpace.AxiomsExamples
import SchwartzEnsembles.QuantumVectorSpace.HiddenPhase

/-!
# High levels of the oscillator with small probabilities

Example 12 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Prepare the level `h_{2ᵏ}` of the harmonic oscillator on the real
line with the probability `2⁻ᵏ`, `k ≥ 1`. The partial mixtures `mₙ` have entropies of at most
`2 log 2`, that is, two bits. But `E[N | mₙ] = (n + Pₙ / 2) / Pₙ ≥ n`, where `N` is the energy in
units of its quantum. The preparation needs two random bits on average and an infinite mean energy.
It is not an ensemble over the Schwartz space, and its partial mixtures are not bounded in `τ_V`.

In Lean the index starts at `0`: the `k`-th level is `h_{2^(k+1)}`, with the weight `2^{-(k+1)}`,
and the note's `mₙ` is the partial mixture of index `n - 1`.

## Main definitions

* `oscillatorLevels hħ`: the pure ensembles of the levels `h_{2^(k+1)}`.

## Main results

* `finiteEntropy_oscillatorMixture_le`: at most two bits;
* `expectation_oscillatorMixture`: the mean energy;
* `not_isBoundedAround_oscillatorMixture`, `not_isEnsemble_oscillatorMixture`: **Example 12**.
-/

open Convexity Filter Finset Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace SchwartzEnsembles SchwartzMap
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The index `2^(k+1)` of the `k`-th level. -/
def levelIndex (k : ℕ) : Fin 1 → ℕ := fun _ => 2 ^ (k + 1)

lemma norm_hermitePi (α : Fin 1 → ℕ) : ‖schwartzInclusion 1 (hermitePi α)‖ = 1 := by
  change ‖(hermitePi α).toLp 2 _‖ = 1
  rw [toLp_hermitePi]
  exact hermitePiBasis.orthonormal.1 α

/-- The energy `N` of the oscillator, in units of its quantum, as an observable on the Schwartz
space. -/
abbrev energyObs : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] L2 (Fin 1) :=
  schwartzInclusion 1 ∘ₗ
    (oscillatorCLM : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] _).toLinearMap

lemma isObservable_energyObs : IsObservable (schwartzInclusion 1) energyObs :=
  fun f g => (inner_oscillator f g).symm

lemma energyObs_hermitePi (α : Fin 1 → ℕ) : energyObs (hermitePi α) =
    (oscillatorEigenvalue (Fin 1) α : ℂ) • schwartzInclusion 1 (hermitePi α) := by
  have h1 : schwartzInclusion 1 (hermitePi α) = hermitePiBasis α := toLp_hermitePi α
  rw [h1]
  exact toLp_oscillatorCLM_hermitePi α

/-- The pure ensembles of the levels `h_{2^(k+1)}`. -/
def oscillatorLevels (k : ℕ) : (isStateSpace_schwartz 1 hħ).FiniteEntropyEnsembles :=
  (isStateSpace_schwartz 1 hħ).pureEnsemble (hermitePi (levelIndex k)) (norm_hermitePi _)

/-- The mean energy of the level `h_{2^(k+1)}` is `2^(k+1) + 1/2`. -/
lemma expectation_oscillatorLevels (k : ℕ) :
    expectation (schwartzInclusion 1) energyObs (oscillatorLevels hħ k).1 =
      ((2 ^ (k + 1) + 1 / 2 : ℝ) : ℂ) := by
  have h1 := (isStateSpace_schwartz 1 hħ).expectation_proj_apply (norm_hermitePi (levelIndex k))
    (oscillatorCLM_mem_algebra 1 hħ) (B := energyObs) fun _ => le_rfl
  rw [energyObs_hermitePi, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (norm_hermitePi (levelIndex k)), mul_one] at h1
  refine h1.trans ?_
  simp [oscillatorEigenvalue, levelIndex]

/-- **Example 12**: the partial mixtures have entropies of at most `2 log 2`, two bits. -/
theorem finiteEntropy_oscillatorMixture_le (n : ℕ) : (isStateSpace_schwartz 1 hħ).finiteEntropy
    (Weights.halving.partialMix (oscillatorLevels hħ) n) ≤ 2 * Real.log 2 := by
  have := nontrivial_L2 1
  have h0 : ∀ k, entropy (oscillatorLevels hħ k) = 0 := fun k =>
    (isStateSpace_schwartz 1 hħ).finiteEntropy_pureEnsemble _ (norm_hermitePi (levelIndex k))
  exact Weights.entropy_partialMix_halving_le h0 n

/-- **Example 12**: the mean energy of the partial mixtures is `(n + 1 + Pₙ / 2) / Pₙ`. -/
theorem expectation_oscillatorMixture (n : ℕ) : expectation (schwartzInclusion 1) energyObs
    (Weights.halving.partialMix (oscillatorLevels hħ) n).1 =
      (((n + 1 + Weights.halving.P n / 2) / Weights.halving.P n : ℝ) : ℂ) := by
  rw [(isStateSpace_schwartz 1 hħ).expectation_partialMix _ _ isObservable_energyObs]
  have h1 : ∀ i, Weights.halving i * (2 ^ (i + 1) + 1 / 2) = 1 + Weights.halving i / 2 :=
    fun i => by
      rw [Weights.halving_apply, mul_add, ← mul_pow]
      norm_num
      ring
  simp only [expectation_oscillatorLevels, Complex.real_smul, ← Complex.ofReal_mul, h1,
    ← Complex.ofReal_sum]
  congr 1
  rw [sum_add_distrib, ← sum_div]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [inv_mul_eq_div]
  push_cast
  rfl

/-- The mean energy of the partial mixtures is at least `n + 1`. -/
lemma le_expectation_oscillatorMixture (n : ℕ) : (n + 1 : ℝ) ≤
    (expectation (schwartzInclusion 1) energyObs
      (Weights.halving.partialMix (oscillatorLevels hħ) n).1).re := by
  rw [expectation_oscillatorMixture, Complex.ofReal_re, le_div_iff₀ (Weights.halving.P_pos n)]
  have := Weights.halving.P_le_one n
  have := Weights.halving.P_pos n
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- **Example 12**: the partial mixtures are not bounded in `τ_V`. -/
theorem not_isBoundedAround_oscillatorMixture
    (ρ : (isStateSpace_schwartz 1 hħ).FiniteEntropyEnsembles) :
    ¬ IsBoundedAround (Set.range (Weights.halving.partialMix (oscillatorLevels hħ))) ρ := by
  have := nontrivial_L2 1
  have h := isStateSpace_schwartz 1 hħ
  intro hb
  obtain ⟨m, hm⟩ := h.boundedMixtureComplete _ _ ⟨ρ, hb⟩
  have h1 := (Complex.continuous_re.tendsto _).comp
    (h.tendsto_expectation_partialMix hm isObservable_energyObs)
  obtain ⟨c, hc⟩ := h1.bddAbove_range
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have h2 := le_expectation_oscillatorMixture hħ n
  have h3 := hc ⟨n, rfl⟩
  simp only [Function.comp_apply] at h3
  linarith

/-- **Example 12**: the preparation is not an ensemble over the Schwartz space. -/
theorem not_isEnsemble_oscillatorMixture : ¬ IsEnsemble (schwartzInclusion 1) (obsN 1 ħ)
    ((isStateSpace_schwartz 1 hħ).mixOperator Weights.halving (oscillatorLevels hħ)) := by
  have := nontrivial_L2 1
  have h := isStateSpace_schwartz 1 hħ
  intro hE
  obtain ⟨m, hm⟩ := (h.exists_hasMixture_iff_mixOperator _ _).2
    ⟨hE, h.entropyCondition_iff.1 (entropyCondition_schwartz 1 hħ) _ hE⟩
  exact not_isBoundedAround_oscillatorMixture hħ m
    (isBoundedAround_range_of_tendsto continuous_mix hm m)

end QuantumEnsembles
