/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Averages
public import SchwartzEnsembles.QuantumVectorSpace.Compactness
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalSpace

/-!
# Ensembles described by the moments of one observable

Let `V` be the quantum vector space of the states on which all powers of a diagonal observable `K ≥
0` are finite (`diagonalSpace`), with any defining observables `Y` that define the same topology and
have `K` among their polynomials. The general theorems on the ensembles over `V` contain the means
`M_A` of all `A ∈ 𝒜`. This file replaces them by the averages `E[Kᵏ|ρ]` of the powers of `K`.

## Main definitions

* `moment a k ρ = E[Kᵏ|ρ]`.

## Main results

* `isEnsemble_iff_moments`: `ρ` is an ensemble over `V` iff `E[Kᵏ|ρ] < ∞` for every `k`;
* `isCompact_iff_moments`: under the entropy condition a set of ensembles is compact iff it is
  closed and `E[Kᵏ|ρ]` is bounded on it for every `k`;
* `existsUnique_entropy_max_moments`: among the ensembles with `E[Kᵏ|ρ] ≤ cₖ` for every `k` exactly
  one has the largest entropy;
* `exists_hasMixture_iff_moments`: a mixture `∑ᵢ pᵢ ρᵢ` converges iff `∑ᵢ pᵢ E[Kᵏ|ρᵢ] < ∞` for every
  `k`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces EnsembleSpace unitInterval
open scoped InnerProductSpace ENNReal NNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {κ : Type u} {a : κ → ℝ}

namespace diagonalSpace

lemma coeff_diagonalOp_pow (x : diagonalSpace a) (k : ℕ) (i : κ) :
    coeff ((diagonalOp a ^ k) x) i = (a i : ℂ) ^ k * coeff x i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, coeff_diagonalOp]
    ring

/-- The mean `⟨ψ, Kᵏ ψ⟩ = ∑ᵢ aᵢᵏ |ψᵢ|²`. -/
lemma hasSum_inner_diagonalOp_pow (x : diagonalSpace a) (k : ℕ) :
    HasSum (fun i => a i ^ k * ‖coeff x i‖ ^ 2)
      (⟪diagonalInclusion a x, diagonalInclusion a ((diagonalOp a ^ k) x)⟫_ℂ).re := by
  refine ((lp.hasSum_inner (𝕜 := ℂ) (diagonalInclusion a x)
    (diagonalInclusion a ((diagonalOp a ^ k) x))).mapL Complex.reCLM).congr_fun fun i => ?_
  change _ = (⟪coeff x i, coeff ((diagonalOp a ^ k) x) i⟫_ℂ).re
  have h1 : ⟪coeff x i, coeff ((diagonalOp a ^ k) x) i⟫_ℂ =
      ((a i ^ k * ‖coeff x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [coeff_diagonalOp_pow, RCLike.inner_apply', mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h1, Complex.ofReal_re]

lemma tsum_ofReal_pow_mul (ha : ∀ i, 0 ≤ a i) (x : diagonalSpace a) (k : ℕ) :
    ∑' i, ENNReal.ofReal (a i ^ k) * ‖⟪diagonalBasis κ i, diagonalInclusion a x⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal
        (⟪diagonalInclusion a x, diagonalInclusion a ((diagonalOp a ^ k) x)⟫_ℂ).re := by
  have h1 := hasSum_inner_diagonalOp_pow x k
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (pow_nonneg (ha i) k) (sq_nonneg _)) h1.summable]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_mul (pow_nonneg (ha i) k), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    inner_diagonalBasis]
  rfl

end diagonalSpace

open diagonalSpace

variable (a) in
/-- The average `E[Kᵏ|ρ]` of a power of the diagonal observable. -/
def moment (k : ℕ) (ρ : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) : ℝ :=
  (expectation (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a ^ k) ρ).re

variable [Countable κ] {ι : Type*} {Y : ι → Module.End ℂ (diagonalSpace a)}
  {ρ : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}

lemma isObservable_diagonalOp_pow (k : ℕ) :
    IsObservable (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro v w
    have h1 := ih v (diagonalOp a w)
    simp only [LinearMap.comp_apply] at h1 ⊢
    rw [pow_succ, mul_apply_eq_comp, h1, ← inner_diagonalOp, ← mul_apply_eq_comp, ← pow_succ',
      pow_succ]

section Moments

variable (ha : ∀ i, 0 ≤ a i) (hY : IsStateSpace (diagonalInclusion a) Y)
  (hK : diagonalOp a ∈ algebra Y)
  (ht : topology (core (diagonalInclusion a)) Y =
    topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a)

include ha hY hK

omit [Countable κ] in
/-- The average `E[Kᵏ|ρ]` is `∑ᵢ aᵢᵏ ⟨i|ρ|i⟩`. -/
theorem energy_pow_eq_moment (hρ : IsEnsemble (diagonalInclusion a) Y ρ) (k : ℕ) :
    0 ≤ moment a k ρ ∧
      energy (diagonalBasis κ) (fun i => a i ^ k) ρ = ENNReal.ofReal (moment a k ρ) := by
  obtain ⟨κ', _, p, v, -, hp, -, hdec⟩ := hY.exists_decomposition hρ
  have hp0 := fun i => (hp i).le
  have h1 := hY.hasSum_expectation hρ (pow_mem hK k) (B := diagonalInclusion a ∘ₗ diagonalOp a ^ k)
    (fun _ => le_rfl) hp0 hdec
  have h2 : HasSum (fun i => p i *
      (⟪diagonalInclusion a (v i), diagonalInclusion a ((diagonalOp a ^ k) (v i))⟫_ℂ).re)
      (moment a k ρ) :=
    (h1.mapL Complex.reCLM).congr_fun fun i => (Complex.re_ofReal_mul _ _).symm
  have h3 : ∀ i, 0 ≤
      (⟪diagonalInclusion a (v i), diagonalInclusion a ((diagonalOp a ^ k) (v i))⟫_ℂ).re :=
    fun i => (hasSum_inner_diagonalOp_pow (v i) k).nonneg fun l =>
      mul_nonneg (pow_nonneg (ha l) k) (sq_nonneg _)
  refine ⟨h2.nonneg fun i => mul_nonneg (hp0 i) (h3 i), ?_⟩
  rw [energy_eq_tsum hp0 hdec, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (hp0 i) (h3 i)) h2.summable]
  exact tsum_congr fun i => by rw [ENNReal.ofReal_mul (hp0 i), tsum_ofReal_pow_mul ha]

omit [Countable κ] in
/-- `M_{Kᵏ}(ρ) = E[K²ᵏ|ρ]`. -/
theorem meanSq_diagonalOp_pow (hρ : IsEnsemble (diagonalInclusion a) Y ρ) (k : ℕ) :
    meanSq (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a ^ k) ρ =
      ENNReal.ofReal (moment a (2 * k) ρ) := by
  obtain ⟨κ', _, p, v, -, hp, -, hdec⟩ := hY.exists_decomposition hρ
  have hp0 := fun i => (hp i).le
  rw [← (energy_pow_eq_moment ha hY hK hρ (2 * k)).2, energy_eq_tsum hp0 hdec,
    hY.meanSq_eq_tsum_of_mem (pow_mem hK k) hp0 hdec fun _ _ => rfl]
  refine tsum_congr fun i => ?_
  congr 1
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun l => ?_
  change ‖coeff _ l‖ₑ ^ 2 = _
  rw [coeff_diagonalOp_pow, inner_diagonalBasis, eNorm_mul, eNorm_pow, mul_pow, ← pow_mul,
    mul_comm k 2, ENNReal.ofReal_pow (ha l), ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (ha l)]
  rfl

include ht

/-- Every `M_A`, `A ∈ 𝒜`, is bounded by finitely many averages of powers of `K`. -/
theorem exists_meanSq_le {A : Module.End ℂ (diagonalSpace a)} (hA : A ∈ algebra Y) :
    ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ρ, IsEnsemble (diagonalInclusion a) Y ρ →
      meanSq (diagonalInclusion a) (diagonalInclusion a ∘ₗ A) ρ ≤
        ENNReal.ofReal (C * ∑ k ∈ s, moment a (2 * k) ρ) := by
  obtain ⟨B, hB, hAB⟩ := (isStateSpace_diagonal (a := a)).exists_norm_le_of_topology_eq ht hA
  obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hB
  set s := Finset.range (q.natDegree + 1)
  set D := ∑ k ∈ s, ‖q.coeff k‖ ^ 2
  refine ⟨s, D, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun ρ hρ => ?_⟩
  obtain ⟨κ', _, p, v, -, hp, -, hdec⟩ := hY.exists_decomposition hρ
  have hp0 := fun i => (hp i).le
  -- the bound for one state, by the Cauchy–Schwarz inequality
  have h1 : ∀ v, ‖diagonalInclusion a (A v)‖ₑ ^ 2 ≤ ENNReal.ofReal D *
      ∑ k ∈ s, ‖diagonalInclusion a ((diagonalOp a ^ k) v)‖ₑ ^ 2 := fun v => by
    have h2 : ‖diagonalInclusion a (A v)‖ ^ 2 ≤
        D * ∑ k ∈ s, ‖diagonalInclusion a ((diagonalOp a ^ k) v)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((hAB v).trans (norm_aeval_le q v)) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (f := fun k => ‖diagonalInclusion a ((diagonalOp a ^ k) v)‖ ^ 2)
        fun k _ => sq_nonneg _] at h3
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h3
  have h4 : ENNReal.ofReal (D * ∑ k ∈ s, moment a (2 * k) ρ) = ENNReal.ofReal D *
      ∑ k ∈ s, meanSq (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a ^ k) ρ := by
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun k _ => (energy_pow_eq_moment ha hY hK hρ _).1]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (meanSq_diagonalOp_pow ha hY hK hρ k).symm
  rw [h4, hY.meanSq_eq_tsum_of_mem hA hp0 hdec fun _ _ => rfl]
  have h5 : ∀ k, meanSq (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a ^ k) ρ = _ :=
    fun k => hY.meanSq_eq_tsum_of_mem (pow_mem hK k) hp0 hdec fun _ _ => rfl
  simp only [h5]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => (mul_le_mul_right (h1 (v i)) _).trans (le_of_eq ?_)
  rw [mul_left_comm, Finset.mul_sum]

/-- **The ensembles over `V`, by the moments of `K`**: a density operator `ρ` is an ensemble over
`V` if and only if `E[Kᵏ|ρ] = ∑ᵢ aᵢᵏ ⟨i|ρ|i⟩` is finite for every `k`. -/
theorem isEnsemble_iff_moments (hρ : IsDensityOperator ρ) :
    IsEnsemble (diagonalInclusion a) Y ρ ↔
      ∀ k : ℕ, energy (diagonalBasis κ) (fun i => a i ^ k) ρ ≠ ⊤ := by
  constructor
  · intro hE k
    rw [(energy_pow_eq_moment ha hY hK hE k).2]
    exact ENNReal.ofReal_ne_top
  · intro hE
    rw [isEnsemble_iff_of_topology_eq isStateSpace_diagonal hY ht,
      (isFullGenerator_diagonal ha).isEnsemble_iff_energy_ne_top isStateSpace_diagonal
        isEigenbasis_closureOp_one_add hρ]
    intro k
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ k))
      (ENNReal.add_ne_top.2 ⟨hE 0, hE k⟩)) ?_
    rw [energy, energy, energy, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (pow_nonneg (ha i) _) (pow_nonneg (ha i) _),
      ← ENNReal.ofReal_mul (pow_nonneg zero_le_two k)]
    rw [pow_zero]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_add_pow_le (ha i) k)) _

omit ha hK ht in
/-- The average of `Kᵏ` is continuous on the ensembles. -/
theorem continuous_moment (k : ℕ) :
    Continuous fun ρ : Ensembles (diagonalInclusion a) Y => moment a k ρ.1 :=
  Complex.continuous_re.comp (hY.continuous_expectation (isObservable_diagonalOp_pow k))

/-- **Compactness, by the moments of `K`.** Under the entropy condition a set of ensembles is
compact if and only if it is closed and the averages of every `Kᵏ` are bounded on it. -/
theorem isCompact_iff_moments (hc : EntropyCondition (diagonalInclusion a) Y)
    {S : Set (Ensembles (diagonalInclusion a) Y)} : IsCompact S ↔
      IsClosed S ∧ ∀ k : ℕ, ∃ c : ℝ, ∀ ρ ∈ S, moment a k ρ.1 ≤ c := by
  constructor
  · intro hS
    refine ⟨((hY.isCompact_ensembles_iff hc).1 hS).1, fun k => ?_⟩
    obtain ⟨c, hcb⟩ := (hS.image (continuous_moment hY k)).bddAbove
    exact ⟨c, fun ρ hρ => hcb ⟨ρ, hρ, rfl⟩⟩
  · rintro ⟨hcl, hb⟩
    refine (hY.isCompact_ensembles_iff hc).2 ⟨hcl, fun A hA => ?_⟩
    obtain ⟨s, C, hC, hs⟩ := exists_meanSq_le ha hY hK ht hA
    choose c hcb using hb
    refine ⟨(C * ∑ k ∈ s, c (2 * k)).toNNReal, fun ρ hρ => (hs _ ρ.2).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => hcb _ ρ hρ) hC)

variable [Nonempty κ]

omit [Countable κ] ha hY hK ht in
lemma nontrivial_l2 : Nontrivial ℓ²(κ, ℂ) :=
  ⟨⟨diagonalBasis κ (Classical.arbitrary κ), 0, (diagonalBasis κ).orthonormal.ne_zero _⟩⟩

/-- **The largest entropy.** Let the entropy condition hold, and let there be ensembles with
`E[Kᵏ|ρ] ≤ cₖ` for every `k`. Then exactly one of them has the largest entropy. -/
theorem existsUnique_entropy_max_moments (hc : EntropyCondition (diagonalInclusion a) Y) (c : ℕ → ℝ)
    (hne : ∃ ρ : hY.FiniteEntropyEnsembles, ∀ k, moment a k ρ.1 ≤ c k) :
    ∃! ρ : hY.FiniteEntropyEnsembles, (∀ k, moment a k ρ.1 ≤ c k) ∧
      ∀ τ : hY.FiniteEntropyEnsembles, (∀ k, moment a k τ.1 ≤ c k) →
        hY.finiteEntropy τ ≤ hY.finiteEntropy ρ := by
  have := nontrivial_l2 (κ := κ)
  set S := {ρ : hY.FiniteEntropyEnsembles | ∀ k, moment a k ρ.1 ≤ c k}
  have hcont : ∀ k, Continuous fun ρ : hY.FiniteEntropyEnsembles => moment a k ρ.1 := fun k =>
    (continuous_moment hY k).comp hY.continuous_toEnsembles
  have hcl : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (hcont k) continuous_const
  have hcomp : IsCompact S := by
    rw [(hY.isEmbedding_toEnsembles hc).isCompact_iff, isCompact_iff_moments ha hY hK ht hc]
    refine ⟨(hY.isHomeomorph_toEnsembles hc).isClosedMap _ hcl, fun k => ⟨c k, ?_⟩⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact hτ k
  have hconv : IsMixConvex S := fun p ρ τ hρ hτ k => by
    have h1 : moment a k (mix p ρ τ).1 = p * moment a k ρ.1 + (1 - p) * moment a k τ.1 := by
      have h2 := hY.expectation_mix (isObservable_diagonalOp_pow (a := a) k) p ρ τ
      rw [moment, h2, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      have h3 : (1 - (p : ℝ)) • expectation (diagonalInclusion a)
          (diagonalInclusion a ∘ₗ diagonalOp a ^ k) τ.1 = ((1 - p : ℝ) : ℂ) * _ :=
        Complex.real_smul
      rw [h3, Complex.re_ofReal_mul]
      rfl
    rw [h1]
    have h4 := mul_le_mul_of_nonneg_left (hρ k) p.2.1
    have h5 := mul_le_mul_of_nonneg_left (hτ k) (sub_nonneg.2 p.2.2)
    linarith
  exact existsUnique_forall_entropy_le hcomp hconv hne

omit [Nonempty κ] in
/-- **Mixtures, by the moments of `K`.** Under the entropy condition a mixture `∑ᵢ pᵢ ρᵢ` of
infinitely many ensembles converges if and only if `∑ᵢ pᵢ E[Kᵏ|ρᵢ] < ∞` for every `k`. -/
theorem exists_hasMixture_iff_moments (hc : EntropyCondition (diagonalInclusion a) Y) (p : Weights)
    (e : ℕ → hY.FiniteEntropyEnsembles) :
    (∃ m, p.HasMixture e m) ↔ ∀ k : ℕ, Summable fun i => p i * moment a k (e i).1 := by
  rw [hY.exists_hasMixture_iff_of_entropyCondition p e hc]
  have hE : ∀ i, IsEnsemble (diagonalInclusion a) Y (e i).1 := fun i => (e i).2.1
  have h0 : ∀ i k, 0 ≤ moment a k (e i).1 := fun i k => (energy_pow_eq_moment ha hY hK (hE i) k).1
  have hp0 : ∀ i, 0 ≤ p i := fun i => p.nonneg i
  have hmean : ∀ i k, hY.mean (diagonalOp a ^ k) (e i) = moment a (2 * k) (e i).1 := fun i k => by
    rw [IsStateSpace.mean, meanSq_diagonalOp_pow ha hY hK (hE i), ENNReal.toReal_ofReal (h0 i _)]
  constructor
  · intro hs k
    -- `E[Kᵏ|ρ] ≤ 1 + E[K²ᵏ|ρ]`
    have h1 := (hs _ (one_mem _)).add (hs _ (pow_mem hK k))
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp0 i) (h0 i k)) (fun i => ?_) h1
    have h2 : hY.mean 1 (e i) = moment a 0 (e i).1 := by simpa using hmean i 0
    rw [h2, hmean, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hp0 i)
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (h0 i _) (h0 i _)),
      ENNReal.ofReal_add (h0 i _) (h0 i _), ← (energy_pow_eq_moment ha hY hK (hE i) _).2,
      ← (energy_pow_eq_moment ha hY hK (hE i) _).2, ← (energy_pow_eq_moment ha hY hK (hE i) _).2,
      energy, energy, energy, ← _root_.tsum_add]
    refine tsum_le_tsum fun l => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (pow_nonneg (ha l) _) (pow_nonneg (ha l) _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [pow_zero, mul_comm 2 k, pow_mul]
    nlinarith [sq_nonneg (a l ^ k - 1), pow_nonneg (ha l) k]
  · intro hs A hA
    obtain ⟨s, C, hC, hsb⟩ := exists_meanSq_le ha hY hK ht hA
    have h1 : Summable fun i => C * ∑ k ∈ s, p i * moment a (2 * k) (e i).1 :=
      (summable_sum fun k _ => hs (2 * k)).mul_left C
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp0 i) (hY.mean_nonneg _ _))
      (fun i => ?_) h1
    have h2 : 0 ≤ C * ∑ k ∈ s, moment a (2 * k) (e i).1 :=
      mul_nonneg hC (Finset.sum_nonneg fun k _ => h0 i _)
    have h3 := ENNReal.toReal_le_of_le_ofReal h2 (hsb _ (hE i))
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 (hp0 i)

end Moments

end QuantumEnsembles
