/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.SpecificLimits.FinsuppGeometric
public import SchwartzEnsembles.FreeField.Fields
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalMoments

/-!
# The free scalar field: entropy and the ensemble space

Theorem 9 (1)–(3), Theorem 10 and Corollary 11 of the note "The free massive scalar field as a
quantum vector space" (`book-problems/QF1/QF1.tex`), for arbitrary values `h j ≥ c > 0` of the
one-particle observable and countably many modes. The numbers for the oscillator in `ℝ³` are in
`SchwartzEnsembles.FreeField.Oscillator`.

## Main results

* `hasProd_partition`: **Theorem 9 (1)**, `tr e^{-βD} = ∏ⱼ (1 - e^{-β hⱼ})⁻¹`;
* `gibbsSum_fockOp_le`, `entropyCondition_fock_of_summable`: **Theorem 9 (2)**,
  `tr e^{-D²} ≤ e^{1/4} Z(1)`, so the entropy condition holds with `A = D`, if `∑ⱼ e^{-hⱼ} < ∞`;
* `entropy_le`, `isEnsemble_thermal`, `entropy_thermal`: **Theorem 9 (3)**,
  `S(ρ) ≤ β E[D|ρ] + log Z(β)`, with equality for the thermal ensemble of `D`;
* `ncard_fock_le`, `entropyCondition_fock_iff`: **Theorem 10**, finite entropy for the field is the
  same as finite entropy for one particle;
* `isEnsemble_fock_iff`, `ensembleSpaceFock`, `continuous_entropy_fock`, `isClosedEmbedding_fock`,
  `isCompact_fock_iff`, `existsUnique_entropy_max_fock`, `exists_hasMixture_fock_iff`:
  **Corollary 11**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp EnsembleSpace unitInterval
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} {β ħ : ℝ}

/-! ### The partition function -/

/-- `e^{-β D}` on the occupation number `n` is `∏ⱼ (e^{-β hⱼ})^{nⱼ}`. -/
lemma exp_neg_mul_fockValue (n : ι →₀ ℕ) :
    Real.exp (-(β * fockValue h n)) = n.prod fun j k => Real.exp (-(β * h j)) ^ k := by
  rw [fockValue, weight_eq_sum_support, Finsupp.prod, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- `Z(β) = tr e^{-β D}`. -/
def partition (h : ι → ℝ) (β : ℝ) : ℝ := ∑' n : ι →₀ ℕ, Real.exp (-(β * fockValue h n))

variable [IsBoundedBelow h]

lemma exp_neg_mul_lt_one (hβ : 0 < β) (j : ι) : Real.exp (-(β * h j)) < 1 := by
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos hβ (pos h j)

/-- The trace `tr e^{-β D}` is finite if `tr e^{-β h}` is. -/
theorem summable_exp_fockValue (hβ : 0 < β) (hs : Summable fun j => Real.exp (-(β * h j))) :
    Summable fun n : ι →₀ ℕ => Real.exp (-(β * fockValue h n)) := by
  simp only [exp_neg_mul_fockValue]
  exact Real.summable_finsupp_prod_pow (fun _ => (Real.exp_pos _).le) (exp_neg_mul_lt_one hβ) hs

/-- **Theorem 9 (1): the partition function** `tr e^{-β D} = ∏ⱼ (1 - e^{-β hⱼ})⁻¹`. -/
theorem hasProd_partition (hβ : 0 < β) (hs : Summable fun j => Real.exp (-(β * h j))) :
    HasProd (fun j => (1 - Real.exp (-(β * h j)))⁻¹) (partition h β) := by
  simp only [partition, exp_neg_mul_fockValue]
  exact Real.hasProd_inv_one_sub (fun _ => (Real.exp_pos _).le) (exp_neg_mul_lt_one hβ) hs

variable [Countable ι]

/-! ### The entropy condition -/

/-- **Theorem 9 (2)**: `tr e^{-D²} ≤ e^{1/4} tr e^{-D}`. -/
theorem gibbsSum_fockOp_le : gibbsSum (incl h) (incl h ∘ₗ fockOp h) 1 ≤
    ENNReal.ofReal (Real.exp (1 / 4)) *
      ∑' n : ι →₀ ℕ, ENNReal.ofReal (Real.exp (-fockValue h n)) := by
  have h1 : gibbsSum (incl h) (incl h ∘ₗ fockOp h) 1 ≤
      partitionFn (fun n => fockValue h n ^ 2) 1 := by
    refine gibbsSum_le_partitionFn (b := diagonalBasis (ι →₀ ℕ)) zero_le_one
      (fun n => sq_nonneg _) fun v => le_of_eq ?_
    rw [tsum_ofReal_pow_mul fockValue_nonneg v 2, pow_two, mul_apply_eq_comp, ← inner_diagonalOp,
      inner_self_eq_norm_sq_to_K]
    have h2 : (((‖incl h (fockOp h v)‖ : ℝ) : ℂ) ^ 2).re = ‖incl h (fockOp h v)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    refine (congrArg ENNReal.ofReal h2).trans ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  refine h1.trans ?_
  rw [partitionFn, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith [sq_nonneg (fockValue h n - 1 / 2)]

/-- **Theorem 9 (2): `V` satisfies the entropy condition**, with `A = D`, if `tr e^{-h} < ∞` for one
particle. -/
theorem entropyCondition_fock_of_summable (hs : Summable fun j => Real.exp (-h j)) :
    EntropyCondition (incl h) (fieldObs h ħ) := by
  refine ⟨fockOp h, fockOp_mem_algebra, ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ?_) gibbsSum_fockOp_le⟩
  have h1 := summable_exp_fockValue (h := h) one_pos (by simpa using hs)
  simp only [one_mul] at h1
  exact h1.tsum_ofReal_ne_top

/-- The number of the occupation numbers with `D ≤ E`. -/
abbrev fockCount (h : ι → ℝ) (E : ℝ) : ℕ := {n : ι →₀ ℕ | fockValue h n ≤ E}.ncard

omit [IsBoundedBelow h] [Countable ι] in
/-- **Theorem 10, the count**: `n_h(E) ≤ n_D(E) ≤ (n_h(E) + 1)^{E/c}`, if `hⱼ ≥ c > 0`. Here `E/c`
is rounded down. -/
theorem ncard_fock_le {c : ℝ} (hc : 0 < c) (hj : ∀ j, c ≤ h j) {E : ℝ}
    (hE : {j | h j ≤ E}.Finite) : {j | h j ≤ E}.ncard ≤ fockCount h E ∧
      fockCount h E ≤ ({j | h j ≤ E}.ncard + 1) ^ ⌊E / c⌋₊ := by
  obtain ⟨h1, h2⟩ := ncard_setOf_weight_le_le hc hj hE
  exact ⟨(ncard_setOf_le_le_ncard_setOf_weight_le h1).2, h2⟩

/-- **Theorem 10: from one particle to the field.** All ensembles over the space `V` of the field
have finite entropy if and only if all ensembles over the one-particle states, with the observable
`h`, do. -/
theorem forall_entropy_ne_top_fock_iff :
    (∀ ρ, IsEnsemble (incl h) (fieldObs h ħ) ρ → vonNeumannEntropy ρ ≠ ⊤) ↔
      ∀ ρ, IsEnsemble (diagonalInclusion h) (fun _ : Unit => diagonalOp h) ρ →
        vonNeumannEntropy ρ ≠ ⊤ := by
  have h1 : ∀ ρ, IsEnsemble (incl h) (fieldObs h ħ) ρ ↔
      IsEnsemble (incl h) (fun _ : Unit => fockOp h) ρ := fun ρ =>
    isEnsemble_iff_of_topology_eq isStateSpace_diagonal isStateSpace_fock topology_field_eq
  simp only [h1]
  rw [forall_entropy_ne_top_diagonal_iff fockValue_nonneg,
    forall_entropy_ne_top_diagonal_iff fun j => (pos h j).le]
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
  constructor
  · rintro ⟨C, k, hC⟩
    refine ⟨C, k, fun E hE => ?_⟩
    obtain ⟨h2, h3⟩ := hC E hE
    obtain ⟨h4, h5⟩ := ncard_setOf_le_le_ncard_setOf_weight_le h2
    refine ⟨h4, le_trans ?_ h3⟩
    rcases Nat.eq_zero_or_pos {j | h j ≤ E}.ncard with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h5)
  · rintro ⟨C, k, hC⟩
    refine ⟨c⁻¹ * (|C| + Real.log 2), k + 1, fun E hE => ?_⟩
    obtain ⟨h2, h3⟩ := hC E hE
    obtain ⟨h4, h5⟩ := ncard_setOf_weight_le_le hc hj h2
    refine ⟨h4, ?_⟩
    set N := {j | h j ≤ E}.ncard
    have hE0 : 0 < E := one_pos.trans_le hE
    have hEk : 1 ≤ E ^ k := one_le_pow₀ hE
    -- `log (N + 1) ≤ log 2 + C Eᵏ`
    have h6 : Real.log ((N : ℝ) + 1) ≤ (|C| + Real.log 2) * E ^ k := by
      have h7 : Real.log 2 ≤ Real.log 2 * E ^ k := le_mul_of_one_le_right (Real.log_nonneg (by
        norm_num)) hEk
      have h8 : 0 ≤ |C| * E ^ k := by positivity
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero, zero_add, Real.log_one]
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        positivity
      · have h9 : (1 : ℝ) ≤ N := by exact_mod_cast h0
        have h10 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul two_ne_zero (by positivity)] at h10
        have h11 : C * E ^ k ≤ |C| * E ^ k := by gcongr; exact le_abs_self C
        linarith
    have h12 : (0 : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have h13 : Real.log ({n : ι →₀ ℕ | weight h n ≤ E}.ncard) ≤
        ⌊E / c⌋₊ * Real.log ((N : ℝ) + 1) := by
      rw [← Real.log_pow]
      rcases Nat.eq_zero_or_pos {n : ι →₀ ℕ | weight h n ≤ E}.ncard with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero, Real.log_pow]
        positivity
      · refine Real.log_le_log (Nat.cast_pos.2 h0) ?_
        exact_mod_cast h5
    refine h13.trans ?_
    calc (⌊E / c⌋₊ : ℝ) * Real.log ((N : ℝ) + 1)
        ≤ E / c * ((|C| + Real.log 2) * E ^ k) :=
          mul_le_mul (Nat.floor_le (by positivity)) h6 h12 (by positivity)
      _ = c⁻¹ * (|C| + Real.log 2) * E ^ (k + 1) := by rw [div_eq_inv_mul, pow_succ]; ring

/-- **Theorem 10**, in terms of the entropy condition. -/
theorem entropyCondition_fock_iff : EntropyCondition (incl h) (fieldObs h ħ) ↔
    EntropyCondition (diagonalInclusion h) fun _ : Unit => diagonalOp h := by
  rw [isStateSpace_fock.entropyCondition_iff, isStateSpace_diagonal.entropyCondition_iff]
  exact forall_entropy_ne_top_fock_iff

/-! ### The entropy and the average of `D` -/

variable {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}

lemma energy_one_eq_moment (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    0 ≤ moment (fockValue h) 1 ρ ∧
      QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h) ρ =
        ENNReal.ofReal (moment (fockValue h) 1 ρ) := by
  have h1 := energy_pow_eq_moment fockValue_nonneg isStateSpace_fock fockOp_mem_algebra hρ 1
  simpa only [pow_one] using h1

/-- **Theorem 9 (3)**: `S(ρ) ≤ β E[D|ρ] + log Z(β)` for every ensemble `ρ` over `V`. -/
theorem entropy_le (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) (hβ : 0 < β)
    (hs : Summable fun j => Real.exp (-(β * h j))) :
    (vonNeumannEntropy ρ).toReal ≤ β * moment (fockValue h) 1 ρ + Real.log (partition h β) := by
  obtain ⟨h0, h1⟩ := energy_one_eq_moment hρ
  have h2 := toReal_vonNeumannEntropy_le (b := diagonalBasis (ι →₀ ℕ)) hρ.1 fockValue_nonneg hβ.le
    (summable_exp_fockValue hβ hs) (by rw [h1]; exact ENNReal.ofReal_ne_top)
  rwa [h1, ENNReal.toReal_ofReal h0] at h2

/-- The thermal state `e^{-β D} / Z(β)` of `D`. -/
abbrev thermal (h : ι → ℝ) (β : ℝ) : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  thermalState (diagonalBasis (ι →₀ ℕ)) (fockValue h) β

/-- **Example 12: the thermal states of `D` are ensembles over `V`.** -/
theorem isEnsemble_thermal (hs : ∀ β > 0, Summable fun j => Real.exp (-(β * h j))) (hβ : 0 < β) :
    IsEnsemble (incl h) (fieldObs h ħ) (thermal h β) := by
  have hZ := summable_exp_fockValue hβ (hs β hβ)
  rw [isEnsemble_iff_moments fockValue_nonneg isStateSpace_fock fockOp_mem_algebra topology_field_eq
    (isDensityOperator_thermalState hZ)]
  intro k
  rw [energy_thermalState hZ]
  set Z := ∑' n : ι →₀ ℕ, Real.exp (-(β * fockValue h n))
  have hZ0 : 0 < Z := hZ.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  -- `xᵏ e^{-βx} ≤ k! (2/β)ᵏ e^{-βx/2}`
  have h1 := summable_exp_fockValue (half_pos hβ) (hs _ (half_pos hβ))
  have h2 : Summable fun n : ι →₀ ℕ =>
      fockValue h n ^ k * (Real.exp (-(β * fockValue h n)) / Z) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (fockValue_nonneg n) k)
      (div_nonneg (Real.exp_pos _).le hZ0.le)) (fun n => ?_)
        (h1.mul_left ((2 / β) ^ k * k.factorial / Z))
    have h3 := Real.pow_div_factorial_le_exp (β / 2 * fockValue h n)
      (mul_nonneg (half_pos hβ).le (fockValue_nonneg n)) k
    have h4 : fockValue h n ^ k ≤
        (2 / β) ^ k * k.factorial * Real.exp (β / 2 * fockValue h n) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at h3
      have h5 : fockValue h n ^ k = (2 / β) ^ k * ((β / 2) ^ k * fockValue h n ^ k) := by
        rw [← mul_assoc, ← mul_pow]
        field_simp
        simp
      rw [h5, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h3.trans (le_of_eq (mul_comm _ _))) (by positivity)
    have h6 : Real.exp (β / 2 * fockValue h n) * Real.exp (-(β * fockValue h n)) =
        Real.exp (-(β / 2 * fockValue h n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc fockValue h n ^ k * (Real.exp (-(β * fockValue h n)) / Z)
        ≤ (2 / β) ^ k * k.factorial * Real.exp (β / 2 * fockValue h n) *
            (Real.exp (-(β * fockValue h n)) / Z) :=
          mul_le_mul_of_nonneg_right h4 (div_nonneg (Real.exp_pos _).le hZ0.le)
      _ = (2 / β) ^ k * k.factorial / Z *
            (Real.exp (β / 2 * fockValue h n) * Real.exp (-(β * fockValue h n))) := by ring
      _ = _ := by rw [h6]
  refine ne_of_eq_of_ne (tsum_congr fun n => ?_) h2.tsum_ofReal_ne_top
  rw [ENNReal.ofReal_mul (pow_nonneg (fockValue_nonneg n) k)]

/-- **Theorem 9 (3), equality** for the thermal ensemble of `D`: `S = β E[D] + log Z(β)`. -/
theorem entropy_thermal (hs : ∀ β > 0, Summable fun j => Real.exp (-(β * h j))) (hβ : 0 < β) :
    (vonNeumannEntropy (thermal h β)).toReal =
      β * moment (fockValue h) 1 (thermal h β) + Real.log (partition h β) := by
  obtain ⟨h0, h1⟩ := energy_one_eq_moment (isEnsemble_thermal (ħ := 1) hs hβ)
  have h2 := toReal_vonNeumannEntropy_thermalState (b := diagonalBasis (ι →₀ ℕ)) fockValue_nonneg
    hβ.le (summable_exp_fockValue hβ (hs β hβ)) (by rw [h1]; exact ENNReal.ofReal_ne_top)
  rwa [h1, ENNReal.toReal_ofReal h0] at h2

/-! ### The ensemble space -/

instance : Nontrivial ℓ²(ι →₀ ℕ, ℂ) := nontrivial_l2

/-- **Corollary 11 (1)**: a density operator `ρ` on Fock space is an ensemble over `V` if and only
if `E[Dᵏ|ρ] = ∑ₙ (∑ⱼ nⱼ hⱼ)ᵏ ⟨n|ρ|n⟩` is finite for every `k`. -/
theorem isEnsemble_fock_iff (hρ : IsDensityOperator ρ) : IsEnsemble (incl h) (fieldObs h ħ) ρ ↔
    ∀ k : ℕ, QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fun n => fockValue h n ^ k) ρ ≠ ⊤ :=
  isEnsemble_iff_moments fockValue_nonneg isStateSpace_fock fockOp_mem_algebra topology_field_eq hρ

/-- **Corollary 11 (2)**: under the entropy condition the ensembles over `V`, with the topology of
the averages (`topology_fock_eq_averageTopology`), satisfy the axioms of ensemble, mixture and
entropy of the book. The entropy is the von Neumann entropy. -/
@[implicit_reducible]
def ensembleSpaceFock (hc : EntropyCondition (incl h) (fieldObs h ħ)) :
    letI := (isStateSpace_fock (h := h) (ħ := ħ)).convexSpaceEnsembles
    EnsembleSpace (Ensembles (incl h) (fieldObs h ħ)) :=
  isStateSpace_fock.ensembleSpaceEnsembles hc

/-- **Corollary 11 (2), the topology**: it is the coarsest one in which the averages of all
observables on `V` are continuous. -/
theorem topology_fock_eq_averageTopology :
    (inferInstance : TopologicalSpace (Ensembles (incl h) (fieldObs h ħ))) =
      averageTopology (incl h) (fieldObs h ħ) :=
  isStateSpace_fock.topology_eq_averageTopology

/-- **Corollary 11 (2), the entropy**: under the entropy condition it is a continuous function of
the averages. -/
theorem continuous_entropy_fock (hc : EntropyCondition (incl h) (fieldObs h ħ)) :
    Continuous fun ρ : Ensembles (incl h) (fieldObs h ħ) => (vonNeumannEntropy ρ.1).toReal :=
  isStateSpace_fock.continuous_entropy_ensembles hc

/-- **Corollary 11 (3)**: the ensembles over `V` are a closed convex set in the complete locally
convex space `W(V)` of the multiples of differences of ensembles. -/
theorem isClosedEmbedding_fock :
    IsClosedEmbedding (isStateSpace_fock (h := h) (ħ := ħ)).toDifference ∧
      Convex ℝ (Set.range (isStateSpace_fock (h := h) (ħ := ħ)).toDifference) ∧
        CompleteSpace (isStateSpace_fock (h := h) (ħ := ħ)).DifferenceSpace ∧
          LocallyConvexSpace ℝ (isStateSpace_fock (h := h) (ħ := ħ)).DifferenceSpace :=
  ⟨isStateSpace_fock.isClosedEmbedding_toDifference, isStateSpace_fock.convex_range_toDifference,
    inferInstance, inferInstance⟩

/-- **Corollary 11 (4)**: under the entropy condition, a set of ensembles over `V` is compact if and
only if it is closed and the averages of every `Dᵏ` are bounded on it. -/
theorem isCompact_fock_iff (hc : EntropyCondition (incl h) (fieldObs h ħ))
    {S : Set (Ensembles (incl h) (fieldObs h ħ))} : IsCompact S ↔
      IsClosed S ∧ ∀ k : ℕ, ∃ c : ℝ, ∀ ρ ∈ S, moment (fockValue h) k ρ.1 ≤ c :=
  isCompact_iff_moments fockValue_nonneg isStateSpace_fock fockOp_mem_algebra topology_field_eq hc

/-- The vacuum, as an ensemble over `V`. -/
def vacuum (h : ι → ℝ) [IsBoundedBelow h] (ħ : ℝ) :
    (isStateSpace_fock (h := h) (ħ := ħ)).FiniteEntropyEnsembles :=
  isStateSpace_fock.pureEnsemble (occ h 0) (by
    rw [diagonalInclusion_basisState]
    exact (diagonalBasis _).orthonormal.1 0)

/-- In the vacuum the averages of all `Dᵏ` with `k ≥ 1` vanish, and that of `D⁰` is `1`. -/
theorem moment_vacuum (k : ℕ) :
    moment (fockValue h) k (vacuum h ħ).1 = if k = 0 then 1 else 0 := by
  classical
  have h1 := (vacuum h ħ).2.1
  obtain ⟨h2, h3⟩ := energy_pow_eq_moment fockValue_nonneg isStateSpace_fock fockOp_mem_algebra h1 k
  rw [energy_eq_tsum (κ' := Unit) (p := fun _ => 1) (φ := fun _ => incl h (occ h 0))
    (fun _ => zero_le_one) (fun x => by
      simp only [Complex.ofReal_one, one_smul]
      exact hasSum_unique fun _ : Unit => Wigner.proj (incl h (occ h 0)) x)] at h3
  have h4 : ∀ n, ‖⟪diagonalBasis (ι →₀ ℕ) n, incl h (occ h 0)⟫_ℂ‖ₑ ^ 2 =
      if n = 0 then 1 else 0 := fun n => by
    rw [inner_diagonalBasis]
    change ‖coeff (occ h 0) n‖ₑ ^ 2 = _
    rw [coeff_basisState]
    split_ifs <;> simp
  rw [tsum_fintype (L := .unconditional _)] at h3
  simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.ofReal_one, one_mul, h4] at h3
  rw [tsum_eq_single 0 fun n hn => by simp [hn]] at h3
  have h5 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_ofReal h2] at h5
  rw [← h5]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, fockValue]

/-- **Corollary 11 (4), the largest entropy**: let the entropy condition hold, and let `c₀ ≥ 1` and
`cₖ ≥ 0`. Among the ensembles over `V` with `E[Dᵏ|ρ] ≤ cₖ` for every `k` exactly one has the largest
entropy. -/
theorem existsUnique_entropy_max_fock (hc : EntropyCondition (incl h) (fieldObs h ħ)) (c : ℕ → ℝ)
    (hc0 : 1 ≤ c 0) (hck : ∀ k, 0 ≤ c k) :
    ∃! ρ : (isStateSpace_fock (h := h) (ħ := ħ)).FiniteEntropyEnsembles,
      (∀ k, moment (fockValue h) k ρ.1 ≤ c k) ∧
        ∀ τ : (isStateSpace_fock (h := h) (ħ := ħ)).FiniteEntropyEnsembles,
          (∀ k, moment (fockValue h) k τ.1 ≤ c k) →
            isStateSpace_fock.finiteEntropy τ ≤ isStateSpace_fock.finiteEntropy ρ :=
  existsUnique_entropy_max_moments fockValue_nonneg isStateSpace_fock fockOp_mem_algebra
    topology_field_eq hc c ⟨vacuum h ħ, fun k => by
      rw [moment_vacuum]
      split_ifs with hk
      · rwa [hk]
      · exact hck k⟩

/-- **Corollary 11 (5)**: under the entropy condition, a mixture `∑ᵢ pᵢ ρᵢ` of infinitely many
ensembles over `V` converges if and only if `∑ᵢ pᵢ E[Dᵏ|ρᵢ] < ∞` for every `k`. -/
theorem exists_hasMixture_fock_iff (hc : EntropyCondition (incl h) (fieldObs h ħ)) (p : Weights)
    (e : ℕ → (isStateSpace_fock (h := h) (ħ := ħ)).FiniteEntropyEnsembles) :
    (∃ m, p.HasMixture e m) ↔
      ∀ k : ℕ, Summable fun i => p i * moment (fockValue h) k (e i).1 :=
  exists_hasMixture_iff_moments fockValue_nonneg isStateSpace_fock fockOp_mem_algebra
    topology_field_eq hc p e

end QuantumEnsembles.FreeField
