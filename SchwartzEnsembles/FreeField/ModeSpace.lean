/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Fields

/-!
# The quantum vector space of the fields of the modes

This file constructs the space `V₀` of Proposition 4 of the note "The free massive scalar field as a
quantum vector space" (`book-problems/QF1/QF1.tex`): the completion of the states with finitely many
particles in finitely many modes, in the topology of the semi-norms `‖A ψ‖`, where `A` is a
polynomial of the fields `Φⱼ`, `Πⱼ` of the modes.

Fock space is `ℓ²(ι →₀ ℕ)`, as in `SchwartzEnsembles.FreeField.Basic`. The space is given here by
the amplitudes: `ψ ∈ V₀` iff for every finite set `J` of modes all powers of the number of particles
in `J` are finite,

`∑ₙ (1 + ∑_{j ∈ J} nⱼ)²ᵏ |ψₙ|² < ∞` for all `J` and `k` (`modeSpace`).

That `V₀` is the completion in the note is the content of `isStateSpace_mode` (it is complete) and
`exists_seq_modeFinite` (the finite combinations are dense in it).

Every operator of the form `s ∑ⱼ (conj zⱼ aⱼ + zⱼ a†ⱼ)`, with finitely many `zⱼ ≠ 0`, is a field
`modeField ħ z`. For real `z = f` it is `∑ⱼ fⱼ Φⱼ`, and for `z = i f` it is `∑ⱼ fⱼ Πⱼ`.

## Main definitions

* `modeSpace ι`, `modeIncl ι`: the space `V₀`, and its inclusion in Fock space;
* `lowerMode j`, `raiseMode j`: the operators `aⱼ` and `a†ⱼ` on `V₀`;
* `modeField ħ z`: the fields; `ModeIndex ι`, `modeObs ι ħ`: the defining observables `Φⱼ`, `Πⱼ`,
  `I`;
* `modeFinite ι`: the states with finitely many particles in finitely many modes.

## Main results

* `isStateSpace_mode`, `isQuantumVectorSpace_mode`: **Proposition 4 (1)**, `V₀` is a quantum vector
  space;
* `exists_seq_modeFinite`: it is the completion of `modeFinite ι`;
* `modeField_mul_modeField`: `[Φ(z), Φ(w)] = i ħ ∑ⱼ Im (conj zⱼ wⱼ)`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp Complex
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u}

/-! ### The operators on amplitudes -/

/-- `(aⱼ ψ)(n) = √(nⱼ + 1) ψ(n + δⱼ)`, on arbitrary amplitudes. -/
def lowerFun (j : ι) : Module.End ℂ ((ι →₀ ℕ) → ℂ) where
  toFun ψ n := ((√((n j : ℝ) + 1) : ℝ) : ℂ) * ψ (n + single j 1)
  map_add' ψ φ := funext fun n => by simp only [Pi.add_apply]; ring
  map_smul' c ψ := funext fun n => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `(a†ⱼ ψ)(n) = √nⱼ ψ(n - δⱼ)`, on arbitrary amplitudes. -/
def raiseFun (j : ι) : Module.End ℂ ((ι →₀ ℕ) → ℂ) where
  toFun ψ n := ((√(n j : ℝ) : ℝ) : ℂ) * ψ (n - single j 1)
  map_add' ψ φ := funext fun n => by simp only [Pi.add_apply]; ring
  map_smul' c ψ := funext fun n => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma lowerFun_apply (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    lowerFun j ψ n = ((√((n j : ℝ) + 1) : ℝ) : ℂ) * ψ (n + single j 1) := rfl

lemma raiseFun_apply (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    raiseFun j ψ n = ((√(n j : ℝ) : ℝ) : ℂ) * ψ (n - single j 1) := rfl

lemma raiseFun_add_single (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    raiseFun j ψ (n + single j 1) = ((√((n j : ℝ) + 1) : ℝ) : ℂ) * ψ n := by
  rw [raiseFun_apply, add_tsub_cancel_right]
  simp

lemma raiseFun_eq_zero {j : ι} {n : ι →₀ ℕ} (hn : n j = 0) (ψ : (ι →₀ ℕ) → ℂ) :
    raiseFun j ψ n = 0 := by simp [raiseFun_apply, hn]

lemma lowerFun_mul_raiseFun (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    lowerFun j (raiseFun j ψ) n = ((n j : ℂ) + 1) * ψ n := by
  rw [lowerFun_apply, raiseFun_add_single, ← mul_assoc, ← ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- `a†ⱼ aⱼ` is the number of particles in the mode `j`. -/
lemma raiseFun_mul_lowerFun (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    raiseFun j (lowerFun j ψ) n = (n j : ℂ) * ψ n := by
  by_cases hn : n j = 0
  · rw [raiseFun_eq_zero hn, hn, Nat.cast_zero, zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + single j 1 := ⟨_, (sub_single_add hn).symm⟩
    rw [raiseFun_add_single, lowerFun_apply, ← mul_assoc, ← ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    simp

lemma lowerFun_mul_raiseFun_of_ne {i j : ι} (hij : i ≠ j) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    lowerFun i (raiseFun j ψ) n = raiseFun j (lowerFun i ψ) n := by
  classical
  have h1 : (n + single i 1 : ι →₀ ℕ) j = n j := by simp [hij]
  by_cases hn : n j = 0
  · rw [lowerFun_apply, raiseFun_eq_zero (h1.trans hn), raiseFun_eq_zero hn, mul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + single j 1 := ⟨_, (sub_single_add hn).symm⟩
    have h2 : (m + single j 1 : ι →₀ ℕ) i = m i := by simp [hij.symm]
    rw [raiseFun_add_single, lowerFun_apply, lowerFun_apply, h2, add_right_comm,
      raiseFun_add_single]
    have h3 : (m + single i 1 : ι →₀ ℕ) j = m j := by simp [hij]
    rw [h3]
    ring

lemma lowerFun_comm (i j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    lowerFun i (lowerFun j ψ) n = lowerFun j (lowerFun i ψ) n := by
  classical
  by_cases hij : i = j
  · rw [hij]
  · simp only [lowerFun_apply, add_right_comm n (single i 1), Finsupp.add_apply,
      single_eq_of_ne hij, single_eq_of_ne' hij, add_zero]
    ring

lemma raiseFun_comm (i j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    raiseFun i (raiseFun j ψ) n = raiseFun j (raiseFun i ψ) n := by
  classical
  by_cases hij : i = j
  · rw [hij]
  · simp only [raiseFun_apply, tsub_right_comm (a := n) (b := single i 1), Finsupp.tsub_apply,
      single_eq_of_ne hij, single_eq_of_ne' hij, tsub_zero]
    ring

lemma continuous_lowerFun (j : ι) : Continuous (lowerFun j) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

lemma continuous_raiseFun (j : ι) : Continuous (raiseFun j) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

/-- A weighted `ℓ²` bound for `aⱼ ψ`. -/
lemma tsum_lowerFun_le (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (w w' : (ι →₀ ℕ) → ℝ≥0∞)
    (h : ∀ n, ψ (n + single j 1) ≠ 0 → w n * ((n j : ℝ≥0∞) + 1) ≤ w' (n + single j 1)) :
    ∑' n, w n * ‖lowerFun j ψ n‖ₑ ^ 2 ≤ ∑' n, w' n * ‖ψ n‖ₑ ^ 2 := by
  refine le_trans (tsum_le_tsum fun n => ?_)
    (tsum_comp_le_tsum_of_injective (add_left_injective (single j 1)) _)
  rw [lowerFun_apply, eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity), ← mul_assoc]
  by_cases h0 : ψ (n + single j 1) = 0
  · simp [h0]
  · refine mul_le_mul_left (le_trans (le_of_eq ?_) (h n h0)) _
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- A weighted `ℓ²` bound for `a†ⱼ ψ`. -/
lemma tsum_raiseFun_le (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (w w' : (ι →₀ ℕ) → ℝ≥0∞)
    (h : ∀ n, ψ n ≠ 0 → w (n + single j 1) * ((n j : ℝ≥0∞) + 1) ≤ w' n) :
    ∑' n, w n * ‖raiseFun j ψ n‖ₑ ^ 2 ≤ ∑' n, w' n * ‖ψ n‖ₑ ^ 2 := by
  rw [← (add_left_injective (single j 1)).tsum_eq (f := fun n => w n * ‖raiseFun j ψ n‖ₑ ^ 2)]
  · refine tsum_le_tsum fun n => ?_
    rw [raiseFun_add_single, eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity), ← mul_assoc]
    by_cases h0 : ψ n = 0
    · simp [h0]
    · refine mul_le_mul_left (le_trans (le_of_eq ?_) (h n h0)) _
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
  · intro n hn
    by_cases h0 : n j = 0
    · simp [raiseFun_eq_zero h0] at hn
    · exact ⟨n - single j 1, sub_single_add h0⟩

/-! ### The space -/

/-- The number `∑_{j ∈ J} nⱼ` of the particles in the modes of `J`. -/
def partCount (J : Finset ι) (n : ι →₀ ℕ) : ℝ := ∑ j ∈ J, (n j : ℝ)

lemma partCount_nonneg (J : Finset ι) (n : ι →₀ ℕ) : 0 ≤ partCount J n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma partCount_mono {J K : Finset ι} (h : J ⊆ K) (n : ι →₀ ℕ) : partCount J n ≤ partCount K n :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _

lemma le_partCount {J : Finset ι} {j : ι} (h : j ∈ J) (n : ι →₀ ℕ) : (n j : ℝ) ≤ partCount J n :=
  Finset.single_le_sum (f := fun j => (n j : ℝ)) (fun _ _ => Nat.cast_nonneg _) h

lemma partCount_le_add_single (J : Finset ι) (n : ι →₀ ℕ) (j : ι) :
    partCount J n ≤ partCount J (n + single j 1) :=
  Finset.sum_le_sum fun i _ => by simp

lemma partCount_add_single_le [DecidableEq ι] (J : Finset ι) (n : ι →₀ ℕ) (j : ι) :
    partCount J (n + single j 1) ≤ partCount J n + 1 := by
  simp only [partCount, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  refine add_le_add_right ?_ _
  simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq]
  split_ifs <;> norm_num

lemma powerSum_partCount_mono {J K : Finset ι} (h : J ⊆ K) {k l : ℕ} (hkl : k ≤ l)
    (ψ : (ι →₀ ℕ) → ℂ) : powerSum (partCount J) k ψ ≤ powerSum (partCount K) l ψ := by
  refine (powerSum_mono_right (partCount_nonneg J) hkl ψ).trans (tsum_le_tsum fun n => ?_)
  have h1 := partCount_nonneg J n
  have h2 := partCount_mono h n
  gcongr

/-- `‖(1 + N_J)ᵏ aⱼ ψ‖² ≤ ‖(1 + N_{J ∪ j})ᵏ⁺¹ ψ‖²`. -/
lemma powerSum_lowerFun_le [DecidableEq ι] (J : Finset ι) (k : ℕ) (j : ι) (ψ : (ι →₀ ℕ) → ℂ) :
    powerSum (partCount J) k (lowerFun j ψ) ≤ powerSum (partCount (insert j J)) (k + 1) ψ := by
  refine tsum_lowerFun_le j ψ _ _ fun n _ => ?_
  have h0 := partCount_nonneg J n
  have h1 : (n j : ℝ≥0∞) + 1 = ENNReal.ofReal ((n j : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h2 := partCount_mono (Finset.subset_insert j J) (n + single j 1)
  have h3 := partCount_le_add_single J n j
  have h4 := le_partCount (Finset.mem_insert_self j J) (n + single j 1)
  simp only [Finsupp.add_apply, single_eq_same, Nat.cast_add, Nat.cast_one] at h4
  set c := partCount (insert j J) (n + single j 1)
  have h5 : 0 ≤ (n j : ℝ) := Nat.cast_nonneg _
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + partCount J n) ^ (2 * k) * ((n j : ℝ) + 1) ≤ (1 + c) ^ (2 * k) * (1 + c) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith)
          (pow_nonneg (by linarith) _)
    _ = (1 + c) ^ (2 * k + 1) := by ring
    _ ≤ (1 + c) ^ (2 * (k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)

/-- `‖(1 + N_J)ᵏ a†ⱼ ψ‖² ≤ 4ᵏ ‖(1 + N_{J ∪ j})ᵏ⁺¹ ψ‖²`. -/
lemma powerSum_raiseFun_le [DecidableEq ι] (J : Finset ι) (k : ℕ) (j : ι) (ψ : (ι →₀ ℕ) → ℂ) :
    powerSum (partCount J) k (raiseFun j ψ) ≤
      ENNReal.ofReal (4 ^ k) * powerSum (partCount (insert j J)) (k + 1) ψ := by
  rw [powerSum, powerSum, ← ENNReal.tsum_mul_left]
  simp only [← mul_assoc]
  refine tsum_raiseFun_le j ψ _ _ fun n _ => ?_
  have h0 := partCount_nonneg J n
  have h1 : (n j : ℝ≥0∞) + 1 = ENNReal.ofReal ((n j : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h2 := partCount_mono (Finset.subset_insert j J) n
  have h3 := partCount_add_single_le J n j
  have h4 := le_partCount (Finset.mem_insert_self j J) n
  have h6 := partCount_nonneg J (n + single j 1)
  set c := partCount (insert j J) n
  have h5 : 0 ≤ (n j : ℝ) := Nat.cast_nonneg _
  rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + partCount J (n + single j 1)) ^ (2 * k) * ((n j : ℝ) + 1)
      ≤ (2 * (1 + c)) ^ (2 * k) * (1 + c) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith)
          (pow_nonneg (by linarith) _)
    _ = 4 ^ k * (1 + c) ^ (2 * k + 1) := by rw [mul_pow, pow_mul 2 2 k]; norm_num; ring
    _ ≤ 4 ^ k * (1 + c) ^ (2 * (k + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)

lemma powerSum_add_le {κ : Type*} (a : κ → ℝ) (k : ℕ) (ψ φ : κ → ℂ) :
    powerSum a k (ψ + φ) ≤ 2 * (powerSum a k ψ + powerSum a k φ) := by
  rw [powerSum, powerSum, powerSum, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h1 : ‖(ψ + φ) n‖ₑ ^ 2 ≤ 2 * (‖ψ n‖ₑ ^ 2 + ‖φ n‖ₑ ^ 2) := by
    have h2 : ‖(ψ + φ) n‖ ^ 2 ≤ 2 * (‖ψ n‖ ^ 2 + ‖φ n‖ ^ 2) := by
      have h3 := norm_add_le (ψ n) (φ n)
      rw [Pi.add_apply]
      nlinarith [sq_nonneg (‖ψ n‖ - ‖φ n‖), norm_nonneg (ψ n + φ n)]
    have h3 := ENNReal.ofReal_le_ofReal h2
    rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm,
      ENNReal.ofReal_ofNat] at h3
  calc _ ≤ ENNReal.ofReal ((1 + a n) ^ (2 * k)) * (2 * (‖ψ n‖ₑ ^ 2 + ‖φ n‖ₑ ^ 2)) :=
        mul_le_mul_right h1 _
    _ = _ := by ring

lemma powerSum_smul {κ : Type*} (a : κ → ℝ) (k : ℕ) (c : ℂ) (ψ : κ → ℂ) :
    powerSum a k (c • ψ) = ‖c‖ₑ ^ 2 * powerSum a k ψ := by
  rw [powerSum, powerSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
  ring

variable (ι) in
/-- **The space `V₀`**: the states for which all powers of the number of particles in every finite
set of modes are finite. -/
def modeSpace : Submodule ℂ ((ι →₀ ℕ) → ℂ) where
  carrier := {ψ | ∀ (J : Finset ι) (k : ℕ), powerSum (partCount J) k ψ ≠ ⊤}
  zero_mem' J k := by simp [powerSum]
  add_mem' hψ hφ J k := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨hψ J k, hφ J k⟩)) (powerSum_add_le _ k _ _)
  smul_mem' c ψ hψ J k := by
    rw [powerSum_smul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (hψ J k)

lemma powerSum_zero_right {κ : Type*} (a : κ → ℝ) (ψ : κ → ℂ) :
    powerSum a 0 ψ = ∑' n, ‖ψ n‖ₑ ^ 2 := by simp [powerSum]

variable (ι) in
/-- The inclusion of `V₀` into Fock space. -/
def modeIncl : modeSpace ι →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) where
  toFun ψ := ⟨ψ.1, memℓp_two_iff.2 (powerSum_zero_right (partCount ∅) ψ.1 ▸ ψ.2 ∅ 0)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma modeIncl_apply (ψ : modeSpace ι) (n : ι →₀ ℕ) : modeIncl ι ψ n = ψ.1 n := rfl

lemma enorm_modeIncl_sq (ψ : modeSpace ι) : ‖modeIncl ι ψ‖ₑ ^ 2 = ∑' n, ‖ψ.1 n‖ₑ ^ 2 :=
  enorm_sq_eq_tsum _

lemma inner_modeIncl (ψ φ : modeSpace ι) :
    ⟪modeIncl ι ψ, modeIncl ι φ⟫_ℂ = ∑' n, conj (ψ.1 n) * φ.1 n := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => by rw [RCLike.inner_apply, mul_comm]; rfl

lemma modeIncl_injective : Function.Injective (modeIncl ι) := fun _ _ h =>
  Subtype.ext (funext fun n => congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) h)

/-- **The operator `aⱼ` on `V₀`.** -/
def lowerMode (j : ι) : Module.End ℂ (modeSpace ι) :=
  (lowerFun j).restrict fun ψ hψ J k => by
    classical
    exact ne_top_of_le_ne_top (hψ _ _) (powerSum_lowerFun_le J k j ψ)

/-- **The operator `a†ⱼ` on `V₀`.** -/
def raiseMode (j : ι) : Module.End ℂ (modeSpace ι) :=
  (raiseFun j).restrict fun ψ hψ J k => by
    classical
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hψ _ _))
      (powerSum_raiseFun_le J k j ψ)

lemma lowerMode_coe (j : ι) (ψ : modeSpace ι) : (lowerMode j ψ).1 = lowerFun j ψ.1 := rfl

lemma raiseMode_coe (j : ι) (ψ : modeSpace ι) : (raiseMode j ψ).1 = raiseFun j ψ.1 := rfl

/-- `[aᵢ, a†ⱼ] = δᵢⱼ`. -/
theorem lowerMode_mul_raiseMode [DecidableEq ι] (i j : ι) :
    lowerMode i * raiseMode j - raiseMode j * lowerMode i = (if i = j then 1 else 0 : ℂ) • 1 := by
  refine LinearMap.ext fun ψ => Subtype.ext (funext fun n => ?_)
  change lowerFun i (raiseFun j ψ.1) n - raiseFun j (lowerFun i ψ.1) n = _ * ψ.1 n
  split_ifs with hij
  · rw [hij, lowerFun_mul_raiseFun, raiseFun_mul_lowerFun]
    ring
  · rw [lowerFun_mul_raiseFun_of_ne hij, sub_self, zero_mul]

theorem lowerMode_comm (i j : ι) : lowerMode i * lowerMode j = lowerMode j * lowerMode i :=
  LinearMap.ext fun ψ => Subtype.ext (funext fun n => lowerFun_comm i j ψ.1 n)

theorem raiseMode_comm (i j : ι) : raiseMode i * raiseMode j = raiseMode j * raiseMode i :=
  LinearMap.ext fun ψ => Subtype.ext (funext fun n => raiseFun_comm i j ψ.1 n)

/-- **`a†ⱼ` is the adjoint of `aⱼ`** on `V₀`. -/
theorem inner_lowerMode (j : ι) (ψ φ : modeSpace ι) :
    ⟪modeIncl ι (lowerMode j ψ), modeIncl ι φ⟫_ℂ =
      ⟪modeIncl ι ψ, modeIncl ι (raiseMode j φ)⟫_ℂ := by
  rw [inner_modeIncl, inner_modeIncl, ← (add_left_injective (single j 1)).tsum_eq
    (f := fun n => conj (ψ.1 n) * (raiseMode j φ).1 n)]
  · refine tsum_congr fun n => ?_
    rw [raiseMode_coe, raiseFun_add_single, lowerMode_coe, lowerFun_apply, map_mul, conj_ofReal]
    ring
  · intro n hn
    by_cases h0 : n j = 0
    · simp [raiseMode_coe, raiseFun_eq_zero h0] at hn
    · exact ⟨n - single j 1, sub_single_add h0⟩

theorem inner_raiseMode (j : ι) (ψ φ : modeSpace ι) :
    ⟪modeIncl ι (raiseMode j ψ), modeIncl ι φ⟫_ℂ =
      ⟪modeIncl ι ψ, modeIncl ι (lowerMode j φ)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_lowerMode, inner_conj_symm]

/-! ### The fields -/

/-- **The fields** `Φ(z) = √(ħ/2) ∑ⱼ (conj zⱼ aⱼ + zⱼ a†ⱼ)`, for finitely many numbers `zⱼ`. For
real `z = f` this is `∑ⱼ fⱼ Φⱼ`, and for `z = i f` it is `∑ⱼ fⱼ Πⱼ`. -/
def modeField (ħ : ℝ) : (ι →₀ ℂ) →ₗ[ℝ] Module.End ℂ (modeSpace ι) :=
  Finsupp.lsum ℝ fun j =>
    { toFun c := ((√(ħ / 2) : ℝ) : ℂ) • (conj c • lowerMode j + c • raiseMode j)
      map_add' c d := by rw [map_add]; module
      map_smul' r c := by
        have h1 : ∀ A : Module.End ℂ (modeSpace ι), r • A = (r : ℂ) • A := fun A => rfl
        rw [RingHom.id_apply, Complex.real_smul, map_mul, conj_ofReal, h1]
        module }

lemma modeField_single (ħ : ℝ) (j : ι) (c : ℂ) : modeField ħ (single j c) =
    ((√(ħ / 2) : ℝ) : ℂ) • (conj c • lowerMode j + c • raiseMode j) := by
  rw [modeField, Finsupp.lsum_single]
  rfl

/-- `Φⱼ = √(ħ/2) (aⱼ + a†ⱼ)`. -/
lemma modeField_single_one (ħ : ℝ) (j : ι) : modeField ħ (single j 1) =
    ((√(ħ / 2) : ℝ) : ℂ) • (lowerMode j + raiseMode j) := by
  rw [modeField_single, map_one, one_smul, one_smul]

/-- `Πⱼ = -i √(ħ/2) (aⱼ - a†ⱼ)`. -/
lemma modeField_single_I (ħ : ℝ) (j : ι) : modeField ħ (single j I) =
    (-I * ((√(ħ / 2) : ℝ) : ℂ)) • (lowerMode j - raiseMode j) := by
  rw [modeField_single, conj_I]
  module

/-- `Φ(z)` is symmetric. -/
theorem inner_modeField (ħ : ℝ) (z : ι →₀ ℂ) (ψ φ : modeSpace ι) :
    ⟪modeIncl ι (modeField ħ z ψ), modeIncl ι φ⟫_ℂ =
      ⟪modeIncl ι ψ, modeIncl ι (modeField ħ z φ)⟫_ℂ := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, hz, hw]
  | single j c =>
    simp only [modeField_single, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_lowerMode,
      inner_raiseMode, conj_ofReal, conj_conj]
    ring

/-- The form `σ(z, w) = ∑ⱼ Im (conj zⱼ wⱼ)`. -/
def symplForm : (ι →₀ ℂ) →ₗ[ℝ] (ι →₀ ℂ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun j => LinearMap.mk₂ ℝ (fun (c : ℂ) (w : ι →₀ ℂ) => (conj c * w j).im)
    (fun c d w => by rw [map_add, add_mul, add_im])
    (fun r c w => by
      rw [Complex.real_smul, map_mul, conj_ofReal, mul_assoc, im_ofReal_mul, smul_eq_mul])
    (fun c w w' => by rw [Finsupp.add_apply, mul_add, add_im])
    (fun r c w => by
      rw [Finsupp.smul_apply, Complex.real_smul, mul_left_comm, im_ofReal_mul, smul_eq_mul])

lemma symplForm_single_left (j : ι) (c : ℂ) (w : ι →₀ ℂ) :
    symplForm (single j c) w = (conj c * w j).im := by
  rw [symplForm, Finsupp.lsum_single]
  rfl

section AbstractIdentities

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private lemma commutator_zero_left (b : Module.End ℂ W) : 0 * b - b * 0 = (0 : ℂ) • 1 := by simp

private lemma commutator_zero_right (b : Module.End ℂ W) : b * 0 - 0 * b = (0 : ℂ) • 1 := by simp

private lemma one_commutator (a : Module.End ℂ W) : a * 1 - 1 * a = 0 := by simp

private lemma one_commutator' (a : Module.End ℂ W) : 1 * a - a * 1 = 0 := by simp

private lemma commutator_add_left {a a' b : Module.End ℂ W} {p q : ℂ}
    (h : a * b - b * a = p • 1) (h' : a' * b - b * a' = q • 1) :
    (a + a') * b - b * (a + a') = (p + q) • 1 := by
  rw [add_mul, mul_add, add_sub_add_comm, h, h', add_smul]

private lemma commutator_add_right {a b b' : Module.End ℂ W} {p q : ℂ}
    (h : a * b - b * a = p • 1) (h' : a * b' - b' * a = q • 1) :
    a * (b + b') - (b + b') * a = (p + q) • 1 := by
  rw [add_mul, mul_add, add_sub_add_comm, h, h', add_smul]

private lemma commutator_combination {a b a' b' : Module.End ℂ W} (s c d : ℂ) {p q : ℂ}
    (h₁ : a * b' - b' * a = p • 1) (h₂ : a' * b - b * a' = q • 1) (h₃ : a * a' = a' * a)
    (h₄ : b * b' = b' * b) : (s • (conj c • a + c • b)) * (s • (conj d • a' + d • b')) -
      (s • (conj d • a' + d • b')) * (s • (conj c • a + c • b)) =
        (s * s * (conj c * d * p - c * conj d * q)) • 1 := by
  have h₅ : (s • (conj c • a + c • b)) * (s • (conj d • a' + d • b')) -
      (s • (conj d • a' + d • b')) * (s • (conj c • a + c • b)) =
        (s * s) • ((conj c * d) • (a * b' - b' * a) - (c * conj d) • (a' * b - b * a') +
          (conj c * conj d) • (a * a' - a' * a) + (c * d) • (b * b' - b' * b)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
    module
  rw [h₅, h₁, h₂, h₃, h₄, sub_self, sub_self]
  module

private lemma ladder_eq_combination (a b : Module.End ℂ W) {s : ℂ} (hs : s ≠ 0) :
    a = (2 * s)⁻¹ • (s • (a + b) + I • (-I * s) • (a - b)) ∧
      b = (2 * s)⁻¹ • (s • (a + b) + (-I) • (-I * s) • (a - b)) := by
  have h1 : I * (-I * s) = s := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have h2 : (2 * s)⁻¹ * s = 1 / 2 := by field_simp
  have h3 : -I * (-I * s) = -s := by linear_combination s * I_sq
  rw [smul_smul, smul_smul, h1, h3]
  constructor
  · rw [← smul_add, smul_smul, h2]
    module
  · rw [neg_smul, ← smul_neg, ← smul_add, smul_smul, h2]
    module

end AbstractIdentities

/-- **The commutation relations** `[Φ(z), Φ(w)] = i ħ σ(z, w)`. -/
theorem modeField_mul_modeField {ħ : ℝ} (hħ : 0 ≤ ħ) (z w : ι →₀ ℂ) :
    modeField ħ z * modeField ħ w - modeField ħ w * modeField ħ z =
      (I * ħ * symplForm z w) • (1 : Module.End ℂ (modeSpace ι)) := by
  classical
  have hs : ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) = ħ / 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero (modeField ħ), map_zero symplForm, LinearMap.zero_apply, ofReal_zero]
    exact (commutator_zero_left _).trans (by rw [mul_zero])
  | add z z' hz hz' =>
    rw [map_add (modeField ħ), map_add symplForm, LinearMap.add_apply, ofReal_add]
    exact (commutator_add_left hz hz').trans (by rw [← mul_add])
  | single i c =>
    induction w using Finsupp.induction_linear with
    | zero =>
      rw [map_zero (modeField ħ), map_zero (symplForm _), ofReal_zero]
      exact (commutator_zero_right _).trans (by rw [mul_zero])
    | add w w' hw hw' =>
      rw [map_add (modeField ħ), map_add (symplForm _), ofReal_add]
      exact (commutator_add_right hw hw').trans (by rw [← mul_add])
    | single j d =>
      rw [modeField_single, modeField_single, symplForm_single_left]
      refine (commutator_combination _ c d (lowerMode_mul_raiseMode i j)
        (lowerMode_mul_raiseMode j i) (lowerMode_comm i j) (raiseMode_comm i j)).trans ?_
      congr 1
      rw [hs]
      by_cases hij : i = j
      · subst hij
        have h6 : c * conj d = conj (conj c * d) := by rw [map_mul, conj_conj]
        rw [ite_eq_left (rfl : i = i), mul_one, mul_one, h6, sub_conj, single_eq_same]
        push_cast
        ring
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), single_eq_of_ne hij]
        simp

/-- The labels of the defining observables: `Φⱼ`, `Πⱼ` and `I`. -/
inductive ModeIndex (ι : Type u) : Type u
  | field (j : ι)
  | momentum (j : ι)
  | one

variable (ι) in
/-- **The defining observables** `Φⱼ`, `Πⱼ` and `I`. -/
def modeObs (ħ : ℝ) : ModeIndex ι → Module.End ℂ (modeSpace ι)
  | .field j => modeField ħ (single j 1)
  | .momentum j => modeField ħ (single j I)
  | .one => 1

instance [Countable ι] : Countable (ModeIndex ι) := by
  let f : ModeIndex ι → Option (ι ⊕ ι) := fun
    | .field j => some (.inl j)
    | .momentum j => some (.inr j)
    | .one => none
  refine Function.Injective.countable (f := f) ?_
  rintro (i | i | _) (j | j | _) h <;> simp_all [f]

lemma inner_modeObs (ħ : ℝ) (i : ModeIndex ι) (ψ φ : modeSpace ι) :
    ⟪modeIncl ι (modeObs ι ħ i ψ), modeIncl ι φ⟫_ℂ =
      ⟪modeIncl ι ψ, modeIncl ι (modeObs ι ħ i φ)⟫_ℂ := by
  cases i with
  | field j => exact inner_modeField ħ _ ψ φ
  | momentum j => exact inner_modeField ħ _ ψ φ
  | one => rfl

section Algebra

variable {ħ : ℝ}

lemma sqrt_ne_zero (hħ : 0 < ħ) : ((√(ħ / 2) : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

/-- The operators `aⱼ` and `a†ⱼ` are combinations of `Φⱼ` and `Πⱼ`. -/
lemma lowerMode_raiseMode_eq (hħ : 0 < ħ) (j : ι) :
    lowerMode j = (2 * ((√(ħ / 2) : ℝ) : ℂ))⁻¹ •
      (modeField ħ (single j 1) + I • modeField ħ (single j I)) ∧
    raiseMode j = (2 * ((√(ħ / 2) : ℝ) : ℂ))⁻¹ •
      (modeField ħ (single j 1) + (-I) • modeField ħ (single j I)) := by
  rw [modeField_single_one, modeField_single_I]
  exact ladder_eq_combination _ _ (sqrt_ne_zero hħ)

lemma field_mem_algebra (j : ι) : modeField ħ (single j 1) ∈ algebra (modeObs ι ħ) :=
  Algebra.subset_adjoin ⟨.field j, rfl⟩

lemma momentum_mem_algebra (j : ι) : modeField ħ (single j I) ∈ algebra (modeObs ι ħ) :=
  Algebra.subset_adjoin ⟨.momentum j, rfl⟩

lemma lowerMode_mem_algebra (hħ : 0 < ħ) (j : ι) : lowerMode j ∈ algebra (modeObs ι ħ) := by
  rw [(lowerMode_raiseMode_eq hħ j).1]
  exact Subalgebra.smul_mem _ (add_mem (field_mem_algebra j)
    (Subalgebra.smul_mem _ (momentum_mem_algebra j) _)) _

lemma raiseMode_mem_algebra (hħ : 0 < ħ) (j : ι) : raiseMode j ∈ algebra (modeObs ι ħ) := by
  rw [(lowerMode_raiseMode_eq hħ j).2]
  exact Subalgebra.smul_mem _ (add_mem (field_mem_algebra j)
    (Subalgebra.smul_mem _ (momentum_mem_algebra j) _)) _

/-- All fields `Φ(z)` are combinations of the defining observables. -/
lemma modeField_mem_algebra (hħ : 0 < ħ) (z : ι →₀ ℂ) : modeField ħ z ∈ algebra (modeObs ι ħ) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add z w hz hw => rw [map_add]; exact add_mem hz hw
  | single j c =>
    rw [modeField_single]
    exact Subalgebra.smul_mem _ (add_mem (Subalgebra.smul_mem _ (lowerMode_mem_algebra hħ j) _)
      (Subalgebra.smul_mem _ (raiseMode_mem_algebra hħ j) _)) _

variable (ι) in
/-- The number of particles in the modes of `J`, as an observable on `V₀`. -/
def modeCount (J : Finset ι) : Module.End ℂ (modeSpace ι) := ∑ j ∈ J, raiseMode j * lowerMode j

lemma one_add_modeCount_pow_mem_algebra (hħ : 0 < ħ) (J : Finset ι) (k : ℕ) :
    (1 + modeCount ι J) ^ k ∈ algebra (modeObs ι ħ) :=
  pow_mem (add_mem (one_mem _) (sum_mem fun j _ =>
    mul_mem (raiseMode_mem_algebra hħ j) (lowerMode_mem_algebra hħ j))) k

lemma modeCount_apply (J : Finset ι) (ψ : modeSpace ι) (n : ι →₀ ℕ) :
    (modeCount ι J ψ).1 n = (partCount J n : ℂ) * ψ.1 n := by
  rw [modeCount, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, partCount, ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofReal_natCast]
  exact raiseFun_mul_lowerFun j ψ.1 n

lemma one_add_modeCount_pow_apply (J : Finset ι) (k : ℕ) (ψ : modeSpace ι) (n : ι →₀ ℕ) :
    (((1 + modeCount ι J) ^ k) ψ).1 n = ((1 + partCount J n : ℝ) : ℂ) ^ k * ψ.1 n := by
  induction k generalizing ψ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.add_apply, one_apply_eq_self,
      Submodule.coe_add, Pi.add_apply, modeCount_apply]
    push_cast
    ring

/-- `‖(1 + N_J)ᵏ ψ‖²` is the sum `∑ₙ (1 + ∑_{j ∈ J} nⱼ)²ᵏ |ψₙ|²`. -/
lemma enorm_one_add_modeCount_pow_sq (J : Finset ι) (k : ℕ) (ψ : modeSpace ι) :
    ‖modeIncl ι (((1 + modeCount ι J) ^ k) ψ)‖ₑ ^ 2 = powerSum (partCount J) k ψ.1 := by
  rw [enorm_modeIncl_sq, powerSum]
  refine tsum_congr fun n => ?_
  have h0 := partCount_nonneg J n
  rw [one_add_modeCount_pow_apply, eNorm_mul, mul_pow, ← ofReal_pow]
  congr 1
  rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 2]

/-- An operator on `V₀` that is bounded in the sums `powerSum`, and that has a continuous extension
to all amplitudes. The polynomials of the fields are of this kind. -/
structure IsModeRegular (A : Module.End ℂ (modeSpace ι)) : Prop where
  exists_le (J : Finset ι) (k : ℕ) : ∃ (J' : Finset ι) (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ : modeSpace ι,
    powerSum (partCount J) k (A ψ).1 ≤ ENNReal.ofReal C * powerSum (partCount J') k' ψ.1
  exists_extension : ∃ F : ((ι →₀ ℕ) → ℂ) → (ι →₀ ℕ) → ℂ, Continuous F ∧ ∀ ψ, (A ψ).1 = F ψ.1

namespace IsModeRegular

variable {A B : Module.End ℂ (modeSpace ι)}

lemma smul (c : ℂ) (hA : IsModeRegular A) : IsModeRegular (c • A) where
  exists_le J k := by
    obtain ⟨J', k', C, hC, h⟩ := hA.exists_le J k
    refine ⟨J', k', ‖c‖ ^ 2 * C, by positivity, fun ψ => ?_⟩
    change powerSum _ k (c • (A ψ).1) ≤ _
    rw [powerSum_smul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, mul_assoc]
    exact mul_le_mul_right (h ψ) _
  exists_extension := by
    obtain ⟨F, hF, h⟩ := hA.exists_extension
    refine ⟨fun x => c • F x, hF.const_smul c, fun ψ => ?_⟩
    change c • (A ψ).1 = c • F ψ.1
    rw [h]

lemma add (hA : IsModeRegular A) (hB : IsModeRegular B) : IsModeRegular (A + B) where
  exists_le J k := by
    classical
    obtain ⟨J₁, k₁, C₁, hC₁, h₁⟩ := hA.exists_le J k
    obtain ⟨J₂, k₂, C₂, hC₂, h₂⟩ := hB.exists_le J k
    refine ⟨J₁ ∪ J₂, max k₁ k₂, 2 * (C₁ + C₂), by positivity, fun ψ => ?_⟩
    refine (powerSum_add_le _ k (A ψ).1 (B ψ).1).trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc,
      ENNReal.ofReal_add hC₁ hC₂, add_mul]
    refine mul_le_mul_right (add_le_add ((h₁ ψ).trans (mul_le_mul_right ?_ _))
      ((h₂ ψ).trans (mul_le_mul_right ?_ _))) _
    · exact powerSum_partCount_mono Finset.subset_union_left (le_max_left _ _) _
    · exact powerSum_partCount_mono Finset.subset_union_right (le_max_right _ _) _
  exists_extension := by
    obtain ⟨F, hF, h⟩ := hA.exists_extension
    obtain ⟨G, hG, h'⟩ := hB.exists_extension
    refine ⟨fun x => F x + G x, hF.add hG, fun ψ => ?_⟩
    change (A ψ).1 + (B ψ).1 = F ψ.1 + G ψ.1
    rw [h, h']

lemma mul (hA : IsModeRegular A) (hB : IsModeRegular B) : IsModeRegular (A * B) where
  exists_le J k := by
    obtain ⟨J₁, k₁, C₁, hC₁, h₁⟩ := hA.exists_le J k
    obtain ⟨J₂, k₂, C₂, hC₂, h₂⟩ := hB.exists_le J₁ k₁
    refine ⟨J₂, k₂, C₁ * C₂, by positivity, fun ψ => ?_⟩
    rw [ENNReal.ofReal_mul hC₁, mul_assoc]
    exact (h₁ (B ψ)).trans (mul_le_mul_right (h₂ ψ) _)
  exists_extension := by
    obtain ⟨F, hF, h⟩ := hA.exists_extension
    obtain ⟨G, hG, h'⟩ := hB.exists_extension
    refine ⟨F ∘ G, hF.comp hG, fun ψ => ?_⟩
    rw [Function.comp_apply, ← h', ← h]
    rfl

protected lemma one : IsModeRegular (1 : Module.End ℂ (modeSpace ι)) :=
  ⟨fun J k => ⟨J, k, 1, zero_le_one, fun ψ => by simp⟩, id, continuous_id, fun _ => rfl⟩

lemma lowerMode (j : ι) : IsModeRegular (lowerMode j) := by
  classical
  exact ⟨fun J k => ⟨insert j J, k + 1, 1, zero_le_one, fun ψ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact powerSum_lowerFun_le J k j ψ.1⟩, lowerFun j, continuous_lowerFun j, fun _ => rfl⟩

lemma raiseMode (j : ι) : IsModeRegular (raiseMode j) := by
  classical
  exact ⟨fun J k => ⟨insert j J, k + 1, 4 ^ k, by positivity, fun ψ =>
    powerSum_raiseFun_le J k j ψ.1⟩, raiseFun j, continuous_raiseFun j, fun _ => rfl⟩

end IsModeRegular

/-- The polynomials of the fields are regular. -/
lemma isModeRegular_of_mem_algebra {A : Module.End ℂ (modeSpace ι)}
    (hA : A ∈ algebra (modeObs ι ħ)) : IsModeRegular A := by
  have hsingle : ∀ (j : ι) (c : ℂ), IsModeRegular (modeField ħ (single j c)) := fun j c => by
    rw [modeField_single]
    exact (((IsModeRegular.lowerMode j).smul _).add ((IsModeRegular.raiseMode j).smul _)).smul _
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    cases i with
    | field j => exact hsingle j 1
    | momentum j => exact hsingle j I
    | one => exact .one
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact .smul r .one
  | add A B _ _ hA hB => exact hA.add hB
  | mul A B _ _ hA hB => exact hA.mul hB

end Algebra

/-! ### Finitely many particles in finitely many modes -/

variable (ι) in
/-- **The states with finitely many particles in finitely many modes**: finitely many amplitudes are
different from zero. -/
def modeFinite : Submodule ℂ (modeSpace ι) where
  carrier := {ψ | (Function.support ψ.1).Finite}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := (hψ.union hφ).subset (Function.support_add ψ.1 φ.1)
  smul_mem' c ψ hψ := hψ.subset (Function.support_const_smul_subset c ψ.1)

lemma mem_modeFinite {ψ : modeSpace ι} : ψ ∈ modeFinite ι ↔ (Function.support ψ.1).Finite := Iff.rfl

lemma powerSum_ne_top_of_support_finite {κ : Type*} (a : κ → ℝ) (k : ℕ) {ψ : κ → ℂ}
    (hψ : (Function.support ψ).Finite) : powerSum a k ψ ≠ ⊤ := by
  rw [powerSum, tsum_eq_sum (s := hψ.toFinset) fun n hn => by
    have h1 : ψ n = 0 := by simpa using hn
    simp [h1]]
  exact ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top eNorm_ne_top)

/-- The part of the state `ψ` with occupation numbers in a finite set `s`. -/
def cutState (s : Finset (ι →₀ ℕ)) (ψ : modeSpace ι) : modeSpace ι :=
  ⟨(s : Set (ι →₀ ℕ)).indicator ψ.1, fun _ k => powerSum_ne_top_of_support_finite _ k
    (s.finite_toSet.subset Set.support_indicator_subset)⟩

lemma cutState_mem (s : Finset (ι →₀ ℕ)) (ψ : modeSpace ι) : cutState s ψ ∈ modeFinite ι :=
  s.finite_toSet.subset Set.support_indicator_subset

/-- **The states with finitely many particles in finitely many modes are dense in `V₀`**: the parts
`cutState s ψ` converge to `ψ` in every semi-norm. -/
theorem tendsto_cutState {ħ : ℝ} (ψ : modeSpace ι) {A : Module.End ℂ (modeSpace ι)}
    (hA : A ∈ algebra (modeObs ι ħ)) :
    Tendsto (fun s => modeIncl ι (A (cutState s ψ))) atTop (𝓝 (modeIncl ι (A ψ))) := by
  obtain ⟨J, k, C, -, hC⟩ := (isModeRegular_of_mem_algebra hA).exists_le ∅ 0
  have h1 : ∀ s, ‖modeIncl ι (A (cutState s ψ)) - modeIncl ι (A ψ)‖ₑ ^ 2 ≤ ENNReal.ofReal C *
      ∑' n : {n // n ∉ s}, ENNReal.ofReal ((1 + partCount J n.1) ^ (2 * k)) * ‖ψ.1 n.1‖ₑ ^ 2 :=
      fun s => by
    rw [← map_sub, ← map_sub, enorm_modeIncl_sq, ← powerSum_zero_right (partCount ∅)]
    refine (hC _).trans (mul_le_mul_right (le_of_eq ?_) _)
    rw [powerSum]
    refine (tsum_subtype_eq_of_support_subset (s := {n | n ∉ s}) fun n hn hns => hn ?_).symm.trans
      (tsum_congr fun n => ?_)
    · have h2 : (cutState s ψ - ψ).1 n = 0 := by
        change (s : Set (ι →₀ ℕ)).indicator ψ.1 n - ψ.1 n = 0
        rw [Set.indicator_of_mem (by simpa using hns), sub_self]
      simp [h2]
    · have h2 : (cutState s ψ - ψ).1 n.1 = -ψ.1 n.1 := by
        change (s : Set (ι →₀ ℕ)).indicator ψ.1 n.1 - ψ.1 n.1 = _
        rw [Set.indicator_of_notMem fun h => n.2 (Finset.mem_coe.1 h), zero_sub]
      rw [h2, eNorm_neg]
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (ENNReal.tendsto_tsum_compl_atTop_zero (ψ.2 J k)) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => zero_le) h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  have h5 := (Real.continuous_sqrt.tendsto _).comp h4
  simpa [Function.comp_def, ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _)] using h5

/-- **`V₀` is the completion of the states with finitely many particles in finitely many modes.** -/
theorem exists_seq_modeFinite [Countable ι] (ħ : ℝ) (ψ : modeSpace ι) :
    ∃ u : ℕ → modeSpace ι, (∀ n, u n ∈ modeFinite ι) ∧ ∀ A ∈ algebra (modeObs ι ħ),
      Tendsto (fun n => modeIncl ι (A (u n))) atTop (𝓝 (modeIncl ι (A ψ))) := by
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset (ι →₀ ℕ)))
  exact ⟨fun n => cutState (s n) ψ, fun n => cutState_mem _ ψ, fun A hA =>
    (tendsto_cutState ψ hA).comp hs⟩

/-! ### The quantum vector space -/

lemma diagonalBasis_apply_of_ne {κ : Type*} {n m : κ} (h : m ≠ n) :
    (diagonalBasis κ n : κ → ℂ) m = 0 :=
  (inner_diagonalBasis m _).symm.trans ((diagonalBasis κ).orthonormal.2 h)

variable (ι) in
/-- The state with the occupation number `n`, in `V₀`. The vacuum is `modeOcc ι 0`. -/
def modeOcc (n : ι →₀ ℕ) : modeSpace ι :=
  ⟨fun m => diagonalBasis (ι →₀ ℕ) n m, fun _ k => powerSum_ne_top_of_support_finite _ k
    ((Set.finite_singleton n).subset fun _ hm => by_contra fun hmn =>
      hm (diagonalBasis_apply_of_ne hmn))⟩

lemma modeIncl_modeOcc (n : ι →₀ ℕ) : modeIncl ι (modeOcc ι n) = diagonalBasis (ι →₀ ℕ) n := rfl

lemma denseRange_modeIncl : DenseRange (modeIncl ι) := by
  have h1 : Submodule.span ℂ (Set.range (diagonalBasis (ι →₀ ℕ))) ≤
      LinearMap.range (modeIncl ι) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨modeOcc ι n, rfl⟩
  have h2 := (diagonalBasis (ι →₀ ℕ)).dense_span
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h2
  exact h2.mono h1

/-- `V₀` is complete. A limit of states of `V₀` in all semi-norms is given by its amplitudes, and it
is in `V₀` because the operators `(1 + N_J)ᵏ` are polynomials of the fields. -/
lemma completeSpace_mode {ħ : ℝ} (hħ : 0 < ħ) :
    @CompleteSpace (modeSpace ι) (uniformSpace (core (modeIncl ι)) (modeObs ι ħ)) := by
  let _ : UniformSpace (modeSpace ι) := uniformSpace (core (modeIncl ι)) (modeObs ι ħ)
  have hi : IsUniformInducing (evalAlgebra (modeIncl ι) (modeObs ι ħ)) :=
    ⟨(congrArg (fun u : UniformSpace (modeSpace ι) => @uniformity _ u)
      (uniformSpace_core_eq (j := modeIncl ι) (X := modeObs ι ħ))).symm⟩
  rw [completeSpace_iff_isComplete_range hi]
  refine IsClosed.isComplete (isClosed_of_closure_subset fun F hF => ?_)
  have happ : ∀ (A : algebra (modeObs ι ħ)) (n : ι →₀ ℕ),
      Continuous fun F : algebra (modeObs ι ħ) → ℓ²(ι →₀ ℕ, ℂ) => F A n := fun A n =>
    ((innerSL ℂ (diagonalBasis (ι →₀ ℕ) n)).continuous.comp (continuous_apply A)).congr fun F =>
      inner_diagonalBasis n _
  have hext : ∀ A : algebra (modeObs ι ħ), ∀ G : ((ι →₀ ℕ) → ℂ) → (ι →₀ ℕ) → ℂ, Continuous G →
      (∀ ψ, (A.1 ψ).1 = G ψ.1) → ∀ n, F A n = G (F 1) n := fun A G hG hAG n => by
    have h1 : IsClosed {F : algebra (modeObs ι ħ) → ℓ²(ι →₀ ℕ, ℂ) | F A n = G (F 1) n} :=
      isClosed_eq (happ A n) ((continuous_apply n).comp (hG.comp (continuous_pi fun m => happ 1 m)))
    refine closure_minimal ?_ h1 hF
    rintro _ ⟨ψ, rfl⟩
    exact congrFun (hAG ψ) n
  -- the limit is in `V₀`
  have hmem : (F 1 : (ι →₀ ℕ) → ℂ) ∈ modeSpace ι := fun J k => by
    have h1 := hext ⟨_, one_add_modeCount_pow_mem_algebra hħ J k⟩
      (fun x n => ((1 + partCount J n : ℝ) : ℂ) ^ k * x n)
      (continuous_pi fun n => continuous_const.mul (continuous_apply n))
      fun ψ => funext fun n => one_add_modeCount_pow_apply J k ψ n
    have h2 := memℓp_two_iff.1 (F ⟨_, one_add_modeCount_pow_mem_algebra hħ J k⟩).2
    refine ne_of_eq_of_ne (tsum_congr fun n => ?_) h2
    have h0 := partCount_nonneg J n
    change _ = ‖F ⟨_, one_add_modeCount_pow_mem_algebra hħ J k⟩ n‖ₑ ^ 2
    rw [h1 n, eNorm_mul, mul_pow, ← ofReal_pow]
    congr 1
    rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 2]
  refine ⟨⟨F 1, hmem⟩, funext fun A => lp.ext (funext fun n => ?_)⟩
  obtain ⟨G, hG, hAG⟩ := (isModeRegular_of_mem_algebra A.2).exists_extension
  rw [hext A G hG hAG n]
  exact congrFun (hAG ⟨F 1, hmem⟩) n

variable [Countable ι] {ħ : ℝ}

/-- **Proposition 4 (1): `V₀` is a quantum vector space** with the defining observables `Φⱼ`, `Πⱼ`
and `I`, and Fock space is its Hilbert completion. -/
theorem isStateSpace_mode (hħ : 0 < ħ) : IsStateSpace (modeIncl ι) (modeObs ι ħ) where
  denseRange := denseRange_modeIncl
  inner_obs := inner_modeObs ħ
  completeSpace := completeSpace_mode hħ
  secondCountableTopology := by
    refine secondCountableTopology_topology _ _ (modeIncl ι) fun ψ => ?_
    exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _

/-- The same with all fields `Φ(z)` as defining observables. -/
theorem isStateSpace_modeField (hħ : 0 < ħ) : IsStateSpace (modeIncl ι) (modeField (ι := ι) ħ) :=
  (isStateSpace_mode hħ).of_continuous (inner_modeField ħ)
    (fun i => match i with
      | .field j => Algebra.subset_adjoin ⟨single j 1, rfl⟩
      | .momentum j => Algebra.subset_adjoin ⟨single j I, rfl⟩
      | .one => one_mem _)
    fun z => continuous_of_mem_algebra (modeField_mem_algebra hħ z)

open scoped Classical in
variable (ι) in
/-- The structure constants: `[Φⱼ, Πₖ] = i ħ δⱼₖ I`, and the other commutators vanish. -/
def modeConst : ModeIndex ι → ModeIndex ι → ModeIndex ι →₀ ℂ
  | .field j, .momentum k => if j = k then single .one 1 else 0
  | .momentum j, .field k => if j = k then single .one (-1) else 0
  | _, _ => 0

/-- **Proposition 4 (1), the Lie algebra**: `V₀` is a quantum vector space in the sense of the brief
"Physical vector spaces for quantum mechanics", with `[Φⱼ, Πₖ] = i ħ δⱼₖ I`. -/
theorem isQuantumVectorSpace_mode (hħ : 0 < ħ) :
    IsQuantumVectorSpace (core (modeIncl ι)) (modeObs ι ħ) ħ (modeConst ι) where
  isSymmetric := inner_modeObs ħ
  completeSpace := (isStateSpace_mode hħ).completeSpace
  secondCountableTopology := (isStateSpace_mode hħ).secondCountableTopology
  comm i k := by
    have h1 : ∀ a : Module.End ℂ (modeSpace ι), a * 1 - 1 * a = 0 := one_commutator
    have h2 : ∀ a : Module.End ℂ (modeSpace ι), 1 * a - a * 1 = 0 := one_commutator'
    have h0 : (I * ħ) • linearCombination ℂ (modeObs ι ħ) 0 = 0 := by rw [map_zero, smul_zero]
    have h3 : ∀ (j k : ι) (c d : ℂ), modeField ħ (single j c) * modeField ħ (single k d) -
        modeField ħ (single k d) * modeField ħ (single j c) =
          (I * ħ * ((conj c * single k d j).im : ℝ)) • 1 := fun j k c d => by
      rw [modeField_mul_modeField hħ.le, symplForm_single_left]
    cases i with
    | field j =>
      cases k with
      | field k =>
        refine (h3 j k 1 1).trans (Eq.trans ?_ h0.symm)
        by_cases hjk : j = k <;> simp [hjk]
      | momentum k =>
        refine (h3 j k 1 I).trans ?_
        by_cases hjk : j = k
        · simp [modeConst, hjk]
          rfl
        · simp only [modeConst, ite_eq_right hjk, map_zero, smul_zero]
          simp [hjk]
      | one => exact (h1 _).trans h0.symm
    | momentum j =>
      cases k with
      | field k =>
        refine (h3 j k I 1).trans ?_
        by_cases hjk : j = k
        · simp [modeConst, hjk]
          exact neg_smul (I * (ħ : ℂ)) (1 : Module.End ℂ (modeSpace ι))
        · simp only [modeConst, ite_eq_right hjk, map_zero, smul_zero]
          simp [hjk]
      | momentum k =>
        refine (h3 j k I I).trans (Eq.trans ?_ h0.symm)
        by_cases hjk : j = k <;> simp [hjk]
      | one => exact (h1 _).trans h0.symm
    | one =>
      cases k with
      | field k => exact (h2 _).trans h0.symm
      | momentum k => exact (h2 _).trans h0.symm
      | one => exact (h1 _).trans h0.symm

end QuantumEnsembles.FreeField
