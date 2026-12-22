/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.Real.Pi.Bounds
public import SchwartzEnsembles.FreeField.CountCondition
public import SchwartzEnsembles.FreeField.Oscillator
public import SchwartzEnsembles.FreeField.WhiteNoisePower

/-!
# The two spaces of the free scalar field for the oscillator modes in `ℝ³`

The numbers in Theorem 19 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). The one-particle observable is `h = ℓ² p²/ħ² + x²/ℓ²` in `ℝ³`, with
the values `h k = 2 (k₁ + k₂ + k₃) + 3` (`modeValue`).

## Main results

* `not_countCondition_modeValue`: **Theorem 16**, `V` does not satisfy the count condition;
* `tsum_modeValue`: the value `2 m + 3` has the multiplicity `(m + 1) (m + 2) / 2`;
* `summable_modeValue_iff`, `hasSum_modeValue`: **Theorem 19 (1)**, `∑ₖ hₖ⁻ᵖ` is finite if and only
  if `p > 3`, and then it is `∑ₘ (m + 1) (m + 2) / (2 (2m + 3)ᵖ)`;
* `countCondition_modeValue`, `isNuclearSpace_modeValue`: **Theorem 19 (1)**, `V_G` satisfies the
  count condition and is a nuclear space;
* `entropyCondition_whiteNoise_modeValue`: **Theorem 19 (2)**, all ensembles over `V_G` have finite
  entropy;
* `log_traceG_four_mem_Icc`: **Theorem 19 (2)**, `0.027 ≤ log tr G⁻⁴ ≤ 0.028`.
-/

open QuantumMechanics QuantumVectorSpaces Real
open scoped ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

instance : IsBoundedBelowOne modeValue := ⟨3, by norm_num, three_le_modeValue⟩

variable {ħ p : ℝ}

/-- **Theorem 16 for the oscillator modes in `ℝ³`.** -/
theorem not_countCondition_modeValue :
    ¬ CountCondition (incl modeValue) (fieldObs modeValue ħ) := not_countCondition_fock

/-! ### The sum of the powers of `h` -/

/-- There are `(m + 1) (m + 2) / 2` triples `k ∈ ℕ³` with `k₁ + k₂ + k₃ = m`. -/
lemma card_antidiagonalTuple_three (m : ℕ) :
    ((Finset.Nat.antidiagonalTuple 3 m).card : ℝ) = (m + 1) * (m + 2) / 2 := by
  have h1 : (Finset.Nat.antidiagonalTuple 3 m).card =
      ((Finset.univ : Finset (Fin 3)).finsuppAntidiag m).card :=
    Finset.card_equiv Finsupp.equivFunOnFinite.symm fun k => by
      simp [Finset.Nat.mem_antidiagonalTuple, Finset.mem_finsuppAntidiag]
  rw [h1, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + m - 1 = m + 2 by omega, Nat.choose_symm_add, Nat.cast_choose_two]
  push_cast
  ring

/-- A sum over the modes of a function of `h`: the value `2 m + 3` has the multiplicity
`(m + 1) (m + 2) / 2`. -/
theorem tsum_modeValue (F : ℝ → ℝ≥0∞) : ∑' k, F (modeValue k) =
    ∑' m : ℕ, ENNReal.ofReal ((m + 1) * (m + 2) / 2) * F (2 * m + 3) := by
  rw [← (Finset.Nat.sigmaAntidiagonalTupleEquivTuple 3).tsum_eq, tsum_sigma']
  refine tsum_congr fun m => ?_
  have h1 : ∀ k : Finset.Nat.antidiagonalTuple 3 m,
      F (modeValue (Finset.Nat.sigmaAntidiagonalTupleEquivTuple 3 ⟨m, k⟩)) = F (2 * m + 3) :=
    fun k => by
      have h2 : ∑ i, k.1 i = m := Finset.Nat.mem_antidiagonalTuple.1 k.2
      change F (modeValue k.1) = _
      rw [modeValue, ← Nat.cast_sum, h2]
  simp only [h1]
  rw [tsum_fintype (L := .unconditional _), Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, ← card_antidiagonalTuple_three, ENNReal.ofReal_natCast]

/-- A sum over the modes of a function `F ≥ 0` of `h`, for real numbers. -/
theorem hasSum_modeValue_iff {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ x → 0 ≤ F x) {S : ℝ} :
    HasSum (fun k => F (modeValue k)) S ↔
      HasSum (fun m : ℕ => (m + 1) * (m + 2) / 2 * F (2 * m + 3)) S := by
  have h1 : ∀ k, 0 ≤ F (modeValue k) := fun k => hF _ (by linarith [three_le_modeValue k])
  have h2 : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * (m + 2) / 2 * F (2 * m + 3) := fun m =>
    mul_nonneg (by positivity) (hF _ (by positivity))
  have h3 : ∑' k, ENNReal.ofReal (F (modeValue k)) =
      ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) * (m + 2) / 2 * F (2 * m + 3)) := by
    rw [tsum_modeValue fun x => ENNReal.ofReal (F x)]
    exact tsum_congr fun m => (ENNReal.ofReal_mul (by positivity)).symm
  have h4 : (Summable fun k => F (modeValue k)) ↔
      Summable fun m : ℕ => ((m : ℝ) + 1) * (m + 2) / 2 * F (2 * m + 3) := by
    rw [summable_iff_tsum_ofReal_ne_top h1, summable_iff_tsum_ofReal_ne_top h2, h3]
  have h5 : (∑' k, F (modeValue k)) = ∑' m : ℕ, ((m : ℝ) + 1) * (m + 2) / 2 * F (2 * m + 3) := by
    have h6 := congrArg ENNReal.toReal h3
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
      ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at h6
    simpa only [ENNReal.toReal_ofReal (h1 _), ENNReal.toReal_ofReal (h2 _)] using h6
  constructor
  · intro h
    rw [← h.tsum_eq, h5]
    exact (h4.1 h.summable).hasSum
  · intro h
    rw [← h.tsum_eq, ← h5]
    exact (h4.2 h.summable).hasSum

/-- **Theorem 19 (1)**: `∑ₖ hₖ⁻ᵖ` is finite if and only if `p > 3`. -/
theorem summable_modeValue_iff : (Summable fun k => modeValue k ^ (-p)) ↔ 3 < p := by
  have h1 : (Summable fun k => modeValue k ^ (-p)) ↔
      Summable fun m : ℕ => ((m : ℝ) + 1) * (m + 2) / 2 * (2 * m + 3) ^ (-p) := by
    have h2 := fun S => hasSum_modeValue_iff (F := fun x => x ^ (-p)) (S := S)
      fun x hx => rpow_nonneg hx _
    exact exists_congr h2
  -- compare with `∑ₘ (m + 1)^{2 - p}`
  have h2 : (Summable fun m : ℕ => ((m : ℝ) + 1) * (m + 2) / 2 * (2 * m + 3) ^ (-p)) ↔
      Summable fun m : ℕ => ((m : ℝ) + 1) ^ (2 - p) := by
    set C := (3 : ℝ) ^ |p|
    have hC : 0 < C := rpow_pos_of_pos three_pos _
    -- `C⁻¹ (m + 1)⁻ᵖ ≤ (2m + 3)⁻ᵖ ≤ C (m + 1)⁻ᵖ`
    have h3 : ∀ m : ℕ, ((m : ℝ) + 1) ^ (-p) ≤ C * (2 * m + 3) ^ (-p) ∧
        (2 * (m : ℝ) + 3) ^ (-p) ≤ C * (m + 1) ^ (-p) := fun m => by
      have hm : (0 : ℝ) < m + 1 := by positivity
      set r := (2 * (m : ℝ) + 3) / (m + 1)
      have hr1 : 1 ≤ r := (one_le_div hm).2 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hr3 : r ≤ 3 := (div_le_iff₀ hm).2 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hr0 : 0 < r := one_pos.trans_le hr1
      have hr : 2 * (m : ℝ) + 3 = r * (m + 1) := (div_mul_cancel₀ _ hm.ne').symm
      have hb : ∀ x : ℝ, x ≤ |p| → r ^ x ≤ C := fun x hx =>
        (rpow_le_rpow_of_exponent_le hr1 hx).trans (rpow_le_rpow hr0.le hr3 (abs_nonneg p))
      have hm0 : 0 ≤ ((m : ℝ) + 1) ^ (-p) := rpow_nonneg hm.le _
      rw [hr, mul_rpow hr0.le hm.le]
      refine ⟨?_, mul_le_mul_of_nonneg_right (hb _ (neg_le_abs p)) hm0⟩
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hm0 ?_
      calc 1 = r ^ p * r ^ (-p) := by rw [← rpow_add hr0]; simp
        _ ≤ C * r ^ (-p) :=
            mul_le_mul_of_nonneg_right (hb _ (le_abs_self p)) (rpow_nonneg hr0.le _)
    have h4 : ∀ m : ℕ, ((m : ℝ) + 1) ^ (2 - p) = ((m : ℝ) + 1) ^ 2 * (m + 1) ^ (-p) := fun m => by
      rw [sub_eq_add_neg, rpow_add (by positivity)]
      norm_num
    constructor <;> intro hs
    · refine (hs.mul_left (2 * C)).of_nonneg_of_le (fun m => by positivity) fun m => ?_
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h5 : 0 ≤ (2 * (m : ℝ) + 3) ^ (-p) := by positivity
      rw [h4]
      calc ((m : ℝ) + 1) ^ 2 * (m + 1) ^ (-p)
          ≤ ((m + 1) * (m + 2)) * (C * (2 * m + 3) ^ (-p)) :=
            mul_le_mul (by nlinarith) (h3 m).1 (by positivity) (by positivity)
        _ = _ := by ring
    · refine (hs.mul_left C).of_nonneg_of_le (fun m => by positivity) fun m => ?_
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [h4]
      calc ((m : ℝ) + 1) * (m + 2) / 2 * (2 * m + 3) ^ (-p)
          ≤ (m + 1) ^ 2 * (C * (m + 1) ^ (-p)) :=
            mul_le_mul (by nlinarith) (h3 m).2 (by positivity) (by positivity)
        _ = _ := by ring
  have h3 : (Summable fun m : ℕ => ((m : ℝ) + 1) ^ (2 - p)) ↔
      Summable fun m : ℕ => (m : ℝ) ^ (2 - p) := by
    have h4 := summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ (2 - p)) 1
    simpa using h4
  rw [h1, h2, h3, summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- **Theorem 19 (1), Eq. (20)**: `∑ₖ hₖ⁻ᵖ = ∑ₘ (m + 1) (m + 2) / (2 (2m + 3)ᵖ)` for `p > 3`. -/
theorem hasSum_modeValue (hp : 3 < p) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) * (m + 2) / (2 * (2 * m + 3) ^ p))
      (∑' k, modeValue k ^ (-p)) := by
  refine ((hasSum_modeValue_iff (F := fun x => x ^ (-p)) fun x hx => rpow_nonneg hx _).1
    (summable_modeValue_iff.2 hp).hasSum).congr_fun fun m => ?_
  rw [rpow_neg (by positivity), ← div_eq_mul_inv, div_div]

/-! ### The count condition and entropy -/

/-- `tr G⁻ᵖ` is finite if and only if `p > 3`. -/
theorem summable_prodValue_modeValue_iff (hp : 0 < p) :
    (Summable fun n : (Fin 3 → ℕ) →₀ ℕ => prodValue modeValue n ^ (-p)) ↔ 3 < p :=
  (summable_prodValue_iff hp).trans summable_modeValue_iff

/-- `∑ₖ hₖ⁻⁴` is finite. -/
lemma summable_modeValue_four : Summable fun k => modeValue k ^ (-((4 : ℕ) : ℝ)) :=
  summable_modeValue_iff.2 (by norm_num)

/-- **Theorem 19 (1): `V_G` satisfies the count condition.** -/
theorem countCondition_modeValue :
    CountCondition (inclG modeValue) (prodObs modeValue ħ) :=
  countCondition_whiteNoise_iff_summable.2 ⟨4, by norm_num, summable_modeValue_four⟩

/-- **Theorem 19 (1): `V_G` is a nuclear space.** -/
theorem isNuclearSpace_modeValue : @IsNuclearSpace ℂ (WhiteNoiseSpace modeValue) _ _ _
    (topology (core (inclG modeValue)) (prodObs modeValue ħ)) :=
  isNuclearSpace_whiteNoise_iff.2 ⟨4, by norm_num, summable_modeValue_four⟩

/-- **Theorem 19 (2): `V_G` satisfies the entropy condition**, so all ensembles over `V_G` have
finite entropy. -/
theorem entropyCondition_whiteNoise_modeValue :
    EntropyCondition (inclG modeValue) (prodObs modeValue ħ) :=
  entropyCondition_whiteNoise (by norm_num) summable_modeValue_four

/-- `∑ₖ hₖ⁻⁴ = π²/64 - π⁴/768`. -/
theorem tsum_modeValue_four : ∑' k, modeValue k ^ (-4 : ℝ) = π ^ 2 / 64 - π ^ 4 / 768 := by
  -- the sums over the odd numbers
  have hodd : ∀ (q : ℕ) (S : ℝ), q ≠ 0 → HasSum (fun n : ℕ => 1 / (n : ℝ) ^ q) S →
      HasSum (fun m : ℕ => 1 / (2 * (m : ℝ) + 1) ^ q) (S - S / 2 ^ q) := fun q S hq hS => by
    have h1 : HasSum (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ q) (S / 2 ^ q) := by
      refine (hS.div_const (2 ^ q)).congr_fun fun m => ?_
      push_cast
      rw [mul_pow, div_div, mul_comm]
    have h2 : Summable fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ q :=
      hS.summable.comp_injective (i := fun m : ℕ => 2 * m + 1) fun a b h => by simpa using h
    have h3 := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ q) h1 h2.hasSum).unique hS
    have h4 : S - S / 2 ^ q = ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ q := by linarith
    rw [h4]
    refine h2.hasSum.congr_fun fun m => ?_
    push_cast
    rfl
  have h2 := (hasSum_nat_add_iff' 1).2 (hodd 2 _ two_ne_zero hasSum_zeta_two)
  have h4 := (hasSum_nat_add_iff' 1).2 (hodd 4 _ four_ne_zero hasSum_zeta_four)
  have h5 := (h2.sub h4).mul_left (1 / 8)
  have h6 := hasSum_modeValue (p := 4) (by norm_num)
  refine h6.unique ?_
  have h7 : (1 / 8 : ℝ) * (π ^ 2 / 6 - π ^ 2 / 6 / 2 ^ 2 -
      ∑ m ∈ Finset.range 1, 1 / (2 * (m : ℝ) + 1) ^ 2 - (π ^ 4 / 90 - π ^ 4 / 90 / 2 ^ 4 -
        ∑ m ∈ Finset.range 1, 1 / (2 * (m : ℝ) + 1) ^ 4)) = π ^ 2 / 64 - π ^ 4 / 768 := by
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_pow]
    ring
  rw [← h7]
  refine h5.congr_fun fun m => ?_
  have h8 : (2 * (m : ℝ) + 3) ^ (4 : ℝ) = (2 * m + 3) ^ 4 := by
    rw [← rpow_natCast]
    norm_num
  have h9 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  rw [h8]
  push_cast
  rw [show 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 by ring]
  field_simp
  ring

/-- **Theorem 19 (2), the constant** `log tr G⁻⁴ ≈ 0.0275`. -/
theorem log_traceG_four_mem_Icc : log (traceG modeValue 4) ∈ Set.Icc (0.027 : ℝ) 0.028 := by
  have hs : Summable fun k => modeValue k ^ (-4 : ℝ) := summable_modeValue_iff.2 (by norm_num)
  have hprod := hasProd_traceG (h := modeValue) four_pos hs
  have h0 : ∀ k, 0 < modeValue k ^ (-4 : ℝ) := fun k => rpow_pos_of_pos (pos modeValue k) _
  have h1 : ∀ k, modeValue k ^ (-4 : ℝ) ≤ 1 / 81 := fun k => by
    calc modeValue k ^ (-4 : ℝ) ≤ 3 ^ (-4 : ℝ) :=
          rpow_le_rpow_of_nonpos three_pos (three_le_modeValue k) (by norm_num)
      _ = 1 / 81 := by
          rw [rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
          norm_num
  have hZ : 0 < traceG modeValue 4 := ((summable_prodValue_iff four_pos).2 hs).tsum_pos
    (fun n => rpow_nonneg (prodValue_nonneg n) _) 0 (by simp)
  have hlog : HasSum (fun k => -log (1 - modeValue k ^ (-4 : ℝ))) (log (traceG modeValue 4)) := by
    have h2 := (continuousAt_log hZ.ne').tendsto.comp hprod
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [log_prod fun k _ => (inv_pos.2 (by linarith [h1 k])).ne']
    exact Finset.sum_congr rfl fun k _ => log_inv _
  -- `x ≤ -log (1 - x) ≤ (81/80) x` for `0 < x ≤ 1/81`
  have hlow : ∀ k, modeValue k ^ (-4 : ℝ) ≤ -log (1 - modeValue k ^ (-4 : ℝ)) := fun k => by
    have h2 := log_le_sub_one_of_pos (show 0 < 1 - modeValue k ^ (-4 : ℝ) by linarith [h1 k])
    linarith
  have hupp : ∀ k, -log (1 - modeValue k ^ (-4 : ℝ)) ≤ modeValue k ^ (-4 : ℝ) * (81 / 80) :=
    fun k => by
      set x := modeValue k ^ (-4 : ℝ)
      have hx1 := h1 k
      have hx0 := h0 k
      have h3 : 0 < 1 - x := by linarith
      have h2 := one_sub_inv_le_log_of_pos h3
      have h4 : (1 - x)⁻¹ ≤ 1 + x * (81 / 80) := by
        rw [inv_le_iff_one_le_mul₀ h3]
        nlinarith
      linarith
  have h2 := hasSum_le hlow hs.hasSum hlog
  have h3 := hasSum_le hupp hlog (hs.hasSum.mul_right _)
  rw [tsum_modeValue_four] at h2 h3
  -- the value of `π`
  have h4 := pi_gt_d4
  have h5 := pi_lt_d4
  have h6 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have h7 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have h8 : π ^ 4 = π ^ 2 * π ^ 2 := by ring
  rw [h8] at h2 h3
  constructor <;> nlinarith

end QuantumEnsembles.FreeField
