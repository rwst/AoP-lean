/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.ZetaValues
public import SchwartzEnsembles.FreeField.Entropy
public import SchwartzEnsembles.Thermal

/-!
# The free scalar field: the oscillator modes in `ℝ³`

The numbers in Theorem 9 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). The one-particle observable is `h = ℓ² p²/ħ² + x²/ℓ²` in `ℝ³`. It is
twice the count operator of the Schwartz space, so its modes are the Hermite functions, labeled by
`k ∈ ℕ³`, with the values `h k = 2 (k₁ + k₂ + k₃) + 3` (`modeValue`).

## Main results

* `hasSum_exp_modeValue`: `∑ₖ e^{-β hₖ} = (2 sinh β)⁻³`;
* `hasSum_log_partition_modeValue`, `log_partition_modeValue_le`: **Eq. (11)**,
  `log Z(β) = ∑_{r ≥ 1} 1 / (8 r sinh³(r β)) ≤ π⁴ / (720 β³)`;
* `entropyCondition_modeValue`: **Theorem 9 (2)**, all ensembles over `V` have finite entropy;
* `entropy_le_rpow`: **Eq. (12)**, `S(ρ) ≤ (4/3) (π⁴/240)^{1/4} E[D|ρ]^{3/4}`.
-/

open QuantumMechanics QuantumVectorSpaces Real
open scoped ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

/-- The values `h k = 2 (k₁ + k₂ + k₃) + 3` of the oscillator `h = ℓ² p²/ħ² + x²/ℓ²` in `ℝ³`. -/
def modeValue (k : Fin 3 → ℕ) : ℝ := 2 * ∑ i, (k i : ℝ) + 3

/-- `h` is twice the count operator of the Schwartz space. -/
lemma modeValue_eq (k : Fin 3 → ℕ) :
    modeValue k = 2 * SchwartzMap.oscillatorEigenvalue (Fin 3) k := by
  rw [modeValue, SchwartzMap.oscillatorEigenvalue, Fintype.card_fin]
  push_cast
  ring

lemma three_le_modeValue (k : Fin 3 → ℕ) : 3 ≤ modeValue k := by
  have h1 : 0 ≤ ∑ i, (k i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rw [modeValue]
  linarith

instance : IsBoundedBelow modeValue := ⟨3, three_pos, three_le_modeValue⟩

variable {β ħ : ℝ}

/-- `∑ₖ e^{-β hₖ} = (2 sinh β)⁻³`. -/
theorem hasSum_exp_modeValue (hβ : 0 < β) :
    HasSum (fun k => exp (-(β * modeValue k))) ((2 * sinh β)⁻¹ ^ 3) := by
  have h1 := SchwartzEnsembles.hasSum_exp_neg_mul_oscillatorEigenvalue (ι := Fin 3)
    (β := 2 * β) (by positivity)
  rw [Fintype.card_fin, mul_div_cancel_left₀ β two_ne_zero] at h1
  refine h1.congr_fun fun k => ?_
  rw [modeValue_eq]
  congr 2
  ring

/-- **Theorem 9 (2) for the oscillator modes in `ℝ³`: `V` satisfies the entropy condition.** -/
theorem entropyCondition_modeValue :
    EntropyCondition (incl modeValue) (fieldObs modeValue ħ) :=
  entropyCondition_fock_of_summable (by simpa using (hasSum_exp_modeValue one_pos).summable)

/-- All ensembles over `V` have finite entropy. -/
theorem entropy_ne_top_modeValue
    {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) : vonNeumannEntropy ρ ≠ ⊤ :=
  isStateSpace_fock.entropyCondition_iff.1 entropyCondition_modeValue ρ hρ

/-- **Eq. (11): the partition function**, `log Z(β) = ∑_{r ≥ 1} 1 / (8 r sinh³(r β))`. The sum is
written over `r = m + 1` with `m : ℕ`. -/
theorem hasSum_log_partition_modeValue (hβ : 0 < β) :
    HasSum (fun m : ℕ => (8 * (m + 1) * sinh ((m + 1) * β) ^ 3)⁻¹)
      (log (partition modeValue β)) := by
  have hs := (hasSum_exp_modeValue hβ).summable
  have hlt := exp_neg_mul_lt_one (h := modeValue) hβ
  -- the double series `∑_{k, m} e^{-(m + 1) β hₖ} / (m + 1)`
  let F : (Fin 3 → ℕ) → ℕ → ℝ := fun k m => exp (-(β * modeValue k)) ^ (m + 1) / (m + 1)
  have hF0 : ∀ k m, 0 ≤ F k m := fun k m => by positivity
  have hrow : ∀ k, HasSum (F k) (-log (1 - exp (-(β * modeValue k)))) := fun k =>
    hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (exp_pos _)]; exact hlt k)
  have hcol : ∀ m : ℕ, HasSum (fun k => F k m) (8 * (m + 1) * sinh ((m + 1) * β) ^ 3)⁻¹ :=
    fun m => by
      have h1 := (hasSum_exp_modeValue (β := (m + 1) * β) (by positivity)).div_const ((m : ℝ) + 1)
      have h2 : (2 * sinh ((m + 1) * β))⁻¹ ^ 3 / ((m : ℝ) + 1) =
          (8 * (m + 1) * sinh ((m + 1) * β) ^ 3)⁻¹ := by
        rw [inv_pow, mul_pow, div_eq_mul_inv, ← mul_inv]
        congr 1
        ring
      rw [h2] at h1
      refine h1.congr_fun fun k => ?_
      simp only [F]
      rw [← exp_natCast_mul]
      congr 2
      push_cast
      ring
  -- the logarithm of the product
  have hprod := hasProd_partition (h := modeValue) hβ hs
  have hpos : ∀ k, 0 < (1 - exp (-(β * modeValue k)))⁻¹ := fun k => inv_pos.2 (by linarith [hlt k])
  have hZ : 0 < partition modeValue β :=
    (summable_exp_fockValue hβ hs).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)
  have hlog : HasSum (fun k => -log (1 - exp (-(β * modeValue k))))
      (log (partition modeValue β)) := by
    have h1 := (continuousAt_log hZ.ne').tendsto.comp hprod
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [log_prod fun k _ => (hpos k).ne']
    exact Finset.sum_congr rfl fun k _ => log_inv _
  -- exchange the sums
  have hsF : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg fun p => hF0 p.1 p.2).2 ⟨fun k => (hrow k).summable, ?_⟩
    exact hlog.summable.congr fun k => (hrow k).tsum_eq.symm
  have h1 : HasSum (Function.uncurry F) (log (partition modeValue β)) := by
    rw [← (hsF.hasSum.prod_fiberwise hrow).unique hlog]
    exact hsF.hasSum
  have h3 : HasSum (fun p : ℕ × (Fin 3 → ℕ) => F p.2 p.1) (log (partition modeValue β)) :=
    (Equiv.prodComm _ _).hasSum_iff.1 h1
  exact h3.prod_fiberwise hcol

/-- **Eq. (11)**: `log Z(β) ≤ π⁴ / (720 β³)`. -/
theorem log_partition_modeValue_le (hβ : 0 < β) :
    log (partition modeValue β) ≤ π ^ 4 / (720 * β ^ 3) := by
  have h1 : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
    have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
    simpa using h2
  have h2 : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 4 * (8 * β ^ 3)⁻¹)
      (π ^ 4 / (720 * β ^ 3)) := by
    have h3 := h1.mul_right (8 * β ^ 3)⁻¹
    have h4 : π ^ 4 / 90 * (8 * β ^ 3)⁻¹ = π ^ 4 / (720 * β ^ 3) := by
      field_simp
      ring
    rwa [h4] at h3
  refine hasSum_le (fun m => ?_) (hasSum_log_partition_modeValue hβ) h2
  have h3 : (0 : ℝ) < (m + 1) * β := by positivity
  have h4 : ((m + 1) * β) ^ 3 ≤ sinh ((m + 1) * β) ^ 3 :=
    pow_le_pow_left₀ h3.le (self_le_sinh_iff.2 h3.le) 3
  rw [one_div, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc ((m : ℝ) + 1) ^ 4 * (8 * β ^ 3) = 8 * (m + 1) * ((m + 1) * β) ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- **Eq. (12)**: `S(ρ) ≤ (4/3) (π⁴/240)^{1/4} E[D|ρ]^{3/4}` for every ensemble `ρ` over `V`. -/
theorem entropy_le_rpow {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    (vonNeumannEntropy ρ).toReal ≤ 4 / 3 * (π ^ 4 / 240) ^ (1 / 4 : ℝ) *
      moment (fockValue modeValue) 1 ρ ^ (3 / 4 : ℝ) := by
  set M := moment (fockValue modeValue) 1 ρ
  have hM : 0 ≤ M := (energy_one_eq_moment hρ).1
  have key : ∀ β > 0, (vonNeumannEntropy ρ).toReal ≤ β * M + π ^ 4 / (720 * β ^ 3) := fun β hβ =>
    (entropy_le hρ hβ (hasSum_exp_modeValue hβ).summable).trans
      (add_le_add_right (log_partition_modeValue_le hβ) _)
  rcases hM.eq_or_lt with h0 | h0
  · -- `M = 0`: let `β → ∞`
    rw [← h0, zero_rpow (by norm_num), mul_zero]
    have h1 : Filter.Tendsto (fun β : ℝ => π ^ 4 / (720 * β ^ 3)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds
        ((Filter.tendsto_pow_atTop three_ne_zero).const_mul_atTop (by norm_num))
    refine ge_of_tendsto h1 ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    have h2 := key β hβ
    rwa [← h0, mul_zero, zero_add] at h2
  · -- the minimum is at `β⁴ = π⁴ / (240 M)`
    set b := π ^ 4 / 240
    have hb : 0 < b := by positivity
    set β := (b / M) ^ (1 / 4 : ℝ)
    have hβ : 0 < β := rpow_pos_of_pos (div_pos hb h0) _
    have hβ4 : β ^ 4 = b / M := by
      rw [← rpow_natCast, ← rpow_mul (div_pos hb h0).le]
      norm_num
    have h1 : π ^ 4 / (720 * β ^ 3) = β * M / 3 := by
      have h2 : π ^ 4 = 240 * (β ^ 4 * M) := by
        rw [hβ4, div_mul_cancel₀ _ h0.ne']
        simp only [b]
        ring
      rw [h2]
      field_simp
      ring
    have h3 : β * M = b ^ (1 / 4 : ℝ) * M ^ (3 / 4 : ℝ) := by
      simp only [β]
      rw [div_rpow hb.le h0.le, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [div_eq_iff (rpow_pos_of_pos h0 _).ne', ← rpow_add h0]
      norm_num
    refine (key β hβ).trans (le_of_eq ?_)
    rw [h1, mul_assoc, ← h3]
    ring

end QuantumEnsembles.FreeField
