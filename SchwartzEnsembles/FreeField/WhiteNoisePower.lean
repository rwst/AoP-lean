/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Entropy
public import SchwartzEnsembles.FreeField.WhiteNoise
public import SchwartzEnsembles.QuantumVectorSpace.PowerLaw

/-!
# The free scalar field: the power law for the white noise space

Theorem 19 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for countably many modes with values `h j ≥ c > 1` of the
one-particle observable. The numbers for the oscillator in `ℝ³` are in
`SchwartzEnsembles.FreeField.OscillatorWhiteNoise`.

The trace `tr G⁻ᵖ = ∑ₙ ∏ⱼ hⱼ^{-p nⱼ}` is a product of geometric series, so it is finite if and only
if `∑ⱼ hⱼ⁻ᵖ` is. Therefore the white noise space `V_G` satisfies the count condition if and only if
the space of one particle does.

## Main results

* `summable_prodValue_iff`, `hasProd_traceG`: **Theorem 19 (1)**, `tr G⁻ᵖ = ∏ⱼ (1 - hⱼ⁻ᵖ)⁻¹`;
* `countCondition_whiteNoise_iff_summable`, `isNuclearSpace_whiteNoise_iff`: the count condition and
  nuclearity of `V_G` in terms of `∑ⱼ hⱼ⁻ᵖ`;
* `entropyCondition_whiteNoise`, `entropy_le_log_traceG`: **Theorem 19 (2)**,
  `S(ρ) ≤ p E[dΓ(log h)|ρ] + log tr G⁻ᵖ`;
* `countCondition_whiteNoise_iff`: **Theorem 19 (3)**.

These are stated for the observables `Φⱼ`, `Πⱼ`, `I` and `G`. The symmetric polynomials that are
among the defining observables of `V_G` change neither the ensembles nor the count condition
(`isEnsemble_withPolynomials_iff`, `countCondition_withPolynomials_iff`).
-/

open QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelowOne h] {p ħ : ℝ}

/-! ### The trace of the powers of `G` -/

/-- `G⁻ᵖ` on the occupation number `n` is `∏ⱼ (hⱼ⁻ᵖ)^{nⱼ}`. -/
lemma prodValue_rpow (n : ι →₀ ℕ) :
    prodValue h n ^ (-p) = n.prod fun j k => (h j ^ (-p)) ^ k := by
  rw [prodValue, Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun j _ => pow_nonneg (pos h j).le _]
  exact Finset.prod_congr rfl fun j _ => (Real.rpow_pow_comm (pos h j).le _ _).symm

omit [IsBoundedBelowOne h] in
/-- `log G = dΓ(log h)`, the sum of `log h` over all particles. -/
lemma log_prodValue [IsBoundedBelow h] (n : ι →₀ ℕ) :
    Real.log (prodValue h n) = weight (fun j => Real.log (h j)) n := by
  rw [prodValue, Finsupp.prod, Real.log_prod fun j _ => (pow_pos (pos h j) _).ne',
    weight_eq_sum_support]
  exact Finset.sum_congr rfl fun j _ => Real.log_pow _ _

/-- `tr G⁻ᵖ`. -/
def traceG (h : ι → ℝ) (p : ℝ) : ℝ := ∑' n : ι →₀ ℕ, prodValue h n ^ (-p)

lemma rpow_neg_lt_one (hp : 0 < p) (j : ι) : h j ^ (-p) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (one_lt h j) (neg_lt_zero.2 hp)

/-- **Theorem 19 (1)**: `tr G⁻ᵖ` is finite if and only if `∑ⱼ hⱼ⁻ᵖ` is. -/
theorem summable_prodValue_iff (hp : 0 < p) :
    (Summable fun n : ι →₀ ℕ => prodValue h n ^ (-p)) ↔ Summable fun j => h j ^ (-p) := by
  constructor
  · intro hs
    refine (hs.comp_injective (single_left_injective one_ne_zero)).congr fun j => ?_
    rw [Function.comp_apply, prodValue_single, pow_one]
  · intro hs
    simp only [prodValue_rpow]
    exact Real.summable_finsupp_prod_pow (fun j => Real.rpow_nonneg (pos h j).le _)
      (rpow_neg_lt_one hp) hs

/-- **Theorem 19 (1), Eq. (20)**: `tr G⁻ᵖ = ∏ⱼ (1 - hⱼ⁻ᵖ)⁻¹`. -/
theorem hasProd_traceG (hp : 0 < p) (hs : Summable fun j => h j ^ (-p)) :
    HasProd (fun j => (1 - h j ^ (-p))⁻¹) (traceG h p) := by
  simp only [traceG, prodValue_rpow]
  exact Real.hasProd_inv_one_sub (fun j => Real.rpow_nonneg (pos h j).le _) (rpow_neg_lt_one hp) hs

/-! ### The count condition -/

omit [IsBoundedBelowOne h] in
/-- For `aᵢ ≥ 1` the sums of the powers of `1 + aᵢ` and of `aᵢ` converge for the same families. The
exponent may be taken positive. -/
lemma exists_summable_one_add_iff {κ : Type*} {a : κ → ℝ} (ha : ∀ i, 1 ≤ a i) :
    (∃ q : ℕ, Summable fun i => ((1 + a i) ^ q)⁻¹) ↔
      ∃ q : ℕ, 0 < q ∧ Summable fun i => a i ^ (-(q : ℝ)) := by
  have ha0 : ∀ i, 0 < a i := fun i => one_pos.trans_le (ha i)
  have hr : ∀ (q : ℕ) i, a i ^ (-(q : ℝ)) = (a i ^ q)⁻¹ := fun q i => by
    rw [Real.rpow_neg (ha0 i).le, Real.rpow_natCast]
  simp only [hr]
  constructor
  · rintro ⟨q, hs⟩
    refine ⟨q + 1, q.succ_pos, (hs.mul_left (2 ^ (q + 1))).of_nonneg_of_le
      (fun i => (inv_pos.2 (pow_pos (ha0 i) _)).le) fun i => ?_⟩
    have h1 := ha i
    have h2 : (1 + a i) ^ q ≤ (2 * a i) ^ (q + 1) := by
      refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + a i ≤ 2 * a i) q).trans ?_
      exact pow_le_pow_right₀ (by linarith) q.le_succ
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) q),
      inv_mul_le_iff₀ (pow_pos (ha0 i) _)]
    calc (1 + a i) ^ q ≤ (2 * a i) ^ (q + 1) := h2
      _ = a i ^ (q + 1) * 2 ^ (q + 1) := by rw [mul_pow, mul_comm]
  · rintro ⟨q, -, hs⟩
    refine ⟨q, hs.of_nonneg_of_le (fun i => (inv_pos.2 (pow_pos (by linarith [ha i]) _)).le)
      fun i => inv_anti₀ (pow_pos (ha0 i) _) (pow_le_pow_left₀ (ha0 i).le (by linarith) _)⟩

lemma exists_summable_one_add_prodValue_iff :
    (∃ q : ℕ, Summable fun n : ι →₀ ℕ => ((1 + prodValue h n) ^ q)⁻¹) ↔
      ∃ q : ℕ, 0 < q ∧ Summable fun j => h j ^ (-(q : ℝ)) := by
  rw [exists_summable_one_add_iff one_le_prodValue]
  exact exists_congr fun q => and_congr_right fun hq => summable_prodValue_iff (Nat.cast_pos.2 hq)

variable [Countable ι]

/-- **The count condition for `V_G`** holds if and only if `∑ⱼ hⱼ⁻ᵖ` is finite for some `p`. -/
theorem countCondition_whiteNoise_iff_summable : CountCondition (inclG h) (prodObs h ħ) ↔
    ∃ q : ℕ, 0 < q ∧ Summable fun j => h j ^ (-(q : ℝ)) := by
  rw [countCondition_diagonal_iff prodValue_nonneg isStateSpace_whiteNoise prodOp_mem_algebra
    topology_prodObs_eq, exists_summable_one_add_prodValue_iff]

/-- **Theorem 19 (3): from one particle to the field.** The white noise space satisfies the count
condition if and only if the space of the one-particle states on which all powers of `h` are finite
does, with `h` as its defining observable. -/
theorem countCondition_whiteNoise_iff : CountCondition (inclG h) (prodObs h ħ) ↔
    CountCondition (diagonalInclusion h) fun _ : Unit => diagonalOp h := by
  rw [countCondition_whiteNoise_iff_summable, countCondition_diagonal_iff (fun j => (pos h j).le)
    isStateSpace_diagonal (Algebra.subset_adjoin ⟨(), rfl⟩) rfl,
    exists_summable_one_add_iff fun j => (one_lt h j).le]

/-- **`V_G` is nuclear** if and only if `∑ⱼ hⱼ⁻ᵖ` is finite for some `p`. -/
theorem isNuclearSpace_whiteNoise_iff :
    @IsNuclearSpace ℂ (WhiteNoiseSpace h) _ _ _ (topology (core (inclG h)) (prodObs h ħ)) ↔
      ∃ q : ℕ, 0 < q ∧ Summable fun j => h j ^ (-(q : ℝ)) := by
  rw [topology_prodObs_eq, whiteNoiseTopology, isNuclearSpace_diagonal_iff prodValue_nonneg,
    exists_summable_one_add_prodValue_iff]

/-! ### Entropy -/

/-- **Theorem 19 (2): `V_G` satisfies the entropy condition**, if `∑ⱼ hⱼ⁻ᵖ < ∞` for some `p`. So all
ensembles over `V_G` have finite entropy, and they satisfy the axioms of ensemble, mixture and
entropy (`IsStateSpace.ensembleSpaceEnsembles`). -/
theorem entropyCondition_whiteNoise {q : ℕ} (hq : 0 < q)
    (hs : Summable fun j => h j ^ (-(q : ℝ))) : EntropyCondition (inclG h) (prodObs h ħ) :=
  isStateSpace_whiteNoise.entropyCondition_iff.2 fun _ hρ =>
    forall_entropy_ne_top_of_countCondition isStateSpace_whiteNoise
      (countCondition_whiteNoise_iff_summable.2 ⟨q, hq, hs⟩) hρ

variable {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}

/-- A density operator `ρ` is an ensemble over `V_G` if and only if `E[Gᵏ|ρ]` is finite for every
`k`. -/
theorem isEnsemble_whiteNoise_iff (hρ : IsDensityOperator ρ) :
    IsEnsemble (inclG h) (prodObs h ħ) ρ ↔ ∀ k : ℕ,
      QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fun n => prodValue h n ^ k) ρ ≠ ⊤ :=
  isEnsemble_iff_moments prodValue_nonneg isStateSpace_whiteNoise prodOp_mem_algebra
    topology_prodObs_eq hρ

/-- The average of `dΓ(log h) = log G` is finite in every ensemble over `V_G`. -/
lemma energy_log_ne_top (hρ : IsEnsemble (inclG h) (prodObs h ħ) ρ) :
    QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (weight fun j => Real.log (h j)) ρ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ((isEnsemble_whiteNoise_iff hρ.1).1 hρ 1) (tsum_le_tsum fun n => ?_)
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  change weight (fun j => Real.log (h j)) n ≤ prodValue h n ^ 1
  rw [← log_prodValue, pow_one]
  exact (Real.log_le_sub_one_of_pos (prodValue_pos n)).trans (by linarith)

/-- **Theorem 19 (2), Eq. (21)**: `S(ρ) ≤ p E[dΓ(log h)|ρ] + log tr G⁻ᵖ` for every ensemble `ρ`
over `V_G`. -/
theorem entropy_le_log_traceG (hρ : IsEnsemble (inclG h) (prodObs h ħ) ρ) (hp : 0 < p)
    (hs : Summable fun j => h j ^ (-p)) :
    (vonNeumannEntropy ρ).toReal ≤ p * (QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ))
      (weight fun j => Real.log (h j)) ρ).toReal + Real.log (traceG h p) := by
  have h1 : ∀ n : ι →₀ ℕ,
      Real.exp (-(p * weight (fun j => Real.log (h j)) n)) = prodValue h n ^ (-p) := fun n => by
    rw [← log_prodValue, Real.rpow_def_of_pos (prodValue_pos n)]
    congr 1
    ring
  have h2 := toReal_vonNeumannEntropy_le (b := diagonalBasis (ι →₀ ℕ)) hρ.1
    (weight_nonneg fun j => Real.log_nonneg (one_lt h j).le) hp.le
    (by simpa only [h1] using (summable_prodValue_iff hp).2 hs) (energy_log_ne_top hρ)
  simp only [h1] at h2
  exact h2

end QuantumEnsembles.FreeField
