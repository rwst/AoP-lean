/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.ThermalEntropy
public import QuantumEnsembles.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# The entropy is bounded by the first moment

Proposition 7 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`). For every
density operator `ρ` on `L²(ℝᵈ)` and every `β > 0`,

`S(ρ) ≤ β M₁(ρ) + log Z(β)`, with `Z(β) = tr e^{-βN} = (2 sinh (β/2))^{-d}`,

and equality holds for the thermal ensemble `e^{-βN} / Z(β)`. This is the Gibbs variational
inequality (`QuantumMechanics.vonNeumannEntropy_add_le`) for the count operator `N`. Minimizing over
`β` gives

`S(ρ) ≤ d [(m + ½) log (m + ½) - (m - ½) log (m - ½)]`, with `m = M₁(ρ) / d`.

The note states this for `d = 1`. The right side is the entropy of the thermal ensemble with the
same first moment, so the bound is optimal for every value `M₁ > d/2`.

## Main definitions

* `thermalEnsemble ι β`: the thermal ensemble `e^{-βN} / Z(β)`;
* `modeEntropy m = (m + ½) log (m + ½) - (m - ½) log (m - ½)`.

## Main results

* `tsum_exp_neg_mul_oscillatorEigenvalue`: `Z(β) = (2 sinh (β/2))^{-d}`;
* `toReal_vonNeumannEntropy_le_mul_add_log`: **Proposition 7**, the bound for every `β`; in
  `[0, ∞]`, without a condition on `ρ`, `vonNeumannEntropy_add_le_mul_add`;
* `toReal_vonNeumannEntropy_thermalEnsemble`: equality for the thermal ensemble;
* `toReal_vonNeumannEntropy_le_modeEntropy`: the minimum over `β`;
* `toReal_countMoment_thermalEnsemble`: the first moment of the thermal ensemble,
  `(d/2) coth (β/2)`;
* `isGreatest_vonNeumannEntropy`: the largest entropy at a given first moment `M > d/2`;
* `vonNeumannEntropy_ne_top_of_countMoment_one`: the entropy is finite if the first moment is;
* `exists_vonNeumannEntropy_eq_top`: there are density operators on `L²(ℝᵈ)` with infinite entropy.
-/

open MeasureTheory Filter Topology Real QuantumMechanics SchwartzMap
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι]

/-! ### The partition function -/

/-- `2 sinh (β/2) = e^{β/2} (1 - e^{-β})`. -/
lemma two_mul_sinh_half (β : ℝ) : 2 * sinh (β / 2) = exp (β / 2) * (1 - exp (-β)) := by
  rw [sinh_eq, mul_sub, ← exp_add]
  ring_nf

/-- **The partition function** `tr e^{-βN} = ∑_α e^{-β ν_α} = (2 sinh (β/2))^{-d}`. -/
theorem hasSum_exp_neg_mul_oscillatorEigenvalue {β : ℝ} (hβ : 0 < β) :
    HasSum (fun α : ι → ℕ => exp (-(β * oscillatorEigenvalue ι α)))
      ((2 * sinh (β / 2))⁻¹ ^ Fintype.card ι) := by
  have hq : exp (-β) < 1 := by rwa [exp_lt_one_iff, neg_lt_zero]
  have h1 : HasSum (fun n : ℕ => exp (-(β / 2)) * exp (-β) ^ n) (2 * sinh (β / 2))⁻¹ := by
    rw [two_mul_sinh_half, mul_inv, ← exp_neg]
    exact (hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left _
  have h2 := TauCeti.hasSum_prod_of_summable_norm (ι := ι) (fun _ => h1) fun _ => h1.summable.norm
  rw [Finset.prod_const, Finset.card_univ] at h2
  refine h2.congr_fun fun α => ?_
  simp_rw [← exp_natCast_mul, ← exp_add, ← exp_sum]
  rw [Finset.sum_add_distrib, oscillatorEigenvalue, mul_add, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [neg_add, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem tsum_exp_neg_mul_oscillatorEigenvalue {β : ℝ} (hβ : 0 < β) :
    ∑' α : ι → ℕ, exp (-(β * oscillatorEigenvalue ι α)) =
      (2 * sinh (β / 2))⁻¹ ^ Fintype.card ι :=
  (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).tsum_eq

/-- `log Z(β) = -d log (2 sinh (β/2))`. -/
lemma log_tsum_exp_neg {β : ℝ} (hβ : 0 < β) :
    log (∑' α : ι → ℕ, exp (-(β * oscillatorEigenvalue ι α))) =
      -(Fintype.card ι * log (2 * sinh (β / 2))) := by
  rw [tsum_exp_neg_mul_oscillatorEigenvalue hβ, Real.log_pow, Real.log_inv, mul_neg]

/-! ### The bound for every `β` -/

lemma countMoment_one (ρ : L2 ι →L[ℂ] L2 ι) :
    countMoment 1 ρ = energy hermitePiBasis (oscillatorEigenvalue ι) ρ := by
  simp only [countMoment, pow_one]

/-- **Proposition 7** for every density operator, in `[0, ∞]`: `S(ρ) ≤ β M₁(ρ) + log Z(β)`, with
`log Z(β) = -d log (2 sinh (β/2))` split into its positive and negative part. -/
theorem vonNeumannEntropy_add_le_mul_add {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsDensityOperator ρ) {β : ℝ}
    (hβ : 0 < β) :
    vonNeumannEntropy ρ + ENNReal.ofReal (Fintype.card ι * log (2 * sinh (β / 2))) ≤
      ENNReal.ofReal β * countMoment 1 ρ +
        ENNReal.ofReal (-(Fintype.card ι * log (2 * sinh (β / 2)))) := by
  have h := vonNeumannEntropy_add_le (b := hermitePiBasis) hρ oscillatorEigenvalue_nonneg hβ.le
    (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).summable
  rwa [log_tsum_exp_neg hβ, neg_neg, ← countMoment_one] at h

/-- **The entropy is finite if the first moment is.** -/
theorem vonNeumannEntropy_ne_top_of_countMoment_one {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsDensityOperator ρ) (h : countMoment 1 ρ ≠ ⊤) : vonNeumannEntropy ρ ≠ ⊤ :=
  QuantumMechanics.vonNeumannEntropy_ne_top hρ oscillatorEigenvalue_nonneg zero_le_one
    (hasSum_exp_neg_mul_oscillatorEigenvalue one_pos).summable (countMoment_one ρ ▸ h)

/-- **Proposition 7.** `S(ρ) ≤ β M₁(ρ) + log Z(β)` with `Z(β) = (2 sinh (β/2))^{-d}`, for every
density operator with a finite first moment and every `β > 0`. -/
theorem toReal_vonNeumannEntropy_le_mul_add_log {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsDensityOperator ρ)
    (h : countMoment 1 ρ ≠ ⊤) {β : ℝ} (hβ : 0 < β) :
    (vonNeumannEntropy ρ).toReal ≤
      β * (countMoment 1 ρ).toReal + log ((2 * sinh (β / 2))⁻¹ ^ Fintype.card ι) := by
  rw [← tsum_exp_neg_mul_oscillatorEigenvalue hβ, countMoment_one]
  exact toReal_vonNeumannEntropy_le hρ oscillatorEigenvalue_nonneg hβ.le
    (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).summable (countMoment_one ρ ▸ h)

/-! ### The thermal ensemble -/

variable (ι) in
/-- The thermal ensemble `e^{-βN} / Z(β)` of the count operator. -/
def thermalEnsemble (β : ℝ) : L2 ι →L[ℂ] L2 ι :=
  thermalState hermitePiBasis (oscillatorEigenvalue ι) β

/-- The thermal ensemble has the eigenstates `h_α`, with weights `e^{-β ν_α} / Z(β)`. -/
theorem thermalEnsemble_apply {β : ℝ} (hβ : 0 < β) (α : ι → ℕ) :
    thermalEnsemble ι β (hermitePiBasis α) =
      ((exp (-(β * oscillatorEigenvalue ι α)) * (2 * sinh (β / 2)) ^ Fintype.card ι : ℝ) : ℂ) •
        hermitePiBasis α := by
  rw [thermalEnsemble, thermalState_apply (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).summable,
    tsum_exp_neg_mul_oscillatorEigenvalue hβ, inv_pow, div_inv_eq_mul]

/-- **The thermal ensemble is a Schwartz ensemble.** -/
theorem isSchwartzDensity_thermalEnsemble [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    IsSchwartzDensity (thermalEnsemble ι β) := by
  have hs := (hasSum_exp_neg_mul_oscillatorEigenvalue (ι := ι) hβ).summable
  refine ⟨isDensityOperator_thermalState hs, fun k => ?_⟩
  rw [countMoment, thermalEnsemble, energy_thermalState hs]
  set Z := ∑' α : ι → ℕ, exp (-(β * oscillatorEigenvalue ι α))
  have hZ : 0 < Z := tsum_exp_pos hs
  have hν := fun α => oscillatorEigenvalue_nonneg (ι := ι) α
  simp_rw [← ENNReal.ofReal_mul (pow_nonneg (hν _) k)]
  have h0 : ∀ α, 0 ≤ oscillatorEigenvalue ι α ^ k * (exp (-(β * oscillatorEigenvalue ι α)) / Z) :=
    fun α => by have := hν α; positivity
  refine (summable_iff_tsum_ofReal_ne_top h0).1 ?_
  set D := 2 * Fintype.card ι + k with hD
  refine summable_of_eigenvalue_pow_mul_le h0 (C := D.factorial / β ^ D / Z) fun α => ?_
  have h1 := pow_div_factorial_le_exp (β * oscillatorEigenvalue ι α)
    (mul_nonneg hβ.le (hν α)) D
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  rw [← mul_assoc, ← pow_add, ← hD, mul_div_assoc', exp_neg]
  gcongr
  rw [← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith

/-- **Equality in Proposition 7** for the thermal ensemble: `S(σ) = β M₁(σ) + log Z(β)`. -/
theorem toReal_vonNeumannEntropy_thermalEnsemble [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    (vonNeumannEntropy (thermalEnsemble ι β)).toReal =
      β * (countMoment 1 (thermalEnsemble ι β)).toReal +
        log ((2 * sinh (β / 2))⁻¹ ^ Fintype.card ι) := by
  have hE := (isSchwartzDensity_thermalEnsemble (ι := ι) hβ).2 1
  rw [countMoment_one] at hE
  rw [← tsum_exp_neg_mul_oscillatorEigenvalue hβ, countMoment_one]
  exact toReal_vonNeumannEntropy_thermalState oscillatorEigenvalue_nonneg hβ.le
    (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).summable hE

/-- **The first moment of the thermal ensemble** is `(d/2) coth (β/2)`. -/
theorem toReal_countMoment_thermalEnsemble [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    (countMoment 1 (thermalEnsemble ι β)).toReal =
      Fintype.card ι / 2 * (cosh (β / 2) / sinh (β / 2)) := by
  have hE := (isSchwartzDensity_thermalEnsemble (ι := ι) hβ).2 1
  rw [countMoment_one] at hE ⊢
  have hs : 0 < sinh (β / 2) := sinh_pos_iff.2 (by positivity)
  have h1 : HasDerivAt (fun b : ℝ => -(Fintype.card ι * log (2 * sinh (b / 2))))
      (-(Fintype.card ι * ((2 * (cosh (β / 2) * (1 / 2))) / (2 * sinh (β / 2))))) β :=
    (((((hasDerivAt_id' β).div_const 2).sinh.const_mul 2).log (by positivity)).const_mul _).neg
  have h2 := toReal_energy_thermalState (b := hermitePiBasis) oscillatorEigenvalue_nonneg hβ
    (fun β' hβ' => (hasSum_exp_neg_mul_oscillatorEigenvalue hβ').summable) hE
    (h1.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hβ] with b hb
      exact log_tsum_exp_neg hb))
  rw [thermalEnsemble, h2]
  field_simp

/-! ### The minimum over `β` -/

/-- `(m + ½) log (m + ½) - (m - ½) log (m - ½)`: the largest entropy of one degree of freedom
whose count has the mean `m ≥ ½`. -/
def modeEntropy (m : ℝ) : ℝ := (m + 1 / 2) * log (m + 1 / 2) - (m - 1 / 2) * log (m - 1 / 2)

lemma continuous_modeEntropy : Continuous modeEntropy :=
  (continuous_mul_log.comp (continuous_add_const _)).sub
    (continuous_mul_log.comp (continuous_id.sub continuous_const))

/-- The inverse temperature `log ((m + ½) / (m - ½))` at which the mean count is `m`. -/
def modeBeta (m : ℝ) : ℝ := log ((m + 1 / 2) / (m - 1 / 2))

lemma modeBeta_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < modeBeta m := by
  refine Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))

/-- For this `β`, `log (2 sinh (β/2)) = -½ (log (m + ½) + log (m - ½))`. -/
lemma log_two_mul_sinh_modeBeta {m : ℝ} (hm : 1 / 2 < m) :
    log (2 * sinh (modeBeta m / 2)) = -((log (m + 1 / 2) + log (m - 1 / 2)) / 2) := by
  have ha : 0 < m + 1 / 2 := by linarith
  have hb : 0 < m - 1 / 2 := by linarith
  have h1 : 1 - exp (-modeBeta m) = (m + 1 / 2)⁻¹ := by
    rw [modeBeta, exp_neg, exp_log (by positivity)]
    field_simp
    ring
  rw [two_mul_sinh_half, h1, Real.log_mul (exp_pos _).ne' (by positivity), log_exp, Real.log_inv,
    modeBeta, Real.log_div ha.ne' hb.ne']
  ring

lemma modeBeta_mul_add_log {m : ℝ} (hm : 1 / 2 < m) (n : ℕ) :
    modeBeta m * (n * m) + log ((2 * sinh (modeBeta m / 2))⁻¹ ^ n) = n * modeEntropy m := by
  have ha : 0 < m + 1 / 2 := by linarith
  have hb : 0 < m - 1 / 2 := by linarith
  rw [Real.log_pow, Real.log_inv, log_two_mul_sinh_modeBeta hm, modeBeta,
    Real.log_div ha.ne' hb.ne', modeEntropy]
  ring

/-- The first moment is at least `d/2`. -/
lemma card_div_two_le_toReal_countMoment [Nonempty ι] {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsDensityOperator ρ) (h : countMoment 1 ρ ≠ ⊤) :
    (Fintype.card ι : ℝ) / 2 ≤ (countMoment 1 ρ).toReal := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : countMoment 0 ρ = 1 := by
    rw [← hρ.posTrace_eq_one, ContinuousLinearMap.posTrace_eq_tsum hρ.nonneg hermitePiBasis]
    simp [countMoment, energy]
  have h1 := countMoment_le zero_le_one ρ
  rw [h0] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) h1
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Nat.sub_zero,
    pow_one, div_mul_eq_mul_div, le_div_iff₀ hd] at h2
  linarith

/-- **Proposition 7, the minimum over `β`**, for every `d`:
`S(ρ) ≤ d [(m + ½) log (m + ½) - (m - ½) log (m - ½)]` with `m = M₁(ρ) / d`. -/
theorem toReal_vonNeumannEntropy_le_modeEntropy [Nonempty ι] {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsDensityOperator ρ) (h : countMoment 1 ρ ≠ ⊤) :
    (vonNeumannEntropy ρ).toReal ≤
      Fintype.card ι * modeEntropy ((countMoment 1 ρ).toReal / Fintype.card ι) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set M := (countMoment 1 ρ).toReal
  have hM : 1 / 2 ≤ M / Fintype.card ι := by
    rw [le_div_iff₀ hd]
    linarith [card_div_two_le_toReal_countMoment hρ h]
  -- the bound holds for every `m > M / d`, and `modeEntropy` is continuous
  have hc : Tendsto (fun m => Fintype.card ι * modeEntropy m) (𝓝[>] (M / Fintype.card ι))
      (𝓝 (Fintype.card ι * modeEntropy (M / Fintype.card ι))) :=
    ((continuous_modeEntropy.tendsto _).mono_left nhdsWithin_le_nhds).const_mul _
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm1 : 1 / 2 < m := hM.trans_lt hm
  have hm2 : M ≤ Fintype.card ι * m := by
    rw [← div_le_iff₀' hd]
    exact (Set.mem_Ioi.1 hm).le
  rw [← modeBeta_mul_add_log hm1]
  refine (toReal_vonNeumannEntropy_le_mul_add_log hρ h (modeBeta_pos hm1)).trans ?_
  have := modeBeta_pos hm1
  gcongr

/-- **Proposition 7 for one degree of freedom**:
`S(ρ) ≤ (M₁ + ½) log (M₁ + ½) - (M₁ - ½) log (M₁ - ½)`. -/
theorem toReal_vonNeumannEntropy_le_of_card_eq_one [Nonempty ι] (hd : Fintype.card ι = 1)
    {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsDensityOperator ρ) (h : countMoment 1 ρ ≠ ⊤) :
    (vonNeumannEntropy ρ).toReal ≤
      ((countMoment 1 ρ).toReal + 1 / 2) * log ((countMoment 1 ρ).toReal + 1 / 2) -
        ((countMoment 1 ρ).toReal - 1 / 2) * log ((countMoment 1 ρ).toReal - 1 / 2) := by
  simpa [hd, modeEntropy] using toReal_vonNeumannEntropy_le_modeEntropy hρ h

/-- The thermal ensemble at the inverse temperature `modeBeta m` has the first moment `d m`. -/
theorem toReal_countMoment_thermalEnsemble_modeBeta [Nonempty ι] {m : ℝ} (hm : 1 / 2 < m) :
    (countMoment 1 (thermalEnsemble ι (modeBeta m))).toReal = Fintype.card ι * m := by
  have ha : 0 < m + 1 / 2 := by linarith
  have hb : 0 < m - 1 / 2 := by linarith
  have hβ := modeBeta_pos hm
  have hs : 0 < sinh (modeBeta m / 2) := sinh_pos_iff.2 (by positivity)
  rw [toReal_countMoment_thermalEnsemble hβ]
  have h1 : exp (modeBeta m / 2) ^ 2 = (m + 1 / 2) / (m - 1 / 2) := by
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, modeBeta,
      exp_log (by positivity)]
  have h2 : cosh (modeBeta m / 2) = 2 * m * sinh (modeBeta m / 2) := by
    have hx := exp_pos (modeBeta m / 2)
    rw [cosh_eq, sinh_eq, exp_neg]
    rw [eq_div_iff hb.ne'] at h1
    field_simp
    linarith
  rw [h2]
  field_simp

/-- **The bound is optimal**: for every `M > d/2`, the largest entropy of a density operator with
the first moment `M` is `d [(m + ½) log (m + ½) - (m - ½) log (m - ½)]`, `m = M / d`. It is attained
by the thermal ensemble. -/
theorem isGreatest_vonNeumannEntropy [Nonempty ι] {m : ℝ} (hm : 1 / 2 < m) :
    IsGreatest (vonNeumannEntropy '' {ρ : L2 ι →L[ℂ] L2 ι | IsDensityOperator ρ ∧
      countMoment 1 ρ = ENNReal.ofReal (Fintype.card ι * m)})
        (ENNReal.ofReal (Fintype.card ι * modeEntropy m)) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hβ := modeBeta_pos hm
  have hσ := isSchwartzDensity_thermalEnsemble (ι := ι) hβ
  have hM := toReal_countMoment_thermalEnsemble_modeBeta (ι := ι) hm
  refine ⟨⟨thermalEnsemble ι (modeBeta m), ⟨hσ.1, ?_⟩, ?_⟩, ?_⟩
  · rw [← hM, ENNReal.ofReal_toReal (hσ.2 1)]
  · rw [← modeBeta_mul_add_log hm, ← hM, ← toReal_vonNeumannEntropy_thermalEnsemble hβ,
      ENNReal.ofReal_toReal (vonNeumannEntropy_ne_top_of_countMoment_one hσ.1 (hσ.2 1))]
  · rintro _ ⟨ρ, ⟨hρ, hE⟩, rfl⟩
    have hfin : countMoment 1 ρ ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal (vonNeumannEntropy_ne_top_of_countMoment_one hρ hfin)]
    refine ENNReal.ofReal_le_ofReal ((toReal_vonNeumannEntropy_le_modeEntropy hρ hfin).trans_eq ?_)
    rw [hE, ENNReal.toReal_ofReal (by positivity), mul_div_cancel_left₀ _ hd.ne']

/-! ### Infinite entropy -/

/-- There are density operators on `L²(ℝᵈ)` with infinite entropy. -/
theorem exists_vonNeumannEntropy_eq_top [Nonempty ι] :
    ∃ ρ : L2 ι →L[ℂ] L2 ι, IsDensityOperator ρ ∧ vonNeumannEntropy ρ = ⊤ :=
  exists_isDensityOperator_vonNeumannEntropy_eq_top fun _ =>
    not_finite_iff_infinite.2 inferInstance
      (hermitePiBasis (ι := ι)).orthonormal.linearIndependent.finite

end SchwartzEnsembles
