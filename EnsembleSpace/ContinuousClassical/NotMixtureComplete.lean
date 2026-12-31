/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.InfiniteMixture
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import EnsembleSpace.ContinuousClassical.MixingDistance
import EnsembleSpace.MixtureEntropy
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ForMathlib.MeasureTheory.Measure.PrescribedVolume
import ForMathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The continuous classical space is not mixture complete

Example 20 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`). Choose pairwise
disjoint regions of the volumes `Aᵢ` (broad) and `1 / Aᵢ` (narrow), with `Aᵢ = 2 ^ 2 ^ (i + 1)`. Let
`eᵢ` be the equal mixture of the uniform distributions on the two regions of index `i`, and
`pᵢ = 2⁻¹ ^ (i + 1)`. In Lean `i` starts at `0`; the note's index is `i + 1`.

* `S(eᵢ) = log 2`, one bit: the entropies `± log Aᵢ` of the two parts cancel. The `eᵢ` are pairwise
  orthogonal, and `H(p) = 2 log 2`.
* Hence the partial mixtures have bounded entropies, with `S(mₙ) → 3 log 2` in every order.
* The density `ρ = ∑ᵢ pᵢ ρᵢ` has the constant value `pᵢ / (2 Aᵢ)` on the broad region and
  `pᵢ Aᵢ / 2` on the narrow region. With `q = (i + 2) / 2 ^ (i + 1)`, their contributions to
  `-∫ ρ log ρ dμ` are `½ (1 + q) log 2` and `-½ (1 - q) log 2`. The sum of the first and the sum of
  the second over all `i` are infinite. So the entropy of `ρ` is not defined, and the mixture does
  not converge, neither in `τ_S` nor for the mixing distance.

Regions with these volumes exist in every space of finite non-zero dimension with a Haar measure,
for instance in the phase space `ℝⁿ × ℝⁿ` with the Liouville measure
(`MeasureTheory.Measure.exists_pairwise_disjoint_measure_eq`), and in general for every measure
without atoms and of infinite total volume, by Sierpiński's theorem. In a finite volume they cannot
exist, and there the space is mixture complete
(`EnsembleSpace.ContinuousClassical.mixtureComplete_of_isFiniteMeasure`).

## Main definitions

* `EnsembleSpace.ContinuousClassical.Regions`: the broad and the narrow regions.
* `EnsembleSpace.ContinuousClassical.Regions.ens`: the ensembles `eᵢ`.

## Main results

* `EnsembleSpace.ContinuousClassical.Regions.diffEntropy_ens`,
  `EnsembleSpace.ContinuousClassical.Regions.orthogonal_ens`: `S(eᵢ) = log 2`, and `eᵢ ⊥ eⱼ`;
* `EnsembleSpace.ContinuousClassical.Regions.tendsto_entropy_partialMix`: `S(mₙ) → 3 log 2`, in
  every order;
* `EnsembleSpace.ContinuousClassical.Regions.setIntegral_negMulLog_broad`,
  `EnsembleSpace.ContinuousClassical.Regions.setIntegral_negMulLog_narrow`: the contributions of the
  regions to the entropy of `ρ`;
* `EnsembleSpace.ContinuousClassical.Regions.lintegral_eq_top`: the positive and the negative part
  of `-∫ ρ log ρ dμ` are both infinite;
* `EnsembleSpace.ContinuousClassical.Regions.not_exists_hasMixture`,
  `EnsembleSpace.ContinuousClassical.Regions.not_exists_tendsto_mixingDistance`: the mixture does
  not converge;
* `EnsembleSpace.ContinuousClassical.mixtureComplete_iff`: if `μ` has no atoms, the space is mixture
  complete if and only if the total volume is finite;
* `EnsembleSpace.ContinuousClassical.not_mixtureComplete`,
  `EnsembleSpace.ContinuousClassical.not_mixtureComplete_phaseSpace`: Example 20.
-/

@[expose] public noncomputable section

open Convexity Filter MeasureTheory Real Set Topology unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The volumes of the regions: `Aᵢ = 2 ^ 2 ^ (i + 1)` for the broad region `inl i`, and `1 / Aᵢ`
for the narrow region `inr i`. -/
def vol : ℕ ⊕ ℕ → ℝ := Sum.elim (fun i ↦ 2 ^ 2 ^ (i + 1)) fun i ↦ (2 ^ 2 ^ (i + 1))⁻¹

lemma vol_pos (k : ℕ ⊕ ℕ) : 0 < vol k := by
  rcases k with i | i <;> simp only [vol, Sum.elim_inl, Sum.elim_inr] <;> positivity

lemma log_vol_inl (i : ℕ) : log (vol (.inl i)) = 2 ^ (i + 1) * log 2 := by
  simp [vol, log_pow]

lemma log_vol_inr (i : ℕ) : log (vol (.inr i)) = -(2 ^ (i + 1) * log 2) := by
  simp [vol, log_pow, log_inv]

variable (μ) in
/-- Pairwise disjoint regions `inl i` (broad) of volume `Aᵢ` and `inr i` (narrow) of volume
`1 / Aᵢ`. -/
structure Regions where
  /-- The regions. -/
  region : ℕ ⊕ ℕ → Set Ω
  measurableSet (k : ℕ ⊕ ℕ) : MeasurableSet (region k)
  disjoint : Pairwise (Function.onFun Disjoint region)
  measure_eq (k : ℕ ⊕ ℕ) : μ (region k) = ENNReal.ofReal (vol k)

namespace Regions

variable (R : Regions μ)

lemma measure_ne_zero (k : ℕ ⊕ ℕ) : μ (R.region k) ≠ 0 := by
  rw [R.measure_eq]
  exact (ENNReal.ofReal_pos.2 (vol_pos k)).ne'

lemma measure_ne_top (k : ℕ ⊕ ℕ) : μ (R.region k) ≠ ∞ := by
  rw [R.measure_eq]
  exact ENNReal.ofReal_ne_top

lemma measureReal_eq (k : ℕ ⊕ ℕ) : μ.real (R.region k) = vol k := by
  rw [measureReal_def, R.measure_eq, ENNReal.toReal_ofReal (vol_pos k).le]

/-! ### The ensembles -/

/-- The uniform distribution on a region. -/
def uni (k : ℕ ⊕ ℕ) : Density μ :=
  uniform (R.region k) (R.measurableSet k) (R.measure_ne_zero k) (R.measure_ne_top k)

/-- The densities of all uniform distributions, at almost every point. -/
lemma uni_ae : ∀ᵐ x ∂μ, ∀ k, R.uni k x = (R.region k).indicator (fun _ ↦ (vol k)⁻¹) x := by
  refine ae_all_iff.2 fun k ↦ ?_
  filter_upwards [uniform_ae (R.measurableSet k) (R.measure_ne_zero k) (R.measure_ne_top k)]
    with x hx
  rw [uni, hx, R.measureReal_eq]

/-- The equal mixture of the uniform distributions on the two regions of index `i`. -/
def ens (i : ℕ) : Density μ := mix half (R.uni (.inl i)) (R.uni (.inr i))

/-- The densities of all `eᵢ` on the regions, at almost every point. -/
lemma ens_ae : ∀ᵐ x ∂μ, ∀ i k, x ∈ R.region k →
    R.ens i x = if Sum.elim id id k = i then (2 * vol k)⁻¹ else 0 := by
  filter_upwards [R.uni_ae, ae_all_iff.2 fun i ↦ mix_ae half (R.uni (.inl i)) (R.uni (.inr i))]
    with x hu hm i k hk
  have h (l : ℕ ⊕ ℕ) : R.uni l x = if l = k then (vol k)⁻¹ else 0 := by
    rw [hu]
    split_ifs with hl
    · rw [hl, indicator_of_mem hk]
    · exact indicator_of_notMem (disjoint_right.1 (R.disjoint hl) hk) _
  rw [ens, hm, h, h, coe_half, coe_symm_half, mul_inv]
  rcases k with j | j <;> by_cases hij : j = i <;> simp [hij, eq_comm (a := i)]

/-- At almost every point outside of the regions all `eᵢ` vanish. -/
lemma ens_ae_of_notMem : ∀ᵐ x ∂μ, ∀ i, (∀ k, x ∉ R.region k) → R.ens i x = 0 := by
  filter_upwards [R.uni_ae, ae_all_iff.2 fun i ↦ mix_ae half (R.uni (.inl i)) (R.uni (.inr i))]
    with x hu hm i hx
  rw [ens, hm, hu, hu, indicator_of_notMem (hx _), indicator_of_notMem (hx _), mul_zero, mul_zero,
    add_zero]

/-- `S(eᵢ) = log 2`, one bit. -/
lemma diffEntropy_ens (i : ℕ) : diffEntropy (R.ens i) = log 2 := by
  have h : IsOrthogonalFor diffEntropy (R.uni (.inl i)) (R.uni (.inr i)) := by
    refine isOrthogonalFor_of_disjoint ?_
    filter_upwards [R.uni_ae] with x hx
    rw [hx, hx]
    by_cases hk : x ∈ R.region (.inl i)
    · exact .inr (indicator_of_notMem (disjoint_left.1 (R.disjoint (by simp)) hk) _)
    · exact .inl (indicator_of_notMem hk _)
  rw [ens, h half, uni, uni, diffEntropy_uniform, diffEntropy_uniform, R.measureReal_eq,
    R.measureReal_eq, log_vol_inl, log_vol_inr, coe_half, coe_symm_half, binEntropy_two_inv]
  ring

/-! ### The density of the mixture -/

/-- The value of the density `ρ = ∑ᵢ pᵢ ρᵢ` on the region `k`. -/
def value (k : ℕ ⊕ ℕ) : ℝ := (1 / 2) ^ (Sum.elim id id k + 1) * (2 * vol k)⁻¹

/-- On the regions `ρ` is constant, at almost every point. -/
lemma mixL1_ae : ∀ᵐ x ∂μ, ∀ k, x ∈ R.region k → mixL1 .halving R.ens x = value k := by
  filter_upwards [hasSum_mixL1_ae .halving R.ens, R.ens_ae] with x hx h k hk
  have hs := hasSum_single (f := fun j ↦ Weights.halving j * R.ens j x) (Sum.elim id id k)
    fun j hj ↦ by rw [h j k hk, ite_eq_right hj.symm, mul_zero]
  rw [hx.unique hs, h _ k hk, ite_eq_left rfl, value, Weights.halving_apply]

/-- The contribution of a region to the entropy of `ρ`. -/
def contribution (k : ℕ ⊕ ℕ) : ℝ := vol k * negMulLog (value k)

lemma negMulLog_value (k : ℕ ⊕ ℕ) : contribution k =
    (1 / 2) ^ (Sum.elim id id k + 2) * (log (vol k) + (Sum.elim id id k + 2 : ℕ) * log 2) := by
  have hv := (vol_pos k).ne'
  rw [contribution, value, negMulLog, log_mul (by positivity) (by positivity), log_inv,
    log_mul two_ne_zero hv, log_pow, one_div, log_inv]
  push_cast
  field_simp
  ring

/-- The broad region of index `i` contributes `½ (1 + (i + 2) / 2 ^ (i + 1)) log 2`. -/
lemma contribution_inl (i : ℕ) :
    contribution (.inl i) = 2⁻¹ * (1 + (i + 2) / 2 ^ (i + 1)) * log 2 := by
  rw [negMulLog_value, log_vol_inl]
  simp only [Sum.elim_inl, id]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

/-- The narrow region of index `i` contributes `-½ (1 - (i + 2) / 2 ^ (i + 1)) log 2`. -/
lemma contribution_inr (i : ℕ) :
    contribution (.inr i) = -(2⁻¹ * (1 - (i + 2) / 2 ^ (i + 1)) * log 2) := by
  rw [negMulLog_value, log_vol_inr]
  simp only [Sum.elim_inr, id]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

lemma setIntegral_negMulLog (k : ℕ ⊕ ℕ) :
    ∫ x in R.region k, negMulLog (mixL1 .halving R.ens x) ∂μ = contribution k := by
  rw [setIntegral_congr_ae (g := fun _ ↦ negMulLog (value k)) (R.measurableSet k),
    setIntegral_const, R.measureReal_eq, smul_eq_mul, contribution]
  filter_upwards [R.mixL1_ae] with x hx hk
  rw [hx k hk]

/-- The contribution of the broad region to the entropy of `ρ`. -/
theorem setIntegral_negMulLog_broad (i : ℕ) :
    ∫ x in R.region (.inl i), negMulLog (mixL1 .halving R.ens x) ∂μ =
      2⁻¹ * (1 + (i + 2) / 2 ^ (i + 1)) * log 2 := by
  rw [setIntegral_negMulLog, contribution_inl]

/-- The contribution of the narrow region to the entropy of `ρ`. -/
theorem setIntegral_negMulLog_narrow (i : ℕ) :
    ∫ x in R.region (.inr i), negMulLog (mixL1 .halving R.ens x) ∂μ =
      -(2⁻¹ * (1 - (i + 2) / 2 ^ (i + 1)) * log 2) := by
  rw [setIntegral_negMulLog, contribution_inr]

/-- If the contributions of infinitely many regions tend to a positive limit, after applying `φ`,
the integral of the positive part is infinite. -/
private lemma lintegral_eq_top_of_tendsto {φ : ℝ → ℝ} {f : ℕ → ℕ ⊕ ℕ} (hf : f.Injective) {c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun i ↦ vol (f i) * φ (value (f i))) atTop (𝓝 c)) :
    ∫⁻ x, ENNReal.ofReal (φ (mixL1 .halving R.ens x)) ∂μ = ∞ := by
  have h₁ (i : ℕ) : ∫⁻ x in R.region (f i), ENNReal.ofReal (φ (mixL1 .halving R.ens x)) ∂μ =
      ENNReal.ofReal (vol (f i) * φ (value (f i))) := by
    rw [setLIntegral_congr_fun_ae (g := fun _ ↦ ENNReal.ofReal (φ (value (f i))))
      (R.measurableSet _), setLIntegral_const, R.measure_eq, mul_comm,
      ENNReal.ofReal_mul (vol_pos _).le]
    filter_upwards [R.mixL1_ae] with x hx hk
    rw [hx _ hk]
  have h₂ : ∑' i, ENNReal.ofReal (vol (f i) * φ (value (f i))) = ∞ := by
    by_contra hne
    have := tendsto_nhds_unique (ENNReal.tendsto_ofReal h) (Nat.cofinite_eq_atTop ▸
      ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne)
    exact hc.not_ge (ENNReal.ofReal_eq_zero.1 this)
  refine top_unique (h₂ ▸ ?_)
  simp only [← h₁]
  have hd : Pairwise (Function.onFun Disjoint fun i ↦ R.region (f i)) :=
    fun i j hij ↦ R.disjoint (hf.ne hij)
  rw [← lintegral_iUnion (fun i ↦ R.measurableSet _) hd]
  exact setLIntegral_le_lintegral _ _

private lemma tendsto_add_two_div_two_pow :
    Tendsto (fun i : ℕ ↦ ((i : ℝ) + 2) / 2 ^ (i + 1)) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).comp
    (tendsto_add_atTop_nat 1)
  have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))).comp
    (tendsto_add_atTop_nat 1)
  have := h₁.add h₂
  rw [add_zero] at this
  refine this.congr fun i ↦ ?_
  simp only [Function.comp_apply, pow_one, pow_zero]
  push_cast
  ring

/-- The positive and the negative part of `-∫ ρ log ρ dμ` are both infinite, so the entropy of
`ρ = ∑ᵢ pᵢ ρᵢ` is not defined. -/
theorem lintegral_eq_top :
    ∫⁻ x, ENNReal.ofReal (negMulLog (mixL1 .halving R.ens x)) ∂μ = ∞ ∧
      ∫⁻ x, ENNReal.ofReal (-negMulLog (mixL1 .halving R.ens x)) ∂μ = ∞ := by
  have hc : 0 < 2⁻¹ * log 2 := mul_pos (by norm_num) (log_pos one_lt_two)
  refine ⟨R.lintegral_eq_top_of_tendsto Sum.inl_injective hc ?_,
    R.lintegral_eq_top_of_tendsto (φ := fun x ↦ -negMulLog x) Sum.inr_injective hc ?_⟩
  · refine Tendsto.congr (fun i ↦ (contribution_inl i).symm) ?_
    simpa using ((tendsto_add_two_div_two_pow.const_add 1).const_mul 2⁻¹).mul_const (log 2)
  · refine Tendsto.congr (fun i ↦ ?_) (f₁ := fun i : ℕ ↦
      2⁻¹ * (1 - ((i : ℝ) + 2) / 2 ^ (i + 1)) * log 2) ?_
    · rw [mul_neg, ← contribution, contribution_inr, neg_neg]
    · simpa using ((tendsto_add_two_div_two_pow.const_sub 1).const_mul 2⁻¹).mul_const (log 2)

lemma not_integrable : ¬ Integrable (fun x ↦ negMulLog (mixL1 .halving R.ens x)) μ := fun h ↦
  h.lintegral_lt_top.ne R.lintegral_eq_top.1

/-! ### The mixture does not converge -/

/-- The mixture `∑ᵢ pᵢ eᵢ` does not converge in `τ_S`. -/
theorem not_exists_hasMixture : ¬ ∃ m, Weights.halving.HasMixture R.ens m := by
  rw [exists_hasMixture_iff]
  exact R.not_integrable

/-- The partial mixtures have no limit for the mixing distance either. -/
theorem not_exists_tendsto_mixingDistance :
    ¬ ∃ m, Tendsto (fun n ↦ mixingDistance (Weights.halving.partialMix R.ens n) m) atTop (𝓝 0) := by
  rintro ⟨m, hm⟩
  refine R.not_exists_hasMixture ⟨m, hasMixture_iff.2 ?_⟩
  exact tendsto_nhds_unique (tendsto_mixingDistance_iff.1 hm) (tendsto_toL1_partialMix _ _)

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- The `eᵢ` are pairwise orthogonal. -/
lemma orthogonal_ens : Pairwise fun i j ↦ Orthogonal (R.ens i) (R.ens j) := by
  intro i j hij
  rw [orthogonal_iff]
  filter_upwards [R.ens_ae, R.ens_ae_of_notMem] with x h₁ h₂
  by_cases hx : ∃ k, x ∈ R.region k
  · obtain ⟨k, hk⟩ := hx
    rw [h₁ i k hk, h₁ j k hk]
    by_cases hki : Sum.elim id id k = i
    · exact .inr (ite_eq_right fun h ↦ hij (hki.symm.trans h))
    · exact .inl (ite_eq_right hki)
  · exact .inl (h₂ i (not_exists.1 hx))

/-- The entropies of the partial mixtures converge to `3 log 2`, three bits, in every order. -/
theorem tendsto_entropy_partialMix (s : ℕ ≃ ℕ) :
    Tendsto (fun n ↦ entropy ((Weights.halving.comp s.toEmbedding).partialMix (R.ens ∘ s) n)) atTop
      (𝓝 (3 * log 2)) := by
  set p := Weights.halving.comp s.toEmbedding with hp
  have hps (i : ℕ) : p i = (1 / 2) ^ (s i + 1) := by
    have h₁ : ∑' j, Weights.halving (s j) = 1 :=
      (s.tsum_eq fun j ↦ Weights.halving j).trans Weights.halving.hasSum.tsum_eq
    simp only [hp, Weights.comp, Equiv.coe_toEmbedding, h₁, inv_one, one_mul]
    rfl
  have hH : HasSum (fun i ↦ negMulLog (p i)) (2 * log 2) := by
    simp only [hps]
    exact s.hasSum_iff.2 hasSum_negMulLog_half_pow
  have hS : HasSum (fun i ↦ p i * entropy ((R.ens ∘ s) i)) (1 * log 2) := by
    simp only [Function.comp_apply, entropy_eq_diffEntropy, diffEntropy_ens]
    exact p.hasSum.mul_right _
  have h := p.tendsto_entropy_partialMix_of_orthogonal (e := R.ens ∘ s)
    (fun i j hij ↦ R.orthogonal_ens (s.injective.ne hij)) hH.summable hS.summable
  rwa [hH.tsum_eq, hS.tsum_eq, ← add_mul, show (2 : ℝ) + 1 = 3 by norm_num] at h

/-- The entropies of the partial mixtures converge to `3 log 2`, three bits. -/
theorem tendsto_entropy_partialMix_halving :
    Tendsto (fun n ↦ entropy (Weights.halving.partialMix R.ens n)) atTop (𝓝 (3 * log 2)) := by
  refine (R.tendsto_entropy_partialMix (Equiv.refl ℕ)).congr fun n ↦ ?_
  refine congrArg entropy ((Weights.partialMix_comp _ (Equiv.refl ℕ).toEmbedding R.ens n).trans ?_)
  simp [Weights.partialMix]

include R in
/-- If there are regions of the volumes `Aᵢ` and `1 / Aᵢ`, the space is not mixture complete. -/
theorem not_mixtureComplete : ¬ MixtureComplete (Density μ) := fun h ↦
  R.not_exists_hasMixture (h _ _ R.tendsto_entropy_partialMix_halving.bddAbove_range
    R.tendsto_entropy_partialMix_halving.bddBelow_range)

end Regions

/-! ### Measures without atoms -/

section NoAtoms

variable [SigmaFinite μ] [NoAtoms μ]

omit [SigmaFinite μ] in
/-- A measure without atoms has the regions if the total volume is infinite. -/
theorem nonempty_regions_of_noAtoms (hT : μ univ = ∞) : Nonempty (Regions μ) := by
  obtain ⟨s, hd, hs⟩ := NoAtoms.exists_pairwise_disjoint_measure_eq (μ := μ) .univ hT
    fun n ↦ (vol (Equiv.natSumNatEquivNat.symm n)).toNNReal
  exact ⟨⟨fun k ↦ s (Equiv.natSumNatEquivNat k), fun k ↦ (hs _).2.1,
    fun k l hkl ↦ hd (Equiv.natSumNatEquivNat.injective.ne hkl), fun k ↦ by
      rw [(hs _).2.2, Equiv.symm_apply_apply]; rfl⟩⟩

variable (μ) in
/-- If `μ` has no atoms, the continuous classical space is mixture complete if and only if the total
volume is finite. -/
theorem mixtureComplete_iff [NeZero μ] [IsSeparable μ] :
    MixtureComplete (Density μ) ↔ IsFiniteMeasure μ := by
  refine ⟨fun h ↦ ⟨lt_top_iff_ne_top.2 fun hT ↦ ?_⟩, fun _ ↦ mixtureComplete_of_isFiniteMeasure μ⟩
  exact (nonempty_regions_of_noAtoms hT).elim fun R ↦ R.not_mixtureComplete h

end NoAtoms

/-! ### Example 20 -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A space of finite non-zero dimension with a Haar measure contains the regions. -/
theorem nonempty_regions : Nonempty (Regions μ) := by
  obtain ⟨s, hd, hm, hv⟩ := μ.exists_pairwise_disjoint_measure_eq
    fun n ↦ (vol (Equiv.natSumNatEquivNat.symm n)).toNNReal
  exact ⟨⟨fun k ↦ s (Equiv.natSumNatEquivNat k), fun k ↦ hm _,
    fun k l hkl ↦ hd (Equiv.natSumNatEquivNat.injective.ne hkl), fun k ↦ by
      rw [hv, Equiv.symm_apply_apply]; rfl⟩⟩

/-- **Example 20** of the note: the probability densities of finite entropy on a real vector space
of finite non-zero dimension, with a Haar measure, do not form a mixture complete ensemble space. -/
theorem not_mixtureComplete : ¬ MixtureComplete (Density μ) :=
  (nonempty_regions μ).elim fun R ↦ R.not_mixtureComplete

-- the instance of `EnsembleSpace` for `ℝⁿ × ℝⁿ` is larger than the default limit
set_option synthInstance.maxSize 1000 in
/-- **Example 20** of the note, for the phase space `ℝⁿ × ℝⁿ` of `n ≥ 1` degrees of freedom with the
Liouville measure `dq₁ … dqₙ dp₁ … dpₙ`. -/
theorem not_mixtureComplete_phaseSpace (n : ℕ) [NeZero n] :
    ¬ MixtureComplete (Density (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ)))) :=
  have : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  not_mixtureComplete volume

end Haar

end EnsembleSpace.ContinuousClassical
