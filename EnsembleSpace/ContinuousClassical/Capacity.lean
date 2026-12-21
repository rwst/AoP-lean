/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Separate
public import EnsembleSpace.FractionCapacity
public import EnsembleSpace.StateCapacity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# State capacity and fraction capacity in the continuous classical ensemble spaces

An event `U`, a measurable set of a phase space with the volume `μ`, corresponds to the set of the
densities that vanish almost everywhere outside of `U`. The state capacity of this set is the volume
`μ(U)`. Its fraction capacity with respect to a density `ρ` is the probability `∫_U ρ dμ`.

**Proofs.** The uniform distribution on a set of volume `V` has the entropy `log V`. For every
density `ρ` on a set of volume `V`, `-ρ log ρ ≤ ρ log V + (1/V - ρ)`, because `log x ≤ x - 1` for
`x = 1 / (V ρ)`. The integral over the set gives `S(ρ) ≤ log V`. The proof for the fraction capacity
is that of the discrete case.

## Main definitions

* `EnsembleSpace.ContinuousClassical.supportedOn μ U`.

## Main results

* `EnsembleSpace.ContinuousClassical.diffEntropy_le_log`;
* `EnsembleSpace.ContinuousClassical.stateCapacity_supportedOn`;
* `EnsembleSpace.ContinuousClassical.fractionCapacity_supportedOn`: the fraction capacity is
  `ρ(U)`, for the probability measure of `ρ`.
-/

@[expose] public section

open Convexity MeasureTheory Real Set unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Set Ω}

variable (μ) in
/-- The densities that vanish almost everywhere outside of `U`. -/
def supportedOn (U : Set Ω) : Set (Density μ) := {a | ∀ᵐ x ∂μ, x ∉ U → a x = 0}

lemma isConvexSet_supportedOn : IsConvexSet ℝ (supportedOn μ U) :=
  isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ by
    filter_upwards [ha, hb, mix_ae p a b] with x h₁ h₂ h₃ hx
    rw [h₃, h₁ hx, h₂ hx, mul_zero, mul_zero, add_zero]

/-! ### State capacity -/

lemma setIntegral_eq_one {a : Density μ} (ha : a ∈ supportedOn μ U) : ∫ x in U, a x ∂μ = 1 := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero ha, a.integral_eq_one]

/-- A set that carries a density does not have the volume zero. -/
lemma measure_ne_zero {a : Density μ} (ha : a ∈ supportedOn μ U) : μ U ≠ 0 := fun h ↦ by
  have := setIntegral_eq_one ha
  rw [setIntegral_measure_zero _ h] at this
  exact zero_ne_one this

/-- **The uniform distribution has the largest entropy**: a density on a set of finite volume `V`
has at most the entropy `log V`. -/
theorem diffEntropy_le_log {a : Density μ} (ha : a ∈ supportedOn μ U) (hT : μ U ≠ ∞) :
    diffEntropy a ≤ log (μ.real U) := by
  have hV : 0 < μ.real U := ENNReal.toReal_pos (measure_ne_zero ha) hT
  have hS : diffEntropy a = ∫ x in U, negMulLog (a x) ∂μ :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero
      (by filter_upwards [ha] with x hx hxU using by simp [hx hxU])).symm
  have hc : IntegrableOn (fun _ : Ω ↦ (μ.real U)⁻¹) U μ := integrableOn_const hT
  have hai : IntegrableOn a U μ := a.integrable.integrableOn
  have key : ∀ᵐ x ∂μ.restrict U, negMulLog (a x) ≤
      a x * log (μ.real U) + ((μ.real U)⁻¹ - a x) := by
    filter_upwards [ae_restrict_of_ae a.nonneg] with x hx
    rcases (show 0 ≤ a x from hx).eq_or_lt with h | h
    · rw [← h]
      simp
    · have h₁ := log_le_sub_one_of_pos (show 0 < (μ.real U)⁻¹ / a x by positivity)
      rw [log_div (by positivity) h.ne', log_inv] at h₁
      have h₂ := mul_le_mul_of_nonneg_left h₁ h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h₂
      rw [negMulLog]
      linarith
  rw [hS]
  refine (integral_mono_ae a.integrable_negMulLog.integrableOn
    ((hai.mul_const _).add (hc.sub hai)) key).trans_eq ?_
  have h₁ : ∫ x in U, ((μ.real U)⁻¹ - a x) ∂μ = 0 := by
    rw [integral_sub hc hai, setIntegral_eq_one ha, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hV.ne', sub_self]
  exact (integral_add (hai.mul_const _) (hc.sub hai)).trans (by
    rw [integral_mul_const, setIntegral_eq_one ha, one_mul]
    exact (add_eq_left.2 h₁))

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- **The state capacity of an event is its volume.** -/
theorem stateCapacity_supportedOn (hU : MeasurableSet U) :
    stateCapacity (supportedOn μ U) = μ U := by
  refine le_antisymm (stateCapacity_le_iff.2 fun a ha ↦ ?_) ?_
  · rw [isConvexSet_supportedOn.convexHull_eq_self] at ha
    rcases eq_or_ne (μ U) ∞ with hT | hT
    · rw [hT]
      exact le_top
    · have hV : 0 < μ.real U := ENNReal.toReal_pos (measure_ne_zero ha) hT
      rw [stateCount, entropy_eq_diffEntropy, ← ENNReal.ofReal_toReal hT]
      exact ENNReal.ofReal_le_ofReal ((le_log_iff_exp_le hV).1 (diffEntropy_le_log ha hT))
  · -- the uniform distributions on the subsets of finite volume
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨s, hs, hsU, hrs, hT⟩ := Measure.exists_subset_measure_lt_top hU hr
    have h₀ : μ s ≠ 0 := (zero_le.trans_lt hrs).ne'
    have h : uniform s hs h₀ hT.ne ∈ supportedOn μ U := by
      filter_upwards [uniform_ae hs h₀ hT.ne] with x hx hxU
      rw [hx, indicator_of_notMem fun h ↦ hxU (hsU h)]
    refine hrs.trans_le (le_trans (le_of_eq ?_)
      (stateCount_le_stateCapacity (subset_convexHull_self h)))
    have hV : 0 < μ.real s := ENNReal.toReal_pos h₀ hT.ne
    rw [stateCount, entropy_eq_diffEntropy, diffEntropy_uniform, exp_log hV, Measure.real,
      ENNReal.ofReal_toReal hT.ne]

omit [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-! ### Fraction capacity -/

lemma setIntegral_mix (p : I) (a b : Density μ) (U : Set Ω) :
    ∫ x in U, mix p a b x ∂μ = p * ∫ x in U, a x ∂μ + σ p * ∫ x in U, b x ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae (mix_ae p a b)),
    integral_add (a.integrable.integrableOn.const_mul _) (b.integrable.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]

lemma setIntegral_nonneg_of_density (a : Density μ) (U : Set Ω) : 0 ≤ ∫ x in U, a x ∂μ :=
  integral_nonneg_of_ae (ae_restrict_of_ae a.nonneg)

lemma toMeasure_apply (a : Density μ) (hU : MeasurableSet U) :
    a.toMeasure U = ENNReal.ofReal (∫ x in U, a x ∂μ) := by
  rw [Density.toMeasure, withDensity_apply _ hU, ofReal_integral_eq_lintegral_ofReal
    a.integrable.integrableOn (ae_restrict_of_ae a.nonneg)]

/-- **The fraction capacity of an event is its probability.** -/
theorem fractionCapacity_supportedOn (a : Density μ) (hU : MeasurableSet U) :
    fractionCapacity a (supportedOn μ U) = a.toMeasure U := by
  rw [toMeasure_apply a hU]
  refine le_antisymm (fractionCapacity_le_of_affine (F := fun a : Density μ ↦ ∫ x in U, a x ∂μ)
    (fun p a b ↦ setIntegral_mix p a b U) (fun a ↦ setIntegral_nonneg_of_density a U)
    (fun a ha ↦ setIntegral_eq_one ha) a) ?_
  have h := integral_add_compl hU a.integrable
  rw [a.integral_eq_one] at h
  have h' := setIntegral_nonneg_of_density a Uᶜ
  rcases (setIntegral_nonneg_of_density a U).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rcases h'.eq_or_lt with h₁ | h₁
  · rw [fractionCapacity_eq_one (subset_convexHull_self (a := a) ?_)]
    · exact ENNReal.ofReal_le_one.2 (by linarith)
    · have := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae a.nonneg)
        a.integrable.integrableOn).1 h₁.symm
      rwa [Filter.EventuallyEq, ae_restrict_iff' hU.compl] at this
  obtain ⟨c, d, hc, -, hcd⟩ := exists_eq_mix a (f := U.indicator a) (a.integrable.indicator hU)
    (by filter_upwards [a.nonneg] with x hx using indicator_nonneg (fun _ _ ↦ hx) x)
    (by filter_upwards [a.nonneg] with x hx using indicator_le_self' (fun _ _ ↦ hx) x)
    (p := ⟨∫ x in U, a x ∂μ, h₀.le, by linarith⟩) (integral_indicator hU) h₀
    (by change ∫ x in U, a x ∂μ < 1; linarith)
  refine le_fractionCapacity (subset_convexHull_self (a := c) ?_)
    ⟨∫ x in U, a x ∂μ, h₀.le, by linarith⟩ hcd
  filter_upwards [hc] with x hx hxU
  rw [hx, indicator_of_notMem hxU, mul_zero]

end EnsembleSpace.ContinuousClassical
