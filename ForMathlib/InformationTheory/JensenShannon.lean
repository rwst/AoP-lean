/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# The Jensen–Shannon divergence and the total variation distance

Let `f` and `g` be probability densities with respect to a measure `μ`, let
`T = ½ ∫ |f - g| dμ` be their total variation distance and
`J = ∫ (η((f + g) / 2) - (η(f) + η(g)) / 2) dμ`, with `η(x) = -x log x`, their Jensen–Shannon
divergence in nats. Then

`log 2 - binEntropy ((1 + T) / 2) ≤ J ≤ T log 2`

(Briët and Harremoës, *Properties of classical and quantum Jensen–Shannon divergence*,
Theorem 9 for `α = 1`, there for distributions on a finite set). The integrand of `J` is
non-negative and at most `|f - g| / 2 · log 2`, so `J` is finite without any assumption on the
entropies of `f` and `g`.

Briët and Harremoës reduce the lower bound to two outcomes by the joint convexity of `J`. Here it
is Jensen's inequality. The integrand is `m ψ(u)` with `m = (f + g) / 2`,
`u = |f - g| / (f + g)` and the convex function `ψ(u) = log 2 - binEntropy ((1 + u) / 2)`
(`Real.negMulLogGap_eq`). As `m` is a probability density and `∫ m u dμ = T`, this gives
`ψ(T) ≤ J`.

For the counting measure on a countable type these are statements about sums.

## Main results

* `MeasureTheory.integral_negMulLogGap_le`: `J ≤ T log 2`;
* `MeasureTheory.le_integral_negMulLogGap`: `log 2 - binEntropy ((1 + T) / 2) ≤ J`;
* `MeasureTheory.integral_negMulLogGap_eq`: `J` is the entropy of `(f + g) / 2` minus the mean of
  the entropies of `f` and `g` if these are finite;
* `tsum_negMulLogGap_le`, `le_tsum_negMulLogGap`: the two bounds for distributions on a countable
  type.
-/

public section

open MeasureTheory Real Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

lemma integrable_negMulLogGap (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hg₀ : 0 ≤ᵐ[μ] g) : Integrable (fun x ↦ negMulLogGap (f x) (g x)) μ := by
  refine (((hf.sub hg).abs.div_const 2).mul_const (log 2)).mono'
    (continuous_negMulLogGap.comp_aestronglyMeasurable (hf.1.prodMk hg.1)) ?_
  filter_upwards [hf₀, hg₀] with x hx hy
  rw [norm_eq_abs, abs_of_nonneg (negMulLogGap_nonneg hx hy)]
  exact negMulLogGap_le hx hy

/-- The Jensen–Shannon divergence is at most the total variation distance, in bits. -/
theorem integral_negMulLogGap_le (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hg₀ : 0 ≤ᵐ[μ] g) :
    ∫ x, negMulLogGap (f x) (g x) ∂μ ≤ (∫ x, |f x - g x| ∂μ) / 2 * log 2 := by
  rw [← integral_div, ← integral_mul_const]
  refine integral_mono_ae (integrable_negMulLogGap hf hg hf₀ hg₀)
    (((hf.sub hg).abs.div_const 2).mul_const (log 2)) ?_
  filter_upwards [hf₀, hg₀] with x hx hy using negMulLogGap_le hx hy

/-- **The lower bound of Briët and Harremoës**: two probability densities of total variation
distance `T` have Jensen–Shannon divergence at least `log 2 - binEntropy ((1 + T) / 2)`. -/
theorem le_integral_negMulLogGap (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hg₀ : 0 ≤ᵐ[μ] g) (hf₁ : ∫ x, f x ∂μ = 1) (hg₁ : ∫ x, g x ∂μ = 1) :
    log 2 - binEntropy ((1 + (∫ x, |f x - g x| ∂μ) / 2) / 2) ≤
      ∫ x, negMulLogGap (f x) (g x) ∂μ := by
  -- the probability measure `ν` with density `(f + g) / 2`
  set m : X → ℝ := fun x ↦ (f x + g x) / 2 with hm
  set u : X → ℝ := fun x ↦ |f x - g x| / (f x + g x) with hu
  have hmi : Integrable m μ := (hf.add hg).div_const 2
  have hm₀ : 0 ≤ᵐ[μ] m := by
    filter_upwards [hf₀, hg₀] with x hx hy using div_nonneg (add_nonneg hx hy) zero_le_two
  have hmm : AEMeasurable (fun x ↦ ENNReal.ofReal (m x)) μ := hmi.1.aemeasurable.ennreal_ofReal
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (m x) with hν
  have hνp : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hmi hm₀, integral_div, integral_add hf hg, hf₁, hg₁]
    norm_num
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  -- integrals with respect to `ν`
  have hint (φ : X → ℝ) : ∫ x, φ x ∂ν = ∫ x, m x * φ x ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hmm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hm₀] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  have hu₀ : ∀ᵐ x ∂ν, u x ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [hac.ae_le hf₀, hac.ae_le hg₀] with x hx hy
    exact Icc_subset_Icc_left (by norm_num) (abs_sub_div_add_mem_Icc hx hy)
  have hum : AEStronglyMeasurable u ν :=
    ((hf.sub hg).abs.1.aemeasurable.div
      (hf.1.aemeasurable.add hg.1.aemeasurable)).aestronglyMeasurable.mono_ac hac
  have hui : Integrable u ν := by
    refine .of_bound hum 1 ?_
    filter_upwards [hu₀] with x hx using abs_le.2 hx
  have hψi : Integrable ((fun u ↦ log 2 - binEntropy ((1 + u) / 2)) ∘ u) ν := by
    refine .of_bound (continuous_log_two_sub_binEntropy.comp_aestronglyMeasurable hum) (log 2) ?_
    filter_upwards [hu₀] with x hx
    rw [Function.comp_apply, norm_eq_abs, abs_of_nonneg (log_two_sub_binEntropy_nonneg _),
      sub_le_self_iff]
    exact binEntropy_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  have key := convexOn_log_two_sub_binEntropy.map_integral_le
    continuous_log_two_sub_binEntropy.continuousOn isClosed_Icc hu₀ hui hψi
  rw [hint, hint] at key
  convert key using 1
  · rw [← integral_div]
    congr 4
    refine integral_congr_ae ?_
    filter_upwards [hf₀, hg₀] with x hx hy
    rcases (add_nonneg hx hy).eq_or_lt with hs | hs
    · have h₁ : f x = 0 := le_antisymm (by simp only [Pi.zero_apply] at *; linarith) hx
      have h₂ : g x = 0 := le_antisymm (by simp only [Pi.zero_apply] at *; linarith) hy
      simp [hm, h₁, h₂]
    · simp only [hm, hu]
      field_simp
  · refine integral_congr_ae ?_
    filter_upwards [hf₀, hg₀] with x hx hy using negMulLogGap_eq hx hy

/-- If `f` and `g` have finite entropy, the integral of the gap is the entropy of `(f + g) / 2`
minus the mean of the entropies of `f` and `g`. -/
theorem integral_negMulLogGap_eq (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hg₀ : 0 ≤ᵐ[μ] g) (hfS : Integrable (fun x ↦ negMulLog (f x)) μ)
    (hgS : Integrable (fun x ↦ negMulLog (g x)) μ) :
    ∫ x, negMulLogGap (f x) (g x) ∂μ = ∫ x, negMulLog ((f x + g x) / 2) ∂μ -
      (∫ x, negMulLog (f x) ∂μ + ∫ x, negMulLog (g x) ∂μ) / 2 := by
  have h : Integrable (fun x ↦ (negMulLog (f x) + negMulLog (g x)) / 2) μ :=
    (hfS.add hgS).div_const 2
  have hm : Integrable (fun x ↦ negMulLog ((f x + g x) / 2)) μ := by
    refine ((integrable_negMulLogGap hf hg hf₀ hg₀).add h).congr (ae_of_all _ fun x ↦ ?_)
    simp [negMulLogGap]
  rw [← integral_add hfS hgS, ← integral_div, ← integral_sub hm h]
  rfl

end MeasureTheory

/-! ### Distributions on a countable type -/

section Sum

variable {ι : Type*} {f g : ι → ℝ}

lemma summable_negMulLogGap (hf : Summable f) (hg : Summable g) (hf₀ : ∀ i, 0 ≤ f i)
    (hg₀ : ∀ i, 0 ≤ g i) : Summable fun i ↦ negMulLogGap (f i) (g i) :=
  .of_nonneg_of_le (fun i ↦ negMulLogGap_nonneg (hf₀ i) (hg₀ i))
    (fun i ↦ negMulLogGap_le (hf₀ i) (hg₀ i)) (((hf.sub hg).abs.div_const 2).mul_right (log 2))

theorem tsum_negMulLogGap_le (hf : Summable f) (hg : Summable g) (hf₀ : ∀ i, 0 ≤ f i)
    (hg₀ : ∀ i, 0 ≤ g i) :
    ∑' i, negMulLogGap (f i) (g i) ≤ (∑' i, |f i - g i|) / 2 * log 2 := by
  rw [← tsum_div_const, ← tsum_mul_right]
  exact (summable_negMulLogGap hf hg hf₀ hg₀).tsum_le_tsum
    (fun i ↦ negMulLogGap_le (hf₀ i) (hg₀ i)) (((hf.sub hg).abs.div_const 2).mul_right (log 2))

theorem le_tsum_negMulLogGap [Countable ι] (hf : HasSum f 1) (hg : HasSum g 1)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i) :
    log 2 - binEntropy ((1 + (∑' i, |f i - g i|) / 2) / 2) ≤ ∑' i, negMulLogGap (f i) (g i) := by
  let _ : MeasurableSpace ι := ⊤
  have hint {φ : ι → ℝ} (h : Summable φ) : ∫ i, φ i ∂.count = ∑' i, φ i := by
    rw [integral_countable (integrable_count_iff.2 h.abs)]
    simp [Measure.real]
  have h := le_integral_negMulLogGap (μ := .count) (integrable_count_iff.2 hf.summable.abs)
    (integrable_count_iff.2 hg.summable.abs) (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by rw [hint hf.summable, hf.tsum_eq]) (by rw [hint hg.summable, hg.tsum_eq])
  rwa [hint (hf.summable.sub hg.summable).abs,
    hint (summable_negMulLogGap hf.summable hg.summable hf₀ hg₀)] at h

end Sum
