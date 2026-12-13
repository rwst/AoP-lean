/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.MixingDistance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The mixing distance of the continuous classical space, and the topology `τ_S`

Proposition 16 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
probability densities of finite entropy (`EnsembleSpace.ContinuousClassical.Basic`): the mixing
distance is the total variation distance `D(a, b) = ½ ∫ |a - b| dμ`, the infimum in its definition
is attained, and `D` is the largest difference `a(A) - b(A)` of the probabilities of an event `A`.

The proof is the one of the note. The densities `c = (b - a)⁺ / T` and `d = (a - b)⁺ / T` hide the
difference. They have finite entropy, because `c ≤ b / T` and `d ≤ a / T`, and
`|η(x)| ≤ y + |η(y)|` for `0 ≤ x ≤ y`, where `η(x) = -x log x`.

Hence the topology `τ_S`, defined by the distance of `L¹(μ)` and the entropy, is the topology of the
note's metric `D(a, b) + |S(a) - S(b)|`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.tvDist`: the total variation distance.
* `EnsembleSpace.ContinuousClassical.prob`: the probability of an event.
* `EnsembleSpace.ContinuousClassical.entropicMetricSpace`: the metric `D + |ΔS|`.

## Main results

* `EnsembleSpace.ContinuousClassical.mixingDistance_eq_tvDist`: `D(a, b) = ½ ∫ |a - b| dμ`;
* `EnsembleSpace.ContinuousClassical.hides_mixingDistance`: the infimum is attained;
* `EnsembleSpace.ContinuousClassical.isGreatest_prob_sub`: `D(a, b) = max_A (a(A) - b(A))`;
* `EnsembleSpace.ContinuousClassical.continuous_mixingDistance`: `D` is continuous for `τ_S`;
* `EnsembleSpace.ContinuousClassical.entropicMetricSpace_toTopologicalSpace`: `τ_S` is the topology
  of the metric `D + |ΔS|`.
-/

@[expose] public noncomputable section

open Convexity Filter MeasureTheory Real Set Topology

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### The total variation distance -/

/-- The total variation distance `½ ∫ |a - b| dμ` of two densities. -/
def tvDist (a b : Density μ) : ℝ := (∫ x, |a x - b x| ∂μ) / 2

lemma tvDist_eq_norm (a b : Density μ) : tvDist a b = ‖a.toL1 - b.toL1‖ / 2 := by
  rw [tvDist, L1.norm_eq_integral_norm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a.toL1 b.toL1] with x hx
  rw [hx, Pi.sub_apply, norm_eq_abs]

lemma tvDist_nonneg (a b : Density μ) : 0 ≤ tvDist a b :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_two

lemma tvDist_comm (a b : Density μ) : tvDist a b = tvDist b a := by
  simp only [tvDist, abs_sub_comm]

lemma eq_of_tvDist_eq_zero {a b : Density μ} (h : tvDist a b = 0) : a = b := by
  rw [tvDist_eq_norm, div_eq_zero_iff, or_iff_left two_ne_zero, norm_eq_zero, sub_eq_zero] at h
  exact Density.toL1_injective h

lemma max_sub_le (a b : Density μ) : ∀ᵐ x ∂μ, max (a x - b x) 0 ≤ a x := by
  filter_upwards [a.nonneg, b.nonneg] with x hx hy
  exact max_le (sub_le_self _ hy) hx

lemma integrable_max_sub (a b : Density μ) : Integrable (fun x ↦ max (a x - b x) 0) μ :=
  (a.integrable.sub b.integrable).pos_part

/-- The total variation distance is the integral of the positive part of `a - b`. -/
lemma tvDist_eq_integral_max (a b : Density μ) :
    tvDist a b = ∫ x, max (a x - b x) 0 ∂μ := by
  have h (x y : ℝ) : |x - y| / 2 = max (x - y) 0 - 2⁻¹ * (x - y) := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring
  rw [tvDist, ← integral_div]
  simp only [h]
  have hs : Integrable (fun x ↦ 2⁻¹ * (a x - b x)) μ :=
    (a.integrable.sub b.integrable).const_mul _
  rw [integral_sub (integrable_max_sub a b) hs,
    integral_const_mul, integral_sub a.integrable b.integrable, a.integral_eq_one,
    b.integral_eq_one, sub_self, mul_zero, sub_zero]

/-! ### Proposition 16 -/

/-- Diluting mixes the densities. -/
lemma dilute_ae {k : ℝ} (hk : 0 ≤ k) (a c : Density μ) :
    dilute k a c =ᵐ[μ] fun x ↦ (1 + k)⁻¹ * (a x + k * c x) := by
  have h1k : (1 + k) ≠ 0 := by positivity
  filter_upwards [mix_ae (toI (1 + k)⁻¹) a c] with x hx
  rw [dilute, hx, unitInterval.coe_symm_eq, coe_toI_inv hk]
  field_simp
  ring

/-- A dilution that hides the difference of `a` and `b` is at least their total variation
distance. -/
lemma tvDist_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : Density μ} (h : Hides k a b) :
    tvDist a b ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have hkd : ∫ x, k * d x ∂μ = k := by rw [integral_const_mul, d.integral_eq_one, mul_one]
  rw [tvDist_eq_integral_max]
  conv_rhs => rw [← hkd]
  refine integral_mono_ae (integrable_max_sub a b) (d.integrable.const_mul k) ?_
  have hb := dilute_ae hk b d
  rw [← h] at hb
  filter_upwards [dilute_ae hk a c, hb, c.nonneg, d.nonneg] with x h₁ h₂ hc hd
  have hi : a x + k * c x = b x + k * d x :=
    mul_left_cancel₀ (inv_ne_zero (by positivity)) (h₁.symm.trans h₂)
  exact max_le (by linarith [mul_nonneg hk hc]) (mul_nonneg hk hd)

/-- A measurable function between `0` and a density has finite entropy. -/
lemma integrable_negMulLog_of_le {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hfg : f ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hS : Integrable (fun x ↦ negMulLog (g x)) μ) : Integrable (fun x ↦ negMulLog (f x)) μ := by
  refine (hg.add hS.abs).mono' (continuous_negMulLog.comp_aestronglyMeasurable hf) ?_
  filter_upwards [hf₀, hfg] with x hx hy using abs_negMulLog_le_add_abs hx hy

/-- The normalized positive part `(a - b)⁺ / D(a, b)`, a density of finite entropy. -/
def posPart (a b : Density μ) (h : 0 < tvDist a b) : Density μ :=
  .ofFun (fun x ↦ (tvDist a b)⁻¹ * max (a x - b x) 0) ((integrable_max_sub a b).const_mul _)
    (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.2 h.le) (le_max_right _ _))
    (by rw [integral_const_mul, ← tvDist_eq_integral_max, inv_mul_cancel₀ h.ne'])
    (integrable_negMulLog_const_mul _ (integrable_max_sub a b)
      (integrable_negMulLog_of_le (integrable_max_sub a b).1 (.of_forall fun _ ↦ le_max_right _ _)
        (max_sub_le a b) a.integrable a.integrable_negMulLog))

lemma posPart_ae (a b : Density μ) (h : 0 < tvDist a b) :
    posPart a b h =ᵐ[μ] fun x ↦ (tvDist a b)⁻¹ * max (a x - b x) 0 := Density.ofFun_ae _ _ _ _

/-- With `T = D(a, b) > 0`, `a ⊕_T ((b - a)⁺ / T) = b ⊕_T ((a - b)⁺ / T)`. -/
lemma dilute_posPart {a b : Density μ} (h : 0 < tvDist a b) (h' : 0 < tvDist b a) :
    dilute (tvDist a b) a (posPart b a h') = dilute (tvDist a b) b (posPart a b h) := by
  refine Density.ext ?_
  filter_upwards [dilute_ae h.le a (posPart b a h'), dilute_ae h.le b (posPart a b h),
    posPart_ae b a h', posPart_ae a b h] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, tvDist_comm b a, mul_inv_cancel_left₀ h.ne', mul_inv_cancel_left₀ h.ne']
  congr 1
  rcases le_total (a x) (b x) with hab | hab
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- The total variation distance hides the difference. -/
lemma hides_tvDist (a b : Density μ) : Hides (tvDist a b) a b := by
  rcases (tvDist_nonneg a b).eq_or_lt with hT | hT
  · rw [← hT, eq_of_tvDist_eq_zero hT.symm]
    exact hides_zero_self b
  exact ⟨posPart b a (tvDist_comm a b ▸ hT), posPart a b hT, dilute_posPart hT _⟩

/-- **Proposition 16**, continuous classical case: the mixing distance is the total variation
distance. -/
theorem mixingDistance_eq_tvDist (a b : Density μ) : mixingDistance a b = tvDist a b :=
  le_antisymm (mixingDistance_le_of_hides (tvDist_nonneg a b) (hides_tvDist a b))
    (le_csInf (nonempty_hides a b) fun _ hk ↦ tvDist_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (a b : Density μ) : Hides (mixingDistance a b) a b := by
  rw [mixingDistance_eq_tvDist]
  exact hides_tvDist a b

/-- The mixing distance is half the distance in `L¹(μ)`. -/
lemma mixingDistance_eq_norm (a b : Density μ) :
    mixingDistance a b = ‖a.toL1 - b.toL1‖ / 2 := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_norm]

/-- The probability of an event. -/
def prob (a : Density μ) (A : Set Ω) : ℝ := ∫ x in A, a x ∂μ

lemma prob_sub_prob (a b : Density μ) (A : Set Ω) :
    prob a A - prob b A = ∫ x in A, (a x - b x) ∂μ :=
  (integral_sub a.integrable.integrableOn b.integrable.integrableOn).symm

/-- The difference of the probabilities of an event is at most the mixing distance. -/
lemma prob_sub_prob_le_mixingDistance (a b : Density μ) (A : Set Ω) :
    prob a A - prob b A ≤ mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_integral_max, prob_sub_prob]
  exact (integral_mono (a.integrable.sub b.integrable).integrableOn
    (integrable_max_sub a b).integrableOn fun _ ↦ le_max_left _ _).trans
    (setIntegral_le_integral (integrable_max_sub a b) (.of_forall fun _ ↦ le_max_right _ _))

lemma measurableSet_lt (a b : Density μ) : MeasurableSet {x | b x < a x} :=
  _root_.measurableSet_lt (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable

/-- The event `{x | a(x) > b(x)}` reaches the mixing distance. -/
lemma prob_sub_prob_eq_mixingDistance (a b : Density μ) :
    prob a {x | b x < a x} - prob b {x | b x < a x} = mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_integral_max, prob_sub_prob,
    ← integral_indicator (measurableSet_lt a b)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases h : b x < a x
  · simp only [indicator_of_mem (show x ∈ {x | b x < a x} from h), max_eq_left (sub_nonneg.2 h.le)]
  · simp only [indicator_of_notMem (show x ∉ {x | b x < a x} from h),
      max_eq_right (sub_nonpos.2 (not_lt.1 h))]

/-- **Proposition 16**, last statement: `D(a, b)` is the largest difference of the probabilities
that `a` and `b` give to a single event. -/
theorem isGreatest_prob_sub (a b : Density μ) :
    IsGreatest {r | ∃ A, MeasurableSet A ∧ prob a A - prob b A = r} (mixingDistance a b) :=
  ⟨⟨_, measurableSet_lt a b, prob_sub_prob_eq_mixingDistance a b⟩, by
    rintro _ ⟨A, -, rfl⟩
    exact prob_sub_prob_le_mixingDistance a b A⟩

/-! ### `τ_S` is the topology of `D + |ΔS|` -/

/-- The mixing distance is continuous for `τ_S`. -/
theorem continuous_mixingDistance :
    Continuous fun q : Density μ × Density μ ↦ mixingDistance q.1 q.2 := by
  simp only [mixingDistance_eq_norm]
  exact ((continuous_toL1.comp continuous_fst).sub (continuous_toL1.comp continuous_snd)).norm
    |>.div_const 2

variable (μ) in
/-- The metric `D(a, b) + |S(a) - S(b)|`. -/
@[implicit_reducible]
def entropicMetricSpace : MetricSpace (Density μ) where
  dist a b := mixingDistance a b + |diffEntropy a - diffEntropy b|
  dist_self a := by simp
  dist_comm a b := by rw [mixingDistance_comm, abs_sub_comm]
  dist_triangle a b c := by
    linarith [mixingDistance_triangle a b c,
      abs_sub_le (diffEntropy a) (diffEntropy b) (diffEntropy c)]
  eq_of_dist_eq_zero {a b} h := by
    refine eq_of_tvDist_eq_zero ?_
    rw [← mixingDistance_eq_tvDist]
    exact ((add_eq_zero_iff_of_nonneg (mixingDistance_nonneg a b) (abs_nonneg _)).1 h).1

/-- Convergence of the mixing distance is convergence in `L¹(μ)`. -/
lemma tendsto_mixingDistance_iff {ι : Type*} {l : Filter ι} {u : ι → Density μ} {a : Density μ} :
    Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0) ↔
      Tendsto (fun n ↦ (u n).toL1) l (𝓝 a.toL1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := fun n ↦ (u n).toL1)]
  simp only [mixingDistance_eq_norm]
  exact ⟨fun h ↦ by simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ), zero_mul] using h.mul_const 2,
    fun h ↦ by simpa only [zero_div] using h.div_const 2⟩

/-- Convergence in `τ_S` is convergence of the mixing distance and of the entropy. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → Density μ} {a : Density μ} :
    Tendsto u l (𝓝 a) ↔ Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0) ∧
      Tendsto (fun n ↦ diffEntropy (u n)) l (𝓝 (diffEntropy a)) := by
  rw [isEmbedding_toProd.tendsto_nhds_iff, toProd, nhds_prod_eq, tendsto_prod_iff',
    tendsto_mixingDistance_iff]
  rfl

/-- The neighbourhoods of `a` for `τ_S` are those of the metric `D + |ΔS|`. -/
lemma nhds_eq_comap (a : Density μ) :
    𝓝 a = comap (fun b ↦ mixingDistance b a + |diffEntropy b - diffEntropy a|) (𝓝 0) := by
  refine le_antisymm (Tendsto.le_comap ?_) (tendsto_id'.1 (tendsto_iff.2 ⟨?_, ?_⟩))
  · have h : Continuous fun b : Density μ ↦ mixingDistance b a + |diffEntropy b - diffEntropy a| :=
      (continuous_mixingDistance.comp (continuous_id.prodMk continuous_const)).add
        (continuous_diffEntropy.sub continuous_const).abs
    simpa using h.tendsto a
  · exact squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun b ↦ le_add_of_nonneg_right (abs_nonneg _)) tendsto_comap
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun b ↦ le_add_of_nonneg_left (mixingDistance_nonneg b a)) tendsto_comap

variable (μ) in
/-- `τ_S` is the topology of the metric `D + |ΔS|`. -/
theorem entropicMetricSpace_toTopologicalSpace :
    (entropicMetricSpace μ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Density μ)) := by
  refine TopologicalSpace.ext_nhds fun a ↦ ?_
  rw [nhds_eq_comap a]
  let := entropicMetricSpace μ
  exact (nhds_comap_dist a).symm

end EnsembleSpace.ContinuousClassical
