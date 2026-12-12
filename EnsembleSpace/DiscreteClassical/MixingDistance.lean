/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.MixingDistance
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ForMathlib.Topology.Semicontinuity.Tsum

/-!
# The mixing distance of the discrete classical spaces, and the topology `τ_S`

Proposition 16 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
distributions on `α` of finite weighted entropy (`EnsembleSpace.DiscreteClassical.Basic`): the
mixing distance is the total variation distance `D(a, b) = ½ ∑ᵢ |aᵢ - bᵢ|`, the infimum in its
definition is attained, and `D` is the largest difference `a(A) - b(A)` of the probabilities of an
event `A`. For the weight one this is the note's discrete classical case.

The proof is the one for finitely many outcomes (`EnsembleSpace.FiniteClassical.MixingDistance`),
with one addition: the distributions `c = (b - a)⁺ / T` and `d = (a - b)⁺ / T` that hide the
difference must have finite entropy. They do, because `c ≤ b / T` and `d ≤ a / T`, and
`η(x) ≤ y + η(y)` for `0 ≤ x ≤ y`, where `η(x) = -x log x`.

The topology `τ_S` of `Distribution w` was defined as the coarsest one that makes the probabilities
and the entropy continuous. It is the topology of the note's metric `D(a, b) + |S(a) - S(b)|`. The
step from convergence of every probability to convergence in total variation is Scheffé's lemma: the
series `∑ᵢ (aᵢ - bᵢ)⁺ = D(a, b)` and `∑ᵢ min aᵢ bᵢ` have non-negative continuous terms and the
constant total one, so both are continuous.

## Main definitions

* `EnsembleSpace.DiscreteClassical.tvDist`: the total variation distance.
* `EnsembleSpace.DiscreteClassical.prob`: the probability of an event.
* `EnsembleSpace.DiscreteClassical.entropicMetricSpace`: the metric `D + |ΔS|`.

## Main results

* `EnsembleSpace.DiscreteClassical.mixingDistance_eq_tvDist`: `D(a, b) = ½ ∑ᵢ |aᵢ - bᵢ|`;
* `EnsembleSpace.DiscreteClassical.hides_mixingDistance`: the infimum is attained;
* `EnsembleSpace.DiscreteClassical.isGreatest_prob_sub`: `D(a, b) = max_A (a(A) - b(A))`;
* `EnsembleSpace.DiscreteClassical.continuous_mixingDistance`: `D` is continuous for `τ_S`;
* `EnsembleSpace.DiscreteClassical.entropicMetricSpace_toTopologicalSpace`: `τ_S` is the topology of
  the metric `D + |ΔS|`.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-! ### The total variation distance -/

/-- The total variation distance `½ ∑ᵢ |aᵢ - bᵢ|` of two distributions. -/
def tvDist (a b : Distribution w) : ℝ := (∑' i, |a i - b i|) / 2

lemma tvDist_nonneg (a b : Distribution w) : 0 ≤ tvDist a b :=
  div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) zero_le_two

lemma tvDist_comm (a b : Distribution w) : tvDist a b = tvDist b a := by
  simp only [tvDist, abs_sub_comm]

lemma max_sub_le (a b : Distribution w) (i : α) : max (a i - b i) 0 ≤ a i :=
  max_le (by linarith [b.nonneg i]) (a.nonneg i)

lemma summable_max_sub (a b : Distribution w) : Summable fun i ↦ max (a i - b i) 0 :=
  .of_nonneg_of_le (fun _ ↦ le_max_right _ _) (max_sub_le a b) a.hasSum.summable

private lemma max_sub_sub_max (x y : ℝ) : max (x - y) 0 - max (y - x) 0 = x - y := by
  rcases le_total x y with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private lemma abs_sub_eq_max_add_max (x y : ℝ) : |x - y| = max (x - y) 0 + max (y - x) 0 := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- The positive parts of `a - b` and of `b - a` have the same total mass. -/
lemma tsum_max_sub_comm (a b : Distribution w) :
    ∑' i, max (a i - b i) 0 = ∑' i, max (b i - a i) 0 := by
  have h := (summable_max_sub a b).hasSum.sub (summable_max_sub b a).hasSum
  simp only [max_sub_sub_max] at h
  linarith [h.unique (a.hasSum.sub b.hasSum)]

/-- The total variation distance is the mass of the positive part of `a - b`. -/
lemma tvDist_eq_tsum_max (a b : Distribution w) : tvDist a b = ∑' i, max (a i - b i) 0 := by
  rw [tvDist, tsum_congr fun i ↦ abs_sub_eq_max_add_max (a i) (b i),
    (summable_max_sub a b).tsum_add (summable_max_sub b a), ← tsum_max_sub_comm]
  ring

lemma sub_le_tvDist (a b : Distribution w) (i : α) : a i - b i ≤ tvDist a b := by
  rw [tvDist_eq_tsum_max]
  exact (le_max_left _ _).trans ((summable_max_sub a b).le_tsum i fun _ _ ↦ le_max_right _ _)

/-- Every single probability changes by at most the total variation distance. -/
lemma abs_sub_le_tvDist (a b : Distribution w) (i : α) : |a i - b i| ≤ tvDist a b :=
  abs_sub_le_iff.2 ⟨sub_le_tvDist a b i, tvDist_comm a b ▸ sub_le_tvDist b a i⟩

lemma eq_of_tvDist_eq_zero {a b : Distribution w} (h : tvDist a b = 0) : a = b :=
  Distribution.ext fun i ↦ sub_eq_zero.1 <|
    abs_eq_zero.1 (le_antisymm (h ▸ abs_sub_le_tvDist a b i) (abs_nonneg _))

/-! ### Proposition 16 -/

/-- Diluting mixes the probabilities. -/
lemma dilute_apply {k : ℝ} (hk : 0 ≤ k) (a c : Distribution w) (i : α) :
    dilute k a c i = (1 + k)⁻¹ * (a i + k * c i) := by
  have h1k : (1 + k) ≠ 0 := by positivity
  rw [dilute, mix_apply, unitInterval.coe_symm_eq, coe_toI_inv hk]
  field_simp
  ring

/-- A dilution that hides the difference of `a` and `b` is at least their total variation
distance. -/
lemma tvDist_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : Distribution w} (h : Hides k a b) :
    tvDist a b ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have hi (i : α) : a i + k * c i = b i + k * d i := by
    have h' := DFunLike.congr_fun h i
    rw [dilute_apply hk, dilute_apply hk] at h'
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) h'
  rw [tvDist_eq_tsum_max]
  refine hasSum_le (fun i ↦ max_le ?_ (mul_nonneg hk (d.nonneg i)))
    (summable_max_sub a b).hasSum (by simpa using d.hasSum.mul_left k)
  linarith [hi i, mul_nonneg hk (c.nonneg i)]

/-- The positive part of `a - b` has finite weighted entropy, because it is at most `a`. -/
lemma summable_negMulLog_max_sub (a b : Distribution w) :
    Summable fun i ↦ (w i : ℝ) * negMulLog (max (a i - b i) 0) :=
  .of_nonneg_of_le
    (fun i ↦ mul_nonneg (weight_pos i).le
      (negMulLog_nonneg (le_max_right _ _) ((max_sub_le a b i).trans (a.le_one i))))
    (fun i ↦ (mul_le_mul_of_nonneg_left (negMulLog_le_add_negMulLog (le_max_right _ _)
      (max_sub_le a b i) (a.le_one i)) (weight_pos i).le).trans_eq (mul_add _ _ _))
    ((summable_weight_mul a.nonneg a.hasSum.summable).add a.summable)

lemma hasSum_inv_mul_max_sub (a b : Distribution w) (h : 0 < tvDist a b) :
    HasSum (fun i ↦ (tvDist a b)⁻¹ * max (a i - b i) 0) 1 := by
  have := (summable_max_sub a b).hasSum.mul_left (tvDist a b)⁻¹
  rwa [← tvDist_eq_tsum_max, inv_mul_cancel₀ h.ne'] at this

/-- The normalized positive part `(a - b)⁺ / D(a, b)`, a distribution of finite entropy. -/
def posPart (a b : Distribution w) (h : 0 < tvDist a b) : Distribution w :=
  .ofFun (fun i ↦ (tvDist a b)⁻¹ * max (a i - b i) 0)
    (fun _ ↦ mul_nonneg (inv_nonneg.2 h.le) (le_max_right _ _)) (hasSum_inv_mul_max_sub a b h)
    (summable_negMulLog_mul _ (fun _ ↦ le_max_right _ _) (summable_max_sub a b)
      (summable_negMulLog_max_sub a b))

lemma posPart_apply (a b : Distribution w) (h : 0 < tvDist a b) (i : α) :
    posPart a b h i = (tvDist a b)⁻¹ * max (a i - b i) 0 := rfl

/-- With `T = D(a, b) > 0`, `a ⊕_T ((b - a)⁺ / T) = b ⊕_T ((a - b)⁺ / T)`. -/
lemma dilute_posPart {a b : Distribution w} (h : 0 < tvDist a b) (h' : 0 < tvDist b a) :
    dilute (tvDist a b) a (posPart b a h') = dilute (tvDist a b) b (posPart a b h) := by
  refine Distribution.ext fun i ↦ ?_
  rw [dilute_apply h.le, dilute_apply h.le, posPart_apply, posPart_apply, tvDist_comm b a,
    mul_inv_cancel_left₀ h.ne', mul_inv_cancel_left₀ h.ne']
  congr 1
  linarith [max_sub_sub_max (a i) (b i)]

/-- The total variation distance hides the difference. -/
lemma hides_tvDist (a b : Distribution w) : Hides (tvDist a b) a b := by
  rcases (tvDist_nonneg a b).eq_or_lt with hT | hT
  · rw [← hT, eq_of_tvDist_eq_zero hT.symm]
    exact hides_zero_self b
  exact ⟨posPart b a (tvDist_comm a b ▸ hT), posPart a b hT, dilute_posPart hT _⟩

/-- **Proposition 16**, discrete classical case: the mixing distance is the total variation
distance. -/
theorem mixingDistance_eq_tvDist (a b : Distribution w) : mixingDistance a b = tvDist a b :=
  le_antisymm (mixingDistance_le_of_hides (tvDist_nonneg a b) (hides_tvDist a b))
    (le_csInf (nonempty_hides a b) fun _ hk ↦ tvDist_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (a b : Distribution w) : Hides (mixingDistance a b) a b := by
  rw [mixingDistance_eq_tvDist]
  exact hides_tvDist a b

/-- The probability of an event. -/
def prob (a : Distribution w) (A : Set α) : ℝ := ∑' i : A, a i

lemma prob_sub_prob (a b : Distribution w) (A : Set α) :
    prob a A - prob b A = ∑' i, A.indicator (fun i ↦ a i - b i) i := by
  rw [prob, prob, tsum_subtype, tsum_subtype,
    ← (a.hasSum.summable.indicator A).tsum_sub (b.hasSum.summable.indicator A)]
  refine tsum_congr fun i ↦ ?_
  by_cases h : i ∈ A <;> simp [h]

/-- The difference of the probabilities of an event is at most the mixing distance. -/
lemma prob_sub_prob_le_mixingDistance (a b : Distribution w) (A : Set α) :
    prob a A - prob b A ≤ mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_tsum_max, prob_sub_prob]
  refine ((a.hasSum.summable.sub b.hasSum.summable).indicator A).tsum_le_tsum (fun i ↦ ?_)
    (summable_max_sub a b)
  by_cases h : i ∈ A
  · simpa only [indicator_of_mem h] using le_max_left _ _
  · simpa only [indicator_of_notMem h] using le_max_right _ _

/-- The event `{i | aᵢ > bᵢ}` reaches the mixing distance. -/
lemma prob_sub_prob_eq_mixingDistance (a b : Distribution w) :
    prob a {i | b i < a i} - prob b {i | b i < a i} = mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_tsum_max, prob_sub_prob]
  refine tsum_congr fun i ↦ ?_
  by_cases h : b i < a i
  · rw [indicator_of_mem (by exact h), max_eq_left (by linarith)]
  · rw [indicator_of_notMem (by exact h), max_eq_right (by linarith)]

/-- **Proposition 16**, last statement: `D(a, b)` is the largest difference of the probabilities
that `a` and `b` give to a single event. -/
theorem isGreatest_prob_sub (a b : Distribution w) :
    IsGreatest (range fun A : Set α ↦ prob a A - prob b A) (mixingDistance a b) :=
  ⟨⟨_, prob_sub_prob_eq_mixingDistance a b⟩, by
    rintro _ ⟨A, rfl⟩
    exact prob_sub_prob_le_mixingDistance a b A⟩

/-! ### `τ_S` is the topology of `D + |ΔS|` -/

/-- The mixing distance is continuous for `τ_S` (Scheffé's lemma). -/
theorem continuous_mixingDistance :
    Continuous fun q : Distribution w × Distribution w ↦ mixingDistance q.1 q.2 := by
  simp only [mixingDistance_eq_tvDist, tvDist_eq_tsum_max]
  have h₁ (i : α) : Continuous fun q : Distribution w × Distribution w ↦ q.1 i :=
    (continuous_apply i).comp continuous_fst
  have h₂ (i : α) : Continuous fun q : Distribution w × Distribution w ↦ q.2 i :=
    (continuous_apply i).comp continuous_snd
  have hmin (q : Distribution w × Distribution w) : Summable fun i ↦ min (q.1 i) (q.2 i) :=
    .of_nonneg_of_le (fun i ↦ le_min (q.1.nonneg i) (q.2.nonneg i)) (fun _ ↦ min_le_left _ _)
      q.1.hasSum.summable
  refine continuous_tsum_of_continuous_add
    (g := fun i (q : Distribution w × Distribution w) ↦ min (q.1 i) (q.2 i))
    (fun i ↦ (((h₁ i).sub (h₂ i)).max continuous_const).lowerSemicontinuous)
    (fun _ _ ↦ le_max_right _ _) (fun q ↦ summable_max_sub q.1 q.2)
    (fun i ↦ ((h₁ i).min (h₂ i)).lowerSemicontinuous)
    (fun i q ↦ le_min (q.1.nonneg i) (q.2.nonneg i)) hmin ?_
  refine (continuous_const (y := (1 : ℝ))).congr fun q ↦ ?_
  rw [← (summable_max_sub q.1 q.2).tsum_add (hmin q), ← q.1.hasSum.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rcases le_total (q.1 i) (q.2 i) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
  · rw [max_eq_left (by linarith), min_eq_right h, sub_add_cancel]

variable (w) in
/-- The metric `D(a, b) + |S(a) - S(b)|`. -/
@[implicit_reducible]
def entropicMetricSpace : MetricSpace (Distribution w) where
  dist a b := mixingDistance a b + |weightedEntropy a - weightedEntropy b|
  dist_self a := by simp
  dist_comm a b := by rw [mixingDistance_comm, abs_sub_comm]
  dist_triangle a b c := by
    linarith [mixingDistance_triangle a b c,
      abs_sub_le (weightedEntropy a) (weightedEntropy b) (weightedEntropy c)]
  eq_of_dist_eq_zero {a b} h := by
    refine eq_of_tvDist_eq_zero ?_
    rw [← mixingDistance_eq_tvDist]
    exact ((add_eq_zero_iff_of_nonneg (mixingDistance_nonneg a b) (abs_nonneg _)).1 h).1

/-- The neighbourhoods of `a` for `τ_S` are those of the metric `D + |ΔS|`. -/
lemma nhds_eq_comap (a : Distribution w) :
    𝓝 a = comap (fun b ↦ mixingDistance b a + |weightedEntropy b - weightedEntropy a|) (𝓝 0) := by
  refine le_antisymm (Tendsto.le_comap ?_) ?_
  · have h : Continuous fun b : Distribution w ↦
        mixingDistance b a + |weightedEntropy b - weightedEntropy a| :=
      (continuous_mixingDistance.comp (continuous_id.prodMk continuous_const)).add
        (continuous_weightedEntropy.sub continuous_const).abs
    simpa using h.tendsto a
  · rw [isEmbedding_toProd.nhds_eq_comap, ← tendsto_iff_comap, toProd, nhds_prod_eq,
      tendsto_prod_iff', tendsto_pi_nhds]
    have h₀ := tendsto_comap (x := 𝓝 (0 : ℝ))
      (f := fun b ↦ mixingDistance b a + |weightedEntropy b - weightedEntropy a|)
    refine ⟨fun i ↦ ?_, ?_⟩ <;> rw [tendsto_iff_dist_tendsto_zero]
    · refine squeeze_zero (fun _ ↦ dist_nonneg) (fun b ↦ ?_) h₀
      rw [mixingDistance_eq_tvDist]
      exact (abs_sub_le_tvDist b a i).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun b ↦ le_add_of_nonneg_left (mixingDistance_nonneg b a)) h₀

/-- Convergence in `τ_S` is convergence of the mixing distance and of the entropy. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → Distribution w} {a : Distribution w} :
    Tendsto u l (𝓝 a) ↔ Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0) ∧
      Tendsto (fun n ↦ weightedEntropy (u n)) l (𝓝 (weightedEntropy a)) := by
  refine ⟨fun h ↦ ⟨?_, (continuous_weightedEntropy.tendsto a).comp h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · simpa [Function.comp_def] using
      (continuous_mixingDistance.tendsto (a, a)).comp (h.prodMk_nhds tendsto_const_nhds)
  · rw [nhds_eq_comap, tendsto_comap_iff]
    simpa [Function.comp_def] using h₁.add (h₂.sub_const (weightedEntropy a)).abs

variable (w) in
/-- `τ_S` is the topology of the metric `D + |ΔS|`. -/
theorem entropicMetricSpace_toTopologicalSpace :
    (entropicMetricSpace w).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Distribution w)) := by
  refine TopologicalSpace.ext_nhds fun a ↦ ?_
  rw [nhds_eq_comap a]
  let := entropicMetricSpace w
  exact (nhds_comap_dist a).symm

end EnsembleSpace.DiscreteClassical
