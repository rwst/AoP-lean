/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy
public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
import EnsembleSpace.DiscreteClassical.MixingDistance
import EnsembleSpace.DiscreteClassical.Pinsker
import EnsembleSpace.MixingDistanceEntropy
import ForMathlib.InformationTheory.JensenShannon

/-!
# The Briët–Harremoës bounds, and the coarsest admissible topology

Proposition 17 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
discrete classical spaces: in nats, the mixing entropy and the mixing distance satisfy

`log 2 - I((1 + D) / 2) ≤ MS ≤ D log 2`  and  `D² / 2 ≤ log 2 - I((1 + D) / 2)`.

The upper bound holds for every weighted entropy. The lower bounds hold up to the factor `c` if all
weights are at least `c`, with `c = 1` for the Shannon entropy. They are the inequalities between
the Jensen–Shannon divergence and the total variation distance from
`ForMathlib.InformationTheory.JensenShannon`, since `MS` is the weighted sum over the outcomes of
the midpoint gap of `η(x) = -x log x`.

Both bounds are sharp for every value `t ∈ [0, 1]` of `D`. The lower one is attained by two
distributions on two outcomes, with the probabilities `(1 ± t) / 2`. The upper one is attained on
three outcomes, by `t δᵢ + (1 - t) δₖ` and `t δⱼ + (1 - t) δₖ`. The note says that both are attained
on two outcomes. For the upper bound this is true only if `D` is `0` or `1`
(`mixingEntropy_lt_of_two_outcomes`): equality requires that `aᵢ = bᵢ`, `aᵢ = 0` or `bᵢ = 0` for
every outcome.

Two consequences. If the weights are bounded below, `MS` and `D` have the same limits and the same
Cauchy sequences. Together with Example 23 (`EnsembleSpace.DiscreteClassical.Pinsker`) this shows
that the note's condition (P) holds exactly when the weights are bounded below. Second, Theorem
18 (b): every topology that satisfies the axioms together with the entropy `S_w` contains `τ_S`. The
mixing entropy is continuous for such a topology, so convergence implies `D → 0`.

## Main results

* `EnsembleSpace.DiscreteClassical.hasSum_mixingEntropy`: `MS` as a sum over the outcomes;
* `EnsembleSpace.DiscreteClassical.mixingEntropy_le`: `MS ≤ D log 2`;
* `EnsembleSpace.DiscreteClassical.le_mixingEntropy`: `log 2 - I((1 + D) / 2) ≤ MS` for `w = 1`,
  and `EnsembleSpace.DiscreteClassical.mul_le_mixingEntropy` for weights at least `c`;
* `EnsembleSpace.DiscreteClassical.sq_div_two_le_mixingEntropy`: `D² / 2 ≤ MS` for `w = 1`;
* `EnsembleSpace.DiscreteClassical.exists_mixingEntropy_eq_lower`,
  `EnsembleSpace.DiscreteClassical.exists_mixingEntropy_eq_upper`: both bounds are sharp;
* `EnsembleSpace.DiscreteClassical.mixingEntropy_eq_upper_iff`: equality in the upper bound;
* `EnsembleSpace.DiscreteClassical.tendsto_mixingEntropy_iff`: `MS → 0` if and only if `D → 0`;
* `EnsembleSpace.DiscreteClassical.exists_pinsker_iff`: (P) holds if and only if the weights are
  bounded below;
* `EnsembleSpace.DiscreteClassical.continuous_of_entropy_eq`,
  `EnsembleSpace.DiscreteClassical.le_of_ensembleSpace`: Theorem 18 (b).
-/

public section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1} [Countable α] [Nonempty α]

/-! ### The bounds -/

/-- The mixing entropy is the weighted sum of the midpoint gaps of `η(x) = -x log x`. -/
lemma hasSum_mixingEntropy (a b : Distribution w) :
    HasSum (fun i ↦ (w i : ℝ) * negMulLogGap (a i) (b i)) (mixingEntropy a b) := by
  refine (((hasSum_weightedEntropy (mix half a b)).sub
    ((hasSum_weightedEntropy a).mul_left 2⁻¹)).sub
    ((hasSum_weightedEntropy b).mul_left 2⁻¹)).congr_fun fun i ↦ ?_
  rw [mix_apply, coe_half, coe_symm_half, negMulLogGap,
    show (a i + b i) / 2 = 2⁻¹ * a i + 2⁻¹ * b i by ring]
  ring

/-- **Proposition 17**, upper bound: `MS ≤ D log 2`, for every weighted entropy. -/
theorem mixingEntropy_le (a b : Distribution w) :
    mixingEntropy a b ≤ mixingDistance a b * log 2 := by
  have hs := summable_negMulLogGap a.hasSum.summable b.hasSum.summable a.nonneg b.nonneg
  rw [mixingDistance_eq_tvDist]
  refine (hasSum_le (fun i ↦ mul_le_of_le_one_left (negMulLogGap_nonneg (a.nonneg i) (b.nonneg i))
    (weight_le_one i)) (hasSum_mixingEntropy a b) hs.hasSum).trans ?_
  exact tsum_negMulLogGap_le a.hasSum.summable b.hasSum.summable a.nonneg b.nonneg

/-- **Proposition 17**, lower bound, for weights that are at least `c`. -/
theorem mul_le_mixingEntropy {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, c ≤ w i) (a b : Distribution w) :
    c * (log 2 - binEntropy ((1 + mixingDistance a b) / 2)) ≤ mixingEntropy a b := by
  have hs := summable_negMulLogGap a.hasSum.summable b.hasSum.summable a.nonneg b.nonneg
  rw [mixingDistance_eq_tvDist]
  calc _ ≤ c * ∑' i, negMulLogGap (a i) (b i) :=
        mul_le_mul_of_nonneg_left
          (le_tsum_negMulLogGap a.hasSum b.hasSum a.nonneg b.nonneg) hc
    _ ≤ mixingEntropy a b := hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (hw i)
        (negMulLogGap_nonneg (a.nonneg i) (b.nonneg i))) (hs.hasSum.mul_left c)
        (hasSum_mixingEntropy a b)

/-- **Proposition 17** (Briët–Harremoës), lower bound for the Shannon entropy:
`log 2 - I((1 + D) / 2) ≤ MS`. -/
theorem le_mixingEntropy (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  simpa using mul_le_mixingEntropy zero_le_one (fun _ ↦ by simp) a b

/-- The quadratic lower bound, for weights that are at least `c`. -/
lemma mul_sq_div_two_le_mixingEntropy {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, c ≤ w i)
    (a b : Distribution w) : c * (mixingDistance a b ^ 2 / 2) ≤ mixingEntropy a b :=
  (mul_le_mul_of_nonneg_left (sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg a b], mixingDistance_le_one a b⟩) hc).trans
    (mul_le_mixingEntropy hc hw a b)

/-- **Proposition 17**, the quadratic lower bound for the Shannon entropy: `D² / 2 ≤ MS`. -/
theorem sq_div_two_le_mixingEntropy (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    mixingDistance a b ^ 2 / 2 ≤ mixingEntropy a b := by
  simpa using mul_sq_div_two_le_mixingEntropy zero_le_one (fun _ ↦ by simp) a b

/-! ### Sharpness -/

/-- The upper bound is attained exactly when every outcome has equal probabilities in `a` and `b`
or probability zero in one of them. -/
theorem mixingEntropy_eq_upper_iff (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    mixingEntropy a b = mixingDistance a b * log 2 ↔ ∀ i, a i = b i ∨ a i = 0 ∨ b i = 0 := by
  have h := (((a.hasSum.summable.sub b.hasSum.summable).abs.hasSum.div_const 2).mul_right
    (log 2)).sub (hasSum_mixingEntropy a b)
  rw [← tvDist, ← mixingDistance_eq_tvDist] at h
  simp only [Pi.one_apply, Ioc.coe_one, one_mul] at h
  simp only [← fun i ↦ negMulLogGap_eq_iff (a.nonneg i) (b.nonneg i)]
  rw [eq_comm, ← sub_eq_zero]
  refine ⟨fun h₀ i ↦ ?_, fun h₀ ↦ ?_⟩
  · rw [h₀, hasSum_zero_iff_of_nonneg
      fun i ↦ sub_nonneg.2 (negMulLogGap_le (a.nonneg i) (b.nonneg i))] at h
    exact (sub_eq_zero.1 (congrFun h i)).symm
  · refine h.unique ?_
    convert hasSum_zero (α := ℝ) (β := α) using 2 with i
    exact sub_eq_zero.2 (h₀ i).symm

/-- On two outcomes the upper bound is not attained, unless `D` is `0` or `1`. -/
theorem mixingEntropy_lt_of_two_outcomes {i j : α} (hα : ∀ k, k = i ∨ k = j)
    {a b : Distribution (1 : α → Ioc (0 : ℝ) 1)} (h₀ : 0 < mixingDistance a b)
    (h₁ : mixingDistance a b < 1) : mixingEntropy a b < mixingDistance a b * log 2 := by
  classical
  refine (mixingEntropy_le a b).lt_of_ne fun h ↦ ?_
  rw [mixingEntropy_eq_upper_iff] at h
  have hsum (d : Distribution (1 : α → Ioc (0 : ℝ) 1)) (hij : i ≠ j) : d i + d j = 1 := by
    rw [← Finset.sum_pair hij]
    exact (hasSum_sum_of_ne_finset_zero fun k hk ↦ absurd (hα k) (by simpa using hk)).unique
      d.hasSum
  have hne : a ≠ b := by
    rintro rfl
    simp at h₀
  have hij : i ≠ j := by
    rintro rfl
    have h₁ (d : Distribution (1 : α → Ioc (0 : ℝ) 1)) : d i = 1 :=
      (hasSum_single i fun k hk ↦ absurd (by simpa using hα k) hk).unique d.hasSum
    exact hne (Distribution.ext fun k ↦ by rw [(or_self_iff.1 (hα k)), h₁ a, h₁ b])
  have hne' (hi : a i = b i) (hj : a j = b j) : False :=
    hne (Distribution.ext fun k ↦ by rcases hα k with rfl | rfl <;> assumption)
  have ha := hsum a hij
  have hb := hsum b hij
  rw [mixingDistance_eq_tvDist] at h₁
  have hi := abs_le.1 (abs_sub_le_tvDist a b i)
  rcases h i with h' | h' | h' <;> rcases h j with h'' | h'' | h'' <;>
    first
    | linarith
    | exact hne' (by linarith) (by linarith)

variable [DecidableEq α]

/-- The lower bound is sharp: on two outcomes it is attained for every value `t` of `D`. -/
theorem exists_mixingEntropy_eq_lower {i j : α} (h : i ≠ j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ a b : Distribution (1 : α → Ioc (0 : ℝ) 1), (∀ k, k ≠ i → k ≠ j → a k = 0 ∧ b k = 0) ∧
      mixingDistance a b = t ∧ mixingEntropy a b = log 2 - binEntropy ((1 + t) / 2) := by
  set p : I := ⟨(1 + t) / 2, by linarith [ht.1], by linarith [ht.2]⟩
  have hp : (p : ℝ) = (1 + t) / 2 := rfl
  have hpt : (p : ℝ) - σ p = t := by rw [coe_symm_eq, hp]; ring
  refine ⟨mix p (pointMass i) (pointMass j), mix (σ p) (pointMass i) (pointMass j),
    fun k hi hj ↦ by simp [mix_apply, pointMass_apply, hi, hj], le_antisymm ?_ ?_, ?_⟩
  · refine (mixingDistance_mix_mix_le _ _ _ _).trans_eq ?_
    rw [mixingDistance_pointMass h, hpt, abs_of_nonneg ht.1, mul_one]
  · rw [mixingDistance_eq_tvDist]
    refine le_trans (le_of_eq ?_) (sub_le_tvDist _ _ i)
    simp [mix_apply, pointMass_apply, h, ← hpt]
  · exact mixingEntropy_mix_mix_symm ((orthogonal_pointMass_iff h).2 (by simp)) p

/-- The upper bound is sharp: on three outcomes it is attained for every value `t` of `D`. -/
theorem exists_mixingEntropy_eq_upper {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ a b : Distribution (1 : α → Ioc (0 : ℝ) 1),
      (∀ l, l ≠ i → l ≠ j → l ≠ k → a l = 0 ∧ b l = 0) ∧
      mixingDistance a b = t ∧ mixingEntropy a b = t * log 2 := by
  refine ⟨mix ⟨t, ht⟩ (pointMass i) (pointMass k), mix ⟨t, ht⟩ (pointMass j) (pointMass k),
    fun l hi hj hk ↦ by simp [mix_apply, pointMass_apply, hi, hj, hk], le_antisymm ?_ ?_, ?_⟩
  · refine (mixingDistance_mix_le' _ _ _ _).trans_eq ?_
    rw [mixingDistance_pointMass hij, mul_one]
  · rw [mixingDistance_eq_tvDist]
    refine le_trans (le_of_eq ?_) (sub_le_tvDist _ _ i)
    simp [mix_apply, pointMass_apply, hij, hik]
  · rw [mixingEntropy_mix_left_of_orthogonal ((orthogonal_pointMass_iff hik.symm).2 (by simp))
      ((orthogonal_pointMass_iff hjk.symm).2 (by simp)), mixingEntropy_pointMass hij]
    simp

omit [DecidableEq α]

/-! ### The mixing entropy and the mixing distance define the same convergence -/

/-- If the weights are bounded below, `MS → 0` if and only if `D → 0`, for any two families of
distributions. So `MS` and `D` have the same limits and the same Cauchy sequences. -/
theorem tendsto_mixingEntropy_iff {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) {ι : Type*}
    {l : Filter ι} {u v : ι → Distribution w} :
    Tendsto (fun n ↦ mixingEntropy (u n) (v n)) l (𝓝 0) ↔
      Tendsto (fun n ↦ mixingDistance (u n) (v n)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : Tendsto (fun n ↦ √(2 / c * mixingEntropy (u n) (v n))) l (𝓝 0) := by
      simpa using (h.const_mul (2 / c)).sqrt
    refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ le_sqrt_of_sq_le ?_) h'
    have := mul_sq_div_two_le_mixingEntropy hc.le hw (u n) (v n)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  · exact squeeze_zero (fun _ ↦ mixingEntropy_nonneg _ _) (fun _ ↦ mixingEntropy_le _ _)
      (by simpa using h.mul_const (log 2))

/-- The note's condition (P), a lower bound `ψ(D) ≤ MS` with `ψ(1) > 0`, holds exactly when the
weights are bounded below. -/
theorem exists_pinsker_iff :
    (∃ ψ : ℝ → ℝ, 0 < ψ 1 ∧ ∀ a b : Distribution w, ψ (mixingDistance a b) ≤ mixingEntropy a b) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ w i := by
  classical
  have h2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨fun ⟨ψ, h₁, hψ⟩ ↦ ?_, fun ⟨c, hc, hw⟩ ↦
    ⟨fun t ↦ c * (log 2 - binEntropy ((1 + t) / 2)), ?_, mul_le_mixingEntropy hc.le hw⟩⟩
  · by_contra! H
    obtain ⟨i, hi⟩ := H (ψ 1 / log 2) (by positivity)
    obtain ⟨j, hj⟩ := H (w i) (weight_pos i)
    have hij : i ≠ j := by
      rintro rfl
      exact hj.false
    have := hψ (pointMass i) (pointMass j)
    rw [mixingDistance_pointMass hij, mixingEntropy_pointMass hij, ← div_le_iff₀ h2] at this
    linarith
  · exact mul_pos hc (log_two_sub_binEntropy_pos one_ne_zero)

/-! ### Theorem 18 (b) -/

/-- If the weights are bounded below, a map from any ensemble space into `Distribution w` that
respects mixtures and the entropy is continuous. -/
theorem continuous_of_entropy_eq {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) {Y : Type*}
    [ConvexSpace ℝ Y] [TopologicalSpace Y] [EnsembleSpace Y] {f : Y → Distribution w}
    (hf : ∀ (p : I) (a b : Y), f (mix p a b) = mix p (f a) (f b))
    (hS : ∀ a, weightedEntropy (f a) = entropy a) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff.2 ⟨?_, ?_⟩
  · rw [← tendsto_mixingEntropy_iff hc hw]
    refine (tendsto_mixingEntropy tendsto_id).congr fun b ↦ ?_
    simp only [mixingEntropy, entropy_eq_weightedEntropy, ← hf, hS, id]
  · simp only [hS]
    exact continuous_entropy.tendsto a

/-- **Theorem 18 (b)**, discrete classical case: every topology on the distributions that satisfies
the axioms with the entropy `S_w` contains `τ_S`, if the weights are bounded below. For the Shannon
entropy see `le_of_ensembleSpace_one`. -/
theorem le_of_ensembleSpace {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i)
    (t : TopologicalSpace (Distribution w)) (E : @EnsembleSpace (Distribution w) _ t)
    (hE : ∀ a, E.entropy a = weightedEntropy a) : t ≤ instTopologicalSpaceDistribution := by
  rw [← continuous_id_iff_le]
  exact @continuous_of_entropy_eq α w _ _ c hc hw (Distribution w) _ t E id (fun _ _ _ ↦ rfl)
    fun a ↦ (hE a).symm

/-- **Theorem 18 (b)**, discrete classical case, for the Shannon entropy: `τ_S` is the coarsest
topology that satisfies the axioms. -/
theorem le_of_ensembleSpace_one (t : TopologicalSpace (Distribution (1 : α → Ioc (0 : ℝ) 1)))
    (E : @EnsembleSpace (Distribution (1 : α → Ioc (0 : ℝ) 1)) _ t)
    (hE : ∀ a, E.entropy a = weightedEntropy a) : t ≤ instTopologicalSpaceDistribution :=
  le_of_ensembleSpace one_pos (fun _ ↦ by simp) t E hE

end EnsembleSpace.DiscreteClassical
