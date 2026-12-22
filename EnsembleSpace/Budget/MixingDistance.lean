/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Budget.Basic
public import EnsembleSpace.DiscreteClassical.MixingDistance
public import EnsembleSpace.MixingDistanceContinuity
import ForMathlib.Topology.Semicontinuity.Tsum

/-!
# The mixing distance under a budget is not continuous

Example 1, (d) to (f), of `book-problems/ES4/ES4-op1-op1.tex`, for every space `Budget N` in which the
outcomes without cost are dense.

The mixing distance of `x` and `y` is the largest of three numbers: the total variation distance, and
the mean costs `∑ᵢ Nᵢ (x - y)⁺ᵢ` and `∑ᵢ Nᵢ (y - x)⁺ᵢ` of what each has more than the other. If the
costs are unbounded, `D` is not continuous: send an ensemble `a` with a small probability `ε` to an
outcome `b` of cost `1 / (2 ε)`. For `ε → 0` the result converges to `a`, but its difference from `a`
always uses half of the budget. If the topology is refined by the mean cost, `D` is continuous.

## Main definitions

* `EnsembleSpace.Budget.surplusCost x y`: the mean cost `∑ᵢ Nᵢ (x - y)⁺ᵢ`.
* `EnsembleSpace.Budget.spike`: the ensemble `(1 - ε) a + ε δ_b`, `ε = 1 / (2 N_b)`.

## Main results

* `EnsembleSpace.Budget.mixingDistance_eq`: Example 1(d);
* `EnsembleSpace.Budget.mixingDistance_spike`: Example 1(e), `D((1 - ε) a + ε δ_b, a) = (1 - a_b) / 2`;
* `EnsembleSpace.Budget.exists_tendsto_mixingDistance`: Example 1(e), a sequence `uₙ → a` with
  `D(uₙ, a) → 1/2` and `MS(uₙ, a) → 0`;
* `EnsembleSpace.Budget.not_continuous_mixingDistance`, `EnsembleSpace.Budget.not_exists_pinsker`:
  `D` is not continuous, and there is no Pinsker-type inequality;
* `EnsembleSpace.Budget.continuous_mixingDistance_refined`,
  `EnsembleSpace.Budget.isReducible_refined`, `EnsembleSpace.Budget.mixtureComplete_refined`:
  Example 1(f).
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology TopologicalSpace unitInterval
open scoped NNReal

namespace EnsembleSpace.Budget

open DiscreteClassical MixingMetric

variable {α : Type*} [TopologicalSpace α] {N : α → ℝ≥0}

/-! ### The formula: Example 1(d) -/

/-- The mean cost `∑ᵢ Nᵢ (x - y)⁺ᵢ` of what `x` has more than `y`. -/
def surplusCost (x y : Budget N) : ℝ := ∑' i, (N i : ℝ) * max (dist x i - dist y i) 0

lemma summable_surplusCost (x y : Budget N) :
    Summable fun i ↦ (N i : ℝ) * max (dist x i - dist y i) 0 :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (N i).2 (le_max_right _ _))
    (fun i ↦ mul_le_mul_of_nonneg_left (max_sub_le _ _ i) (N i).2) x.hasSum_mean.summable

lemma surplusCost_nonneg (x y : Budget N) : 0 ≤ surplusCost x y :=
  tsum_nonneg fun i ↦ mul_nonneg (N i).2 (le_max_right _ _)

lemma surplusCost_le_mean (x y : Budget N) : surplusCost x y ≤ mean x :=
  hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (max_sub_le _ _ i) (N i).2)
    (summable_surplusCost x y).hasSum x.hasSum_mean

lemma dist_dilute (k : ℝ) (x c : Budget N) : dist (dilute k x c) = dilute k (dist x) (dist c) :=
  dist_mix _ x c

/-- A dilution that hides the difference of `x` and `y` is at least the cost of the surplus. -/
lemma surplusCost_le_of_hides {k : ℝ} (hk : 0 ≤ k) {x y : Budget N} (h : Hides k x y) :
    surplusCost x y ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have hi (i : α) : dist x i + k * dist c i = dist y i + k * dist d i := by
    have h' := DFunLike.congr_fun (congrArg dist h) i
    rw [dist_dilute, dist_dilute, dilute_apply hk, dilute_apply hk] at h'
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) h'
  refine (hasSum_le (fun i ↦ ?_) (summable_surplusCost x y).hasSum
    (d.hasSum_mean.mul_left k)).trans (mul_le_of_le_one_right hk d.mean_lt_one.le)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (mul_nonneg hk ((dist d).nonneg i))) (N i).2
  linarith [hi i, mul_nonneg hk ((dist c).nonneg i)]

/-- If `k` is larger than the three numbers of Example 1(d), then the normalized surplus of `x`, diluted
with a cheap ensemble, is an ensemble. -/
private lemma exists_diluted_surplus {x y r : Budget N} (hT : 0 < tvDist (dist x) (dist y)) {k : ℝ}
    (hk : 0 < k) (hTk : tvDist (dist x) (dist y) < k)
    (hr : ∀ i, 0 < dist r i ↔ 0 < dist x i ∨ 0 < dist y i)
    (hcost : surplusCost x y / k + mean r < 1) :
    ∃ d : Budget N, ∀ i, k * dist d i =
      max (dist x i - dist y i) 0 + (k - tvDist (dist x) (dist y)) * dist r i := by
  set T := tvDist (dist x) (dist y) with hT₀
  have hTk' : T / k < 1 := (div_lt_one hk).2 hTk
  set t : I := ⟨T / k, (div_pos hT hk).le, hTk'.le⟩
  have hval (i : α) : k * mix t (posPart _ _ hT) (dist r) i =
      max (dist x i - dist y i) 0 + (k - T) * dist r i := by
    rw [mix_apply, posPart_apply, coe_symm_eq, ← hT₀]
    simp only [t]
    field_simp
  have hsupp (i : α) : 0 < mix t (posPart _ _ hT) (dist r) i ↔ 0 < dist r i := by
    rw [pos_mix_iff (div_pos hT hk) hTk']
    refine or_iff_right_of_imp fun h ↦ (hr i).2 (.inl ?_)
    rw [posPart_apply, mul_pos_iff_of_pos_left (inv_pos.2 hT)] at h
    exact h.trans_le (max_sub_le _ _ i)
  refine ⟨ofDist (mix t (posPart _ _ hT) (dist r)) (by simpa only [hsupp] using r.isOpen_support)
    (m := k⁻¹ * (surplusCost x y + (k - T) * mean r)) ?_ ?_, hval⟩
  · refine (((summable_surplusCost x y).hasSum.add
      (r.hasSum_mean.mul_left (k - T))).mul_left k⁻¹).congr_fun fun i ↦ ?_
    rw [← mul_left_cancel_iff_of_pos hk, mul_inv_cancel_left₀ hk.ne', mul_left_comm, hval]
    ring
  · have h₁ : k⁻¹ * ((k - T) * mean r) ≤ mean r := by
      rw [inv_mul_le_iff₀ hk]
      exact mul_le_mul_of_nonneg_right (by linarith) r.mean_nonneg
    rw [mul_add, ← div_eq_inv_mul]
    linarith

/-- **Example 1(d)** of `ES4-op1-op1`: if the outcomes without cost are dense, the mixing distance is the
maximum of the total variation distance and of the costs of the two surpluses. -/
theorem mixingDistance_eq (hN : Dense {i | N i = 0}) (x y : Budget N) :
    mixingDistance x y =
      max (tvDist (dist x) (dist y)) (max (surplusCost x y) (surplusCost y x)) := by
  classical
  set T := tvDist (dist x) (dist y) with hTdef
  set M := max T (max (surplusCost x y) (surplusCost y x)) with hM
  have hTM : T ≤ M := le_max_left _ _
  have h₁M : surplusCost x y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂M : surplusCost y x ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine le_antisymm ?_ (le_csInf (nonempty_hides x y) fun k hk ↦ max_le ?_ (max_le
    (surplusCost_le_of_hides hk.1.1 hk.2) (surplusCost_le_of_hides hk.1.1 hk.2.symm)))
  swap
  · obtain ⟨c, d, h⟩ := hk.2
    exact tvDist_le_of_hides hk.1.1
      ⟨dist c, dist d, by rw [← dist_dilute, ← dist_dilute, h]⟩
  rcases (tvDist_nonneg (dist x) (dist y)).eq_or_lt with hT | hT
  · rw [dist_injective (eq_of_tvDist_eq_zero hT.symm), mixingDistance_self]
    exact (tvDist_nonneg _ _).trans hTM
  refine le_of_forall_gt_imp_ge_of_dense fun k hk ↦ ?_
  have hk₀ : 0 < k := (hT.trans_le hTM).trans hk
  -- a cheap ensemble `r` that contains all outcomes of `x` and `y`
  have hsupp (i : α) : 0 < mix half (dist x) (dist y) i ↔ 0 < dist x i ∨ 0 < dist y i :=
    pos_mix_iff (by norm_num) (by norm_num) _ _ i
  obtain ⟨g, hg, hgN⟩ := hN.inter_open_nonempty _ (mix half x y).isOpen_support
    (exists_pos (dist (mix half x y)))
  have hδ : 0 < (1 - M / k) / 2 := half_pos (sub_pos.2 ((div_lt_one hk₀).2 hk))
  obtain ⟨r, -, -, -, -, hr, hrm⟩ := exists_cheap (N := N) (dist (mix half x y))
    (mix half x y).isOpen_support (mix half x y).hasSum_mean.summable hg hgN hδ
  have hr' (i : α) : 0 < dist r i ↔ 0 < dist x i ∨ 0 < dist y i := by
    rw [hr, dist_mix, hsupp]
  have hcost {s : ℝ} (hs : s ≤ M) : s / k + mean r < 1 := by
    have := div_le_div_of_nonneg_right hs hk₀.le
    linarith
  have hT' : tvDist (dist y) (dist x) = T := tvDist_comm _ _
  obtain ⟨d, hd⟩ := exists_diluted_surplus hT hk₀ (hTM.trans_lt hk) hr' (hcost h₁M)
  obtain ⟨c, hc⟩ := exists_diluted_surplus (hT' ▸ hT) hk₀ (hT' ▸ hTM.trans_lt hk)
    (fun i ↦ (hr' i).trans or_comm) (hcost h₂M)
  refine mixingDistance_le_of_hides hk₀.le ⟨c, d, dist_injective (Distribution.ext fun i ↦ ?_)⟩
  rw [dist_dilute, dist_dilute, dilute_apply hk₀.le, dilute_apply hk₀.le, hc, hd, hT', ← hTdef]
  congr 1
  rcases le_total (dist x i) (dist y i) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Without costs the mixing distance is the total variation distance, as in the full classical space,
although the space is smaller. -/
theorem mixingDistance_eq_tvDist_of_eq_zero (hN : ∀ i, N i = 0) (x y : Budget N) :
    mixingDistance x y = tvDist (dist x) (dist y) := by
  rw [mixingDistance_eq (by simp [hN])]
  simp [surplusCost, hN, tvDist_nonneg]

/-! ### A costly outcome: Example 1(e) -/

section Spike

variable [DecidableEq α]

/-- The probability `1 / (2 N_b)`, for `N_b ≥ 1`. -/
def spikeWeight (N : α → ℝ≥0) (b : α) (hb : 1 ≤ N b) : I :=
  ⟨1 / (2 * N b), by positivity, by
    have : (1 : ℝ) ≤ N b := mod_cast hb
    rw [div_le_one (by linarith)]
    linarith⟩

omit [TopologicalSpace α] [DecidableEq α] in
lemma coe_spikeWeight (b : α) (hb : 1 ≤ N b) : (spikeWeight N b hb : ℝ) = 1 / (2 * N b) := rfl

/-- The preparation `a`, except that with the probability `ε = 1 / (2 N_b)` the outcome is `b`:
`ε δ_b + (1 - ε) a`. It uses half of the budget for the exception. -/
def spike (a : Budget N) (ha : mean a ≤ 1 / 2) (b : α) (hb : 1 ≤ N b) (hab : 0 < dist a b) :
    Budget N :=
  have hb' : (1 : ℝ) ≤ N b := mod_cast hb
  have hε₀ : 0 < (spikeWeight N b hb : ℝ) := by
    rw [coe_spikeWeight]
    positivity
  ofDist (mix (spikeWeight N b hb) (pointMass b) (dist a))
    (by
      have hε₁ : (spikeWeight N b hb : ℝ) < 1 := by
        rw [coe_spikeWeight, div_lt_one (by linarith)]
        linarith
      convert a.isOpen_support using 3 with i
      rw [pos_mix_iff hε₀ hε₁, pointMass_apply]
      refine or_iff_right_of_imp fun h ↦ ?_
      split_ifs at h with hi
      · exact hi ▸ hab
      · exact absurd h (lt_irrefl _))
    (m := 1 / 2 + (1 - spikeWeight N b hb) * mean a)
    (by
      have h₁ : HasSum (fun i ↦ (N i : ℝ) * pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) b i) (N b) := by
        convert hasSum_ite_eq b (N b : ℝ) using 2 with i
        rw [pointMass_apply]
        split_ifs with hi <;> simp [hi]
      convert (h₁.mul_left (spikeWeight N b hb : ℝ)).add
        (a.hasSum_mean.mul_left (1 - spikeWeight N b hb : ℝ)) using 1
      · funext i
        rw [mix_apply, coe_symm_eq]
        ring
      · rw [coe_spikeWeight]
        field_simp)
    (by nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 (spikeWeight N b hb).2.2)])

variable {a : Budget N} {ha : mean a ≤ 1 / 2} {b : α} {hb : 1 ≤ N b} {hab : 0 < dist a b}

lemma dist_spike : dist (spike a ha b hb hab) = mix (spikeWeight N b hb) (pointMass b) (dist a) := rfl

/-- **Example 1(e)** of `ES4-op1-op1`: the mixing distance of the preparations with and without the
costly exception `b` is `(1 - a_b) / 2`, whatever the cost of `b` is. -/
theorem mixingDistance_spike (hN : Dense {i | N i = 0}) :
    mixingDistance (spike a ha b hb hab) a = (1 - dist a b) / 2 := by
  have hb' : (1 : ℝ) ≤ N b := mod_cast hb
  set ε : ℝ := 1 / (2 * N b) with hε
  have hε₀ : 0 < ε := by positivity
  have hεb : ε * N b = 1 / 2 := by rw [hε]; field_simp
  have hε₁ : ε ≤ 1 / 2 := by nlinarith
  have ha₁ : dist a b ≤ 1 := (dist a).le_one b
  have hw (i : α) : dist (spike a ha b hb hab) i - dist a i =
      ε * ((if i = b then 1 else 0) - dist a i) := by
    rw [dist_spike, mix_apply, pointMass_apply, coe_symm_eq, coe_spikeWeight, ← hε]
    ring
  -- the surplus of the spike is at `b`
  have h₁ (i : α) : max (dist (spike a ha b hb hab) i - dist a i) 0 =
      if i = b then ε * (1 - dist a b) else 0 := by
    rw [hw]
    split_ifs with hi
    · rw [hi, max_eq_left (mul_nonneg hε₀.le (by linarith))]
    · exact max_eq_right (by nlinarith [(dist a).nonneg i])
  have hT : tvDist (dist (spike a ha b hb hab)) (dist a) = ε * (1 - dist a b) := by
    rw [tvDist_eq_tsum_max, tsum_congr h₁, tsum_ite_eq]
  have hs₁ : surplusCost (spike a ha b hb hab) a = (1 - dist a b) / 2 := by
    rw [surplusCost, tsum_eq_single b fun i hi ↦ by rw [h₁, ite_eq_right hi, mul_zero], h₁,
      ite_eq_left rfl]
    linear_combination (1 - dist a b) * hεb
  have hs₂ : surplusCost a (spike a ha b hb hab) ≤ (1 - dist a b) / 2 := by
    have h₂ : HasSum (fun i ↦ (N i : ℝ) * (ε * dist a i) - if i = b then N b * (ε * dist a b) else 0)
        (ε * mean a - N b * (ε * dist a b)) := by
      refine ((a.hasSum_mean.mul_left ε).congr_fun fun i ↦ by ring).sub (hasSum_ite_eq b _)
    refine (hasSum_le (fun i ↦ ?_) (summable_surplusCost a _).hasSum h₂).trans ?_
    · have h₃ := hw i
      split_ifs at h₃ ⊢ with hi
      · rw [max_eq_right (by nlinarith [(dist a).le_one i]), hi]
        simp
      · rw [max_eq_left (by nlinarith [(dist a).nonneg i])]
        exact le_of_eq (by linear_combination -(N i : ℝ) * h₃)
    · nlinarith [a.mean_nonneg]
  rw [mixingDistance_eq hN, hT, hs₁, max_eq_left hs₂, max_eq_right]
  nlinarith

/-- **Example 1(e)** of `ES4-op1-op1`: if the cost of the exception grows, and with it its probability
decreases, the preparations with the exception converge to `a`. -/
theorem tendsto_spike {ι : Type*} {l : Filter ι} {b : ι → α} (hb : ∀ n, 1 ≤ N (b n))
    (hab : ∀ n, 0 < dist a (b n)) (h : Tendsto (fun n ↦ (N (b n) : ℝ)) l atTop) :
    Tendsto (fun n ↦ spike a ha (b n) (hb n) (hab n)) l (𝓝 a) := by
  have hε : Tendsto (fun n ↦ (spikeWeight N (b n) (hb n) : ℝ)) l (𝓝 0) := by
    simp only [coe_spikeWeight, one_div]
    exact (h.const_mul_atTop two_pos).inv_tendsto_atTop
  rw [isEmbedding_dist.tendsto_nhds_iff, DiscreteClassical.tendsto_iff]
  simp only [Function.comp_apply, dist_spike]
  constructor
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ ?_) hε
    rw [mix_symm, mixingDistance_comm]
    simpa using mixingDistance_mix_self_le (σ (spikeWeight N (b n) (hb n))) (dist a) (pointMass (b n))
  · have hσ : Tendsto (fun n ↦ (1 - (spikeWeight N (b n) (hb n) : ℝ)) * weightedEntropy (dist a)) l
        (𝓝 (weightedEntropy (dist a))) := by
      simpa using (hε.const_sub 1).mul_const (weightedEntropy (dist a))
    have hI : Tendsto (fun n ↦ binEntropy (spikeWeight N (b n) (hb n))) l (𝓝 0) := by
      simpa [Function.comp_def] using (binEntropy_continuous.tendsto 0).comp hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hσ (by simpa using hI.add hσ) (fun n ↦ ?_)
      fun n ↦ ?_
    · simpa [coe_symm_eq] using
        weightedEntropy_mix_ge (spikeWeight N (b n) (hb n)) (pointMass (b n)) (dist a)
    · simpa [coe_symm_eq] using
        weightedEntropy_mix_le (spikeWeight N (b n) (hb n)) (pointMass (b n)) (dist a)

end Spike

variable [Countable α]

/-- **Example 1(e)** of `ES4-op1-op1`: if the outcomes without cost are dense and the costs are
unbounded, there are ensembles `uₙ → a` with `D(uₙ, a) → 1/2` and `MS(uₙ, a) → 0`. -/
theorem exists_tendsto_mixingDistance [Nonempty (Budget N)] (hN : Dense {i | N i = 0})
    (hN' : ¬ BddAbove (range N)) : ∃ (u : ℕ → Budget N) (a : Budget N), Tendsto u atTop (𝓝 a) ∧
      Tendsto (fun n ↦ mixingDistance (u n) a) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n ↦ mixingEntropy (u n) a) atTop (𝓝 0) := by
  classical
  have : Nonempty α := (exists_pos (dist (Classical.arbitrary (Budget N)))).nonempty
  obtain ⟨g, hg⟩ := hN.nonempty
  obtain ⟨a, hpos, ha⟩ := exists_full (N := N) hg (δ := 1 / 2) (by norm_num)
  have hb (n : ℕ) : ∃ i, (n + 1 : ℝ≥0) < N i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hN' (n + 1)
    exact ⟨i, hi⟩
  choose b hb using hb
  have hb' (n : ℕ) : (n + 1 : ℝ) < N (b n) := mod_cast hb n
  have hb₁ (n : ℕ) : 1 ≤ N (b n) := le_add_self.trans (hb n).le
  have hu := tendsto_spike (ha := ha) hb₁ (fun n ↦ hpos (b n))
    (tendsto_atTop_mono (fun n ↦ (hb' n).le) (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop))
  refine ⟨_, a, hu, ?_, tendsto_mixingEntropy hu⟩
  simp only [mixingDistance_spike hN]
  -- `a(bₙ) ≤ ⟨N⟩ / N(bₙ) → 0`
  have h₀ : Tendsto (fun n ↦ dist a (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (dist a).nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h₁ : (N (b n) : ℝ) * dist a (b n) ≤ mean a :=
      le_hasSum a.hasSum_mean (b n) fun i _ ↦ mul_nonneg (N i).2 ((dist a).nonneg i)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hb' n, (dist a).nonneg (b n)]
  simpa using (h₀.const_sub 1).div_const 2

variable [Nonempty (Budget N)]

/-- **Example 1** of `ES4-op1-op1`: the mixing distance is not continuous for the topology of the
space. -/
theorem not_continuous_toMixingMetric (hN : Dense {i | N i = 0}) (hN' : ¬ BddAbove (range N)) :
    ¬ Continuous (toMixingMetric : Budget N → MixingMetric (Budget N)) := fun h ↦ by
  obtain ⟨u, a, hu, hD, -⟩ := exists_tendsto_mixingDistance hN hN'
  have := tendsto_iff_dist_tendsto_zero.1 ((h.tendsto a).comp hu)
  simp only [Function.comp_apply, dist_toMixingMetric] at this
  exact absurd (tendsto_nhds_unique hD this) (by norm_num)

/-- **Example 1** of `ES4-op1-op1`: `D` is not continuous as a function of two ensembles. -/
theorem not_continuous_mixingDistance (hN : Dense {i | N i = 0}) (hN' : ¬ BddAbove (range N)) :
    ¬ Continuous fun q : Budget N × Budget N ↦ mixingDistance q.1 q.2 := fun h ↦
  not_continuous_toMixingMetric hN hN' (continuous_mixingDistance_iff.1 h)

/-- **Example 1** of `ES4-op1-op1`: there is no Pinsker-type inequality `MS ≥ ψ(D)` with a `ψ` that is
increasing on `[0, 1]` and positive on `(0, 1]`. -/
theorem not_exists_pinsker (hN : Dense {i | N i = 0}) (hN' : ¬ BddAbove (range N)) :
    ¬ ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Icc 0 1) ∧ (∀ x ∈ Ioc (0 : ℝ) 1, 0 < ψ x) ∧
      ∀ x y : Budget N, ψ (mixingDistance x y) ≤ mixingEntropy x y := fun ⟨_, h₁, h₂, h₃⟩ ↦
  not_continuous_toMixingMetric hN hN' (continuous_toMixingMetric_of_le h₁ h₂ h₃)

/-! ### The topology refined by the mean cost: Example 1(f) -/

omit [Countable α] [Nonempty (Budget N)] in
/-- **Example 1(f)** of `ES4-op1-op1`: the mixing distance is continuous for the topology refined by the
mean cost. -/
theorem continuous_mixingDistance_refined (hN : Dense {i | N i = 0}) :
    letI := refinedTopology (mean (N := N))
    Continuous fun q : Budget N × Budget N ↦ mixingDistance q.1 q.2 := by
  have hle := refinedTopology_le (mean (N := N))
  have hdist : Continuous[refinedTopology (mean (N := N)), _] (dist (N := N)) :=
    continuous_le_dom hle isEmbedding_dist.continuous
  have hmean : Continuous[refinedTopology (mean (N := N)), _] (mean (N := N)) :=
    continuous_refinedTopology _
  let := refinedTopology (mean (N := N))
  simp only [mixingDistance_eq hN]
  have h₁ (i : α) : Continuous fun q : Budget N × Budget N ↦ dist q.1 i :=
    (continuous_apply i).comp (hdist.comp continuous_fst)
  have h₂ (i : α) : Continuous fun q : Budget N × Budget N ↦ dist q.2 i :=
    (continuous_apply i).comp (hdist.comp continuous_snd)
  -- Scheffé's lemma with the costs as weights
  have hcost : Continuous fun q : Budget N × Budget N ↦ surplusCost q.1 q.2 := by
    have hmin (q : Budget N × Budget N) :
        Summable fun i ↦ (N i : ℝ) * min (dist q.1 i) (dist q.2 i) :=
      .of_nonneg_of_le
        (fun i ↦ mul_nonneg (N i).2 (le_min ((dist q.1).nonneg i) ((dist q.2).nonneg i)))
        (fun i ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (N i).2) q.1.hasSum_mean.summable
    refine continuous_tsum_of_continuous_add
      (g := fun i (q : Budget N × Budget N) ↦ (N i : ℝ) * min (dist q.1 i) (dist q.2 i))
      (fun i ↦ (continuous_const.mul (((h₁ i).sub (h₂ i)).max
        continuous_const)).lowerSemicontinuous)
      (fun i _ ↦ mul_nonneg (N i).2 (le_max_right _ _)) (fun q ↦ summable_surplusCost q.1 q.2)
      (fun i ↦ (continuous_const.mul ((h₁ i).min (h₂ i))).lowerSemicontinuous)
      (fun i q ↦ mul_nonneg (N i).2 (le_min ((dist q.1).nonneg i) ((dist q.2).nonneg i))) hmin ?_
    refine (hmean.comp continuous_fst).congr fun q ↦ ?_
    rw [← (summable_surplusCost q.1 q.2).tsum_add (hmin q), Function.comp_apply,
      ← q.1.hasSum_mean.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    rw [← mul_add]
    congr 1
    rcases le_total (dist q.1 i) (dist q.2 i) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
    · rw [max_eq_left (by linarith), min_eq_right h, sub_add_cancel]
  have hT₀ : Continuous fun q : Distribution (1 : α → Ioc (0 : ℝ) 1) × Distribution 1 ↦
      tvDist q.1 q.2 := by
    simpa only [DiscreteClassical.mixingDistance_eq_tvDist] using
      DiscreteClassical.continuous_mixingDistance (w := (1 : α → Ioc (0 : ℝ) 1))
  have hpair : Continuous fun q : Budget N × Budget N ↦ (dist q.1, dist q.2) :=
    (hdist.comp continuous_fst).prodMk (hdist.comp continuous_snd)
  have hT : Continuous fun q : Budget N × Budget N ↦ tvDist (dist q.1) (dist q.2) :=
    hT₀.comp hpair
  have hcost' : Continuous fun q : Budget N × Budget N ↦ surplusCost q.2 q.1 :=
    hcost.comp continuous_swap
  exact hT.max (hcost.max hcost')

variable (N) in
/-- **Example 1(f)** of `ES4-op1-op1`: `Budget N` with the topology refined by the mean cost is an
ensemble space, with the same entropy. -/
abbrev refinedEnsembleSpace :
    @EnsembleSpace (Budget N) _ (refinedTopology mean) := refine mean mean_mix

/-- **Example 1(f)** of `ES4-op1-op1`: with the refined topology the space is still reducible. -/
theorem isReducible_refined [T1Space α] [∀ i : α, (𝓝[≠] i).NeBot] (hN : Dense {i | N i = 0})
    (hB : IsTopologicalBasis {s : Set α | IsClopen s}) :
    @IsReducible (Budget N) _ (refinedTopology mean) (refinedEnsembleSpace N) :=
  have h := isReducible hN hB
  @IsReducible.mk (Budget N) _ (refinedTopology mean) (refinedEnsembleSpace N)
    h.separatelyDecomposable h.orthogonal_of_separate

/-- **Example 1(f)** of `ES4-op1-op1`: with the refined topology the space is still mixture complete. -/
theorem mixtureComplete_refined :
    @MixtureComplete (Budget N) _ (refinedTopology mean) (refinedEnsembleSpace N) := by
  intro p e hb hb'
  obtain ⟨m, hm⟩ := mixtureComplete N p e hb hb'
  have hd : p.HasMixture (fun j ↦ dist (e j)) (dist m) :=
    ((isEmbedding_dist.continuous.tendsto m).comp hm).congr fun n ↦ dist_partialMix p e n
  obtain ⟨m', hm', hmean, h⟩ := exists_hasMixture_of_dist hd
  refine ⟨m', tendsto_refinedTopology_iff.2 ⟨h, ?_⟩⟩
  rw [hmean]
  simp only [mean_partialMix]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).mul
    ((summable_mul_mean p e).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

end EnsembleSpace.Budget
