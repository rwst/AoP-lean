/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.MixingDistance
public import EnsembleSpace.MixingDistanceEntropy
import EnsembleSpace.DiscreteClassical.BrietHarremoes
import Mathlib.Algebra.Order.Group.Indicator

/-!
# The entropy is not continuous for the mixing distance

Theorem 18 (c) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
discrete classical spaces (`EnsembleSpace.DiscreteClassical.Basic`): with infinitely many outcomes
the topology `τ_S` of `D + |ΔS|` is strictly finer than the topology `τ_D` of the mixing distance.

The example is the one of the book. With probability `1 - 1/n` the outcome is a fixed one, `δ₀`;
with probability `1/n` it is one of `2ⁿ` other outcomes, all equally likely:

`p⁽ⁿ⁾ = (1 - 1/n) δ₀ + (1/n) (uniform on 2ⁿ other outcomes)`.

The mixing distance from `δ₀` is `1/n`. The entropy is `I(1/n) + 1` bits, because the `n` bits of
the uniform distribution occur with probability `1/n`. So `p⁽ⁿ⁾` tends to `δ₀` for `D`, and by
Proposition 17 also for the mixing entropy, but its entropy tends to one bit, not to `S(δ₀) = 0`.

With finitely many outcomes the entropy is a finite sum of continuous functions of the
probabilities, and the two topologies agree. The result holds for every weighted entropy whose
weights are bounded below by a positive number. In Lean `n` starts at `0`, so the note's `n` is
`n + 1` here.

## Main definitions

* `EnsembleSpace.DiscreteClassical.mixingTopology`: the topology `τ_D` of the mixing distance.
* `EnsembleSpace.DiscreteClassical.uniform`: the uniform distribution on a finite set of outcomes.
* `EnsembleSpace.DiscreteClassical.dilute`: an outcome, replaced with the probability `1/n` by one
  of finitely many others.
* `EnsembleSpace.DiscreteClassical.spread`: the distributions `p⁽ⁿ⁾`.

## Main results

* `EnsembleSpace.DiscreteClassical.mixingDistance_spread`: `D(p⁽ⁿ⁾, δ₀) = 1/n`;
* `EnsembleSpace.DiscreteClassical.weightedEntropy_spread`: `S(p⁽ⁿ⁾) = I(1/n) + 1` bits;
* `EnsembleSpace.DiscreteClassical.not_continuous_weightedEntropy`: the entropy is not continuous
  for `τ_D`;
* `EnsembleSpace.DiscreteClassical.lt_mixingTopology`: Theorem 18 (c);
* `EnsembleSpace.DiscreteClassical.lt_mixingTopology_iff`: `τ_S` is strictly finer than `τ_D` if and
  only if there are infinitely many outcomes.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-! ### Uniform distributions -/

lemma hasSum_indicator_inv_card {s : Finset α} (hs : s.Nonempty) :
    HasSum ((s : Set α).indicator fun _ ↦ (s.card : ℝ)⁻¹) 1 := by
  have h : HasSum ((s : Set α).indicator fun _ ↦ (s.card : ℝ)⁻¹)
      (∑ i ∈ s, (s : Set α).indicator (fun _ ↦ (s.card : ℝ)⁻¹) i) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ indicator_of_notMem (by simpa using hi) _
  rwa [Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (Finset.mem_coe.2 hi) _,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by simpa using hs.ne_empty)] at h

lemma indicator_inv_card_nonneg (s : Finset α) (i : α) :
    0 ≤ (s : Set α).indicator (fun _ ↦ (s.card : ℝ)⁻¹) i :=
  indicator_nonneg (fun _ _ ↦ by positivity) i

/-- The uniform distribution on a finite set of outcomes. -/
def uniform (s : Finset α) (hs : s.Nonempty) : Distribution w :=
  .ofFun ((s : Set α).indicator fun _ ↦ (s.card : ℝ)⁻¹)
    (indicator_inv_card_nonneg s) (hasSum_indicator_inv_card hs)
    (summable_of_ne_finset_zero (s := s) fun i hi ↦ by
      rw [indicator_of_notMem (by simpa using hi), negMulLog_zero, mul_zero])

lemma uniform_apply_of_mem {s : Finset α} (hs : s.Nonempty) {i : α} (hi : i ∈ s) :
    uniform (w := w) s hs i = (s.card : ℝ)⁻¹ := by
  rw [uniform, Distribution.ofFun_apply, indicator_of_mem (Finset.mem_coe.2 hi)]

lemma uniform_apply_of_notMem {s : Finset α} (hs : s.Nonempty) {i : α} (hi : i ∉ s) :
    uniform (w := w) s hs i = 0 := by
  rw [uniform, Distribution.ofFun_apply, indicator_of_notMem (mt Finset.mem_coe.1 hi)]

/-- The entropy of the uniform distribution on `N` outcomes is `log N` times the mean weight. -/
lemma weightedEntropy_uniform {s : Finset α} (hs : s.Nonempty) :
    weightedEntropy (uniform (w := w) s hs) =
      (∑ i ∈ s, (w i : ℝ)) * ((s.card : ℝ)⁻¹ * log s.card) := by
  rw [weightedEntropy, tsum_eq_sum fun i hi ↦ by
    rw [uniform_apply_of_notMem hs hi, negMulLog_zero, mul_zero], Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uniform_apply_of_mem hs hi, negMulLog, log_inv]
  ring

/-- The Shannon entropy of the uniform distribution on `N` outcomes is `log N`. -/
lemma weightedEntropy_uniform_one {s : Finset α} (hs : s.Nonempty) :
    weightedEntropy (uniform (w := 1) s hs) = log s.card := by
  have : (s.card : ℝ) ≠ 0 := by simpa using hs.ne_empty
  simp [weightedEntropy_uniform, mul_inv_cancel_left₀ this]

lemma le_weightedEntropy_uniform {c : ℝ} (hw : ∀ i, c ≤ w i) {s : Finset α} (hs : s.Nonempty) :
    c * log s.card ≤ weightedEntropy (uniform (w := w) s hs) := by
  have h₀ : (s.card : ℝ) ≠ 0 := by simpa using hs.ne_empty
  have h : s.card * c ≤ ∑ i ∈ s, (w i : ℝ) := by
    simpa using Finset.card_nsmul_le_sum s (fun i ↦ (w i : ℝ)) c fun i _ ↦ hw i
  have h' : 0 ≤ (s.card : ℝ)⁻¹ * log s.card :=
    mul_nonneg (inv_nonneg.2 s.card.cast_nonneg) (log_natCast_nonneg _)
  calc c * log s.card = s.card * c * ((s.card : ℝ)⁻¹ * log s.card) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right h h').trans_eq (weightedEntropy_uniform hs).symm

/-! ### A vanishing probability that carries one bit of entropy -/

/-- The probability `1 / (n + 1)`. -/
def natInv (n : ℕ) : I :=
  ⟨((n : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])⟩

@[simp] lemma coe_natInv (n : ℕ) : (natInv n : ℝ) = ((n : ℝ) + 1)⁻¹ := rfl

lemma tendsto_natInv : Tendsto (fun n ↦ (natInv n : ℝ)) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The outcomes `1, …, 2^(n+1)`, numbered by `f`. -/
def others (f : ℕ ↪ α) (n : ℕ) : Finset α :=
  (Finset.range (2 ^ (n + 1))).map ((addRightEmbedding 1).trans f)

@[simp] lemma card_others (f : ℕ ↪ α) (n : ℕ) : (others f n).card = 2 ^ (n + 1) := by simp [others]

lemma others_nonempty (f : ℕ ↪ α) (n : ℕ) : (others f n).Nonempty :=
  Finset.card_pos.1 (by simp)

lemma zero_notMem_others (f : ℕ ↪ α) (n : ℕ) : f 0 ∉ others f n := by simp [others]

variable [DecidableEq α]

/-- The outcome `i` has the probability `1 - 1/(n+1)`, and the outcomes in `s` share the rest
equally. -/
def dilute (i : α) (s : Finset α) (hs : s.Nonempty) (n : ℕ) : Distribution w :=
  mix (σ (natInv n)) (pointMass i) (uniform s hs)

section Dilute

variable {i : α} {s : Finset α} (hs : s.Nonempty) (n : ℕ)

/-- The mixing distance from `δᵢ` is at most `1/(n+1)`. -/
lemma mixingDistance_dilute_le :
    mixingDistance (dilute (w := w) i s hs n) (pointMass i) ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [mixingDistance_comm, dilute]
  exact (mixingDistance_mix_self_le _ _ _).trans_eq (by simp)

/-- The mixing distance from `δᵢ` is `1/(n+1)` if `i` is not in `s`. -/
lemma mixingDistance_dilute (hi : i ∉ s) :
    mixingDistance (dilute (w := w) i s hs n) (pointMass i) = ((n : ℝ) + 1)⁻¹ := by
  refine le_antisymm (mixingDistance_dilute_le hs n) ?_
  have := sub_le_tvDist (pointMass (w := w) i) (dilute i s hs n) i
  rw [← mixingDistance_eq_tvDist, dilute, mix_apply, pointMass_apply,
    uniform_apply_of_notMem _ hi] at this
  rw [mixingDistance_comm, dilute]
  simpa using this

/-- The Shannon entropy is `I(1/(n+1)) + log |s| / (n+1)` if `i` is not in `s`. -/
lemma weightedEntropy_dilute (hi : i ∉ s) :
    weightedEntropy (dilute (w := 1) i s hs n) =
      binEntropy ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ * log s.card := by
  have horth : IsOrthogonalFor weightedEntropy (pointMass (w := 1) i) (uniform s hs) := by
    refine isOrthogonalFor_of_disjoint fun j ↦ ⟨?_, fun _ ↦ rfl⟩
    by_cases hj : j = i
    · exact Or.inr (hj ▸ uniform_apply_of_notMem _ hi)
    · exact Or.inl (by simp [pointMass_apply, hj])
  rw [dilute, horth, weightedEntropy_pointMass, weightedEntropy_uniform_one]
  simp

/-- If the weights are at least `c`, the entropy is at least `c log |s| / (n+1)`. -/
lemma le_weightedEntropy_dilute {c : ℝ} (hw : ∀ i, c ≤ w i) :
    ((n : ℝ) + 1)⁻¹ * (c * log s.card) ≤ weightedEntropy (dilute (w := w) i s hs n) := by
  have h := weightedEntropy_mix_ge (σ (natInv n)) (pointMass (w := w) i) (uniform s hs)
  rw [weightedEntropy_pointMass, mul_zero, zero_add, symm_symm, coe_natInv] at h
  exact (mul_le_mul_of_nonneg_left (le_weightedEntropy_uniform hw hs) (by positivity)).trans h

end Dilute

/-- The distribution `p⁽ⁿ⁺¹⁾`: the outcome `f 0` has the probability `1 - 1/(n+1)`, and `2^(n+1)`
other outcomes share the rest equally. -/
def spread (f : ℕ ↪ α) (n : ℕ) : Distribution w := dilute (f 0) (others f n) (others_nonempty f n) n

/-- `D(p⁽ⁿ⁾, δ₀) = 1/n`. -/
lemma mixingDistance_spread (f : ℕ ↪ α) (n : ℕ) :
    mixingDistance (spread (w := w) f n) (pointMass (f 0)) = ((n : ℝ) + 1)⁻¹ :=
  mixingDistance_dilute _ _ (zero_notMem_others f n)

/-- `n log 2 / n = log 2`. -/
lemma inv_mul_log_two_pow (n : ℕ) : ((n : ℝ) + 1)⁻¹ * log (2 ^ (n + 1) : ℕ) = log 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [inv_mul_cancel_left₀ hn]

/-- `S(p⁽ⁿ⁾) = I(1/n) + log 2` for the Shannon entropy: `I(1/n)` and one bit. -/
lemma weightedEntropy_spread (f : ℕ ↪ α) (n : ℕ) :
    weightedEntropy (spread (w := 1) f n) = binEntropy ((n : ℝ) + 1)⁻¹ + log 2 := by
  rw [spread, weightedEntropy_dilute _ _ (zero_notMem_others f n), card_others, inv_mul_log_two_pow]

/-- If the weights are at least `c`, all `p⁽ⁿ⁾` have at least `c` bits of entropy. -/
lemma le_weightedEntropy_spread {c : ℝ} (hw : ∀ i, c ≤ w i) (f : ℕ ↪ α) (n : ℕ) :
    c * log 2 ≤ weightedEntropy (spread (w := w) f n) := by
  have h := le_weightedEntropy_dilute (i := f 0) (others_nonempty f n) n hw
  rwa [card_others, mul_left_comm, inv_mul_log_two_pow] at h

/-- `p⁽ⁿ⁾` tends to `δ₀` for the mixing distance. -/
lemma tendsto_mixingDistance_spread (f : ℕ ↪ α) :
    Tendsto (fun n ↦ mixingDistance (spread (w := w) f n) (pointMass (f 0))) atTop (𝓝 0) := by
  simpa only [mixingDistance_spread, coe_natInv] using tendsto_natInv

/-- The Shannon entropy of `p⁽ⁿ⁾` tends to `log 2`, one bit. -/
lemma tendsto_weightedEntropy_spread (f : ℕ ↪ α) :
    Tendsto (fun n ↦ weightedEntropy (spread (w := 1) f n)) atTop (𝓝 (log 2)) := by
  simp only [weightedEntropy_spread]
  simpa using ((binEntropy_continuous.tendsto 0).comp tendsto_natInv).add_const (log 2)

/-- `p⁽ⁿ⁾` does not tend to `δ₀` in `τ_S`. -/
lemma not_tendsto_spread {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) (f : ℕ ↪ α) :
    ¬ Tendsto (spread (w := w) f) atTop (𝓝 (pointMass (f 0))) := fun h ↦ by
  have := ge_of_tendsto' (tendsto_iff.1 h).2 (le_weightedEntropy_spread hw f)
  rw [weightedEntropy_pointMass] at this
  exact (mul_pos hc (log_pos one_lt_two)).not_ge this

/-- `p⁽ⁿ⁾` tends to `δ₀` also for the mixing entropy. -/
lemma tendsto_mixingEntropy_spread [Countable α] [Nonempty α] {c : ℝ} (hc : 0 < c)
    (hw : ∀ i, c ≤ w i) (f : ℕ ↪ α) :
    Tendsto (fun n ↦ mixingEntropy (spread (w := w) f n) (pointMass (f 0))) atTop (𝓝 0) :=
  (tendsto_mixingEntropy_iff hc hw).2 (tendsto_mixingDistance_spread f)

/-! ### Theorem 18 (c) -/

omit [DecidableEq α]

variable [Countable α] [Nonempty α]

open MixingMetric

variable (w) in
/-- The topology `τ_D` of the mixing distance. -/
abbrev mixingTopology : TopologicalSpace (Distribution w) :=
  .induced toMixingMetric inferInstance

/-- Convergence in `τ_D` is convergence of the mixing distance. -/
lemma tendsto_mixingTopology_iff {ι : Type*} {l : Filter ι} {u : ι → Distribution w}
    {a : Distribution w} : Tendsto u l (@nhds _ (mixingTopology w) a) ↔
      Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_iff_dist_tendsto_zero]
  rfl

variable (w) in
/-- `τ_S` is finer than `τ_D`. -/
lemma le_mixingTopology :
    (inferInstance : TopologicalSpace (Distribution w)) ≤ mixingTopology w :=
  continuous_iff_le_induced.1 <| continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_dist_tendsto_zero.2 (tendsto_iff.1 tendsto_id).1

/-- With infinitely many outcomes, and weights bounded below by a positive number, the entropy is
not continuous for the mixing distance. -/
theorem not_continuous_weightedEntropy [Infinite α] {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    ¬ Continuous[mixingTopology w, _] weightedEntropy := by
  classical
  intro h
  have f := Infinite.natEmbedding α
  refine not_tendsto_spread hc hw f (tendsto_iff.2 ⟨tendsto_mixingDistance_spread f, ?_⟩)
  exact (@Continuous.tendsto _ _ (mixingTopology w) _ _ h (pointMass (f 0))).comp
    (tendsto_mixingTopology_iff.2 (tendsto_mixingDistance_spread f))

omit [Countable α] [Nonempty α] in
/-- With finitely many outcomes `D → 0` implies convergence in `τ_S`, for every weight: the entropy
is a finite sum of continuous functions of the probabilities. -/
lemma tendsto_of_tendsto_mixingDistance [Finite α] {ι : Type*} {l : Filter ι}
    {u : ι → Distribution w} {a : Distribution w}
    (h : Tendsto (fun n ↦ mixingDistance (u n) a) l (𝓝 0)) : Tendsto u l (𝓝 a) := by
  have := Fintype.ofFinite α
  refine tendsto_iff.2 ⟨h, ?_⟩
  simp only [weightedEntropy, tsum_fintype]
  refine tendsto_finsetSum _ fun i _ ↦ ((continuous_negMulLog.tendsto _).comp ?_).const_mul _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h)
  rw [mixingDistance_eq_tvDist]
  exact abs_sub_le_tvDist (u n) a i

/-- `τ_S` is strictly finer than `τ_D` if and only if there are infinitely many outcomes, if the
weights are bounded below by a positive number. -/
theorem lt_mixingTopology_iff {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i) :
    (inferInstance : TopologicalSpace (Distribution w)) < mixingTopology w ↔ Infinite α := by
  refine ⟨fun h ↦ not_finite_iff_infinite.1 fun _ ↦ h.not_ge ?_, fun _ ↦
    (le_mixingTopology w).lt_of_not_ge fun h ↦ not_continuous_weightedEntropy hc hw
      (continuous_le_dom h continuous_weightedEntropy)⟩
  exact le_iff_nhds _ _ |>.2 fun a ↦
    tendsto_of_tendsto_mixingDistance (tendsto_mixingTopology_iff.1 tendsto_id)

variable (α) in
/-- **Theorem 18 (c)** of the note, discrete classical case: with infinitely many outcomes the
topology `τ_S` of `D + |ΔS|` is strictly finer than the topology `τ_D` of the mixing distance. -/
theorem lt_mixingTopology [Infinite α] :
    (inferInstance : TopologicalSpace (Distribution (1 : α → Ioc (0 : ℝ) 1))) < mixingTopology 1 :=
  (lt_mixingTopology_iff one_pos fun _ ↦ le_rfl).2 ‹_›

end EnsembleSpace.DiscreteClassical
