/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Completion
import EnsembleSpace.DiscreteClassical.MixingDistance
public import EnsembleSpace.DiscreteClassical.MixtureComplete
import ForMathlib.Analysis.PSeriesLog

/-!
# Completeness for the mixing distance is too strong

Example 10 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`). In the discrete
classical space the partial mixtures of `∑ᵢ pᵢ δᵢ` with `pᵢ = c / (i log² i)`, `i ≥ 2`, are a Cauchy
sequence for the mixing distance `D`, as for every infinite mixture. Their only possible limit is the
distribution `p` itself, and its entropy is infinite. So the sequence has no limit in the ensemble
space, and the space is not complete for `D`: its completion contains infinite mixtures of infinite
entropy.

Two facts are behind this. A mixture converges for `D` to an ensemble of the space exactly when it
converges in `τ_S`, because both limits have the probabilities `∑ⱼ pⱼ eⱼ(i)`. And `∑ⱼ pⱼ δⱼ`
converges exactly when the entropy of its coefficients is finite.

For `log² i ≥ c` we have `pᵢ ≤ 1/i`, so `-pᵢ log pᵢ ≥ pᵢ log i = c / (i log i)`, the terms of a
divergent series.

In Lean the weights are numbered from `0`, with `c / ((i + 2) log² (i + 2))` in place `i`, and the
outcomes `δᵢ` are any distinct outcomes `f 0, f 1, …` of a space with infinitely many outcomes.

## Main definitions

* `EnsembleSpace.Weights.logSq`: the weights `c / (i log² i)`, `i ≥ 2`.

## Main results

* `EnsembleSpace.DiscreteClassical.tendsto_mixingDistance_partialMix_iff`: an infinite mixture
  converges to `m` for `D` if and only if it does in `τ_S`;
* `EnsembleSpace.DiscreteClassical.exists_hasMixture_pointMass_iff`: `∑ⱼ pⱼ δⱼ` converges if and only
  if the entropy of `p` is finite;
* `EnsembleSpace.Weights.not_summable_negMulLog_logSq`: the weights `logSq` have infinite entropy;
* `EnsembleSpace.DiscreteClassical.not_exists_tendsto_mixingDistance_logSq`: Example 10;
* `EnsembleSpace.DiscreteClassical.hatMixture_logSq_notMem_range`: the limit in the completion is not
  an ensemble of the space;
* `EnsembleSpace.DiscreteClassical.not_completeSpace`: with infinitely many outcomes the discrete
  classical space is not complete for the mixing distance.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology

namespace EnsembleSpace

/-! ### Weights of infinite entropy -/

namespace Weights

/-- The terms `1 / ((i + 2) log² (i + 2))`. -/
lemma summable_logSq : Summable fun i : ℕ ↦ (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ) ^ 2)⁻¹ :=
  (summable_nat_add_iff 2).2 (summable_nat_mul_log_pow_inv.2 one_lt_two)

lemma logSq_pos (i : ℕ) : 0 < (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ) ^ 2)⁻¹ := by
  have : 0 < log (i + 2 : ℕ) := log_pos (by norm_cast; omega)
  positivity

/-- The sum of the terms `1 / (i log² i)`, `i ≥ 2`. -/
def logSqSum : ℝ := ∑' i : ℕ, (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ) ^ 2)⁻¹

lemma logSqSum_pos : 0 < logSqSum :=
  summable_logSq.tsum_pos (fun i ↦ (logSq_pos i).le) 0 (logSq_pos 0)

/-- The weights `c / (i log² i)` for `i ≥ 2`, where `c` makes their sum one. -/
def logSq : Weights where
  toFun i := logSqSum⁻¹ * (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ) ^ 2)⁻¹
  pos i := mul_pos (inv_pos.2 logSqSum_pos) (logSq_pos i)
  hasSum := by
    have := summable_logSq.hasSum.mul_left logSqSum⁻¹
    rwa [← logSqSum, inv_mul_cancel₀ logSqSum_pos.ne'] at this

lemma logSq_apply (i : ℕ) :
    logSq i = logSqSum⁻¹ * (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ) ^ 2)⁻¹ := rfl

/-- The weights `c / (i log² i)` have infinite Shannon entropy. -/
theorem not_summable_negMulLog_logSq : ¬ Summable fun i ↦ negMulLog (logSq i) := by
  intro h
  -- eventually `c / (i log i) ≤ η(pᵢ)`
  refine not_summable_nat_mul_log_inv ((summable_nat_add_iff 2).1 ?_)
  rw [← summable_mul_left_iff (inv_ne_zero logSqSum_pos.ne')]
  refine summable_of_isBigO_nat h (.of_bound 1 ?_)
  have hl : Tendsto (fun i : ℕ ↦ log (i + 2 : ℕ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  filter_upwards [hl.eventually_ge_atTop logSqSum⁻¹] with i hi
  have hn : (0 : ℝ) < (i + 2 : ℕ) := by positivity
  have hlog : 0 < log (i + 2 : ℕ) := log_pos (by norm_cast; omega)
  have hp := logSq.pos i
  have hle : logSq i ≤ ((i + 2 : ℕ) : ℝ)⁻¹ := by
    rw [logSq_apply, mul_inv, mul_left_comm]
    refine mul_le_of_le_one_right (inv_nonneg.2 hn.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hi
  have hlog' : log (i + 2 : ℕ) ≤ -log (logSq i) := by
    rw [le_neg, ← log_inv]
    exact log_le_log hp hle
  have key : logSqSum⁻¹ * (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ))⁻¹ ≤ negMulLog (logSq i) := by
    calc _ = logSq i * log (i + 2 : ℕ) := by
          rw [logSq_apply]
          field_simp
      _ ≤ logSq i * -log (logSq i) := mul_le_mul_of_nonneg_left hlog' hp.le
      _ = negMulLog (logSq i) := by rw [negMulLog]; ring
  have h₀ : 0 ≤ logSqSum⁻¹ * (((i + 2 : ℕ) : ℝ) * log (i + 2 : ℕ))⁻¹ :=
    mul_nonneg (inv_nonneg.2 logSqSum_pos.le) (by positivity)
  rw [one_mul, norm_of_nonneg h₀, norm_of_nonneg (h₀.trans key)]
  exact key

end Weights

namespace DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-! ### Limits of infinite mixtures for the mixing distance -/

/-- An infinite mixture converges to `m` for the mixing distance if and only if it converges to `m`
in `τ_S`. -/
theorem tendsto_mixingDistance_partialMix_iff (p : Weights) (e : ℕ → Distribution w)
    {m : Distribution w} :
    Tendsto (fun n ↦ mixingDistance (p.partialMix e n) m) atTop (𝓝 0) ↔ p.HasMixture e m := by
  refine ⟨fun h ↦ hasMixture_iff.2 fun i ↦ ?_, fun h ↦ (tendsto_iff.1 h).1⟩
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (tendsto_partialMix_apply p e i)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h
  rw [mixingDistance_eq_tvDist]
  exact abs_sub_le_tvDist _ m i

section PointMass

variable [DecidableEq α] (p : Weights) (f : ℕ ↪ α)

/-- In the mixture `∑ⱼ pⱼ δ_{f j}` the outcome `f j` has the probability `pⱼ`. -/
lemma mixProb_pointMass (j : ℕ) : mixProb p (fun j ↦ pointMass (w := w) (f j)) (f j) = p j := by
  rw [mixProb, tsum_eq_single j fun k hk ↦ by simp [pointMass_apply, hk.symm]]
  simp [pointMass_apply]

lemma mixProb_pointMass_of_notMem {i : α} (hi : i ∉ range f) :
    mixProb p (fun j ↦ pointMass (w := w) (f j)) i = 0 := by
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  rw [pointMass_apply, ite_eq_right fun h ↦ hi ⟨j, h.symm⟩, mul_zero]

/-- The mixture `∑ⱼ pⱼ δ_{f j}` of distinct outcomes converges if and only if the entropy of its
coefficients is finite. -/
theorem exists_hasMixture_pointMass_iff :
    (∃ m, p.HasMixture (fun j ↦ pointMass (w := w) (f j)) m) ↔
      Summable fun j ↦ (w (f j) : ℝ) * negMulLog (p j) := by
  rw [exists_hasMixture_iff_summable, ← f.injective.summable_iff fun i hi ↦ by
    rw [mixProb_pointMass_of_notMem p f hi, negMulLog_zero, mul_zero]]
  simp only [Function.comp_def, mixProb_pointMass]

end PointMass

/-! ### Example 10 -/

section Example

variable [DecidableEq α] (f : ℕ ↪ α)

/-- **Example 10** of the note: for `pᵢ = c / (i log² i)` the partial mixtures of `∑ᵢ pᵢ δᵢ`, which
are a Cauchy sequence for the mixing distance (`EnsembleSpace.Weights.cauchySeq_partialMix`), have no
limit for it in the discrete classical space. -/
theorem not_exists_tendsto_mixingDistance_logSq :
    ¬ ∃ m : Distribution (1 : α → Ioc (0 : ℝ) 1), Tendsto
      (fun n ↦ mixingDistance (Weights.logSq.partialMix (fun j ↦ pointMass (f j)) n) m)
        atTop (𝓝 0) := by
  simp only [tendsto_mixingDistance_partialMix_iff, exists_hasMixture_pointMass_iff]
  simpa using Weights.not_summable_negMulLog_logSq

variable [Countable α] [Nonempty α]

/-- The entropies of the partial mixtures of Example 10 are not bounded. -/
lemma not_bddAbove_weightedEntropy_logSq :
    ¬ BddAbove (range fun n ↦ weightedEntropy (Weights.logSq.partialMix
      (fun j ↦ pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) (f j)) n)) := by
  rw [← exists_hasMixture_iff, exists_hasMixture_pointMass_iff]
  simpa using Weights.not_summable_negMulLog_logSq

/-- The limit of the partial mixtures of Example 10 in the completion for the mixing distance is not
an ensemble of the discrete classical space. -/
theorem hatMixture_logSq_notMem_range :
    Weights.logSq.hatMixture (fun j ↦ pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) (f j)) ∉
      range toCompletion := by
  rintro ⟨m, hm⟩
  refine not_exists_tendsto_mixingDistance_logSq f ⟨m, ?_⟩
  have := Weights.logSq.tendsto_hatMixture fun j ↦ pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) (f j)
  rw [← hm, tendsto_iff_dist_tendsto_zero] at this
  simpa only [dist_toCompletion] using this

end Example

variable (α) in
/-- With infinitely many outcomes the discrete classical space is not complete for the mixing
distance, although it is mixture complete (`EnsembleSpace.DiscreteClassical.mixtureComplete`). -/
theorem not_completeSpace [Countable α] [Nonempty α] [Infinite α] :
    ¬ CompleteSpace (MixingMetric (Distribution (1 : α → Ioc (0 : ℝ) 1))) := by
  classical
  intro _
  have f := Infinite.natEmbedding α
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (Weights.logSq.cauchySeq_partialMix
    fun j ↦ pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) (f j))
  exact not_exists_tendsto_mixingDistance_logSq f
    ⟨MixingMetric.toMixingMetric.symm m, tendsto_iff_dist_tendsto_zero.1 hm⟩

end DiscreteClassical

end EnsembleSpace
