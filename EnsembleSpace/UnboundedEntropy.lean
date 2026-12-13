/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistanceEntropy

/-!
# An unbounded entropy is not continuous for the mixing distance

If the entropy of an ensemble space takes arbitrarily large positive or negative values, it is not
continuous for the mixing distance `D`, at any ensemble `a`. The reason is the one of the book's
example: an admixture of small weight `q` can carry the entropy `q S(b) = ±1`. Choose `bₙ` with
`|S(bₙ)| ≥ n + 1` and `qₙ = 1 / |S(bₙ)|`. Then `uₙ = qₙ bₙ + (1 - qₙ) a` satisfies
`D(uₙ, a) ≤ qₙ → 0`, but by the bounds on the entropy of a mixture `S(uₙ) - S(a)` differs from
`qₙ S(bₙ) = ±1` by at most `I(qₙ) + qₙ |S(a)| → 0`.

This is the general form of Theorem 18 (c) of the note on ensemble space completeness
(`book-problems/ES4/ES4.tex`): the topology of an ensemble space with unbounded entropy is never the
topology of `D`.

## Main results

* `EnsembleSpace.exists_tendsto_mixingDistance_not_tendsto_entropy`
-/

public section

open Convexity Filter Real Topology unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- If the entropy is unbounded, then every ensemble `a` is the limit for the mixing distance of
ensembles whose entropies do not tend to `S(a)`. -/
theorem exists_tendsto_mixingDistance_not_tendsto_entropy
    (h : ∀ C : ℝ, ∃ x : X, C ≤ |entropy x|) (a : X) :
    ∃ u : ℕ → X, Tendsto (fun n ↦ mixingDistance (u n) a) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ entropy (u n)) atTop (𝓝 (entropy a)) := by
  choose b hb using fun n : ℕ ↦ h ((n : ℝ) + 1)
  have hb₀ (n : ℕ) : 0 < |entropy (b n)| := (by positivity : (0 : ℝ) < n + 1).trans_le (hb n)
  set q : ℕ → I := fun n ↦ ⟨|entropy (b n)|⁻¹, (inv_pos.2 (hb₀ n)).le,
    inv_le_one_of_one_le₀ ((by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1).trans (hb n))⟩
  have hqc (n : ℕ) : (q n : ℝ) = |entropy (b n)|⁻¹ := rfl
  have hq : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (q n).2.1) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [hqc, one_div]
    exact inv_anti₀ (by positivity) (hb n)
  refine ⟨fun n ↦ mix (q n) (b n) a, ?_, fun hS ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ ?_) hq
    dsimp only
    rw [mixingDistance_comm, mix_symm]
    simpa using mixingDistance_mix_self_le (σ (q n)) a (b n)
  -- `1 = |qₙ S(bₙ)| ≤ |S(uₙ) - S(a)| + I(qₙ) + qₙ |S(a)| → 0`
  have hlim : Tendsto (fun n ↦ |entropy (mix (q n) (b n) a) - entropy a| + binEntropy (q n) +
      q n * |entropy a|) atTop (𝓝 0) := by
    simpa using ((hS.sub_const (entropy a)).abs.add
      ((binEntropy_continuous.tendsto 0).comp hq)).add (hq.mul_const |entropy a|)
  refine absurd (ge_of_tendsto' hlim fun n ↦ ?_) one_pos.not_ge
  have h₁ : |(q n : ℝ) * entropy (b n)| = 1 := by
    rw [abs_mul, abs_of_nonneg (q n).2.1, hqc, inv_mul_cancel₀ (hb₀ n).ne']
  have h₂ := entropy_mix_ge (q n) (b n) a
  have h₃ := entropy_mix_le (q n) (b n) a
  have h₄ : |(q n : ℝ) * entropy a| = q n * |entropy a| := by rw [abs_mul, abs_of_nonneg (q n).2.1]
  have h₅ := binEntropy_nonneg (q n).2.1 (q n).2.2
  rw [coe_symm_eq] at h₂ h₃
  have h₆ := abs_le.1 (le_refl |entropy (mix (q n) (b n) a) - entropy a|)
  have h₇ := abs_le.1 h₄.le
  rw [← h₁]
  exact abs_le.2 ⟨by linarith [h₆.1, h₆.2, h₇.1, h₇.2], by linarith [h₆.1, h₆.2, h₇.1, h₇.2]⟩

end EnsembleSpace
