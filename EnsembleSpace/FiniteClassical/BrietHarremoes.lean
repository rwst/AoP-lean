/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy
public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
import EnsembleSpace.FiniteClassical.MixingDistance
import ForMathlib.InformationTheory.JensenShannon

/-!
# The Briët–Harremoës bounds for finitely many outcomes

Proposition 17 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
distributions on a finite set with the Shannon entropy. In nats,

`D² / 2 ≤ log 2 - I((1 + D) / 2) ≤ MS ≤ D log 2`.

These are the inequalities between the Jensen–Shannon divergence and the total variation distance
from `ForMathlib.InformationTheory.JensenShannon`. The sharpness of the bounds and their
consequences are in `EnsembleSpace.DiscreteClassical.BrietHarremoes`, for countably many outcomes.

## Main results

* `EnsembleSpace.FiniteClassical.mixingEntropy_eq_sum`: `MS` as a sum over the outcomes;
* `EnsembleSpace.FiniteClassical.mixingEntropy_le`: `MS ≤ D log 2`;
* `EnsembleSpace.FiniteClassical.le_mixingEntropy`: `log 2 - I((1 + D) / 2) ≤ MS`;
* `EnsembleSpace.FiniteClassical.sq_div_two_le_mixingEntropy`: `D² / 2 ≤ MS`.
-/

public section

open Convexity Real

namespace EnsembleSpace.FiniteClassical

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The mixing entropy is the sum of the midpoint gaps of `η(x) = -x log x`. -/
lemma mixingEntropy_eq_sum (a b : StdSimplex ℝ α) :
    mixingEntropy a b = ∑ i, negMulLogGap (a.weights i) (b.weights i) := by
  simp only [mixingEntropy, entropy_eq_shannon, shannon, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weights_mix_apply, coe_half, coe_symm_half, negMulLogGap,
    show (a.weights i + b.weights i) / 2 = 2⁻¹ * a.weights i + 2⁻¹ * b.weights i by ring]
  ring

/-- **Proposition 17**, upper bound: `MS ≤ D log 2`. -/
theorem mixingEntropy_le (a b : StdSimplex ℝ α) :
    mixingEntropy a b ≤ mixingDistance a b * log 2 := by
  rw [mixingEntropy_eq_sum, mixingDistance_eq_tvDist, tvDist,
    ← tsum_fintype (L := .unconditional α), ← tsum_fintype (L := .unconditional α)]
  exact tsum_negMulLogGap_le (.of_finite) (.of_finite) a.weights_nonneg b.weights_nonneg

/-- **Proposition 17** (Briët–Harremoës), lower bound: `log 2 - I((1 + D) / 2) ≤ MS`. -/
theorem le_mixingEntropy (a b : StdSimplex ℝ α) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  have h (d : StdSimplex ℝ α) : HasSum (fun i ↦ d.weights i) 1 := by
    simpa using hasSum_fintype fun i ↦ d.weights i
  rw [mixingEntropy_eq_sum, mixingDistance_eq_tvDist, tvDist,
    ← tsum_fintype (L := .unconditional α), ← tsum_fintype (L := .unconditional α)]
  exact le_tsum_negMulLogGap (h a) (h b) a.weights_nonneg b.weights_nonneg

/-- **Proposition 17**, the quadratic lower bound: `D² / 2 ≤ MS`. -/
theorem sq_div_two_le_mixingEntropy (a b : StdSimplex ℝ α) :
    mixingDistance a b ^ 2 / 2 ≤ mixingEntropy a b :=
  (sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg a b], mixingDistance_le_one a b⟩).trans
    (le_mixingEntropy a b)

end EnsembleSpace.FiniteClassical
