/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance
public import EnsembleSpace.Quantum.Basic
public import ForPhyslib.QuantumMechanics.TraceDistance

/-!
# The mixing distance of the quantum space

Proposition 16 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case on a Hilbert space of any dimension: the mixing distance of two density operators of finite
entropy is the trace distance `D(ρ, τ) = ½ tr |ρ - τ|`, the infimum in its definition is attained,
and `D` is the largest difference `tr Πρ - tr Πτ` of the probabilities of "yes" in a projective
measurement `Π`.

If `ρ ⊕ₖ c = τ ⊕ₖ d`, then `ρ - τ = k (d - c)`, and `½ tr |d - c| ≤ 1`, so `k ≥ T`, the trace
distance. For `k = T > 0` the operators `c = (ρ - τ)⁻ / T` and `d = (ρ - τ)⁺ / T` hide the
difference. They have to be elements of the space, so their entropies have to be finite. The note
uses the monotonicity of the eigenvalues (Weyl) here. The formal proof uses the entropy of mixtures
instead (`ForPhyslib.QuantumMechanics.TraceDistance`).

## Main definitions

* `EnsembleSpace.Quantum.prob`: the probability `tr Aρ` of "yes".

## Main results

* `EnsembleSpace.Quantum.mixingDistance_eq_traceDistance`: `D(ρ, τ) = ½ tr |ρ - τ|`;
* `EnsembleSpace.Quantum.hides_mixingDistance`: the infimum is attained;
* `EnsembleSpace.Quantum.prob_sub_le_mixingDistance`: an effect `0 ≤ A ≤ 1` separates the
  probabilities by at most `D`;
* `EnsembleSpace.Quantum.isGreatest_prob_sub`: `D` is the largest difference over
  projective measurements.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set QuantumMechanics PhyslibAlpha.ProbabilisticTheory
open scoped ComplexOrder ENNReal

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Dilution of density operators: `ρ ⊕ₖ c = (1 + k)⁻¹ (ρ + k c)`. -/
lemma val_dilute {k : ℝ} (hk : 0 ≤ k) (ρ c : DensityOperator E) :
    (dilute k ρ c).1 = (1 + k)⁻¹ • (ρ.1 + k • c.1) := by
  have h1k : 1 + k ≠ 0 := by positivity
  rw [dilute, val_mix, coe_symm_eq, coe_toI_inv hk, smul_add, smul_smul]
  congr 2
  field_simp
  ring

/-- A dilution that hides the difference of `ρ` and `τ` is at least their trace distance. -/
lemma traceDistance_le_of_hides {k : ℝ} (hk : 0 ≤ k) {ρ τ : DensityOperator E}
    (h : Hides k ρ τ) : traceDistance ρ.1 τ.1 ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have h' := congrArg Subtype.val h
  rw [val_dilute hk, val_dilute hk] at h'
  have e : ρ.1 + k • c.1 = τ.1 + k • d.1 :=
    smul_right_injective _ (inv_ne_zero (by positivity : (1 + k) ≠ 0)) h'
  have e' : ρ.1 - τ.1 = (k : ℂ) • (d.1 - c.1) := by
    rw [Complex.coe_smul, smul_sub, sub_eq_sub_iff_add_eq_add, e, add_comm]
  rw [traceDistance, e', div_le_iff₀ two_pos, traceENorm_smul _
    (isTraceClass_sub d.isDensityOperator.isTraceClass c.isDensityOperator.isTraceClass)]
  have h2 : (traceENorm (d.1 - c.1)).toReal ≤ 2 := by
    have := (traceENorm_sub_le_add d.1 c.1)
    rw [d.isDensityOperator.traceENorm_eq_one, c.isDensityOperator.traceENorm_eq_one,
      one_add_one_eq_two] at this
    exact ENNReal.toReal_mono ENNReal.ofNat_ne_top this
  rw [ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left h2 hk

/-- The trace distance hides the difference: with `T = T(ρ, τ) > 0` and `A = ρ - τ`,
`ρ ⊕_T (A⁻ / T) = τ ⊕_T (A⁺ / T)`. -/
lemma hides_traceDistance (ρ τ : DensityOperator E) : Hides (traceDistance ρ.1 τ.1) ρ τ := by
  rcases (traceDistance_nonneg ρ.1 τ.1).eq_or_lt with hT | hT
  · have : ρ = τ := DensityOperator.ext
      ((traceDistance_eq_zero_iff ρ.isDensityOperator τ.isDensityOperator).1 hT.symm)
    rw [← hT, this]
    exact hides_zero_self τ
  have hT' : 0 < traceDistance τ.1 ρ.1 := traceDistance_comm ρ.1 τ.1 ▸ hT
  let c : DensityOperator E := ⟨_,
    isDensityOperator_inv_smul_posPart τ.isDensityOperator ρ.isDensityOperator hT',
    vonNeumannEntropy_inv_smul_posPart_ne_top τ.isDensityOperator ρ.isDensityOperator
      τ.vonNeumannEntropy_ne_top hT'⟩
  let d : DensityOperator E := ⟨_,
    isDensityOperator_inv_smul_posPart ρ.isDensityOperator τ.isDensityOperator hT,
    vonNeumannEntropy_inv_smul_posPart_ne_top ρ.isDensityOperator τ.isDensityOperator
      ρ.vonNeumannEntropy_ne_top hT⟩
  refine ⟨c, d, DensityOperator.ext ?_⟩
  rw [val_dilute hT.le, val_dilute hT.le]
  congr 1
  have hc : traceDistance ρ.1 τ.1 • c.1 = (ρ.1 - τ.1)⁻ := by
    simp only [c]
    rw [Complex.coe_smul, traceDistance_comm τ.1, smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
      ← CFC.posPart_neg, neg_sub]
  have hd : traceDistance ρ.1 τ.1 • d.1 = (ρ.1 - τ.1)⁺ := by
    simp only [d]
    rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  rw [hc, hd]
  exact add_negPart_eq_add_posPart ρ.isDensityOperator τ.isDensityOperator

/-- **Proposition 16**, quantum case: the mixing distance is the trace distance. -/
theorem mixingDistance_eq_traceDistance (ρ τ : DensityOperator E) :
    mixingDistance ρ τ = traceDistance ρ.1 τ.1 :=
  le_antisymm (mixingDistance_le_of_hides (traceDistance_nonneg _ _) (hides_traceDistance ρ τ))
    (le_csInf (nonempty_hides ρ τ) fun _ hk ↦ traceDistance_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (ρ τ : DensityOperator E) : Hides (mixingDistance ρ τ) ρ τ := by
  rw [mixingDistance_eq_traceDistance]
  exact hides_traceDistance ρ τ

/-- The probability `tr Aρ` of "yes" for the effect `A` in the state `ρ`. -/
def prob (A : E →L[ℂ] E) (ρ : DensityOperator E) : ℝ :=
  (trace (A * ρ.1) (isTraceClass_mul_left A ρ.isDensityOperator.isTraceClass)).re

/-- For an effect `0 ≤ A ≤ 1`, the probabilities `tr Aρ` and `tr Aτ` of "yes" differ by at most the
mixing distance. -/
lemma prob_sub_le_mixingDistance (ρ τ : DensityOperator E) {A : E →L[ℂ] E} (hA : 0 ≤ A)
    (hA1 : A ≤ 1) : prob A ρ - prob A τ ≤ mixingDistance ρ τ := by
  rw [mixingDistance_eq_traceDistance]
  exact re_trace_mul_sub_le_traceDistance ρ.isDensityOperator τ.isDensityOperator hA hA1

/-- **Proposition 16**, last statement: `D(ρ, τ)` is the largest difference of the probabilities
of "yes" that `ρ` and `τ` give in a projective measurement `Π = Π† = Π²`. -/
theorem isGreatest_prob_sub (ρ τ : DensityOperator E) :
    IsGreatest ((fun P : E →L[ℂ] E ↦ prob P ρ - prob P τ) '' {P | IsStarProjection P})
      (mixingDistance ρ τ) := by
  rw [mixingDistance_eq_traceDistance]
  exact isGreatest_re_trace_mul_sub ρ.isDensityOperator τ.isDensityOperator

end EnsembleSpace.Quantum
