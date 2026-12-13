/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.FiniteMean
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EnsembleSpace.ContinuousClassical.FiniteMeanComplete
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Ensembles of finite entropy and finite mean energy of harmonic oscillators

An example for `EnsembleSpace.ContinuousClassical.FiniteMeanComplete`: the phase space `ℝⁿ × ℝⁿ` of
`n ≥ 1` degrees of freedom with the Liouville measure, and the energy `E(q, p) = ∑ᵢ (qᵢ² + pᵢ²) / 2`
of `n` harmonic oscillators, in units in which the masses and the frequencies are `1`. The densities of
finite entropy and finite mean energy form an ensemble space. The partition function `∫ e^(-E) dq dp`
is finite. So an infinite mixture converges if and only if the entropies of its partial mixtures are
bounded below and their mean energies are bounded. Bounded entropies alone do not suffice: the space is
not mixture complete in the sense of Definition 14 of the note `book-problems/ES4/ES4.tex`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.oscillatorEnergy n`: the energy of `n` harmonic oscillators.

## Main results

* `EnsembleSpace.ContinuousClassical.mixtureCompleteFor_oscillatorEnergy`;
* `EnsembleSpace.ContinuousClassical.not_mixtureComplete_oscillatorEnergy`.
-/

@[expose] public noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace EnsembleSpace.ContinuousClassical

/-- The energy `∑ᵢ (qᵢ² + pᵢ²) / 2` of `n` harmonic oscillators of unit mass and frequency. -/
def oscillatorEnergy (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0 :=
  ⟨∑ i, (x.1 i ^ 2 + x.2 i ^ 2) / 2, Finset.sum_nonneg fun _ _ ↦ by positivity⟩

lemma coe_oscillatorEnergy (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (oscillatorEnergy n x : ℝ) = ∑ i, (x.1 i ^ 2 + x.2 i ^ 2) / 2 := rfl

instance (n : ℕ) : Fact (Measurable (oscillatorEnergy n)) :=
  ⟨Measurable.subtype_mk (by fun_prop)⟩

/-- The partition function of the oscillators is finite, at the inverse temperature `1`. -/
lemma integrable_exp_neg_oscillatorEnergy (n : ℕ) :
    Integrable (fun x ↦ exp (-(1 * oscillatorEnergy n x)))
      (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) := by
  have h₁ : Integrable (fun y : Fin n → ℝ ↦ ∏ i, exp (-(1 / 2) * y i ^ 2)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)
  refine (h₁.mul_prod h₁).congr (.of_forall fun x ↦ ?_)
  simp only [← exp_sum, ← exp_add, coe_oscillatorEnergy, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact congrArg exp (Finset.sum_congr rfl fun i _ ↦ by ring)

-- the instance of `EnsembleSpace` for `ℝⁿ × ℝⁿ` is larger than the default limit
set_option synthInstance.maxSize 1000 in
/-- For harmonic oscillators, an infinite mixture converges if the entropies and the mean energies of
its partial mixtures are bounded. -/
theorem mixtureCompleteFor_oscillatorEnergy (n : ℕ) [NeZero n] :
    MixtureCompleteFor (FiniteMean.mean (μ := (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))))
      (N := oscillatorEnergy n)) :=
  FiniteMean.mixtureCompleteFor_mean (integrable_exp_neg_oscillatorEnergy n)

set_option synthInstance.maxSize 1000 in
/-- Bounded entropies alone do not suffice. -/
theorem not_mixtureComplete_oscillatorEnergy (n : ℕ) [NeZero n] :
    ¬ MixtureComplete
      (FiniteMean (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (oscillatorEnergy n)) := by
  have : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : NoAtoms (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) :=
    ⟨fun s ↦ Measure.not_isAtom_of_nullSingletonClass s⟩
  exact FiniteMean.not_mixtureComplete_of_measure_eq_top (measure_univ_of_isAddLeftInvariant _)

end EnsembleSpace.ContinuousClassical
