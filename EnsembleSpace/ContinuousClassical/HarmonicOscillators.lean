/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.FiniteMean
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import EnsembleSpace.ContinuousClassical.BoundedEnergy
import EnsembleSpace.ContinuousClassical.FiniteMeanComplete
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Ensembles of finite entropy and finite mean energy of harmonic oscillators

An example for `EnsembleSpace.ContinuousClassical.FiniteMeanComplete`: the phase space `ℝⁿ × ℝⁿ` of
`n ≥ 1` degrees of freedom with the Liouville measure, and the energy `E(q, p) = ∑ᵢ (qᵢ² + pᵢ²) / 2`
of `n` harmonic oscillators, in units in which the masses and the frequencies are `1`. The densities
of finite entropy and finite mean energy form an ensemble space. The partition function
`∫ e^(-β E) dq dp` is finite at every temperature. So an infinite mixture converges if and only if
the entropies of its partial mixtures are bounded below and their mean energies are bounded. Bounded
entropies alone do not suffice: the space is not mixture complete in the sense of Definition 14 of
the note `book-problems/ES4/ES4.tex`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.oscillatorEnergy n`: the energy of `n` harmonic oscillators.

## Main results

* `EnsembleSpace.ContinuousClassical.mixtureCompleteFor_oscillatorEnergy`;
* `EnsembleSpace.ContinuousClassical.not_mixtureComplete_oscillatorEnergy`;
* `EnsembleSpace.ContinuousClassical.exists_tendsto_oscillatorEnergy`: at bounded energy the entropy
  is still not continuous for the mixing distance.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace EnsembleSpace.ContinuousClassical

/-- The energy `∑ᵢ (qᵢ² + pᵢ²) / 2` of `n` harmonic oscillators of unit mass and frequency. -/
def oscillatorEnergy (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0 :=
  ⟨∑ i, (x.1 i ^ 2 + x.2 i ^ 2) / 2, Finset.sum_nonneg fun _ _ ↦ by positivity⟩

lemma coe_oscillatorEnergy (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (oscillatorEnergy n x : ℝ) = ∑ i, (x.1 i ^ 2 + x.2 i ^ 2) / 2 := rfl

instance (n : ℕ) : Fact (Measurable (oscillatorEnergy n)) := by
  have h : oscillatorEnergy n = fun x => Real.toNNReal (∑ i, (x.1 i ^ 2 + x.2 i ^ 2) / 2) :=
    funext fun x => NNReal.eq (by
      rw [coe_oscillatorEnergy, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => by positivity)])
  exact ⟨h ▸ Measurable.real_toNNReal (by fun_prop)⟩

/-- The partition function of the oscillators is finite at every temperature. -/
lemma integrable_exp_neg_oscillatorEnergy (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ exp (-(β * oscillatorEnergy n x)))
      (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) := by
  have h₁ : Integrable (fun y : Fin n → ℝ ↦ ∏ i, exp (-(β / 2) * y i ^ 2)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (half_pos hβ)
  refine (h₁.mul_prod h₁).congr (.of_forall fun x ↦ ?_)
  simp only [← exp_sum, ← exp_add, coe_oscillatorEnergy]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact congrArg exp (Finset.sum_congr rfl fun i _ ↦ by ring)

-- the instances for `ℝⁿ × ℝⁿ` are larger than the default limit
set_option synthInstance.maxSize 1000 in
/-- The Liouville measure has no atoms. -/
lemma noAtoms_volume_phaseSpace (n : ℕ) [NeZero n] :
    NoAtoms (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) := by
  have : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact ⟨fun s ↦ Measure.not_isAtom_of_nullSingletonClass s⟩

set_option synthInstance.maxSize 1000 in
/-- For harmonic oscillators, an infinite mixture converges if the entropies and the mean energies
of its partial mixtures are bounded. -/
theorem mixtureCompleteFor_oscillatorEnergy (n : ℕ) [NeZero n] :
    MixtureCompleteFor (FiniteMean.mean (μ := (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))))
      (N := oscillatorEnergy n)) :=
  FiniteMean.mixtureCompleteFor_mean (integrable_exp_neg_oscillatorEnergy n one_pos)

set_option synthInstance.maxSize 1000 in
/-- Bounded entropies alone do not suffice. -/
theorem not_mixtureComplete_oscillatorEnergy (n : ℕ) [NeZero n] :
    ¬ MixtureComplete
      (FiniteMean (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (oscillatorEnergy n)) := by
  have : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have := noAtoms_volume_phaseSpace n
  exact FiniteMean.not_mixtureComplete_of_measure_eq_top (measure_univ_of_isAddLeftInvariant _)

/-- The partition function is finite at every temperature, but a bound on the mean energy does not
make the entropy continuous for the mixing distance. Every density is a limit for `D` of densities
whose mean energies converge to its own, but whose entropies converge to one bit less. -/
theorem exists_tendsto_oscillatorEnergy (n : ℕ) [NeZero n]
    (a : FiniteMean (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (oscillatorEnergy n)) :
    ∃ u : ℕ → FiniteMean (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (oscillatorEnergy n),
      Tendsto (fun k ↦ mixingDistance (u k).dens a.dens) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (u k).mean) atTop (𝓝 a.mean) ∧
      Tendsto (fun k ↦ diffEntropy (u k).dens) atTop (𝓝 (diffEntropy a.dens - log 2)) :=
  have := noAtoms_volume_phaseSpace n
  a.exists_tendsto_diffEntropy_sub_log_two

end EnsembleSpace.ContinuousClassical
