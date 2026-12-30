/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QuantumEnsembles.SchwartzSpace.Basic

/-!
# The entropy of Schwartz ensembles

On the Schwartz ensembles (`SchwartzEnsembles.IsSchwartzDensity`) the von Neumann entropy is finite,
and it is continuous: convergence in the topology of the Schwartz operators of Keyl, Kiukas and
Werner implies convergence in the trace norm and of the first moment `M₁(ρ) = tr ρN`, and then the
entropy converges by Wehrl's theorem (`QuantumMechanics.tendsto_vonNeumannEntropy`), since
`tr e^{-βN} < ∞` for every `β > 0`.

These results are Theorem 4.2 (2), (4) of `briefs/QuantumVectorSpaces/further-results.tex`, there
for one dimension. They give the finiteness in Proposition 7 of the note "Ensembles for Schwartz
spaces" (`book-problems/QM3/QM3.tex`). Its bound by the entropy of the thermal ensemble is in
`QuantumEnsembles.SchwartzSpace.Thermal`.

## Main results

* `IsSchwartzDensity.vonNeumannEntropy_ne_top`: the entropy is finite on Schwartz ensembles;
* `tendsto_vonNeumannEntropy_of_tendsto_countMoment`: if `‖ρₘ - σ‖₁ → 0` and
  `tr ρₘN → tr σN < ∞`, then `S(ρₘ) → S(σ)`.

## References

* M. Keyl, J. Kiukas, R. F. Werner, Schwartz operators, Rev. Math. Phys. 28 (2016) 1630001,
  arXiv:1503.04086, Sec. 3.2: the seminorms `‖Q^α P^β T P^β' Q^α'‖₁` induce the topology of
  Schwartz operators.
* A. Wehrl, General properties of entropy, Rev. Mod. Phys. 50 (1978) 221–260, Sec. II.D.
-/

open MeasureTheory Filter Topology Real QuantumMechanics SchwartzMap
open scoped ENNReal NNReal

public section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `tr e^{-βN} < ∞` for every `β > 0`. -/
lemma summable_exp_neg_mul_oscillatorEigenvalue {β : ℝ} (hβ : 0 < β) :
    Summable fun α : ι → ℕ => exp (-(β * oscillatorEigenvalue ι α ^ 1)) := by
  set D := 2 * Fintype.card ι
  refine summable_of_eigenvalue_pow_mul_le (fun α => (exp_pos _).le) (C := D.factorial / β ^ D)
    fun α => ?_
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  have h1 := pow_div_factorial_le_exp (β * oscillatorEigenvalue ι α) (by positivity) D
  rw [pow_one, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  linarith

/-- **The entropy is finite on Schwartz ensembles.** -/
theorem IsSchwartzDensity.vonNeumannEntropy_ne_top {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsSchwartzDensity ρ) : vonNeumannEntropy ρ ≠ ⊤ :=
  QuantumMechanics.vonNeumannEntropy_ne_top hρ.1
    (fun α => pow_nonneg (oscillatorEigenvalue_nonneg α) 1) zero_le_one
    (summable_exp_neg_mul_oscillatorEigenvalue one_pos) (hρ.2 1)

/-- **The entropy is continuous on the Schwartz ensembles.** If density operators `ρₘ` converge to
`σ` in the trace norm and `tr ρₘN → tr σN < ∞`, then `S(ρₘ) → S(σ)`. Convergence of Schwartz
ensembles in the topology of Keyl, Kiukas and Werner gives both hypotheses. -/
theorem tendsto_vonNeumannEntropy_of_tendsto_countMoment {α : Type*} {l : Filter α}
    {ρ : α → L2 ι →L[ℂ] L2 ι} {σ : L2 ι →L[ℂ] L2 ι} (hρ : ∀ a, IsDensityOperator (ρ a))
    (hσ : IsDensityOperator σ) (h : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hE : Tendsto (fun a => countMoment 1 (ρ a)) l (𝓝 (countMoment 1 σ)))
    (hσE : countMoment 1 σ ≠ ⊤) :
    Tendsto (fun a => vonNeumannEntropy (ρ a)) l (𝓝 (vonNeumannEntropy σ)) := by
  set h₀ : ℝ≥0 := (countMoment 1 σ).toNNReal + 1
  have hlt : countMoment 1 σ < h₀ := by
    rw [← ENNReal.coe_toNNReal hσE, ENNReal.coe_lt_coe]
    exact lt_add_one _
  have hev : ∀ᶠ a in l, countMoment 1 (ρ a) ≤ h₀ :=
    (hE.eventually (gt_mem_nhds hlt)).mono fun a ha => ha.le
  exact tendsto_vonNeumannEntropy (fun α => pow_nonneg (oscillatorEigenvalue_nonneg α) 1)
    (fun β hβ => summable_exp_neg_mul_oscillatorEigenvalue hβ) hρ hσ h hev

end SchwartzEnsembles
