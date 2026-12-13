/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.Decomposition
public import SchwartzEnsembles.QuantumVectorSpace.Completion

/-!
# The Schwartz space as a quantum vector space

The Schwartz space `𝓢(ℝᵈ)` with the positions, the momenta and the identity as defining observables
is a quantum vector space with Hilbert completion `L²(ℝᵈ)`. The ensembles over it in the general
sense of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`) are the
*Schwartz ensembles* of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`): the
density operators with finite moments of the count operator.

## Main results

* `isStateSpace_schwartz`: `𝓢(ℝᵈ) → L²(ℝᵈ)` is a quantum vector space in its completion;
* `isEnsemble_schwartz_iff`: the two notions of ensemble agree, for `d ≥ 1`.
-/

open MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces SchwartzEnsembles
open scoped InnerProductSpace ENNReal SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable (n : ℕ)

/-- The inclusion of the Schwartz space into `L²(ℝⁿ)`. -/
abbrev schwartzInclusion : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] L2 (Fin n) :=
  (toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).toLinearMap

/-- The Schwartz space, with the positions, the momenta and the identity, is a quantum vector space
with Hilbert completion `L²(ℝⁿ)`. -/
theorem isStateSpace_schwartz {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsStateSpace (schwartzInclusion n) (obsN n ħ) :=
  .of_isQuantumVectorSpace (isQuantumVectorSpace_schwartzN n hħ)
    (SchwartzMap.denseRange_toLpCLM (by norm_num)) fun _ _ => rfl

/-- **The ensembles over the Schwartz space are the Schwartz ensembles**, for `n ≥ 1`. -/
theorem isEnsemble_schwartz_iff [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) {ρ : L2 (Fin n) →L[ℂ] L2 (Fin n)} :
    IsEnsemble (schwartzInclusion n) (obsN n ħ) ρ ↔ IsSchwartzDensity ρ := by
  have h := isStateSpace_schwartz n hħ
  constructor
  · exact fun hE => (isSchwartzDensity_iff_forall_exists_toLp hE.1).2 (hE.exists_apply_eq h)
  intro hρ
  refine ⟨hρ.1, fun A hA => ?_⟩
  obtain ⟨κ, _, p, ψ, -, hp, -, hdec⟩ := hρ.1.exists_spectral_decomposition
  obtain ⟨f, hf, -⟩ := (isSchwartzDensity_iff_summable_inner hρ.1 hp hdec).1 hρ
  obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
  have hs := (SchwartzEnsembles.IsObservable.hasSum_expectation
    (A := schwartzInclusion n ∘ₗ (A' * A)) (isObservable_adjoint_mul hadj) hρ.2
    (fun i => (hp i).le) hdec hf).summable.norm
  rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hp i).le) hdec fun i _ => hf i]
  refine ne_of_eq_of_ne (tsum_congr fun i => ?_)
    ((summable_iff_tsum_ofReal_ne_top fun i => norm_nonneg _).1 hs)
  have h1 : ⟪(f i).toLp 2, (schwartzInclusion n ∘ₗ (A' * A)) (f i)⟫_ℂ =
      ⟪schwartzInclusion n (A (f i)), schwartzInclusion n (A (f i))⟫_ℂ := (hadj _ _).symm
  rw [h1, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
    Complex.norm_of_nonneg (hp i).le, ENNReal.ofReal_mul (hp i).le,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end QuantumEnsembles
