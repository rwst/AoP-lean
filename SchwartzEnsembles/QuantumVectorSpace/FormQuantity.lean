/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.DensityAtPoint

/-!
# Quantities given by a sesquilinear form

Let `b` be a sesquilinear form on `V` with real values `b(ψ, ψ)`, and let `F` be a function of the
ensembles with `F(ρ) = ∑ᵢ pᵢ b(ψᵢ, ψᵢ)` for every decomposition `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`. If `F` is the
average of an observable, or if it is the mean of a random variable with a finite mean square on an
ensemble that contains `ψ`, then `b(·, ψ) = ⟨·, y⟩` with a vector `y` of the Hilbert space. So if no
`ψ ≠ 0` has this property, then `F` is not given by an observable, and every random variable with
the mean `F` has an infinite mean square on every ensemble. This is the argument in the proof of
Proposition 10 (`DensityAtPoint`) for a general form. It is used for the field at a point,
Proposition 23 (3) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`).

## Main results

* `IsStateSpace.form_eq_inner_of_isObservable`: the form of an observable `A` is `⟨φ, A ψ⟩`;
* `IsStateSpace.form_lintegral_eq_top`: the mean square is infinite on every ensemble.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {F : Ensembles j X → ℝ}
  (hF : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
    (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
      HasSum (fun i => p i * (b (v i) (v i)).re) (F ρ))
include hF

lemma IsStateSpace.form_pure (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) :
    F (Ensembles.pure h v hv) = (b v v).re := by
  have := hF (Ensembles.pure h v hv) (κ := PUnit) (fun _ => 1) (fun _ => v) (fun _ => zero_le_one)
    fun x => by
      convert hasSum_unique (fun _ : PUnit => Wigner.proj (j v) x) using 1 <;> first | rfl | simp
  simpa using ((hasSum_unique _).unique this).symm

variable (hb : ∀ v, ((b v v).re : ℂ) = b v v) (hb0 : ∀ v, j v = 0 → b v v = 0)
include hb hb0

/-- If `F` is the average of the observable `A`, then the form is `⟨φ, A ψ⟩`. -/
theorem IsStateSpace.form_eq_inner_of_isObservable (h : IsStateSpace j X) {A : V →ₗ[ℂ] H}
    (hA : IsObservable j A) (hFA : ∀ ρ : Ensembles j X, (F ρ : ℂ) = expectation j A ρ.1)
    (φ ψ : V) : b φ ψ = ⟪j φ, A ψ⟫_ℂ := by
  have key : b = innerForm j A := LinearMap.ext_of_apply_self fun v => by
    rcases eq_or_ne (j v) 0 with h0 | h0
    · rw [hb0 v h0, innerForm_apply, h0, inner_zero_left]
    obtain ⟨u, hu, hvu⟩ := exists_eq_smul_unit h0
    generalize ‖j v‖ = c at hvu
    subst hvu
    have e1 : b u u = innerForm j A u u := by
      rw [← hb, innerForm_apply, ← h.form_pure hF u hu, hFA, hA.expectation_pure h u hu]
    simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, e1]
  rw [key, innerForm_apply]

/-- **Infinite spread.** If `b(·, ψ)` is not given by a vector of the Hilbert space for any state
`ψ ≠ 0`, then every random variable with the mean `F` has an infinite mean square on every
ensemble. -/
theorem IsStateSpace.form_lintegral_eq_top (h : IsStateSpace j X)
    (hne : ∀ ψ, j ψ ≠ 0 → ¬ ∃ y : H, ∀ φ, b φ ψ = ⟪j φ, y⟫_ℂ)
    {μ : Ensembles j X → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ) (ρ : Ensembles j X) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ = ⊤ := by
  by_contra hfin
  obtain ⟨κ, _, p, v, hon, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hv : ∀ i, ‖j (v i)‖ = 1 := fun i => hon.1 i
  obtain ⟨i⟩ : Nonempty κ := by
    by_contra hemp
    have hemp' : IsEmpty κ := not_nonempty_iff.1 hemp
    have h0 : ρ.1 = 0 := ContinuousLinearMap.ext fun x => (hdec x).unique hasSum_empty
    have h1 := (QuantumMechanics.isDensityOperator_iff.1 ρ.2.1).2
    rw [h0, ContinuousLinearMap.posTrace_zero] at h1
    exact zero_ne_one h1
  set ν := μ (Ensembles.pure h (v i) (hv i))
  have := hμ.isProbabilityMeasure (Ensembles.pure h (v i) (hv i))
  have hle : ENNReal.ofReal (p i) * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ := by
    rw [hμ.eq_sum_pure h ρ (fun i => (hp i).le) hv hdec, lintegral_sum_measure]
    refine le_trans (le_of_eq ?_) (le_tsum _ i)
    rw [lintegral_smul_measure, smul_eq_mul]
  have hfin' : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ⊤ := fun htop => by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hp i)).ne', top_le_iff] at hle
    exact hfin hle
  have hsq : Integrable (fun x => x ^ 2) ν := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg x)]
    exact lt_top_iff_ne_top.2 hfin'
  have hb1 : ∀ w (hw : ‖j w‖ = 1), b w w = ∫ x, x ∂μ (Ensembles.pure h w hw) :=
    fun w hw => by rw [← hb, ← (hm _).2, h.form_pure hF w hw]
  obtain ⟨y, -, hy⟩ := hμ.exists_inner_eq h (fun ρ => (hm ρ).1) hb1 hb0 (hv i) hsq
  exact hne (v i) (fun h0 => by have := hv i; rw [h0, norm_zero] at this; exact zero_ne_one this)
    ⟨y, hy⟩

end QuantumEnsembles
