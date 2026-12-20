/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Spread

/-!
# Densities at a point

Proposition 10 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`).

**Proposition 10.** Let `e ≠ 0` be a continuous linear functional on `V`. Then
`F(ρ) = ∑ᵢ pᵢ |e(ψᵢ)|²` is a statistical quantity on the ensembles over `V`. It is given by an
observable on `V` if and only if `e = ⟨w, ·⟩` with a vector `w ∈ H`. If it is not, every random
variable with the mean `F` has an infinite mean square on every ensemble with `F(ρ) ≠ 0`.

As in the note, `e` is bounded by one of the semi-norms of `V`, `|e(ψ)| ≤ ‖B ψ‖`, so
`e(ψ) = ⟨u, B ψ⟩` with `u ∈ H`, and `F(ρ) = tr (G B ρ B†)` with `G = |u⟩⟨u|`. The form is
`b(φ, ψ) = conj (e φ) e ψ`. The last part uses the mean square only on one state `ψ` of a
decomposition with `e(ψ) ≠ 0` (`IsRandomVariable.exists_inner_eq`); that the mean square on `ρ`
controls the one on `ψ` is the countable mixing of random variables
(`IsRandomVariable.eq_sum_pure`). The hypothesis `e ≠ 0` is not needed.

## Main results

* `IsStateSpace.respectsMixing_of_hasSum`: a function given by `∑ᵢ pᵢ f(ψᵢ)` on every
  decomposition respects mixing;
* `IsStateSpace.exists_density`, `IsStateSpace.density_isObservable_iff`,
  `IsStateSpace.density_lintegral_eq_top`: **Proposition 10**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open TraceClass
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- A function given by `F(ρ) = ∑ᵢ pᵢ f(ψᵢ)` on every decomposition `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` respects
mixing. -/
theorem IsStateSpace.respectsMixing_of_hasSum (h : IsStateSpace j X) {F : Ensembles j X → ℝ}
    {f : V → ℝ} (hF : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V),
      (∀ i, 0 ≤ p i) → (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
        HasSum (fun i => p i * f (v i)) (F ρ)) : RespectsMixing F := by
  intro ρ σ τ t h0 h1 hτ
  obtain ⟨κ₁, _, p, v, -, hp, -, hdp⟩ := h.exists_decomposition ρ.2
  obtain ⟨κ₂, _, q, w, -, hq, -, hdq⟩ := h.exists_decomposition σ.2
  let r : κ₁ ⊕ κ₂ → ℝ := Sum.elim (fun i => t * p i) (fun i => (1 - t) * q i)
  let u : κ₁ ⊕ κ₂ → V := Sum.elim v w
  have hr : ∀ i, 0 ≤ r i := by
    rintro (i | i)
    exacts [mul_nonneg h0 (hp i).le, mul_nonneg (sub_nonneg.2 h1) (hq i).le]
  have hd : ∀ x, HasSum (fun i => (r i : ℂ) • Wigner.proj (j (u i)) x) (τ.1 x) := fun x => by
    rw [hτ, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
    refine HasSum.sum (((hdp x).const_smul (t : ℂ)).congr_fun fun i => ?_)
      (((hdq x).const_smul ((1 - t : ℝ) : ℂ)).congr_fun fun i => ?_)
    · simp only [Function.comp_apply, r, u, Sum.elim_inl, Complex.ofReal_mul, mul_smul]
    · simp only [Function.comp_apply, r, u, Sum.elim_inr, Complex.ofReal_mul, mul_smul]
  have h2 := HasSum.sum (f := fun i => r i * f (u i))
    (((hF ρ p v (fun i => (hp i).le) hdp).mul_left t).congr_fun fun i => by
      simp only [Function.comp_apply, r, u, Sum.elim_inl, mul_assoc])
    (((hF σ q w (fun i => (hq i).le) hdq).mul_left (1 - t)).congr_fun fun i => by
      simp only [Function.comp_apply, r, u, Sum.elim_inr, mul_assoc])
  exact (hF τ r u hr hd).unique h2

/-- The form `b(φ, ψ) = conj (e φ) e ψ`. -/
def densityForm (e : V →ₗ[ℂ] ℂ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => conj (e v) * e w)
    (by intro u v w; simp [add_mul]) (by intro c v w; simp [mul_assoc])
    (by intro u v w; simp [mul_add]) (by intro c v w; simp; ring)

omit [CompleteSpace H] in
lemma densityForm_apply (e : V →ₗ[ℂ] ℂ) (v w : V) : densityForm e v w = conj (e v) * e w := rfl

lemma densityForm_self (e : V →ₗ[ℂ] ℂ) (v : V) : densityForm e v v = ((‖e v‖ ^ 2 : ℝ) : ℂ) := by
  rw [densityForm_apply, RCLike.conj_mul]; push_cast; rfl

omit [CompleteSpace H] in
/-- If `conj (e φ) e(ψ) = ⟨φ, y⟩` for all `φ` and `e(ψ) ≠ 0`, then `e = ⟨w, ·⟩`. -/
lemma exists_eq_inner_of_densityForm {e : V →ₗ[ℂ] ℂ} {v₀ : V} (h0 : e v₀ ≠ 0) {y : H}
    (hy : ∀ φ, densityForm e φ v₀ = ⟪j φ, y⟫_ℂ) : ∃ w : H, ∀ φ, e φ = ⟪w, j φ⟫_ℂ := by
  refine ⟨(e v₀)⁻¹ • y, fun φ => ?_⟩
  rw [inner_smul_left, ← inner_conj_symm, ← hy, densityForm_apply, map_mul, RCLike.conj_conj,
    map_inv₀]
  field_simp [(map_ne_zero (starRingEnd ℂ)).2 h0]

variable {e : V →ₗ[ℂ] ℂ}

/-- A continuous linear functional on `V`: `|e(ψ)| ≤ ‖B ψ‖` with `B ∈ 𝒜`, and `e(ψ) = ⟨u, B ψ⟩`. -/
lemma IsStateSpace.exists_inner_of_continuous (h : IsStateSpace j X)
    (he : letI := topology (core j) X; Continuous e) :
    ∃ B ∈ algebra X, ∃ u : H, (∀ v, ‖e v‖ ≤ ‖j (B v)‖) ∧ ∀ v, e v = ⟪u, j (B v)⟫_ℂ := by
  obtain ⟨B, hB, hb⟩ := h.exists_norm_bound ((normSeminorm ℂ ℂ).comp e)
    (by let := topology (core j) X; exact he.norm)
  obtain ⟨u, hu⟩ := exists_inner_eq_of_norm_le (D := j ∘ₗ B) (f := e) zero_le_one fun v => by
    rw [one_mul]; exact hb v
  exact ⟨B, hB, u, hb, hu⟩

lemma IsStateSpace.apply_eq_zero_of_continuous (h : IsStateSpace j X)
    (he : letI := topology (core j) X; Continuous e) {v : V} (hv : j v = 0) : e v = 0 := by
  obtain ⟨B, hB, u, hbd, -⟩ := h.exists_inner_of_continuous he
  have := hbd v
  rw [h.apply_eq_apply hB (hv.trans (map_zero j).symm), map_zero, map_zero, norm_zero] at this
  exact norm_le_zero_iff.1 this

/-- **Proposition 10, the statistical quantity.** For a continuous linear functional `e` on `V`
there is a statistical quantity `F` with `F(ρ) = ∑ᵢ pᵢ |e(ψᵢ)|²` for every decomposition
`ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`. -/
theorem IsStateSpace.exists_density (h : IsStateSpace j X)
    (he : letI := topology (core j) X; Continuous e) :
    ∃ F : Ensembles j X → ℝ, RespectsMixing F ∧ Continuous F ∧
      ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
        (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
          HasSum (fun i => p i * ‖e (v i)‖ ^ 2) (F ρ) := by
  obtain ⟨B, hB, u, -, hu⟩ := h.exists_inner_of_continuous he
  set G := Wigner.proj u
  have hG : IsSelfAdjoint G := (proj_nonneg u).isSelfAdjoint
  have hterm : ∀ v, ⟪j (B v), G (j (B v))⟫_ℂ = ((‖e v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [← densityForm_self, densityForm_apply, Wigner.proj_apply, inner_smul_right, hu,
      ← inner_conj_symm (j (B v)), mul_comm]
  let F : Ensembles j X → ℝ := fun ρ =>
    (trace (G * filtered j (j ∘ₗ B) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hB G)).re
  have h1 : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
      (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
        HasSum (fun i => ((p i * ‖e (v i)‖ ^ 2 : ℝ) : ℂ))
          (trace (G * filtered j (j ∘ₗ B) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hB G)) :=
    fun ρ κ p v hp hdec => (h.hasSum_trace_mul_filtered ρ.2 hB G hp hdec).congr_fun fun i => by
      rw [hterm, Complex.ofReal_mul]
  have hsum : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
      (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
        HasSum (fun i => p i * ‖e (v i)‖ ^ 2) (F ρ) := fun ρ κ p v hp hdec => by
    have := Complex.hasSum_re (h1 ρ p v hp hdec)
    simp only [Complex.ofReal_re] at this
    exact this
  have hF := h.respectsMixing_of_hasSum (f := fun v => ‖e v‖ ^ 2) hsum
  have hFG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ B) ρ.1),
      (F ρ : ℂ) = trace _ hT := fun ρ => ⟨h.isTraceClass_mul_filtered ρ.2 hB G, by
    obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
    exact ((hsum ρ p v (fun i => (hp i).le) hdec).mapL Complex.ofRealCLM).unique
      (h1 ρ p v (fun i => (hp i).le) hdec)⟩
  have T := (h.statisticalQuantity_tfae hF).out 1 3
  have hc : Continuous F := T.2 ⟨B, hB, G, hG, hFG⟩
  exact ⟨F, hF, hc, hsum⟩

variable {F : Ensembles j X → ℝ}
  (hF : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
    (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
      HasSum (fun i => p i * ‖e (v i)‖ ^ 2) (F ρ))
include hF

lemma IsStateSpace.density_pure (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) :
    F (Ensembles.pure h v hv) = ‖e v‖ ^ 2 := by
  have := hF (Ensembles.pure h v hv) (κ := PUnit) (fun _ => 1) (fun _ => v) (fun _ => zero_le_one)
    fun x => by
      convert hasSum_unique (fun _ : PUnit => Wigner.proj (j v) x) using 1 <;> first | rfl | simp
  simpa using ((hasSum_unique _).unique this).symm

/-- **Proposition 10, observables.** `F` is `tr (A ρ)` with an observable `A` on `V` iff
`e = ⟨w, ·⟩` with `w ∈ H`. -/
theorem IsStateSpace.density_isObservable_iff (h : IsStateSpace j X)
    (he : letI := topology (core j) X; Continuous e) :
    (∃ A : V →ₗ[ℂ] H, IsObservable j A ∧ ∀ ρ : Ensembles j X, (F ρ : ℂ) = expectation j A ρ.1) ↔
      ∃ w : H, ∀ v, e v = ⟪w, j v⟫_ℂ := by
  constructor
  · rintro ⟨A, hA, hFA⟩
    by_cases he0 : ∀ v, e v = 0
    · exact ⟨0, fun v => by rw [he0, inner_zero_left]⟩
    push Not at he0
    obtain ⟨v₀, hv₀⟩ := he0
    -- the two forms agree
    have key : densityForm e = innerForm j A := LinearMap.ext_of_apply_self fun v => by
      rcases eq_or_ne (j v) 0 with h0 | h0
      · rw [densityForm_apply, h.apply_eq_zero_of_continuous he h0, innerForm_apply, h0,
          inner_zero_left, mul_zero]
      obtain ⟨u, hu, hvu⟩ := exists_eq_smul_unit h0
      generalize ‖j v‖ = c at hvu
      subst hvu
      have e1 : densityForm e u u = innerForm j A u u := by
        rw [densityForm_self, innerForm_apply, ← h.density_pure hF u hu, hFA,
          hA.expectation_pure h u hu]
      simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, e1]
    exact exists_eq_inner_of_densityForm hv₀ fun φ => by rw [key, innerForm_apply]
  · rintro ⟨w, hw⟩
    let A : V →ₗ[ℂ] H := e.smulRight w
    have hA : IsObservable j A := fun v v' => by
      simp only [A, LinearMap.smulRight_apply, inner_smul_right, inner_smul_left, hw]
      rw [← inner_conj_symm (j v)]; ring
    refine ⟨A, hA, fun ρ => ?_⟩
    obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
    obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
    refine ((hF ρ p v (fun i => (hp i).le) hdec).mapL Complex.ofRealCLM).unique
      ((h.hasSum_expectation ρ.2 hB hAB (fun i => (hp i).le) hdec).congr_fun fun i => ?_)
    simp only [A, LinearMap.smulRight_apply, inner_smul_right, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]
    rw [← densityForm_self, densityForm_apply, hw, ← inner_conj_symm (j (v i))]
    ring

/-- **Proposition 10, infinite spread.** If `e` is not of the form `⟨w, ·⟩`, then every random
variable with the mean `F` has an infinite mean square on every ensemble with `F(ρ) ≠ 0`. -/
theorem IsStateSpace.density_lintegral_eq_top (h : IsStateSpace j X)
    (he : letI := topology (core j) X; Continuous e) (hne : ¬ ∃ w : H, ∀ v, e v = ⟪w, j v⟫_ℂ)
    {μ : Ensembles j X → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ) {ρ : Ensembles j X}
    (hρ : F ρ ≠ 0) : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ = ⊤ := by
  by_contra hfin
  obtain ⟨κ, _, p, v, hon, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hv : ∀ i, ‖j (v i)‖ = 1 := fun i => hon.1 i
  obtain ⟨i, hi⟩ : ∃ i, e (v i) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hρ ((hF ρ p v (fun i => (hp i).le) hdec).unique ?_)
    simp [hall]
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
  have hb : ∀ w (hw : ‖j w‖ = 1), densityForm e w w = ∫ x, x ∂μ (Ensembles.pure h w hw) :=
    fun w hw => by rw [densityForm_self, ← (hm _).2, h.density_pure hF w hw]
  have hb0 : ∀ w, j w = 0 → densityForm e w w = 0 := fun w hw => by
    rw [densityForm_apply, h.apply_eq_zero_of_continuous he hw, mul_zero]
  obtain ⟨y, -, hy⟩ := hμ.exists_inner_eq h (fun ρ => (hm ρ).1) hb hb0 (hv i) hsq
  exact hne (exists_eq_inner_of_densityForm hi hy)

end QuantumEnsembles
