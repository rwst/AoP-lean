/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.PositiveSum
public import SchwartzEnsembles.QuantumVectorSpace.StatisticalQuantity
import Mathlib.MeasureTheory.Function.Floor

/-!
# Random variables on the ensembles over a quantum vector space

Definition 5 and Lemma 6 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`). A *random variable on `V`* is an affine map `ρ ↦ μ_ρ` from the
ensembles over `V` to the probability measures on `ℝ`.

**Lemma 6.** For every random variable there are operators `0 ≤ E(B) ≤ 1` on `H`, one for each
measurable `B ⊆ ℝ`, with `μ_ρ(B) = tr (E(B) ρ)`, `E(ℝ) = 1`, and `E(⋃ₙ Bₙ) = ∑ₙ E(Bₙ)` for disjoint
`Bₙ`. So `|μ_ρ(B) - μ_σ(B)| ≤ ½ ‖ρ - σ‖₁`. Moreover, for `Aₙ = ∫_{|λ| ≤ n} λ E(dλ)` and `n ≥ m`,

`‖(Aₙ - Aₘ) ψ‖² ≤ ∫_{m < |λ| ≤ n} λ² dμ_{ρ_ψ}`.

**The operators `∫ f dE`.** For a bounded measurable `f`, `ρ ↦ ∫ f dμ_ρ` respects mixing and is
bounded, so Theorem 2 with `C = 1` gives a bounded self-adjoint operator `∫ f dE` with
`tr ((∫ f dE) ρ) = ∫ f dμ_ρ` (`integralOp`). It is unique, so it is linear in `f`. `E(B)` is
`∫ 1_B dE`, and `Aₙ` is `∫ λ 1_{|λ| ≤ n} dE`.

**The proof of the inequality.** As in the note, it is first proved for step functions
`f = ∑ᵢ cᵢ 1_{Bᵢ}`, by the Cauchy–Schwarz inequality for the positive forms `⟨φ, E(Bᵢ) ψ⟩`
(`ContinuousLinearMap.norm_sum_smul_apply_sq_le`), and then for every bounded measurable `f` by
uniform approximation: `‖(∫ f dE) ψ‖² ≤ ∫ f² dμ_{ρ_ψ}`
(`IsRandomVariable.norm_integralOp_apply_sq_le`).

**Countable additivity.** The sum converges in the strong operator topology, unconditionally.

## Main definitions

* `IsRandomVariable μ`: **Definition 5**;
* `trMul A ρ`: `tr (A ρ)` for an ensemble `ρ`;
* `integralOp μ f`: the operator `∫ f dE`, and `effect μ B = E(B)`, `cutoffOp μ n = Aₙ`.

## Main results

* `IsRandomVariable.trMul_effect`, `effect_nonneg`, `effect_le_one`, `effect_univ`,
  `hasSum_effect_apply`: **Lemma 6**, the effects;
* `IsRandomVariable.abs_measureReal_sub_le`: **Lemma 6**, the bound by the trace distance;
* `IsRandomVariable.norm_cutoffOp_sub_sq_le`: **Lemma 6**, the inequality.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-! ### Traces on ensembles -/

/-- `A ↦ tr (A ρ)` for an ensemble `ρ`, a continuous linear functional. -/
def trMulCLM (ρ : Ensembles j X) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (ofOperator ρ.1 ρ.isTraceClass)).comp
    tracePairingContinuousLinearMap

/-- `tr (A ρ)` for a bounded operator `A` and an ensemble `ρ`. -/
def trMul (A : H →L[ℂ] H) (ρ : Ensembles j X) : ℂ := trMulCLM ρ A

lemma trMul_eq (A : H →L[ℂ] H) (ρ : Ensembles j X) :
    trMul A ρ = trace (A * ρ.1) (isTraceClass_mul_left A ρ.isTraceClass) := rfl

lemma trMul_add (A B : H →L[ℂ] H) (ρ : Ensembles j X) : trMul (A + B) ρ = trMul A ρ + trMul B ρ :=
  map_add (trMulCLM ρ) A B

lemma trMul_sub (A B : H →L[ℂ] H) (ρ : Ensembles j X) : trMul (A - B) ρ = trMul A ρ - trMul B ρ :=
  map_sub (trMulCLM ρ) A B

lemma trMul_smul (c : ℂ) (A : H →L[ℂ] H) (ρ : Ensembles j X) : trMul (c • A) ρ = c * trMul A ρ :=
  map_smul (trMulCLM ρ) c A

lemma trMul_sum (s : Finset κ) (A : κ → H →L[ℂ] H) (ρ : Ensembles j X) :
    trMul (∑ i ∈ s, A i) ρ = ∑ i ∈ s, trMul (A i) ρ :=
  map_sum (trMulCLM ρ) A s

lemma trMul_one (ρ : Ensembles j X) : trMul 1 ρ = 1 := by
  rw [trMul_eq, trace_transport (one_mul ρ.1)]
  exact ρ.2.1.trace_eq_one

/-- `|tr (A ρ)| ≤ ‖A‖`. -/
lemma norm_trMul_le (A : H →L[ℂ] H) (ρ : Ensembles j X) : ‖trMul A ρ‖ ≤ ‖A‖ := by
  have h1 := (tracePairing A).le_opNorm (ofOperator ρ.1 ρ.isTraceClass)
  rw [ρ.2.1.norm_ofOperator, mul_one] at h1
  exact h1.trans (norm_tracePairing_le A)

/-- `tr (A ρ) = ∑ᵢ pᵢ ⟨vᵢ, A vᵢ⟩` for a decomposition `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|`. -/
theorem IsStateSpace.hasSum_trMul (h : IsStateSpace j X) (ρ : Ensembles j X) (A : H →L[ℂ] H)
    {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) :
    HasSum (fun i => (p i : ℂ) * ⟪j (v i), A (j (v i))⟫_ℂ) (trMul A ρ) := by
  have h1 := h.hasSum_trace_mul_filtered ρ.2 (one_mem _) A hp hdec
  rw [trMul_eq, trace_transport (show A * ρ.1 = A * filtered j (j ∘ₗ 1) ρ.1 by
    rw [h.filtered_one ρ.2])]
  exact h1

/-- The pure ensemble `|v⟩⟨v|` of a unit vector `v ∈ V`. -/
def Ensembles.pure (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) : Ensembles j X :=
  ⟨Wigner.proj (j v), (isEnsemble_proj_iff h hv).2 ⟨v, rfl⟩⟩

lemma Ensembles.pure_op (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) :
    (Ensembles.pure h v hv).1 = Wigner.proj (j v) := rfl

lemma IsStateSpace.trMul_pure (h : IsStateSpace j X) (A : H →L[ℂ] H) (v : V) (hv : ‖j v‖ = 1) :
    trMul A (Ensembles.pure h v hv) = ⟪j v, A (j v)⟫_ℂ := by
  have h1 := h.hasSum_trMul (Ensembles.pure h v hv) A (κ := Unit) (p := fun _ => 1)
    (fun _ => zero_le_one) (v := fun _ => v) fun x => by
      convert hasSum_unique (fun _ : Unit => Wigner.proj (j v) x) using 1 <;> first | rfl | simp
  simpa using ((hasSum_unique _).unique h1).symm

/-- A nonzero vector of `V` is a multiple of a pure ensemble. -/
lemma IsStateSpace.exists_inner_eq_mul_trMul (h : IsStateSpace j X) {v : V} (hv : j v ≠ 0) :
    ∃ (u : V) (hu : ‖j u‖ = 1), ∀ A : H →L[ℂ] H,
      ⟪j v, A (j v)⟫_ℂ = ((‖j v‖ ^ 2 : ℝ) : ℂ) * trMul A (Ensembles.pure h u hu) := by
  have hn : ‖j v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u := (((‖j v‖⁻¹ : ℝ) : ℂ)) • v
  have hu : ‖j u‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine ⟨u, hu, fun A => ?_⟩
  rw [h.trMul_pure A u hu, map_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have : ‖j v‖ ^ 2 * ‖j v‖⁻¹ * ‖j v‖⁻¹ = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_mul]

/-- **A bounded operator is determined by its traces on the ensembles.** -/
theorem IsStateSpace.ext_of_trMul (h : IsStateSpace j X) {A B : H →L[ℂ] H}
    (hAB : ∀ ρ : Ensembles j X, trMul A ρ = trMul B ρ) : A = B := by
  rw [← sub_eq_zero]
  have h1 : ∀ x, ⟪(A - B) x, x⟫_ℂ = 0 := fun x => by
    refine h.denseRange.induction_on (p := fun x => ⟪(A - B) x, x⟫_ℂ = 0) x
      (isClosed_eq (by fun_prop) continuous_const) fun v => ?_
    rcases eq_or_ne (j v) 0 with h0 | h0
    · rw [h0, inner_zero_right]
    obtain ⟨u, hu, hA⟩ := h.exists_inner_eq_mul_trMul h0
    rw [← inner_conj_symm, hA, trMul_sub, hAB, sub_self, mul_zero, map_zero]
  have h2 := (inner_map_self_eq_zero ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H)).1 h1
  ext x
  exact LinearMap.congr_fun h2 x

/-- **Positivity from the ensembles.** A self-adjoint operator with `tr (A ρ) ≥ 0` for every
ensemble is positive. -/
theorem IsStateSpace.nonneg_of_trMul (h : IsStateSpace j X) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (h0 : ∀ ρ : Ensembles j X, 0 ≤ (trMul A ρ).re) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨hA, fun x => ?_⟩
  refine h.denseRange.induction_on (p := fun x => 0 ≤ A.reApplyInnerSelf x) x
    (isClosed_le continuous_const A.reApplyInnerSelf_continuous) fun v => ?_
  rcases eq_or_ne (j v) 0 with hv | hv
  · simp [ContinuousLinearMap.reApplyInnerSelf, hv]
  obtain ⟨u, hu, hA'⟩ := h.exists_inner_eq_mul_trMul hv
  rw [ContinuousLinearMap.reApplyInnerSelf, ← inner_conj_symm, hA', RCLike.conj_re]
  change 0 ≤ (((‖j v‖ ^ 2 : ℝ) : ℂ) * trMul A (Ensembles.pure h u hu)).re
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) (h0 _)

/-! ### Definition 5: random variables -/

/-- **Definition 5.** A *random variable on `V`*: an affine map `ρ ↦ μ_ρ` from the ensembles over
`V` to the probability measures on `ℝ`. -/
structure IsRandomVariable (μ : Ensembles j X → Measure ℝ) : Prop where
  isProbabilityMeasure (ρ : Ensembles j X) : IsProbabilityMeasure (μ ρ)
  map_mix (ρ σ τ : Ensembles j X) (t : ℝ) : 0 ≤ t → t ≤ 1 →
    τ.1 = (t : ℂ) • ρ.1 + ((1 - t : ℝ) : ℂ) • σ.1 →
      μ τ = ENNReal.ofReal t • μ ρ + ENNReal.ofReal (1 - t) • μ σ

variable {μ : Ensembles j X → Measure ℝ}

namespace IsRandomVariable

/-- The mean of an integrable function of the outcomes respects mixing. -/
theorem respectsMixing (hμ : IsRandomVariable μ) {f : ℝ → ℝ} (hf : ∀ ρ, Integrable f (μ ρ)) :
    RespectsMixing fun ρ : Ensembles j X => ∫ x, f x ∂μ ρ := by
  intro ρ σ τ t h0 h1 hτ
  simp only
  rw [hμ.map_mix ρ σ τ t h0 h1 hτ, integral_add_measure ((hf ρ).smul_measure ENNReal.ofReal_ne_top)
    ((hf σ).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1), smul_eq_mul, smul_eq_mul]

lemma integrable (hμ : IsRandomVariable μ) {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ x, |f x| ≤ c) (ρ : Ensembles j X) : Integrable f (μ ρ) := by
  have := hμ.isProbabilityMeasure ρ
  exact Integrable.of_bound hf.aestronglyMeasurable c (.of_forall fun x => hc x)

lemma abs_integral_le (hμ : IsRandomVariable μ) {f : ℝ → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (ρ : Ensembles j X) : |∫ x, f x ∂μ ρ| ≤ c := by
  have := hμ.isProbabilityMeasure ρ
  have h1 := norm_integral_le_of_norm_le_const (μ := μ ρ) (f := f) (C := c) (.of_forall hc)
  simpa using h1

end IsRandomVariable

/-! ### The operators `∫ f dE` -/

open Classical in
/-- The operator `∫ f dE`: for a bounded measurable `f`, the bounded self-adjoint operator with
`tr ((∫ f dE) ρ) = ∫ f dμ_ρ` for every ensemble `ρ`. -/
def integralOp (μ : Ensembles j X → Measure ℝ) (f : ℝ → ℝ) : H →L[ℂ] H :=
  if h : ∃ A : H →L[ℂ] H, IsSelfAdjoint A ∧ ∀ ρ : Ensembles j X, trMul A ρ = ∫ x, f x ∂μ ρ then
    h.choose else 0

namespace IsRandomVariable

variable (h : IsStateSpace j X) (hμ : IsRandomVariable μ)
include h hμ

theorem integralOp_spec {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    IsSelfAdjoint (integralOp μ f) ∧
      ∀ ρ : Ensembles j X, trMul (integralOp μ f) ρ = ∫ x, f x ∂μ ρ := by
  have hex : ∃ A : H →L[ℂ] H, IsSelfAdjoint A ∧ ∀ ρ : Ensembles j X,
      trMul A ρ = ∫ x, f x ∂μ ρ := by
    have hK : ∀ ρ : Ensembles j X, |∫ x, f x ∂μ ρ| ≤
        c * (meanSq j (j ∘ₗ (1 : Module.End ℂ V)) ρ.1).toReal := fun ρ => by
      have h1 := hμ.abs_integral_le hc ρ
      have h2 := h.one_le_toReal_meanSq (C := 1) (one_mem _) (fun _ => le_rfl) ρ
      have h3 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
      nlinarith
    obtain ⟨S, hS, hFS⟩ := h.exists_eq_trace_of_le (F := fun ρ => ∫ x, f x ∂μ ρ)
      (hμ.respectsMixing fun ρ => hμ.integrable hf hc ρ) (one_mem _) hK
    exact ⟨S, hS, fun ρ => by
      rw [trMul_eq]; exact ((hFS ρ).trans (trace_transport (by rw [h.filtered_one ρ.2]) _)).symm⟩
  rw [integralOp, dite_eq_left hex]
  exact hex.choose_spec

/-- `∫ f dE` is the only operator with `tr (A ρ) = ∫ f dμ_ρ`. -/
theorem integralOp_eq {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    {A : H →L[ℂ] H} (hA : ∀ ρ : Ensembles j X, trMul A ρ = ∫ x, f x ∂μ ρ) : integralOp μ f = A :=
  h.ext_of_trMul fun ρ => ((hμ.integralOp_spec h hf hc).2 ρ).trans (hA ρ).symm

theorem integralOp_add {f g : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (hg : Measurable g) {d : ℝ} (hd : ∀ x, |g x| ≤ d) :
    integralOp μ (f + g) = integralOp μ f + integralOp μ g := by
  refine hμ.integralOp_eq h (hf.add hg) (c := c + d) (fun x => (abs_add_le _ _).trans
    (add_le_add (hc x) (hd x))) fun ρ => ?_
  rw [trMul_add, (hμ.integralOp_spec h hf hc).2, (hμ.integralOp_spec h hg hd).2, Pi.add_def,
    integral_add (hμ.integrable hf hc ρ) (hμ.integrable hg hd ρ), Complex.ofReal_add]

theorem integralOp_const_mul {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (a : ℝ) : integralOp μ (fun x => a * f x) = (a : ℂ) • integralOp μ f := by
  refine hμ.integralOp_eq h (hf.const_mul a) (c := |a| * c) (fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg a)) fun ρ => ?_
  rw [trMul_smul, (hμ.integralOp_spec h hf hc).2, integral_const_mul, Complex.ofReal_mul]

theorem integralOp_sub {f g : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (hg : Measurable g) {d : ℝ} (hd : ∀ x, |g x| ≤ d) :
    integralOp μ (f - g) = integralOp μ f - integralOp μ g := by
  have h1 := hμ.integralOp_const_mul h hg hd (-1)
  have h2 := hμ.integralOp_add h hf hc (g := fun x => -1 * g x) (hg.const_mul _) (d := d)
    fun x => by rw [neg_one_mul, abs_neg]; exact hd x
  rw [h1] at h2
  rw [sub_eq_add_neg, show -g = fun x => -1 * g x from funext fun x => by simp, h2]
  simp [sub_eq_add_neg]

theorem integralOp_sum (s : Finset κ) {f : κ → ℝ → ℝ} (hf : ∀ i, Measurable (f i)) {c : κ → ℝ}
    (hc : ∀ i x, |f i x| ≤ c i) :
    integralOp μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, integralOp μ (f i) := by
  refine hμ.integralOp_eq h (Finset.measurable_sum s fun i _ => hf i) (c := ∑ i ∈ s, c i)
    (fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hc i x))
    fun ρ => ?_
  rw [trMul_sum, integral_finsetSum s fun i _ => hμ.integrable (hf i) (hc i) ρ,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (hμ.integralOp_spec h (hf i) (hc i)).2 ρ

theorem integralOp_const (a : ℝ) : integralOp μ (fun _ => a) = (a : ℂ) • 1 := by
  refine hμ.integralOp_eq h measurable_const (c := |a|) (fun _ => le_rfl) fun ρ => ?_
  have := hμ.isProbabilityMeasure ρ
  rw [trMul_smul, trMul_one, mul_one, integral_const, probReal_univ, one_smul]

theorem integralOp_nonneg {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (h0 : ∀ x, 0 ≤ f x) : 0 ≤ integralOp μ f := by
  obtain ⟨hA, htr⟩ := hμ.integralOp_spec h hf hc
  refine h.nonneg_of_trMul hA fun ρ => ?_
  rw [htr, Complex.ofReal_re]
  exact integral_nonneg h0

theorem integralOp_mono {f g : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (hg : Measurable g) {d : ℝ} (hd : ∀ x, |g x| ≤ d) (hfg : ∀ x, f x ≤ g x) :
    integralOp μ f ≤ integralOp μ g := by
  rw [← sub_nonneg, ← hμ.integralOp_sub h hg hd hf hc]
  exact hμ.integralOp_nonneg h (hg.sub hf) (c := d + c)
    (fun x => (abs_sub _ _).trans (add_le_add (hd x) (hc x))) fun x => sub_nonneg.2 (hfg x)

/-- `‖∫ f dE‖ ≤ 3 sup |f|`. -/
theorem norm_integralOp_le {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    ‖integralOp μ f‖ ≤ 3 * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hfc : ∀ x, |f x + c| ≤ 2 * c := fun x => by
    rw [abs_le]; have := abs_le.1 (hc x); constructor <;> linarith
  have h1 : integralOp μ (fun x => f x + c) = integralOp μ f + (c : ℂ) • 1 := by
    rw [← hμ.integralOp_const h c]
    exact hμ.integralOp_add h hf hc measurable_const (d := |c|) fun _ => le_rfl
  have h2 : 0 ≤ integralOp μ (fun x => f x + c) :=
    hμ.integralOp_nonneg h (hf.add_const c) hfc fun x => by
      have := abs_le.1 (hc x); linarith
  have h3 : integralOp μ (fun x => f x + c) ≤ ((2 * c : ℝ) : ℂ) • 1 := by
    rw [← hμ.integralOp_const h]
    exact hμ.integralOp_mono h (hf.add_const c) hfc measurable_const (d := |2 * c|)
      (fun _ => le_rfl) fun x => by have := abs_le.1 (hc x); linarith
  have h4 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h3 h2
  have h5 : ‖((2 * c : ℝ) : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 2 * c := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h6 : ‖(c : ℂ) • (1 : H →L[ℂ] H)‖ ≤ c := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hc0]
    exact mul_le_of_le_one_right hc0 ContinuousLinearMap.norm_id_le
  have h7 : integralOp μ f = integralOp μ (fun x => f x + c) - (c : ℂ) • 1 := by
    rw [h1, add_sub_cancel_right]
  rw [h7]
  calc _ ≤ ‖integralOp μ (fun x => f x + c)‖ + ‖(c : ℂ) • (1 : H →L[ℂ] H)‖ := norm_sub_le _ _
    _ ≤ 2 * c + c := add_le_add (h4.trans h5) h6
    _ = 3 * c := by ring

/-- For `0 ≤ f ≤ 1`: `‖(∫ f dE) x‖² ≤ ⟨x, (∫ f dE) x⟩` and `⟨x, (∫ f dE) x⟩ ≤ ‖x‖²`. -/
theorem re_inner_integralOp_le {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (x : H) : RCLike.re ⟪x, integralOp μ f x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  have hc : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have h2 : integralOp μ f ≤ (((1 : ℝ)) : ℂ) • 1 := by
    rw [← hμ.integralOp_const h]
    exact hμ.integralOp_mono h hf hc measurable_const (d := |1|) (fun _ => le_rfl) h1
  rw [Complex.ofReal_one, one_smul, ← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at h2
  have h3 := h2.re_inner_nonneg_right x
  rw [show ((1 : H →L[ℂ] H) - integralOp μ f) x = x - integralOp μ f x from rfl, inner_sub_right,
    map_sub, inner_self_eq_norm_sq] at h3
  linarith

theorem norm_integralOp_apply_sq_le_re_inner {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (x : H) :
    ‖integralOp μ f x‖ ^ 2 ≤ RCLike.re ⟪x, integralOp μ f x⟫_ℂ := by
  have hc : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have h2 := ContinuousLinearMap.norm_sum_smul_apply_sq_le (Finset.univ : Finset Unit)
    (T := fun _ => integralOp μ f) (fun _ => hμ.integralOp_nonneg h hf hc h0)
    (fun y => by simpa using hμ.re_inner_integralOp_le h hf h0 h1 y) (fun _ => 1) x
  simpa using h2

end IsRandomVariable

/-! ### Lemma 6: the effects -/

/-- The effect `E(B)` of a random variable: `∫ 1_B dE`. -/
def effect (μ : Ensembles j X → Measure ℝ) (B : Set ℝ) : H →L[ℂ] H := integralOp μ (B.indicator 1)

lemma abs_indicator_one_le (B : Set ℝ) (x : ℝ) : |B.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ B <;> simp [hx]

namespace IsRandomVariable

variable (h : IsStateSpace j X) (hμ : IsRandomVariable μ)
include h hμ

/-- **Lemma 6.** `μ_ρ(B) = tr (E(B) ρ)`. -/
theorem trMul_effect {B : Set ℝ} (hB : MeasurableSet B) (ρ : Ensembles j X) :
    trMul (effect μ B) ρ = (μ ρ).real B := by
  rw [effect, (hμ.integralOp_spec h (measurable_one.indicator hB)
    (abs_indicator_one_le B)).2, integral_indicator_one hB]

theorem isSelfAdjoint_effect {B : Set ℝ} (hB : MeasurableSet B) : IsSelfAdjoint (effect μ B) :=
  (hμ.integralOp_spec h (measurable_one.indicator hB) (abs_indicator_one_le B)).1

/-- **Lemma 6.** `E(B) ≥ 0`. -/
theorem effect_nonneg {B : Set ℝ} (hB : MeasurableSet B) : 0 ≤ effect μ B :=
  hμ.integralOp_nonneg h (measurable_one.indicator hB) (abs_indicator_one_le B)
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- **Lemma 6.** `E(ℝ) = 1`. -/
theorem effect_univ : effect μ (Set.univ : Set ℝ) = 1 := by
  rw [effect, Set.indicator_univ, show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl,
    hμ.integralOp_const h, Complex.ofReal_one, one_smul]

/-- `E(B) + E(Bᶜ) = 1`. -/
theorem effect_add_effect_compl {B : Set ℝ} (hB : MeasurableSet B) :
    effect μ B + effect μ Bᶜ = 1 := by
  rw [effect, effect, ← hμ.integralOp_add h (measurable_one.indicator hB)
    (abs_indicator_one_le B) (measurable_one.indicator hB.compl)
    (abs_indicator_one_le Bᶜ), Set.indicator_self_add_compl,
    show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, hμ.integralOp_const h, Complex.ofReal_one,
    one_smul]

/-- **Lemma 6.** `E(B) ≤ 1`. -/
theorem effect_le_one {B : Set ℝ} (hB : MeasurableSet B) : effect μ B ≤ 1 := by
  rw [← hμ.effect_add_effect_compl h hB]
  exact le_add_of_nonneg_right (hμ.effect_nonneg h hB.compl)

/-- **Lemma 6.** `|μ_ρ(B) - μ_σ(B)| ≤ ½ ‖ρ - σ‖₁`. -/
theorem abs_measureReal_sub_le {B : Set ℝ} (hB : MeasurableSet B) (ρ σ : Ensembles j X) :
    |(μ ρ).real B - (μ σ).real B| ≤ traceDistance ρ.1 σ.1 := by
  have key : ∀ ρ σ : Ensembles j X, (μ ρ).real B - (μ σ).real B ≤ traceDistance ρ.1 σ.1 :=
    fun ρ σ => by
      have h1 := re_trace_mul_sub_le_traceDistance ρ.2.1 σ.2.1 (hμ.effect_nonneg h hB)
        (hμ.effect_le_one h hB)
      rwa [← trMul_eq, ← trMul_eq, hμ.trMul_effect h hB, hμ.trMul_effect h hB,
        Complex.ofReal_re, Complex.ofReal_re] at h1
  rw [abs_le]
  exact ⟨by linarith [key σ ρ, traceDistance_comm ρ.1 σ.1], key ρ σ⟩

/-- **Lemma 6.** `E(⋃ₙ Bₙ) = ∑ₙ E(Bₙ)` for disjoint measurable `Bₙ`, in the strong operator
topology. -/
theorem hasSum_effect_apply {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (Function.onFun Disjoint B)) (x : H) :
    HasSum (fun n => effect μ (B n) x) (effect μ (⋃ n, B n) x) := by
  have hU : MeasurableSet (⋃ n, B n) := MeasurableSet.iUnion hB
  -- the remainders `g_s = 1_{⋃ B} - ∑_{n ∈ s} 1_{Bₙ}` take the values `0` and `1`
  set g : Finset ℕ → ℝ → ℝ := fun s y => (⋃ n, B n).indicator 1 y - ∑ n ∈ s, (B n).indicator 1 y
  have hsum : ∀ s y m, y ∈ B m →
      ∑ n ∈ s, (B n).indicator (1 : ℝ → ℝ) y = if m ∈ s then 1 else 0 := fun s y m hm => by
    have h1 : ∀ n, (B n).indicator (1 : ℝ → ℝ) y = if m = n then 1 else 0 := fun n => by
      by_cases hn : m = n
      · subst hn; simp [Set.indicator_of_mem hm]
      · simp only [hn, ↓reduceIte]
        exact Set.indicator_of_notMem (fun hy => Set.disjoint_left.1 (hd (Ne.symm hn)) hy hm) _
    simp_rw [h1]
    exact Finset.sum_ite_eq s m fun _ => (1 : ℝ)
  have hg01 : ∀ s y, 0 ≤ g s y ∧ g s y ≤ 1 := fun s y => by
    by_cases hy : y ∈ ⋃ n, B n
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hy
      simp only [g, Set.indicator_of_mem hy, Pi.one_apply, hsum s y m hm]
      split_ifs <;> norm_num
    · have h0 : ∀ n, y ∉ B n := fun n hn => hy (Set.mem_iUnion.2 ⟨n, hn⟩)
      simp [g, Set.indicator_of_notMem hy, Set.indicator_of_notMem (h0 _)]
  have hgm : ∀ s, Measurable (g s) := fun s =>
    (measurable_one.indicator hU).sub
      (Finset.measurable_sum s fun n _ => measurable_one.indicator (hB n))
  have hgE : ∀ s, integralOp μ (g s) = effect μ (⋃ n, B n) - ∑ n ∈ s, effect μ (B n) := fun s => by
    rw [show g s = (⋃ n, B n).indicator 1 - fun y => ∑ n ∈ s, (B n).indicator (1 : ℝ → ℝ) y
      from rfl,
      hμ.integralOp_sub h (measurable_one.indicator hU) (abs_indicator_one_le _)
        (Finset.measurable_sum s fun n _ => measurable_one.indicator (hB n)) (d := ∑ n ∈ s, (1 : ℝ))
        (fun y => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n _ => abs_indicator_one_le _ _)),
      hμ.integralOp_sum h s (fun n => measurable_one.indicator (hB n))
        (fun n => abs_indicator_one_le (B n))]
    rfl
  have hle : ∀ s y, RCLike.re ⟪y, integralOp μ (g s) y⟫_ℂ ≤ ‖y‖ ^ 2 := fun s y =>
    hμ.re_inner_integralOp_le h (hgm s) (fun y => (hg01 s y).1) (fun y => (hg01 s y).2) y
  have hnorm : ∀ s, ‖integralOp μ (g s)‖ ≤ 1 := fun s => by
    have h0 := hμ.integralOp_nonneg h (hgm s) (c := 1)
      (fun y => abs_le.2 ⟨by linarith [(hg01 s y).1], (hg01 s y).2⟩) fun y => (hg01 s y).1
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).2 ?_
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.one _).sub (hμ.integralOp_spec h (hgm s) (c := 1)
      (fun y => abs_le.2 ⟨by linarith [(hg01 s y).1], (hg01 s y).2⟩)).1, fun y => ?_⟩
    have h1 := hle s y
    rw [ContinuousLinearMap.reApplyInnerSelf, ← inner_conj_symm, RCLike.conj_re,
      show ((1 : H →L[ℂ] H) - integralOp μ (g s)) y = y - integralOp μ (g s) y from rfl,
      inner_sub_right, map_sub, inner_self_eq_norm_sq]
    linarith
  -- on unit vectors of `V` the remainders go to zero
  have hV : ∀ (v : V) (hv : ‖j v‖ = 1),
      Tendsto (fun s => ‖integralOp μ (g s) (j v)‖) atTop (𝓝 0) := fun v hv => by
    set ρ := Ensembles.pure h v hv
    have h1 : ∀ s, ‖integralOp μ (g s) (j v)‖ ^ 2 ≤
        (μ ρ).real (⋃ n, B n) - ∑ n ∈ s, (μ ρ).real (B n) := fun s => by
      refine (hμ.norm_integralOp_apply_sq_le_re_inner h (hgm s) (fun y => (hg01 s y).1)
        (fun y => (hg01 s y).2) _).trans (le_of_eq ?_)
      rw [← h.trMul_pure _ v hv, hgE s, trMul_sub, trMul_sum, hμ.trMul_effect h hU,
        Finset.sum_congr rfl fun n _ => hμ.trMul_effect h (hB n) _, ← Complex.ofReal_sum,
        ← Complex.ofReal_sub]
      exact Complex.ofReal_re _
    have h2 : HasSum (fun n => (μ ρ).real (B n)) ((μ ρ).real (⋃ n, B n)) := by
      have := hμ.isProbabilityMeasure ρ
      have h3 := measure_iUnion (μ := μ ρ) hd hB
      simp only [Measure.real]
      rw [h3, ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]
      exact (ENNReal.summable_toReal (by rw [← h3]; exact measure_ne_top _ _)).hasSum
    have h3 := (tendsto_const_nhds (x := (μ ρ).real (⋃ n, B n))).sub h2
    rw [sub_self] at h3
    have h4 : Tendsto (fun s => √((μ ρ).real (⋃ n, B n) - ∑ n ∈ s, (μ ρ).real (B n))) atTop
        (𝓝 0) := by
      have h5 := (Real.continuous_sqrt.tendsto 0).comp h3
      rw [Real.sqrt_zero] at h5
      exact h5
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun s => by simpa using Real.abs_le_sqrt (h1 s)) h4
  have hV' : ∀ v : V, Tendsto (fun s => ‖integralOp μ (g s) (j v)‖) atTop (𝓝 0) := fun v => by
    rcases eq_or_ne (j v) 0 with h0 | h0
    · simp only [h0, map_zero, norm_zero]; exact tendsto_const_nhds
    have hn : ‖j v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    obtain ⟨u, hu, hju⟩ : ∃ u : V, ‖j u‖ = 1 ∧ j v = ((‖j v‖ : ℝ) : ℂ) • j u := by
      refine ⟨(((‖j v‖⁻¹ : ℝ)) : ℂ) • v, ?_, ?_⟩
      · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one,
          one_smul]
    have h1 := (hV u hu).const_mul ‖j v‖
    rw [mul_zero] at h1
    refine h1.congr fun s => ?_
    conv_rhs => rw [hju]
    rw [map_smul, norm_smul, Complex.norm_real, norm_norm]
  -- all of `H`, since `‖g_s‖ ≤ 1`
  have hx : Tendsto (fun s => ‖integralOp μ (g s) x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨v, hv⟩ := h.denseRange.exists_dist_lt x (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 (hV' v) (ε / 2) (half_pos hε)] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs ⊢
    calc ‖integralOp μ (g s) x‖ = ‖integralOp μ (g s) (x - j v) + integralOp μ (g s) (j v)‖ := by
          rw [← map_add, sub_add_cancel]
      _ ≤ ‖integralOp μ (g s)‖ * ‖x - j v‖ + ‖integralOp μ (g s) (j v)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact (integralOp μ (g s)).le_opNorm _)
      _ ≤ 1 * dist x (j v) + ‖integralOp μ (g s) (j v)‖ := by
          rw [dist_eq_norm]; gcongr; exact hnorm s
      _ < ε := by linarith
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine hx.congr fun s => ?_
  rw [norm_sub_rev, hgE s, _root_.sub_apply, _root_.sum_apply]

/-! ### Lemma 6: the inequality -/

/-- **Step functions.** `∫ φ(m) dE = ∑ᵢ φ(i) E(m⁻¹{i})` for an integer valued `m` with values in
`s`. -/
theorem integralOp_comp_int {m : ℝ → ℤ} (hm : Measurable m) {s : Finset ℤ} (hs : ∀ x, m x ∈ s)
    (φ : ℤ → ℝ) : integralOp μ (fun x => φ (m x)) = ∑ i ∈ s, (φ i : ℂ) • effect μ (m ⁻¹' {i}) := by
  have hB : ∀ i, MeasurableSet (m ⁻¹' {i}) := fun i => hm (measurableSet_singleton i)
  have h1 : (fun x => φ (m x)) = fun x => ∑ i ∈ s, φ i * (m ⁻¹' {i}).indicator 1 x :=
    funext fun x => by
      rw [Finset.sum_eq_single_of_mem (m x) (hs x) fun i _ hi => ?_]
      · rw [Set.indicator_of_mem (show x ∈ m ⁻¹' {m x} from rfl), Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem (show x ∉ m ⁻¹' {i} from fun hx => hi hx.symm), mul_zero]
  rw [h1, hμ.integralOp_sum h s (f := fun i x => φ i * (m ⁻¹' {i}).indicator 1 x)
    (fun i => (measurable_one.indicator (hB i)).const_mul _) (c := fun i => |φ i|)
    fun i x => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hμ.integralOp_const_mul h (measurable_one.indicator (hB i)) (abs_indicator_one_le _), effect]

/-- **The inequality for step functions**: `‖(∫ φ(m) dE) v‖² ≤ ∫ φ(m)² dμ_{ρ_v}`. -/
theorem norm_integralOp_comp_int_sq_le {m : ℝ → ℤ} (hm : Measurable m) {s : Finset ℤ}
    (hs : ∀ x, m x ∈ s) (φ : ℤ → ℝ) (v : V) (hv : ‖j v‖ = 1) :
    ‖integralOp μ (fun x => φ (m x)) (j v)‖ ^ 2 ≤
      ∫ x, φ (m x) ^ 2 ∂μ (Ensembles.pure h v hv) := by
  have hB : ∀ i, MeasurableSet (m ⁻¹' {i}) := fun i => hm (measurableSet_singleton i)
  set E := fun i => effect μ (m ⁻¹' {i}) (X := X)
  -- the effects add up to one
  have hE1 : ∑ i ∈ s, E i = 1 := by
    have h1 := hμ.integralOp_comp_int h hm hs fun _ => 1
    simp only [Complex.ofReal_one, one_smul] at h1
    rw [← h1, hμ.integralOp_const h, Complex.ofReal_one, one_smul]
  have hsum : ∀ y, ∑ i ∈ s, RCLike.re ⟪y, E i y⟫_ℂ ≤ ‖y‖ ^ 2 := fun y => by
    rw [← map_sum, ← inner_sum, ← _root_.sum_apply, hE1,
      show (1 : H →L[ℂ] H) y = y from rfl, inner_self_eq_norm_sq]
  have h2 := ContinuousLinearMap.norm_sum_smul_apply_sq_le s (T := E)
    (fun i => hμ.effect_nonneg h (hB i)) hsum φ (j v)
  rw [hμ.integralOp_comp_int h hm hs φ, _root_.sum_apply]
  simp only [_root_.smul_apply]
  refine h2.trans (le_of_eq ?_)
  -- the right side is `∫ φ(m)² dμ`
  have hmeas : Measurable fun x => φ (m x) ^ 2 := (measurable_of_countable _).comp hm |>.pow_const 2
  have hb : ∀ x, |φ (m x) ^ 2| ≤ ∑ i ∈ s, |φ i ^ 2| := fun x =>
    Finset.single_le_sum (f := fun i => |φ i ^ 2|) (fun i _ => abs_nonneg _) (hs x)
  have h3 := (hμ.integralOp_spec h hmeas hb).2 (Ensembles.pure h v hv)
  have h5 := hμ.integralOp_comp_int h hm hs (fun i => φ i ^ 2)
  beta_reduce at h5
  rw [h5, trMul_sum] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.ofReal_re, Complex.re_sum] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trMul_smul, h.trMul_pure, Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

/-- **The inequality**: `‖(∫ g dE) v‖² ≤ ∫ g² dμ_{ρ_v}` for a bounded measurable `g` and a unit
vector `v ∈ V`. -/
theorem norm_integralOp_apply_sq_le {g : ℝ → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ x, |g x| ≤ c)
    (v : V) (hv : ‖j v‖ = 1) :
    ‖integralOp μ g (j v)‖ ^ 2 ≤ ∫ x, g x ^ 2 ∂μ (Ensembles.pure h v hv) := by
  set ρ := Ensembles.pure h v hv
  have := hμ.isProbabilityMeasure ρ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hg2 : ∀ x, |g x ^ 2| ≤ c ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
  have hI : 0 ≤ ∫ x, g x ^ 2 ∂μ ρ := integral_nonneg fun x => sq_nonneg _
  -- the step functions `⌊K g⌋ / K` with `K = k + 1`
  have key : ∀ k : ℕ, ‖integralOp μ g (j v)‖ ≤
      √(∫ x, g x ^ 2 ∂μ ρ + (2 * c + 1) * (1 / ((k : ℝ) + 1))) + 3 * (1 / ((k : ℝ) + 1)) := by
    intro k
    set K : ℝ := (k : ℝ) + 1
    have hK : 1 ≤ K := by simp [K]
    have hK0 : 0 < K := by linarith
    set m : ℝ → ℤ := fun x => ⌊K * g x⌋
    have hm : Measurable m := (hg.const_mul K).floor
    set N : ℤ := ⌈K * c⌉ + 1
    have hs : ∀ x, m x ∈ Finset.Icc (-N) N := fun x => by
      have h1 := abs_le.1 (hc x)
      have h2 := Int.floor_le (K * g x)
      have h3 := Int.lt_floor_add_one (K * g x)
      have h4 := Int.le_ceil (K * c)
      have h5 : K * g x ≤ K * c := mul_le_mul_of_nonneg_left h1.2 hK0.le
      have h6 : -(K * c) ≤ K * g x := by nlinarith
      rw [Finset.mem_Icc]
      constructor
      · have : ((-N : ℤ) : ℝ) < (m x : ℝ) + 1 := by push_cast [N]; linarith
        exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
      · have : (m x : ℝ) ≤ (N : ℝ) := by push_cast [N]; linarith
        exact_mod_cast this
    set f : ℝ → ℝ := fun x => (m x : ℝ) / K
    have hf : Measurable f := (measurable_of_countable (fun i : ℤ => (i : ℝ) / K)).comp hm
    have hfg : ∀ x, |g x - f x| ≤ 1 / K := fun x => by
      have h2 := Int.floor_le (K * g x)
      have h3 := Int.lt_floor_add_one (K * g x)
      have e : g x - f x = (K * g x - (m x : ℝ)) / K := by simp only [f]; field_simp
      rw [e, abs_div, abs_of_pos hK0]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hK0.le
    have hfc : ∀ x, |f x| ≤ c + 1 := fun x => by
      have h1 := abs_sub_abs_le_abs_sub (f x) (g x)
      rw [abs_sub_comm] at h1
      have h2 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
      linarith [hfg x, hc x]
    -- `‖(∫ g dE) v‖ ≤ ‖(∫ f dE) v‖ + 3 / K`
    have h1 : ‖integralOp μ g (j v)‖ ≤ ‖integralOp μ f (j v)‖ + 3 * (1 / K) := by
      have h2 : integralOp μ g = integralOp μ f + integralOp μ (g - f) := by
        rw [hμ.integralOp_sub h hg hc hf hfc, add_sub_cancel]
      have h3 := hμ.norm_integralOp_le h (hg.sub hf) hfg
      rw [h2, _root_.add_apply]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      calc ‖integralOp μ (g - f) (j v)‖ ≤ ‖integralOp μ (g - f)‖ * ‖j v‖ :=
            (integralOp μ (g - f)).le_opNorm _
        _ ≤ 3 * (1 / K) := by rw [hv, mul_one]; exact h3
    -- `‖(∫ f dE) v‖² ≤ ∫ f² ≤ ∫ g² + (2c + 1) / K`
    have h2 : ‖integralOp μ f (j v)‖ ^ 2 ≤ ∫ x, g x ^ 2 ∂μ ρ + (2 * c + 1) * (1 / K) := by
      have h3 := hμ.norm_integralOp_comp_int_sq_le h hm hs (fun i => (i : ℝ) / K) v hv
      refine h3.trans ?_
      have hf2 : ∀ x, f x ^ 2 ≤ g x ^ 2 + (2 * c + 1) * (1 / K) := fun x => by
        have h4 := abs_le.1 (hfg x)
        have h5 := abs_le.1 (hc x)
        have h6 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
        have h7 : 0 ≤ 1 / K := by positivity
        nlinarith
      calc ∫ x, f x ^ 2 ∂μ ρ ≤ ∫ x, (g x ^ 2 + (2 * c + 1) * (1 / K)) ∂μ ρ :=
            integral_mono (hμ.integrable (hf.pow_const 2) (c := (c + 1) ^ 2) (fun x => by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfc x) 2) ρ)
              ((hμ.integrable (hg.pow_const 2) hg2 ρ).add (integrable_const _)) hf2
        _ = _ := by
          rw [integral_add (hμ.integrable (hg.pow_const 2) hg2 ρ) (integrable_const _),
            integral_const, probReal_univ, one_smul]
    exact h1.trans (add_le_add (Real.le_sqrt_of_sq_le h2) le_rfl)
  have hlim : Tendsto (fun k : ℕ => √(∫ x, g x ^ 2 ∂μ ρ + (2 * c + 1) * (1 / ((k : ℝ) + 1))) +
      3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (√(∫ x, g x ^ 2 ∂μ ρ))) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := ((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := ∫ x, g x ^ 2 ∂μ ρ)).add (h0.const_mul (2 * c + 1)))).add
        (h0.const_mul 3)
    simpa using h1
  have h1 := ge_of_tendsto' hlim key
  calc ‖integralOp μ g (j v)‖ ^ 2 ≤ √(∫ x, g x ^ 2 ∂μ ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt hI

end IsRandomVariable

/-- `Aₙ = ∫ λ 1_{|λ| ≤ n} dE`. -/
def cutoffOp (μ : Ensembles j X → Measure ℝ) (n : ℕ) : H →L[ℂ] H :=
  integralOp μ ({x : ℝ | |x| ≤ n}.indicator id)

namespace IsRandomVariable

variable (h : IsStateSpace j X) (hμ : IsRandomVariable μ)
include h hμ

/-- **Lemma 6, the inequality.** `‖(Aₙ - Aₘ) ψ‖² ≤ ∫_{m < |λ| ≤ n} λ² dμ_{ρ_ψ}` for `n ≥ m` and a
unit vector `ψ ∈ V`. -/
theorem norm_cutoffOp_sub_sq_le {m n : ℕ} (hmn : m ≤ n) (v : V) (hv : ‖j v‖ = 1) :
    ‖(cutoffOp μ n - cutoffOp μ m) (j v)‖ ^ 2 ≤
      ∫ x in {x : ℝ | (m : ℝ) < |x| ∧ |x| ≤ n}, x ^ 2 ∂μ (Ensembles.pure h v hv) := by
  have hS : ∀ k : ℕ, MeasurableSet {x : ℝ | |x| ≤ k} := fun k =>
    measurableSet_le continuous_abs.measurable measurable_const
  have hb : ∀ k : ℕ, ∀ x, |{x : ℝ | |x| ≤ k}.indicator id x| ≤ k := fun k x => by
    by_cases hx : |x| ≤ k
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ k} from hx)]; exact hx
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ k} from hx), abs_zero]
      exact Nat.cast_nonneg k
  set S := {x : ℝ | |x| ≤ n} \ {x : ℝ | |x| ≤ m}
  have hSm : MeasurableSet S := (hS n).diff (hS m)
  have hsub : {x : ℝ | |x| ≤ m} ⊆ {x : ℝ | |x| ≤ n} := fun x (hx : |x| ≤ m) =>
    show |x| ≤ n from hx.trans (by exact_mod_cast hmn)
  have h1 : cutoffOp μ n - cutoffOp μ m = integralOp μ (S.indicator id) := by
    rw [cutoffOp, cutoffOp, ← hμ.integralOp_sub h (measurable_id.indicator (hS n)) (hb n)
      (measurable_id.indicator (hS m)) (hb m)]
    congr 1
    funext x
    by_cases hm' : |x| ≤ m
    · have hxS : x ∉ S := fun hx => hx.2 hm'
      rw [Pi.sub_apply, Set.indicator_of_mem (hsub hm'),
        Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ m} from hm'), sub_self,
        Set.indicator_of_notMem hxS]
    · by_cases hn' : |x| ≤ n
      · rw [Pi.sub_apply, Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ n} from hn'),
          Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ m} from hm'), sub_zero,
          Set.indicator_of_mem (show x ∈ S from ⟨hn', hm'⟩)]
      · rw [Pi.sub_apply, Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ n} from hn'),
          Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ m} from hm'), sub_zero,
          Set.indicator_of_notMem (show x ∉ S from fun hx => hn' hx.1)]
  have hbS : ∀ x, |S.indicator id x| ≤ n := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hx.1
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg n
  have h2 := hμ.norm_integralOp_apply_sq_le h (measurable_id.indicator hSm) hbS v hv
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  have hS' : S = {x : ℝ | (m : ℝ) < |x| ∧ |x| ≤ n} := by
    ext x
    change (|x| ≤ n ∧ ¬ |x| ≤ m) ↔ ((m : ℝ) < |x| ∧ |x| ≤ n)
    rw [not_le]
    exact and_comm
  rw [← hS', ← integral_indicator hSm]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

end IsRandomVariable

end QuantumEnsembles
