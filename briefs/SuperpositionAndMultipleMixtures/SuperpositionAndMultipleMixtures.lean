/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

/-
Superpositions correspond to multiple decompositions.
Technical brief by G. Carcassi for the Assumptions of Physics collaboration,
https://assumptionsofphysics.org/resources/briefs

A pure state `ϕ` is a superposition of `ψ₁` and `ψ₂` (QSUP-PUR) if and only if some mixed state
is both a mixture of `ψ₁` and `ψ₂` and a mixture of `ϕ` and some other state (QSUP-MIX).

Formalized here, for a complex inner product space `E` of any dimension, with pure states
`ρ_ψ = |ψ⟩⟨ψ| / ⟨ψ|ψ⟩` for nonzero `ψ`:
* `QSupPur`, `QSupMix`         the two conditions;
* `proj_add_proj_hat`          eq. (2): `|ϕ⟩⟨ϕ| + |ϕ̂⟩⟨ϕ̂| = 2|c₁|² |ψ₁⟩⟨ψ₁| + 2|c₂|² |ψ₂⟩⟨ψ₂|`;
* `QSupPur.qSupMix`            QSUP-PUR ⇒ QSUP-MIX, with the probabilities of eq. (3) and the
                               decompositions of eq. (4);
* `mem_span_of_mixture_eq`     the support argument: if a mixture with a positive weight on `ϕ`
                               is a mixture of `ψ₁` and `ψ₂`, then `ϕ ∈ span {ψ₁, ψ₂}`;
* `isMixed_mixture`            a mixture of two independent states is not pure;
* `QSupMix.qSupPur`            QSUP-MIX ⇒ QSUP-PUR;
* `qSupPur_iff_qSupMix`        Theorem 1, for `ϕ ≠ 0`;
* `isPositive_mixture`, `mixture_apply_mem_span`, `hasSum_inner_mixture`, `isDensity_mixture`
                               a convex combination of two pure states is positive, of finite
                               rank, and of trace one over any Hilbert basis: a density operator;
* `QSupMix.ne_zero`, `QSupMix.isDensity`
                               so the `ρ` of QSUP-MIX is a density operator.
* `classicalMixture_injective`, `not_cSupMix`
                               no classical superpositions: a mixture of Dirac measures determines
                               its weights, and the classical analogue of QSUP-MIX never holds.

QSUP-MIX ⇒ QSUP-PUR uses neither that `ρ` is mixed nor that the weight on the other state is
positive: the linear independence of `ψ₁` and `ψ₂` follows from `ρ_ϕ ∉ {ρ_ψ₁, ρ_ψ₂}`.
-/
public import ForMathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import ForPhyslib.QuantumMechanics.Wigner.Density
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

open scoped InnerProductSpace ComplexOrder
open InnerProductSpace QuantumMechanics.Wigner Submodule

@[expose] public noncomputable section

namespace SuperpositionAndMultipleMixtures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The pure state `ρ_ψ = |ψ⟩⟨ψ| / ⟨ψ|ψ⟩`; it is `0` at `ψ = 0`. -/
def pureState (ψ : E) : E →L[ℂ] E := (((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) • proj ψ

/-- A mixed state: an operator that is not a pure state. -/
def IsMixed (ρ : E →L[ℂ] E) : Prop := ∀ ψ : E, ψ ≠ 0 → ρ ≠ pureState ψ

/-- The mixture `p ρ_ψ + q ρ_χ`. -/
def mixture (p : ℝ) (ψ : E) (q : ℝ) (χ : E) : E →L[ℂ] E :=
  (p : ℂ) • pureState ψ + (q : ℂ) • pureState χ

/-- Condition QSUP-PUR: `|ϕ⟩ = c₁|ψ₁⟩ + c₂|ψ₂⟩` with `ψ₁, ψ₂` linearly independent and
`c₁, c₂ ≠ 0`. -/
def QSupPur (ϕ ψ₁ ψ₂ : E) : Prop :=
  LinearIndependent ℂ ![ψ₁, ψ₂] ∧ ∃ c₁ c₂ : ℂ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ϕ = c₁ • ψ₁ + c₂ • ψ₂

/-- Condition QSUP-MIX: a mixed state `ρ = p₁ ρ_ψ₁ + p₂ ρ_ψ₂ = p_ϕ ρ_ϕ + p_ϕ̂ ρ_ϕ̂` with
`ρ_ϕ ∉ {ρ_ψ₁, ρ_ψ₂}`, all weights in `(0, 1)` and `p₁ + p₂ = p_ϕ + p_ϕ̂ = 1`. -/
def QSupMix (ϕ ψ₁ ψ₂ : E) : Prop :=
  ∃ (p₁ p₂ q q' : ℝ) (ϕ' : E), ϕ' ≠ 0 ∧
    p₁ ∈ Set.Ioo 0 1 ∧ p₂ ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ q' ∈ Set.Ioo 0 1 ∧
    p₁ + p₂ = 1 ∧ q + q' = 1 ∧
    IsMixed (mixture p₁ ψ₁ p₂ ψ₂) ∧ mixture p₁ ψ₁ p₂ ψ₂ = mixture q ϕ q' ϕ' ∧
    pureState ϕ ≠ pureState ψ₁ ∧ pureState ϕ ≠ pureState ψ₂

/-! ### Pure states -/

lemma pureState_apply (ψ x : E) :
    pureState ψ x = ((((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪ψ, x⟫_ℂ) • ψ := by
  rw [pureState, smul_apply, proj_apply, smul_smul]

lemma pureState_apply_self {ψ : E} (hψ : ψ ≠ 0) : pureState ψ ψ = ψ := by
  have hn : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hψ).ne'
  have h : (((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp
    rfl
  rw [pureState_apply, h, one_smul]

lemma pureState_smul {c : ℂ} (hc : c ≠ 0) (ψ : E) : pureState (c • ψ) = pureState ψ := by
  have : ‖c‖ ^ 2 ≠ 0 := by positivity
  rw [pureState, pureState, proj_smul, smul_smul, ← Complex.ofReal_mul, norm_smul, mul_pow,
    mul_inv, mul_right_comm, inv_mul_cancel₀ this, one_mul]

/-- Two nonzero vectors with the same pure state are proportional. -/
lemma exists_eq_smul_of_pureState_eq {ϕ ψ : E} (hϕ : ϕ ≠ 0) (h : pureState ϕ = pureState ψ) :
    ∃ a : ℂ, ϕ = a • ψ := by
  refine ⟨(((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪ψ, ϕ⟫_ℂ, ?_⟩
  rw [← pureState_apply, ← h, pureState_apply_self hϕ]

/-- `⟪x, ρ_ψ x⟫ = |⟪ψ, x⟫|² / ‖ψ‖²`. -/
lemma re_inner_pureState_apply (ψ x : E) :
    (⟪x, pureState ψ x⟫_ℂ).re = ‖⟪ψ, x⟫_ℂ‖ ^ 2 / ‖ψ‖ ^ 2 := by
  rw [pureState, smul_apply, inner_smul_right, inner_proj_apply,
    ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]

lemma re_inner_mixture_apply (p : ℝ) (ψ : E) (q : ℝ) (χ : E) (x : E) :
    (⟪x, mixture p ψ q χ x⟫_ℂ).re =
      p * (‖⟪ψ, x⟫_ℂ‖ ^ 2 / ‖ψ‖ ^ 2) + q * (‖⟪χ, x⟫_ℂ‖ ^ 2 / ‖χ‖ ^ 2) := by
  rw [mixture, add_apply, inner_add_right, Complex.add_re,
    smul_apply, smul_apply, inner_smul_right,
    inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_inner_pureState_apply,
    re_inner_pureState_apply]

/-- The support argument: if a mixture with a positive weight on `ϕ` is a mixture of `ψ₁` and
`ψ₂`, then `ϕ` lies in the span of `ψ₁` and `ψ₂`. -/
theorem mem_span_of_mixture_eq {ϕ ϕ' ψ₁ ψ₂ : E} {q q' p₁ p₂ : ℝ} (hϕ : ϕ ≠ 0) (hq : 0 < q)
    (hq' : 0 ≤ q') (h : mixture q ϕ q' ϕ' = mixture p₁ ψ₁ p₂ ψ₂) :
    ϕ ∈ span ℂ {ψ₁, ψ₂} := by
  refine mem_span_of_forall_inner_eq_zero (Set.toFinite _) fun x hx => ?_
  have h0 : (⟪x, mixture q ϕ q' ϕ' x⟫_ℂ).re = 0 := by
    rw [h, re_inner_mixture_apply, hx ψ₁ (by simp), hx ψ₂ (by simp)]
    simp
  have hϕ2 : 0 < ‖ϕ‖ ^ 2 := by positivity
  have h1 : 0 ≤ ‖⟪ϕ, x⟫_ℂ‖ ^ 2 / ‖ϕ‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖⟪ϕ', x⟫_ℂ‖ ^ 2 / ‖ϕ'‖ ^ 2 := by positivity
  rw [re_inner_mixture_apply] at h0
  have e : ‖⟪ϕ, x⟫_ℂ‖ ^ 2 / ‖ϕ‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg hq' h2, mul_nonneg hq.le h1]
  simpa [hϕ2.ne'] using e

lemma pureState_eq_mixture (χ : E) : pureState χ = mixture 1 χ 0 χ := by
  simp [mixture]

/-- A mixture of two linearly independent states with positive weights is not pure. -/
theorem isMixed_mixture {ψ₁ ψ₂ : E} (hind : LinearIndependent ℂ ![ψ₁, ψ₂]) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) : IsMixed (mixture p₁ ψ₁ p₂ ψ₂) := by
  rw [LinearIndependent.pair_iff] at hind
  have hψ₁ : ψ₁ ≠ 0 := fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1
  have hψ₂ : ψ₂ ≠ 0 := fun h0 => one_ne_zero (hind 0 1 (by simp [h0])).2
  intro χ _ heq
  rw [pureState_eq_mixture] at heq
  have h₁ := mem_span_of_mixture_eq hψ₁ hp₁ hp₂.le heq
  have h₂ := mem_span_of_mixture_eq hψ₂ hp₂ hp₁.le
    (by rw [← heq, mixture, mixture, add_comm])
  rw [Set.pair_eq_singleton, mem_span_singleton] at h₁ h₂
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  have := hind b (-a) (by rw [smul_smul, smul_smul, neg_mul, neg_smul, mul_comm, add_neg_cancel])
  exact hψ₂ (by rw [this.1, zero_smul])

/-! ### QSUP-PUR implies QSUP-MIX -/

/-- `|ϕ̂⟩ = c₁|ψ₁⟩ - c₂|ψ₂⟩`. -/
abbrev hat (c₁ c₂ : ℂ) (ψ₁ ψ₂ : E) : E := c₁ • ψ₁ - c₂ • ψ₂

/-- Eq. (2): `|ϕ⟩⟨ϕ| + |ϕ̂⟩⟨ϕ̂| = 2|c₁|² |ψ₁⟩⟨ψ₁| + 2|c₂|² |ψ₂⟩⟨ψ₂|`. -/
theorem proj_add_proj_hat (c₁ c₂ : ℂ) (ψ₁ ψ₂ : E) :
    proj (c₁ • ψ₁ + c₂ • ψ₂) + proj (hat c₁ c₂ ψ₁ ψ₂) =
      ((2 * ‖c₁‖ ^ 2 : ℝ) : ℂ) • proj ψ₁ + ((2 * ‖c₂‖ ^ 2 : ℝ) : ℂ) • proj ψ₂ := by
  rw [hat, proj_add_add_proj_sub, proj_smul, proj_smul, smul_smul, smul_smul]
  push_cast
  rfl

/-- QSUP-PUR implies QSUP-MIX, with the weights of eq. (3) and the decompositions of eq. (4). -/
theorem QSupPur.qSupMix {ϕ ψ₁ ψ₂ : E} (h : QSupPur ϕ ψ₁ ψ₂) : QSupMix ϕ ψ₁ ψ₂ := by
  obtain ⟨hind₀, c₁, c₂, hc₁, hc₂, rfl⟩ := h
  have hind := LinearIndependent.pair_iff.mp hind₀
  have hψ₁ : ψ₁ ≠ 0 := fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1
  have hψ₂ : ψ₂ ≠ 0 := fun h0 => one_ne_zero (hind 0 1 (by simp [h0])).2
  have hϕ : c₁ • ψ₁ + c₂ • ψ₂ ≠ 0 := fun h0 => hc₁ (hind c₁ c₂ h0).1
  have hϕ' : hat c₁ c₂ ψ₁ ψ₂ ≠ 0 := fun h0 =>
    hc₁ (hind c₁ (-c₂) (by rw [neg_smul, ← sub_eq_add_neg]; exact h0)).1
  set ϕ := c₁ • ψ₁ + c₂ • ψ₂
  set ϕ' := hat c₁ c₂ ψ₁ ψ₂
  set N := ‖ϕ‖ ^ 2 + ‖ϕ'‖ ^ 2
  have hN : N = 2 * ‖c₁‖ ^ 2 * ‖ψ₁‖ ^ 2 + 2 * ‖c₂‖ ^ 2 * ‖ψ₂‖ ^ 2 := by
    have := parallelogram_law_with_norm ℂ (c₁ • ψ₁) (c₂ • ψ₂)
    simp only [N, ϕ, ϕ', hat, norm_smul] at this ⊢
    nlinarith [this]
  have hn : 0 < ‖ϕ‖ ^ 2 := by positivity
  have hn' : 0 < ‖ϕ'‖ ^ 2 := by positivity
  have hn₁ : 0 < 2 * ‖c₁‖ ^ 2 * ‖ψ₁‖ ^ 2 := by positivity
  have hn₂ : 0 < 2 * ‖c₂‖ ^ 2 * ‖ψ₂‖ ^ 2 := by positivity
  have hN0 : 0 < N := by positivity
  -- the mixture `ρ = (|ϕ⟩⟨ϕ| + |ϕ̂⟩⟨ϕ̂|) / N` and its two decompositions, eq. (4)
  have hϕc : (‖ϕ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hϕ).ne'
  have hϕ'c : (‖ϕ'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hϕ').ne'
  have hψ₁c : (‖ψ₁‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hψ₁).ne'
  have hψ₂c : (‖ψ₂‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hψ₂).ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hρϕ : mixture (‖ϕ‖ ^ 2 / N) ϕ (‖ϕ'‖ ^ 2 / N) ϕ' =
      ((N⁻¹ : ℝ) : ℂ) • (proj ϕ + proj ϕ') := by
    rw [mixture, pureState, pureState, smul_smul, smul_smul, smul_add]
    congr 2 <;> push_cast <;> field_simp
  have hρψ : mixture (2 * ‖c₁‖ ^ 2 * ‖ψ₁‖ ^ 2 / N) ψ₁ (2 * ‖c₂‖ ^ 2 * ‖ψ₂‖ ^ 2 / N) ψ₂ =
      ((N⁻¹ : ℝ) : ℂ) • (proj ϕ + proj ϕ') := by
    rw [proj_add_proj_hat, mixture, pureState, pureState, smul_smul, smul_smul, smul_add,
      smul_smul, smul_smul]
    congr 2 <;> push_cast <;> field_simp
  have hmem₁ : pureState ϕ ≠ pureState ψ₁ := fun heq => by
    obtain ⟨a, ha⟩ := exists_eq_smul_of_pureState_eq hϕ heq
    exact hc₂ (hind (c₁ - a) c₂ (by rw [sub_smul, ← ha, sub_add_eq_add_sub, sub_eq_zero])).2
  have hmem₂ : pureState ϕ ≠ pureState ψ₂ := fun heq => by
    obtain ⟨a, ha⟩ := exists_eq_smul_of_pureState_eq hϕ heq
    exact hc₁ (hind c₁ (c₂ - a) (by rw [sub_smul, ← ha, ← add_sub_assoc, sub_eq_zero])).1
  refine ⟨2 * ‖c₁‖ ^ 2 * ‖ψ₁‖ ^ 2 / N, 2 * ‖c₂‖ ^ 2 * ‖ψ₂‖ ^ 2 / N, ‖ϕ‖ ^ 2 / N,
    ‖ϕ'‖ ^ 2 / N, ϕ', hϕ', ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩,
    ⟨by positivity, ?_⟩, ?_, ?_, ?_, by rw [hρψ, hρϕ], hmem₁, hmem₂⟩
  · rw [div_lt_one hN0]; linarith
  · rw [div_lt_one hN0]; linarith
  · rw [div_lt_one hN0]; linarith
  · rw [div_lt_one hN0]; linarith
  · rw [← add_div, ← hN, div_self hN0.ne']
  · rw [← add_div, div_self hN0.ne']
  · exact isMixed_mixture hind₀ (by positivity) (by positivity)

/-! ### QSUP-MIX implies QSUP-PUR -/

/-- QSUP-MIX implies QSUP-PUR. -/
theorem QSupMix.qSupPur {ϕ ψ₁ ψ₂ : E} (hϕ : ϕ ≠ 0) (h : QSupMix ϕ ψ₁ ψ₂) : QSupPur ϕ ψ₁ ψ₂ := by
  obtain ⟨p₁, p₂, q, q', ϕ', -, -, -, hq, hq', -, -, -, heq, h₁, h₂⟩ := h
  obtain ⟨c₁, c₂, hc⟩ := mem_span_pair.mp (mem_span_of_mixture_eq hϕ hq.1 hq'.1.le heq.symm)
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hc
    have : c₂ ≠ 0 := by rintro rfl; simp [← hc] at hϕ
    exact h₂ (by rw [← hc, pureState_smul this])
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hc
    exact h₁ (by rw [← hc, pureState_smul hc₁])
  refine ⟨LinearIndependent.pair_iff.mpr fun s t hst => ?_, c₁, c₂, hc₁, hc₂, hc.symm⟩
  -- if `s ψ₁ + t ψ₂ = 0` nontrivially, then `ψ₂` and so `ϕ` lie on the line of `ψ₁`
  by_contra hne
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at hst
    rcases hst with hs | h0
    · exact hne ⟨hs, rfl⟩
    · rw [h0, smul_zero, zero_add] at hc
      exact h₂ (by rw [← hc, pureState_smul hc₂])
  have hψ : ψ₂ = (-(s / t)) • ψ₁ := by
    have e : t * -(s / t) = -s := by field_simp
    refine smul_right_injective E ht ?_
    simp only
    rw [smul_smul, e, neg_smul, eq_neg_iff_add_eq_zero, add_comm, hst]
  have hϕ₁ : ϕ = (c₁ + c₂ * -(s / t)) • ψ₁ := by
    rw [← hc, hψ, smul_smul, add_smul]
  have hne0 : c₁ + c₂ * -(s / t) ≠ 0 := by
    rintro h0
    rw [h0, zero_smul] at hϕ₁
    exact hϕ hϕ₁
  exact h₁ (by rw [hϕ₁, pureState_smul hne0])

/-- **Theorem 1.** QSUP-PUR and QSUP-MIX are equivalent. -/
theorem qSupPur_iff_qSupMix {ϕ ψ₁ ψ₂ : E} (hϕ : ϕ ≠ 0) :
    QSupPur ϕ ψ₁ ψ₂ ↔ QSupMix ϕ ψ₁ ψ₂ :=
  ⟨QSupPur.qSupMix, QSupMix.qSupPur hϕ⟩

/-! ### The mixtures are density operators -/

/-- A pure state is a positive operator. -/
lemma isPositive_pureState (ψ : E) : (pureState ψ : E →ₗ[ℂ] E).IsPositive := by
  have h : (0 : ℂ) ≤ (((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ (‖ψ‖ ^ 2)⁻¹)
  rw [pureState, ContinuousLinearMap.toLinearMap_smul]
  exact (isPositive_rankOne_self ψ).toLinearMap.smul_of_nonneg h

/-- A mixture with nonnegative weights is a positive operator. -/
theorem isPositive_mixture {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ψ χ : E) :
    (mixture p ψ q χ : E →ₗ[ℂ] E).IsPositive := by
  rw [mixture, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul]
  exact ((isPositive_pureState ψ).smul_of_nonneg (by exact_mod_cast hp)).add
    ((isPositive_pureState χ).smul_of_nonneg (by exact_mod_cast hq))

/-- A mixture of `ψ` and `χ` has finite rank: its range lies in `span {ψ, χ}`. -/
theorem mixture_apply_mem_span (p : ℝ) (ψ : E) (q : ℝ) (χ : E) (x : E) :
    mixture p ψ q χ x ∈ span ℂ {ψ, χ} := by
  rw [mixture, add_apply, smul_apply, smul_apply, pureState_apply, pureState_apply]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (subset_span (by simp))))
    (smul_mem _ _ (smul_mem _ _ (subset_span (by simp))))

/-- The trace of a pure state over a Hilbert basis: `∑ᵢ ⟪eᵢ, ρ_ψ eᵢ⟫ = 1`. -/
lemma hasSum_inner_pureState {ι : Type*} (b : HilbertBasis ι ℂ E) {ψ : E} (hψ : ψ ≠ 0) :
    HasSum (fun i => ⟪b i, pureState ψ (b i)⟫_ℂ) 1 := by
  have hn : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hψ).ne'
  convert (b.hasSum_inner_mul_inner ψ ψ).mul_left (((‖ψ‖ ^ 2)⁻¹ : ℝ) : ℂ) using 1
  · ext i
    rw [pureState_apply, inner_smul_right, mul_assoc]
  · rw [inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp
    rfl

/-- The trace of a mixture over any Hilbert basis: `∑ᵢ ⟪eᵢ, (p ρ_ψ + q ρ_χ) eᵢ⟫ = p + q`. With
positivity (`isPositive_mixture`), a mixture with `p + q = 1` is a density operator of trace one in
any Hilbert space, and trace class. -/
theorem hasSum_inner_mixture {ι : Type*} (b : HilbertBasis ι ℂ E) {ψ χ : E} (hψ : ψ ≠ 0)
    (hχ : χ ≠ 0) (p q : ℝ) :
    HasSum (fun i => ⟪b i, mixture p ψ q χ (b i)⟫_ℂ) (p + q) := by
  have h := ((hasSum_inner_pureState b hψ).mul_left (p : ℂ)).add
    ((hasSum_inner_pureState b hχ).mul_left (q : ℂ))
  rw [mul_one, mul_one] at h
  convert h using 2 with i
  rw [mixture, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_smul_right]

/-- In finite dimension, the trace of a pure state is one. -/
lemma trace_pureState [FiniteDimensional ℂ E] {ψ : E} (hψ : ψ ≠ 0) :
    LinearMap.trace ℂ E (pureState ψ) = 1 := by
  have hn : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hψ).ne'
  rw [pureState, ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rankOne,
    inner_self_eq_norm_sq_to_K, smul_eq_mul]
  push_cast
  field_simp
  rfl

/-- In finite dimension, a convex combination of two pure states is a density operator. -/
theorem isDensity_mixture [FiniteDimensional ℂ E] {ψ χ : E} (hψ : ψ ≠ 0) (hχ : χ ≠ 0) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) : IsDensity (mixture p ψ q χ) where
  isPositive := isPositive_mixture hp hq ψ χ
  trace_eq_one := by
    rw [mixture, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, map_smul, trace_pureState hψ,
      trace_pureState hχ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hpq,
      Complex.ofReal_one]

/-- In QSUP-MIX with `ϕ ≠ 0`, the vectors `ψ₁` and `ψ₂` are nonzero, as are `ϕ` and `ϕ̂`; so
both decompositions of `ρ` are convex combinations of two pure states, and `ρ` is a density
operator (`isPositive_mixture`, `hasSum_inner_mixture`, `isDensity_mixture`). -/
theorem QSupMix.ne_zero {ϕ ψ₁ ψ₂ : E} (hϕ : ϕ ≠ 0) (h : QSupMix ϕ ψ₁ ψ₂) : ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 :=
  ⟨by simpa using (h.qSupPur hϕ).1.ne_zero 0, by simpa using (h.qSupPur hϕ).1.ne_zero 1⟩

/-- In finite dimension, the mixed state `ρ` of QSUP-MIX is a density operator. -/
theorem QSupMix.isDensity [FiniteDimensional ℂ E] {ϕ ψ₁ ψ₂ : E} (hϕ : ϕ ≠ 0)
    (h : QSupMix ϕ ψ₁ ψ₂) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    IsDensity (mixture p₁ ψ₁ p₂ ψ₂) :=
  isDensity_mixture (h.ne_zero hϕ).1 (h.ne_zero hϕ).2 hp₁ hp₂ hp

/-! ### No classical superpositions

A classical state is a point `x` of a measurable space `X` in which points are measurable; an
ensemble is a measure on `X`, and the pure state of `x` is the Dirac measure `δ_x`. -/

section Classical

open MeasureTheory Measure
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The classical mixture `∑ₓ wₓ δ_x` of finitely many pure states with weights `w`. -/
def classicalMixture (w : X →₀ ℝ≥0∞) : Measure X := w.sum fun x a => a • dirac x

/-- The mixture gives the point `x` its weight: `(∑ᵧ w_y δ_y) {x} = wₓ`. -/
lemma classicalMixture_apply_singleton (w : X →₀ ℝ≥0∞) (x : X) :
    classicalMixture w {x} = w x := by
  rw [classicalMixture, Finsupp.sum, _root_.sum_apply]
  simp_rw [smul_apply, dirac_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x (fun y _ hyx => by simp [hyx])
    (fun hx => by simp [Finsupp.notMem_support_iff.mp hx])]
  simp

/-- The decomposition of a classical ensemble into pure states is unique: different mixtures of
classical states give different ensembles. -/
theorem classicalMixture_injective : Function.Injective (classicalMixture (X := X)) :=
  fun w v h => Finsupp.ext fun x => by
    rw [← classicalMixture_apply_singleton, h, classicalMixture_apply_singleton]

/-- The classical analogue of QSUP-MIX: an ensemble `ρ = p₁ δ_x₁ + p₂ δ_x₂ = q δ_y + q' δ_y'` that
is not pure, with `δ_y ∉ {δ_x₁, δ_x₂}`, all weights in `(0, 1)` and `p₁ + p₂ = q + q' = 1`. -/
def CSupMix (y x₁ x₂ : X) : Prop :=
  ∃ (p₁ p₂ q q' : ℝ≥0∞) (y' : X),
    p₁ ∈ Set.Ioo 0 1 ∧ p₂ ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ q' ∈ Set.Ioo 0 1 ∧
    p₁ + p₂ = 1 ∧ q + q' = 1 ∧
    (∀ z, p₁ • dirac x₁ + p₂ • dirac x₂ ≠ dirac z) ∧
    p₁ • dirac x₁ + p₂ • dirac x₂ = q • dirac y + q' • dirac y' ∧
    dirac y ≠ dirac x₁ ∧ dirac y ≠ dirac x₂

/-- **No classical superpositions.** The classical analogue of QSUP-MIX never holds: a mixture of
`δ_x₁` and `δ_x₂` gives no weight to a third point `y`, so it is not a mixture of `δ_y` and some
other state with a positive weight on `δ_y`. -/
theorem not_cSupMix (y x₁ x₂ : X) : ¬ CSupMix y x₁ x₂ := by
  rintro ⟨p₁, p₂, q, q', y', -, -, hq, -, -, -, -, heq, h₁, h₂⟩
  have hx₁ : x₁ ∉ ({y} : Set X) := fun h => h₁ (by rw [Set.mem_singleton_iff.mp h])
  have hx₂ : x₂ ∉ ({y} : Set X) := fun h => h₂ (by rw [Set.mem_singleton_iff.mp h])
  have h := congrArg (fun μ : Measure X => μ {y}) heq
  simp only [add_apply, smul_apply, dirac_apply, smul_eq_mul, Set.indicator_of_notMem hx₁,
    Set.indicator_of_notMem hx₂, Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply,
    mul_one, mul_zero, add_zero] at h
  have h0 : q + q' * ({y} : Set X).indicator 1 y' = 0 := h.symm
  exact hq.1.ne' (le_antisymm (le_self_add.trans h0.le) bot_le)

end Classical

end SuperpositionAndMultipleMixtures
