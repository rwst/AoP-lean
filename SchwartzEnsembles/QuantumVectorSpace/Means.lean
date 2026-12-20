/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Topology.Algebra.Module.LinearPMap
public import SchwartzEnsembles.QuantumVectorSpace.RandomVariable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Every statistical quantity is a mean of outcomes

Theorem 7 of the note "Statistical quantities and observables" (`book-problems/QM3/QM3-op2.tex`).

**Theorem 7.** A function `F` on the ensembles over `V` is a statistical quantity if and only if it
is the mean of a random variable on `V` with `∫ |λ| dμ_ρ < ∞` for every ensemble `ρ`.

**The proof of ⇒.** As in the note, `a(ρ) = ∫ |λ| dμ_ρ` is bounded by `K M_C(ρ)`, and then Theorem 2
applies. The note mixes countably many ensembles `ρₖ` on which `a` is large into one ensemble `ρ`
and uses `a(ρ) = ∑ₖ qₖ a(ρₖ)`. A random variable is only asked to respect finite mixtures; here
`ρ = qₖ ρₖ + (1 - qₖ) τₖ` with an ensemble `τₖ` gives `a(ρ) ≥ qₖ a(ρₖ)`, which is enough
(`IsStateSpace.exists_le_of_nonneg`). Countable mixtures of ensembles are ensembles when the means
`M_A` add up (`IsStateSpace.exists_hasSum_ensembles`).

**The proof of ⇐.** The note writes `F = Q₊ - Q₋` with `Q₊(ρ) = tr ((K + G) C ρ C†)` and
`Q₋(ρ) = K M_C(ρ)`, measures the self-adjoint operators `H₊ = (R C̄)* (R C̄)`,
`R = (K + G)^{1/2}`, and `H₋ = K C* C̄` with the spectral theorem, and tosses a coin. Here no
spectral theorem is used: one measurement with countably many outcomes does it. For a closed
operator `T` with the bounded approximations `Tₙ` (`LinearPMap.approx`), `‖Tₙ ψ‖² ↑ ‖T ψ‖²`, so the
increments `Pₙ = Tₙ† Tₙ - Tₙ₋₁† Tₙ₋₁` are positive with `∑ₙ tr (Pₙ ρ) = ∑ᵢ pᵢ ‖T ψᵢ‖²`. The effects
are `Pₙ / λₙ` for `T = R C̄` with the outcomes `λₙ`, `Pₙ' / λₙ'` for `T = √K C̄` with the outcomes
`-λₙ'`, and the rest with the outcome `0`, where `λₙ = 2ⁿ⁺² (‖Pₙ‖ + 1)` makes the effects add up
to at most one (`discreteRV`). `R C̄` is closed because `R ≥ 1` (`LinearPMap.IsClosed.compPMap`).

## Main definitions

* `discreteRV E S t`: the random variable with the outcomes `tₖ` and the effects `Eₖ`, and the
  outcome `0` with the effect `1 - S`, `S = ∑ₖ Eₖ`.

## Main results

* `IsStateSpace.exists_hasSum_ensembles`: countable mixtures of ensembles;
* `IsStateSpace.exists_le_of_nonneg`: a nonnegative function that respects mixing is at most
  `K M_C`;
* `IsStateSpace.statisticalQuantity_iff_mean`: **Theorem 7**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal ComplexOrder

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-! ### Countable mixtures -/

/-- **Countable mixtures of ensembles.** If `∑ₙ qₙ M_A(ρₙ) < ∞` for every `A ∈ 𝒜`, then
`∑ₙ qₙ ρₙ` is an ensemble over `V`. -/
theorem IsStateSpace.exists_hasSum_ensembles (h : IsStateSpace j X) (ρ : ℕ → Ensembles j X)
    {q : ℕ → ℝ} (hq0 : ∀ n, 0 ≤ q n) (hq : HasSum q 1)
    (hM : ∀ A ∈ algebra X, ∑' n, ENNReal.ofReal (q n) * meanSq j (j ∘ₗ A) (ρ n).1 ≠ ⊤) :
    ∃ σ : Ensembles j X, ∀ x, HasSum (fun n => (q n : ℂ) • (ρ n).1 x) (σ.1 x) := by
  have hs : Summable fun n => (q n : ℂ) • (ρ n).1 := by
    refine Summable.of_norm_bounded hq.summable fun n => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hq0 n)]
    exact mul_le_of_le_one_right (hq0 n) (ρ n).2.1.norm_le_one
  set S := ∑' n, (q n : ℂ) • (ρ n).1
  have hS : ∀ x, HasSum (fun n => (q n : ℂ) • (ρ n).1 x) (S x) := fun x =>
    hs.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
  have hS0 : 0 ≤ S := hs.hasSum.nonneg fun n =>
    smul_nonneg (by exact_mod_cast hq0 n) (ρ n).2.1.nonneg
  have htr : posTrace S = 1 := by
    have h1 := posTrace_conj_eq_tsum_posTrace hq0 (fun n => (ρ n).2.1.nonneg) hS 1
    simp only [one_mul, star_one, mul_one] at h1
    rw [h1]
    simp_rw [fun n => (ρ n).2.1.posTrace_eq_one, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq0 hq.summable, hq.tsum_eq, ENNReal.ofReal_one]
  have hD : IsDensityOperator S := isDensityOperator_iff.2 ⟨hS0, htr⟩
  refine ⟨⟨S, hD, fun A hA => ?_⟩, hS⟩
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
  rw [meanSq_eq_tsum_meanSq h.denseRange hB' hq0 (fun n => (ρ n).2.1) hS]
  exact hM A hA

/-! ### Theorem 7, ⇒ -/

/-- **A nonnegative function that respects mixing is at most `K M_C`**, for some `C ∈ 𝒜`. -/
theorem IsStateSpace.exists_le_of_nonneg (h : IsStateSpace j X) {G : Ensembles j X → ℝ}
    (hG : RespectsMixing G) (hG0 : ∀ ρ, 0 ≤ G ρ) :
    ∃ C ∈ algebra X, ∃ K : ℝ, ∀ ρ : Ensembles j X, G ρ ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal := by
  obtain ⟨C, hC, hC0, hmono, hdom⟩ := h.exists_seq_dominating
  have hC1 : ∀ n v, ‖j v‖ ≤ ‖j (C n v)‖ := fun n v => (hC0 v).trans (hmono v (Nat.zero_le n))
  by_contra! hcon
  choose ρ hρ using fun n => hcon (C n) (hC n) (4 ^ n)
  set M : ℕ → ℝ := fun n => (meanSq j (j ∘ₗ C n) (ρ n).1).toReal
  have hM : ∀ n, 1 ≤ M n := fun n => h.one_le_toReal_meanSq (hC n) (hC1 n) (ρ n)
  have hM0 : ∀ n, 0 < M n := fun n => one_pos.trans_le (hM n)
  -- the weights `qₙ ∝ 2⁻ⁿ / M_{Cₙ}(ρₙ)`
  set w : ℕ → ℝ := fun n => (1 / 2) ^ n / M n
  have hw0 : ∀ n, 0 < w n := fun n => div_pos (by positivity) (hM0 n)
  have hwle : ∀ n, w n ≤ (1 / 2) ^ n := fun n => div_le_self (by positivity) (hM n)
  have hws : Summable w :=
    Summable.of_nonneg_of_le (fun n => (hw0 n).le) hwle summable_geometric_two
  set W := ∑' n, w n
  have hW0 : 0 < W := hws.tsum_pos (fun n => (hw0 n).le) 0 (hw0 0)
  have hW2 : W ≤ 2 :=
    (hws.tsum_le_tsum hwle summable_geometric_two).trans_eq tsum_geometric_two
  set q : ℕ → ℝ := fun n => w n / W
  have hq0 : ∀ n, 0 ≤ q n := fun n => div_nonneg (hw0 n).le hW0.le
  have hq : HasSum q 1 := by
    have h1 := hws.hasSum.div_const W
    rwa [div_self hW0.ne'] at h1
  have hq1 : ∀ n, q n < 1 := fun n => by
    rw [div_lt_one hW0]
    calc w n < w n + w (n + 1) := lt_add_of_pos_right _ (hw0 _)
      _ = ∑ i ∈ {n, n + 1}, w i := by rw [Finset.sum_pair (by omega)]
      _ ≤ W := hws.sum_le_tsum _ fun i _ => (hw0 i).le
  -- mixtures with weights at most `a qₙ` are ensembles
  have hfin : ∀ (a : ℝ) (r : ℕ → ℝ), (∀ m, 0 ≤ r m) → (∀ m, r m ≤ a * q m) →
      ∀ A ∈ algebra X, ∑' m, ENNReal.ofReal (r m) * meanSq j (j ∘ₗ A) (ρ m).1 ≠ ⊤ := by
    intro a r hr0 hra A hA
    obtain ⟨k, c, hc0, hk⟩ := hdom A hA
    have hle : ∀ m ≥ k, (meanSq j (j ∘ₗ A) (ρ m).1).toReal ≤ c ^ 2 * M m := fun m hm => by
      have h1 : meanSq j (j ∘ₗ A) (ρ m).1 ≤ meanSq j (j ∘ₗ ((c : ℂ) • C m)) (ρ m).1 :=
        meanSq_mono (fun v => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
            norm_smul, Complex.norm_of_nonneg hc0]
          exact (hk v).trans (mul_le_mul_of_nonneg_left (hmono v hm) hc0)) _
      rw [meanSq_smul h (ρ m).2 (hC m), ← ofReal_norm, Complex.norm_of_nonneg hc0,
        ← ENNReal.ofReal_pow hc0] at h1
      have h2 := ENNReal.toReal_mono (by have := (ρ m).2.2 _ (hC m); finiteness) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    have hsum : Summable fun m => r m * (meanSq j (j ∘ₗ A) (ρ m).1).toReal := by
      refine Summable.of_norm_bounded_eventually_nat
        (summable_geometric_two.mul_left (a * c ^ 2 / W)) ?_
      filter_upwards [eventually_ge_atTop k] with m hm
      rw [Real.norm_of_nonneg (mul_nonneg (hr0 m) ENNReal.toReal_nonneg)]
      calc r m * (meanSq j (j ∘ₗ A) (ρ m).1).toReal ≤ (a * q m) * (c ^ 2 * M m) :=
            mul_le_mul (hra m) (hle m hm) ENNReal.toReal_nonneg ((hr0 m).trans (hra m))
        _ = a * c ^ 2 / W * (1 / 2) ^ m := by
            simp only [q, w]
            field_simp [(hM0 m).ne']
    have h1 : ∀ m, ENNReal.ofReal (r m) * meanSq j (j ∘ₗ A) (ρ m).1 =
        ENNReal.ofReal (r m * (meanSq j (j ∘ₗ A) (ρ m).1).toReal) := fun m => by
      rw [ENNReal.ofReal_mul (hr0 m), ENNReal.ofReal_toReal ((ρ m).2.2 A hA)]
    rw [tsum_congr h1, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (hr0 m) ENNReal.toReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨σ, hσ⟩ := h.exists_hasSum_ensembles ρ hq0 hq (hfin 1 q hq0 fun m => by rw [one_mul])
  -- `σ = qₙ ρₙ + (1 - qₙ) τₙ`, so `G(σ) ≥ qₙ G(ρₙ)`
  have hmain : ∀ n, q n * G (ρ n) ≤ G σ := fun n => by
    have hqn : 0 < 1 - q n := sub_pos.2 (hq1 n)
    set q' : ℕ → ℝ := fun m => (if m = n then 0 else q m) / (1 - q n)
    have hq'0 : ∀ m, 0 ≤ q' m := fun m =>
      div_nonneg (by split_ifs; exacts [le_rfl, hq0 m]) hqn.le
    have hq' : HasSum q' 1 := by
      have h1 : HasSum (fun m => if m = n then 0 else q m) (1 - q n) := by
        have h2 := hasSum_ite_mem_zero hq {n}
        simpa using h2
      have h2 := h1.div_const (1 - q n)
      rwa [div_self hqn.ne'] at h2
    obtain ⟨τ, hτ⟩ := h.exists_hasSum_ensembles ρ hq'0 hq'
      (hfin (1 / (1 - q n)) q' hq'0 fun m => by
        simp only [q']
        split_ifs
        · rw [zero_div]; exact mul_nonneg (by positivity) (hq0 m)
        · rw [div_eq_inv_mul, one_div])
    have hst : σ.1 = ((q n : ℝ) : ℂ) • (ρ n).1 + ((1 - q n : ℝ) : ℂ) • τ.1 := by
      ext x
      refine (hσ x).unique ?_
      have h1 := (hτ x).const_smul (((1 - q n : ℝ)) : ℂ)
      have h2 := hasSum_ite_eq n (((q n : ℝ) : ℂ) • (ρ n).1 x)
      convert h2.add h1 using 1
      funext m
      by_cases hm : m = n
      · subst hm; simp [q']
      · simp only [q', hm, ↓reduceIte, zero_add, smul_smul, ← Complex.ofReal_mul]
        congr 2
        field_simp
    have h1 := hG (ρ n) τ σ (q n) (hq0 n) (hq1 n).le hst
    rw [h1]
    exact le_add_of_nonneg_right (mul_nonneg hqn.le (hG0 τ))
  -- but `qₙ G(ρₙ) > 2ⁿ / W ≥ 2ⁿ⁻¹`
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * G σ) one_lt_two
  have h1 : q n * (4 ^ n * M n) = 2 ^ n / W := by
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    simp only [q, w]
    rw [h4, one_div_pow]
    field_simp [(hM0 n).ne']
  have h2 : 2 ^ n / 2 ≤ 2 ^ n / W := div_le_div_of_nonneg_left (by positivity) hW0 hW2
  have h3 : q n * (4 ^ n * M n) ≤ q n * G (ρ n) :=
    mul_le_mul_of_nonneg_left (hρ n).le (hq0 n)
  linarith [hmain n]

variable {μ : Ensembles j X → Measure ℝ}

/-- **Theorem 7, ⇒.** The mean of a random variable with `∫ |λ| dμ_ρ < ∞` on every ensemble is a
statistical quantity. -/
theorem IsStateSpace.continuous_mean (h : IsStateSpace j X) (hμ : IsRandomVariable μ)
    (hint : ∀ ρ, Integrable (fun x => x) (μ ρ)) : Continuous fun ρ => ∫ x, x ∂μ ρ := by
  have ha := hμ.respectsMixing (f := fun x => |x|) fun ρ => (hint ρ).abs
  obtain ⟨C, hC, K, hK⟩ := h.exists_le_of_nonneg ha fun ρ => integral_nonneg fun x => abs_nonneg x
  have hb : ∃ C ∈ algebra X, ∃ K : ℝ, ∀ ρ : Ensembles j X,
      |∫ x, x ∂μ ρ| ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal :=
    ⟨C, hC, K, fun ρ => abs_integral_le_integral_abs.trans (hK ρ)⟩
  exact ((h.statisticalQuantity_tfae (hμ.respectsMixing hint)).out 1 2).2 hb

/-! ### Discrete random variables -/

/-- `tr (A τ) = t tr (A ρ) + (1 - t) tr (A σ)` for `τ = t ρ + (1 - t) σ`. -/
lemma trMul_mix {ρ σ τ : Ensembles j X} {t : ℝ}
    (hτ : τ.1 = (t : ℂ) • ρ.1 + ((1 - t : ℝ) : ℂ) • σ.1) (A : H →L[ℂ] H) :
    trMul A τ = t * trMul A ρ + (1 - t : ℝ) * trMul A σ := by
  have h1 : ofOperator τ.1 τ.isTraceClass = (t : ℂ) • ofOperator ρ.1 ρ.isTraceClass +
      ((1 - t : ℝ) : ℂ) • ofOperator σ.1 σ.isTraceClass := Subtype.ext hτ
  change tracePairingContinuousLinearMap A (ofOperator τ.1 τ.isTraceClass) = _
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma re_trMul_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) (ρ : Ensembles j X) : 0 ≤ (trMul A ρ).re := by
  rw [trMul_eq, trace_mul_eq_posTrace hA ρ.2.1.nonneg ρ.isTraceClass, Complex.ofReal_re]
  exact ENNReal.toReal_nonneg

/-- **A discrete random variable**: the outcome `t k` with the effect `E k`, and the outcome `0`
with the effect `1 - S`, where `S = ∑ₖ E k`. -/
def discreteRV (E : κ → H →L[ℂ] H) (S : H →L[ℂ] H) (t : κ → ℝ) (ρ : Ensembles j X) :
    Measure ℝ :=
  ENNReal.ofReal (1 - (trMul S ρ).re) • Measure.dirac 0 +
    Measure.sum fun k => ENNReal.ofReal (trMul (E k) ρ).re • Measure.dirac (t k)

section Discrete

variable {E : κ → H →L[ℂ] H} {S : H →L[ℂ] H} (hE : ∀ k, 0 ≤ E k) (hS : HasSum E S)
  (hS1 : ‖S‖ ≤ 1) (t : κ → ℝ)

include hS in
lemma hasSum_re_trMul (ρ : Ensembles j X) :
    HasSum (fun k => (trMul (E k) ρ).re) (trMul S ρ).re :=
  Complex.hasSum_re (hS.mapL (trMulCLM ρ))

include hS1 in
lemma re_trMul_le_one (ρ : Ensembles j X) : (trMul S ρ).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((norm_trMul_le S ρ).trans hS1)

include hE hS hS1 in
/-- The discrete random variable is a random variable. -/
theorem isRandomVariable_discreteRV :
    IsRandomVariable (discreteRV (j := j) (X := X) E S t) := by
  have hw : ∀ k (ρ : Ensembles j X), 0 ≤ (trMul (E k) ρ).re := fun k ρ => re_trMul_nonneg (hE k) ρ
  have hs0 : ∀ ρ : Ensembles j X, 0 ≤ (trMul S ρ).re := fun ρ =>
    (hasSum_re_trMul hS ρ).nonneg fun k => hw k ρ
  have hs1 := re_trMul_le_one hS1 (j := j) (X := X)
  refine ⟨fun ρ => ⟨?_⟩, fun ρ σ τ s h0 h1 hτ => ?_⟩
  · rw [discreteRV, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.sum_apply _ MeasurableSet.univ,
      measure_univ, smul_eq_mul, mul_one]
    simp_rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hw k ρ) (hasSum_re_trMul hS ρ).summable,
      (hasSum_re_trMul hS ρ).tsum_eq, ← ENNReal.ofReal_add (sub_nonneg.2 (hs1 ρ)) (hs0 ρ),
      sub_add_cancel, ENNReal.ofReal_one]
  · have hmix : ∀ A : H →L[ℂ] H,
        (trMul A τ).re = s * (trMul A ρ).re + (1 - s) * (trMul A σ).re := fun A => by
      rw [trMul_mix hτ A, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ENNReal.ofReal (s * a + (1 - s) * b) =
        ENNReal.ofReal s * ENNReal.ofReal a + ENNReal.ofReal (1 - s) * ENNReal.ofReal b :=
      fun a b ha hb => by
        rw [ENNReal.ofReal_add (mul_nonneg h0 ha) (mul_nonneg (sub_nonneg.2 h1) hb),
          ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (sub_nonneg.2 h1)]
    have h2 : 1 - (trMul S τ).re = s * (1 - (trMul S ρ).re) + (1 - s) * (1 - (trMul S σ).re) := by
      rw [hmix]; ring
    ext B hB
    simp only [discreteRV, FunLike.coe_add, Pi.add_apply, smul_apply, Measure.sum_apply _ hB,
      smul_eq_mul]
    rw [h2, key _ _ (sub_nonneg.2 (hs1 ρ)) (sub_nonneg.2 (hs1 σ))]
    simp_rw [hmix, key _ _ (hw _ ρ) (hw _ σ), add_mul, tsum_add, mul_assoc,
      ENNReal.tsum_mul_left]
    ring

include hE in
/-- The mean of the discrete random variable. -/
theorem integrable_discreteRV [Countable κ] (ρ : Ensembles j X)
    (hsum : Summable fun k => (trMul (E k) ρ).re * |t k|) :
    Integrable (fun x => x) (discreteRV E S t ρ) ∧
      ∫ x, x ∂discreteRV E S t ρ = ∑' k, (trMul (E k) ρ).re * t k := by
  have hw : ∀ k, 0 ≤ (trMul (E k) ρ).re := fun k => re_trMul_nonneg (hE k) ρ
  have hi0 : Integrable (fun x : ℝ => x)
      (ENNReal.ofReal (1 - (trMul S ρ).re) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hik : ∀ k, Integrable (fun x : ℝ => x)
      (ENNReal.ofReal (trMul (E k) ρ).re • Measure.dirac (t k)) := fun k =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable (fun x : ℝ => x)
      (Measure.sum fun k => ENNReal.ofReal (trMul (E k) ρ).re • Measure.dirac (t k)) := by
    refine integrable_sum_measure_iff.2 ⟨hik, hsum.congr fun k => ?_⟩
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), Real.norm_eq_abs,
      smul_eq_mul]
  refine ⟨hi0.add_measure hi1, ?_⟩
  rw [discreteRV, integral_add_measure hi0 hi1, integral_smul_measure, integral_dirac, smul_zero,
    zero_add, integral_sum_measure hi1]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]

end Discrete

/-! ### The increments of the bounded approximations -/

/-- **The increments of the bounded approximations of `R C̄`.** For `C ∈ 𝒜` and a bounded operator
`R` that is bounded below there are positive operators `Pₙ` with
`∑ₙ tr (Pₙ ρ) = tr (R† R C ρ C†)` for every ensemble `ρ`. -/
theorem IsStateSpace.exists_increments (h : IsStateSpace j X) {C : Module.End ℂ V}
    (hC : C ∈ algebra X) (R : H →L[ℂ] H) {c : ℝ≥0} (hR : AntilipschitzWith c R) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, 0 ≤ P n) ∧ ∀ ρ : Ensembles j X,
      HasSum (fun n => (trMul (P n) ρ).re)
        (trace (star R * R * filtered j (j ∘ₗ C) ρ.1)
          (h.isTraceClass_mul_filtered ρ.2 hC _)).re := by
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hC
  set T := (R : H →ₗ[ℂ] H).compPMap (closureOp j (j ∘ₗ C))
  have hT : T.IsClosed := (isClosed_closureOp h.denseRange hB').compPMap R hR
  have hd : Dense (T.domain : Set H) := dense_domain_closureOp h.denseRange hB'
  have hTv : ∀ v : V, ∃ hv : j v ∈ T.domain, T ⟨j v, hv⟩ = R (j (C v)) := fun v => by
    obtain ⟨hv, hv'⟩ := exists_mem_closureOp h.denseRange hB' v
    exact ⟨hv, by change R (closureOp j (j ∘ₗ C) ⟨j v, hv⟩) = _; rw [hv']; rfl⟩
  set A : ℕ → H →L[ℂ] H := fun n => T.approx (scale n)
  set W : ℕ → H →L[ℂ] H := fun n => star (A n) * A n
  have hsq : ∀ (B : H →L[ℂ] H) (x : H), ⟪x, (star B * B) x⟫_ℂ = ((‖B x‖ ^ 2 : ℝ) : ℂ) :=
    fun B x => by
      rw [show (star B * B) x = star B (B x) from rfl, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
  have hmono : ∀ n x, ‖A n x‖ ≤ ‖A (n + 1) x‖ := fun n x =>
    hT.norm_approx_anti (scale_pos (n + 1)) (antitone_scale (Nat.le_succ n)) x
  let P : ℕ → H →L[ℂ] H := fun n => match n with
    | 0 => W 0
    | n + 1 => W (n + 1) - W n
  have hP : ∀ n, 0 ≤ P n := by
    rintro (_ | n)
    · exact star_mul_self_nonneg (A 0)
    · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨(IsSelfAdjoint.star_mul_self _).sub (IsSelfAdjoint.star_mul_self _), fun x => ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf, ← inner_conj_symm, RCLike.conj_re]
      change 0 ≤ RCLike.re ⟪x, (W (n + 1) - W n) x⟫_ℂ
      rw [show (W (n + 1) - W n) x = W (n + 1) x - W n x from rfl, inner_sub_right, map_sub,
        hsq, hsq]
      change 0 ≤ (‖A (n + 1) x‖ ^ 2 : ℝ) - ‖A n x‖ ^ 2
      have := hmono n x
      nlinarith [norm_nonneg (A n x)]
  have hPW : ∀ N, ∑ n ∈ Finset.range (N + 1), P n = W N := by
    intro N
    induction N with
    | zero => simp [P]
    | succ N ih => rw [Finset.sum_range_succ, ih]; simp [P]
  refine ⟨P, hP, fun ρ => ?_⟩
  obtain ⟨κ', _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hp0 := fun i => (hp i).le
  -- `tr (W_N ρ) = ∑ᵢ pᵢ ‖A_N vᵢ‖²` and the limit `∑ᵢ pᵢ ‖R C vᵢ‖²`
  have hWN : ∀ N, HasSum (fun i => p i * ‖A N (j (v i))‖ ^ 2) (trMul (W N) ρ).re := fun N => by
    refine (Complex.hasSum_re (h.hasSum_trMul ρ (W N) hp0 hdec)).congr_fun fun i => ?_
    rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlim : HasSum (fun i => p i * ‖R (j (C (v i)))‖ ^ 2)
      (trace (star R * R * filtered j (j ∘ₗ C) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hC _)).re := by
    refine (Complex.hasSum_re (h.hasSum_trace_mul_filtered ρ.2 hC (star R * R) hp0 hdec)).congr_fun
      fun i => ?_
    rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpt : ∀ i, Tendsto (fun N => p i * ‖A N (j (v i))‖ ^ 2) atTop
      (𝓝 (p i * ‖R (j (C (v i)))‖ ^ 2)) := fun i => by
    obtain ⟨hv, hv'⟩ := hTv (v i)
    have h1 := hT.iSup_enorm_approx hd scale_pos antitone_scale tendsto_scale (j (v i))
    rw [LinearPMap.enormSq_of_mem hv, hv'] at h1
    have h2 : Monotone fun N => ‖A N (j (v i))‖ₑ ^ 2 := monotone_nat_of_le_succ fun N => by
      gcongr; exact eNorm_le_iff_norm_le.2 (hmono N _)
    have h3 := (ENNReal.tendsto_toReal (by rw [← h1]; exact
      (h1 ▸ (by simp : ‖R (j (C (v i)))‖ₑ ^ 2 ≠ ⊤)))).comp (h1 ▸ tendsto_atTop_iSup h2)
    simp only [Function.comp_def, ENNReal.toReal_pow, toReal_eNorm] at h3
    exact h3.const_mul (p i)
  have hconv := tendsto_tsum_of_dominated_convergence hlim.summable hpt
    (.of_forall fun N i => by
      obtain ⟨hv, hv'⟩ := hTv (v i)
      have h1 := hT.norm_approx_le (scale_pos N) ⟨j (v i), hv⟩
      rw [hv'] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (hp0 i) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hp0 i))
  simp_rw [fun N => (hWN N).tsum_eq, hlim.tsum_eq] at hconv
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => re_trMul_nonneg (hP n) ρ),
    ← tendsto_add_atTop_iff_nat 1]
  refine hconv.congr fun N => ?_
  rw [← hPW N, trMul_sum, Complex.re_sum]

/-! ### Theorem 7 -/

/-- `R = √B` for a self-adjoint `B ≥ 1`: `R† R = B` and `‖x‖ ≤ ‖R x‖`. -/
lemma exists_sqrt_of_one_le {B : H →L[ℂ] H} (hB : IsSelfAdjoint B)
    (h1 : ∀ x, ‖x‖ ^ 2 ≤ RCLike.re ⟪x, B x⟫_ℂ) :
    ∃ R : H →L[ℂ] H, star R * R = B ∧ AntilipschitzWith 1 R := by
  have hB0 : 0 ≤ B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hB, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf, ← inner_conj_symm, RCLike.conj_re]
    exact (sq_nonneg _).trans (h1 x)
  refine ⟨CFC.sqrt B, ?_, ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_⟩
  · rw [(CFC.sqrt_nonneg B).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self B hB0]
  · have h2 := h1 x
    rw [ContinuousLinearMap.re_inner_apply_self_eq hB0] at h2
    rw [NNReal.coe_one, one_mul]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h2

/-- **Theorem 7, ⇐.** Every statistical quantity is the mean of a random variable with
`∫ |λ| dμ_ρ < ∞` on every ensemble. -/
theorem IsStateSpace.exists_isRandomVariable_mean (h : IsStateSpace j X) {F : Ensembles j X → ℝ}
    (hF : RespectsMixing F) (hc : Continuous F) :
    ∃ μ : Ensembles j X → Measure ℝ, IsRandomVariable μ ∧
      ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ := by
  obtain ⟨C, hC, G, hG, hFG⟩ := ((h.statisticalQuantity_tfae hF).out 1 3).1 hc
  set K : ℝ := ‖G‖ + 1
  set Bm : H →L[ℂ] H := (K : ℝ) • (1 : H →L[ℂ] H)
  set Bp : H →L[ℂ] H := G + Bm
  have hBm : IsSelfAdjoint Bm := (IsSelfAdjoint.all K).smul (IsSelfAdjoint.one _)
  have hBmx : ∀ x, RCLike.re ⟪x, Bm x⟫_ℂ = K * ‖x‖ ^ 2 := fun x => by
    rw [show Bm x = (K : ℂ) • x from (Complex.coe_smul K x).symm, inner_smul_right,
      show RCLike.re ((K : ℂ) * ⟪x, x⟫_ℂ) = K * RCLike.re ⟪x, x⟫_ℂ from Complex.re_ofReal_mul _ _,
      inner_self_eq_norm_sq]
  have hGx : ∀ x, -(‖G‖ * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, G x⟫_ℂ := fun x => by
    have h1 := (RCLike.abs_re_le_norm ⟪x, G x⟫_ℂ).trans (norm_inner_le_norm x (G x))
    have h2 := G.le_opNorm x
    have h3 := abs_le.1 h1
    nlinarith [norm_nonneg x, norm_nonneg (G x)]
  obtain ⟨Rp, hRp, hRp1⟩ := exists_sqrt_of_one_le (B := Bp) (hG.add hBm) fun x => by
    rw [show Bp x = G x + Bm x from rfl, inner_add_right, map_add, hBmx]
    nlinarith [hGx x, sq_nonneg ‖x‖]
  obtain ⟨Rm, hRm, hRm1⟩ := exists_sqrt_of_one_le (B := Bm) hBm fun x => by
    rw [hBmx]
    nlinarith [sq_nonneg ‖x‖, norm_nonneg G]
  obtain ⟨Pp, hPp0, hPp⟩ := h.exists_increments hC Rp hRp1
  obtain ⟨Pm, hPm0, hPm⟩ := h.exists_increments hC Rm hRm1
  -- `F = Q₊ - Q₋`
  have hQ : ∀ ρ : Ensembles j X,
      (trace (star Rp * Rp * filtered j (j ∘ₗ C) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hC _)).re -
        (trace (star Rm * Rm * filtered j (j ∘ₗ C) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hC _)).re =
          F ρ := fun ρ => by
    obtain ⟨hT, hFρ⟩ := hFG ρ
    have h1 := congrArg (fun f => f (ofOperator _ (h.isTraceClass_filtered ρ.2 hC)))
      (map_sub (tracePairingContinuousLinearMap (H := H)) (star Rp * Rp) (star Rm * Rm))
    simp only [_root_.sub_apply] at h1
    change trace ((star Rp * Rp - star Rm * Rm) * filtered j (j ∘ₗ C) ρ.1) _ =
      trace (star Rp * Rp * filtered j (j ∘ₗ C) ρ.1) _ -
        trace (star Rm * Rm * filtered j (j ∘ₗ C) ρ.1) _ at h1
    rw [← Complex.sub_re, ← h1, ← Complex.ofReal_re (F ρ), hFρ]
    congr 1
    exact trace_transport (by rw [hRp, hRm, add_sub_cancel_right]) _
  -- the outcomes and the effects
  set lp : ℕ → ℝ := fun n => 2 ^ (n + 2) * (‖Pp n‖ + 1)
  set lm : ℕ → ℝ := fun n => 2 ^ (n + 2) * (‖Pm n‖ + 1)
  have hlp : ∀ n, 0 < lp n := fun n => by positivity
  have hlm : ∀ n, 0 < lm n := fun n => by positivity
  set E : ℕ ⊕ ℕ → H →L[ℂ] H := Sum.elim (fun n => (((lp n)⁻¹ : ℝ) : ℂ) • Pp n)
    (fun n => (((lm n)⁻¹ : ℝ) : ℂ) • Pm n)
  set t : ℕ ⊕ ℕ → ℝ := Sum.elim lp fun n => -lm n
  have hE : ∀ k, 0 ≤ E k := by
    rintro (n | n)
    · exact smul_nonneg (by exact_mod_cast (inv_pos.2 (hlp n)).le) (hPp0 n)
    · exact smul_nonneg (by exact_mod_cast (inv_pos.2 (hlm n)).le) (hPm0 n)
  set g : ℕ → ℝ := fun n => (1 / 2) ^ (n + 2)
  have hnorm : ∀ (Q : H →L[ℂ] H) n, ‖(((2 ^ (n + 2) * (‖Q‖ + 1) : ℝ)⁻¹ : ℝ) : ℂ) • Q‖ ≤ g n :=
    fun Q n => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖Q‖ ≤ ‖Q‖ + 1 := by linarith
      calc (2 ^ (n + 2) * (‖Q‖ + 1))⁻¹ * ‖Q‖ ≤ (2 ^ (n + 2) * (‖Q‖ + 1))⁻¹ * (‖Q‖ + 1) := by
            gcongr
        _ = g n := by simp only [g]; rw [one_div_pow]; field_simp
  have hg : HasSum g (1 / 2) := by
    have h1 := hasSum_geometric_two.mul_left (1 / 4)
    convert h1 using 1
    · funext n; simp only [g, pow_add]; ring
    · norm_num
  have hEg : ∀ k, ‖E k‖ ≤ Sum.elim g g k := by
    rintro (n | n)
    · exact hnorm (Pp n) n
    · exact hnorm (Pm n) n
  have hEs : Summable E :=
    Summable.of_norm_bounded (Summable.sum (Sum.elim g g) hg.summable hg.summable) hEg
  set S := ∑' k, E k
  have hS : HasSum E S := hEs.hasSum
  have hS1 : ‖S‖ ≤ 1 := by
    have := hS.norm_le_of_bounded (HasSum.sum (f := Sum.elim g g) hg hg) hEg
    linarith
  refine ⟨discreteRV E S t, isRandomVariable_discreteRV hE hS hS1 t, fun ρ => ?_⟩
  -- the mean
  have hep : ∀ n, (trMul (E (.inl n)) ρ).re * t (.inl n) = (trMul (Pp n) ρ).re := fun n => by
    change (trMul ((((lp n)⁻¹ : ℝ) : ℂ) • Pp n) ρ).re * lp n = _
    rw [trMul_smul, Complex.re_ofReal_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ (hlp n).ne',
      one_mul]
  have hem : ∀ n, (trMul (E (.inr n)) ρ).re * t (.inr n) = -(trMul (Pm n) ρ).re := fun n => by
    change (trMul ((((lm n)⁻¹ : ℝ) : ℂ) • Pm n) ρ).re * -lm n = _
    rw [trMul_smul, Complex.re_ofReal_mul, mul_neg, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (hlm n).ne', one_mul]
  have habs : ∀ k, (trMul (E k) ρ).re * |t k| = |(trMul (E k) ρ).re * t k| := fun k => by
    rw [abs_mul, abs_of_nonneg (re_trMul_nonneg (hE k) ρ)]
  have hsum : Summable fun k => (trMul (E k) ρ).re * |t k| := by
    simp_rw [habs]
    refine Summable.sum _ ((hPp ρ).summable.congr fun n => ?_)
      ((hPm ρ).summable.congr fun n => ?_)
    · simp only [Function.comp_apply, hep, abs_of_nonneg (re_trMul_nonneg (hPp0 n) ρ)]
    · simp only [Function.comp_apply, hem, abs_neg, abs_of_nonneg (re_trMul_nonneg (hPm0 n) ρ)]
  obtain ⟨hint, hmean⟩ := integrable_discreteRV hE t ρ hsum (S := S)
  refine ⟨hint, ?_⟩
  rw [hmean, ← hQ ρ, sub_eq_add_neg]
  refine (HasSum.tsum_eq ?_).symm
  refine HasSum.sum ((hPp ρ).congr_fun fun n => hep n) ?_
  exact ((hPm ρ).neg).congr_fun fun n => hem n

/-- **Theorem 7: means.** A function on the ensembles over `V` is a statistical quantity (it
respects mixing and is continuous for `τ_V`) iff it is the mean of a random variable on `V` with
`∫ |λ| dμ_ρ < ∞` for every ensemble `ρ`. -/
theorem IsStateSpace.statisticalQuantity_iff_mean (h : IsStateSpace j X)
    {F : Ensembles j X → ℝ} : (RespectsMixing F ∧ Continuous F) ↔
      ∃ μ : Ensembles j X → Measure ℝ, IsRandomVariable μ ∧
        ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ := by
  refine ⟨fun ⟨hF, hc⟩ => h.exists_isRandomVariable_mean hF hc, fun ⟨μ, hμ, hm⟩ => ?_⟩
  obtain rfl : F = fun ρ => ∫ x, x ∂μ ρ := funext fun ρ => (hm ρ).2
  exact ⟨hμ.respectsMixing fun ρ => (hm ρ).1, h.continuous_mean hμ fun ρ => (hm ρ).1⟩

end QuantumEnsembles
