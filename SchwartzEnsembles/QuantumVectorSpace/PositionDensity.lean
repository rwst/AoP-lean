/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.PointBound
public import SchwartzEnsembles.QuantumVectorSpace.DensityAtPoint
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz

/-!
# The density of positions at a point

Example 11 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`), first part. Let `V = 𝓢(ℝ)` with position and momentum, and
`F(ρ) = ρ(x₀, x₀)`.

* `|ψ(x₀)|² ≤ ‖ψ‖ ‖ψ'‖`, so `ħ |ψ(x₀)|² ≤ ‖ψ‖ ‖P ψ‖` and `ρ(x₀, x₀) ≤ ħ⁻¹ E[P² | ρ]^{1/2}`;
* the evaluation `ψ ↦ ψ(x₀)` is continuous on `V`, so the density at `x₀` is finite and continuous
  on the ensembles (Proposition 10);
* it is not `⟨w, ψ⟩` with `w ∈ L²(ℝ)`: test with smooth `ψ` supported away from `x₀`. So the density
  is not an observable, and every random variable with the mean `ρ(x₀, x₀)` has an infinite mean
  square on every ensemble with `ρ(x₀, x₀) ≠ 0` (Proposition 10).

The line is `EuclideanSpace ℝ (Fin 1)` and `P = -iħ ∂` is `momOpN 1 ħ 0`. The density
`F(ρ) = ∑ᵢ pᵢ |ψᵢ(x₀)|²` is the function of Proposition 10 for `e(ψ) = ψ(x₀)`.

## Main results

* `QuantumEnsembles.abs_mul_norm_sq_evalAt_le`: `|ħ| |ψ(x₀)|² ≤ ‖ψ‖ ‖P ψ‖`;
* `QuantumEnsembles.continuous_evalAt`: `ψ ↦ ψ(x₀)` is continuous on `V`;
* `QuantumEnsembles.not_exists_inner_eq_evalAt`: it is not `⟨w, ·⟩`;
* `QuantumEnsembles.exists_positionDensity`, `QuantumEnsembles.positionDensity_le`,
  `QuantumEnsembles.positionDensity_not_isObservable`,
  `QuantumEnsembles.positionDensity_lintegral_eq_top`: **Example 11**, the density at a point.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open SchwartzMap SchwartzEnsembles
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap LineDeriv

@[expose] public noncomputable section

namespace QuantumEnsembles

/-- The evaluation `ψ ↦ ψ(x₀)` on the Schwartz space of the line. -/
def evalAt (x₀ : EuclideanSpace ℝ (Fin 1)) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := ψ x₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalAt_apply (x₀ : EuclideanSpace ℝ (Fin 1)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    evalAt x₀ ψ = ψ x₀ := rfl

variable {ħ : ℝ}

lemma momOpN_mem_algebra : momOpN 1 ħ 0 ∈ algebra (obsN 1 ħ) :=
  Algebra.subset_adjoin ⟨.mom 0, rfl⟩

lemma norm_schwartzInclusion_momOpN (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ‖schwartzInclusion 1 (momOpN 1 ħ 0 ψ)‖ = |ħ| * ‖(∂_{unitLine} ψ).toLp 2‖ := by
  rw [momOpN_eq, LinearMap.smul_apply, map_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, derivN_apply]
  rfl

/-- `|ħ| |ψ(x₀)|² ≤ ‖ψ‖ ‖P ψ‖`. -/
theorem abs_mul_norm_sq_evalAt_le (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    |ħ| * ‖ψ x₀‖ ^ 2 ≤ ‖schwartzInclusion 1 ψ‖ * ‖schwartzInclusion 1 (momOpN 1 ħ 0 ψ)‖ := by
  rw [norm_schwartzInclusion_momOpN, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_norm_toLp_mul ψ x₀) (abs_nonneg ħ)

/-- **The evaluation at a point is continuous** on `V = 𝓢(ℝ)`. -/
theorem continuous_evalAt (hħ : ħ ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    letI := topology (core (schwartzInclusion 1)) (obsN 1 ħ); Continuous (evalAt x₀) := by
  let := topology (core (schwartzInclusion 1)) (obsN 1 ħ)
  have hp := withSeminorms (core (schwartzInclusion 1)) (obsN 1 ħ)
  have := hp.isTopologicalAddGroup
  have hħ' : 0 < |ħ| := abs_pos.2 hħ
  let A : Fin 2 → algebra (obsN 1 ħ) := ![1, ⟨_, momOpN_mem_algebra⟩]
  have hq := continuous_of_le_sum (core (schwartzInclusion 1)) (obsN 1 ħ)
    ((normSeminorm ℂ ℂ).comp (evalAt x₀)) A (1 + |ħ|⁻¹) fun ψ => by
      simp only [Fin.sum_univ_two, seminormFamily_core_apply, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, OneMemClass.coe_one, one_apply_eq_self,
        Seminorm.comp_apply, coe_normSeminorm, evalAt_apply]
      set a := ‖schwartzInclusion 1 ψ‖
      set b := ‖schwartzInclusion 1 (momOpN 1 ħ 0 ψ)‖
      have h := abs_mul_norm_sq_evalAt_le (ħ := ħ) ψ x₀
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hb' : 0 ≤ b / |ħ| := div_nonneg hb hħ'.le
      have h1 : ‖ψ x₀‖ ^ 2 ≤ (a + b / |ħ|) ^ 2 := by
        have : ‖ψ x₀‖ ^ 2 ≤ a * (b / |ħ|) := by
          rw [mul_div_assoc', le_div_iff₀ hħ']; linarith
        nlinarith
      have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
      have h3 : b / |ħ| ≤ |ħ|⁻¹ * b := by rw [div_eq_inv_mul]
      have h4 : 0 ≤ |ħ|⁻¹ := inv_nonneg.2 hħ'.le
      nlinarith
  refine continuous_of_continuousAt_zero (evalAt x₀) ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have := hq.tendsto 0
  rwa [map_zero] at this

/-- `⟨w, ψ⟩ = ∫ conj (w x) ψ(x) dx`. -/
lemma inner_schwartzInclusion (w : L2 (Fin 1)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ⟪w, schwartzInclusion 1 ψ⟫_ℂ = ∫ x, conj (w x) * ψ x := by
  rw [schwartzInclusion, ContinuousLinearMap.coe_coe, toLpCLM_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- **The evaluation at a point is not `⟨w, ·⟩`** with `w ∈ L²(ℝ)`. -/
theorem not_exists_inner_eq_evalAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ ∃ w : L2 (Fin 1), ∀ ψ, evalAt x₀ ψ = ⟪w, schwartzInclusion 1 ψ⟫_ℂ := by
  rintro ⟨w, hw⟩
  have h0 : ∀ᵐ x ∂volume, x ∈ ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) → w x = 0 :=
    isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp w).locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun g hg hgc hsub => by
        let ψ := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hg)
        have hψ : ψ x₀ = 0 := by
          change ((g x₀ : ℝ) : ℂ) = 0
          rw [image_eq_zero_of_notMem_tsupport fun h => hsub h rfl, Complex.ofReal_zero]
        have h1 := hw ψ
        rw [evalAt_apply, hψ, inner_schwartzInclusion] at h1
        have h2 : ∫ x, g x • w x = conj (∫ x, conj (w x) * ψ x) := by
          rw [← integral_conj]
          refine integral_congr_ae (.of_forall fun x => ?_)
          change g x • w x = conj (conj (w x) * ((g x : ℝ) : ℂ))
          rw [map_mul, RCLike.conj_conj, Complex.conj_ofReal, Complex.real_smul, mul_comm]
        rw [h2, ← h1, map_zero]
  have hw0 : w = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [h0, measure_eq_zero_iff_ae_notMem.1 (measure_singleton x₀)] with x h1 h2
    exact h1 h2
  let b : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have h1 := hw ψ
  rw [hw0, inner_zero_left, evalAt_apply] at h1
  change ((b x₀ : ℝ) : ℂ) = 0 at h1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h1
  exact one_ne_zero (Complex.ofReal_eq_zero.1 h1)

/-! ### The density at a point -/

/-- A real series with `∑ ofReal (fᵢ) = c < ∞` has the sum `c`. -/
lemma hasSum_toReal_of_tsum_ofReal {κ : Type*} {f : κ → ℝ} (hf : ∀ i, 0 ≤ f i) {c : ℝ≥0∞}
    (h : ∑' i, ENNReal.ofReal (f i) = c) (hc : c ≠ ⊤) : HasSum f c.toReal := by
  have hs := (summable_iff_tsum_ofReal_ne_top hf).2 (h ▸ hc)
  rw [← h, ← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  exact hs.hasSum

variable (hħ : ħ ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 1))
include hħ

/-- **Example 11.** The density at `x₀`, `F(ρ) = ∑ᵢ pᵢ |ψᵢ(x₀)|²`, is a well-defined continuous
function on the ensembles over `𝓢(ℝ)` that respects mixing: a statistical quantity. -/
theorem exists_positionDensity :
    ∃ F : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → ℝ, RespectsMixing F ∧ Continuous F ∧
      ∀ (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) {κ : Type} (p : κ → ℝ)
        (v : κ → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)), (∀ i, 0 ≤ p i) →
        (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (schwartzInclusion 1 (v i)) x) (ρ.1 x)) →
          HasSum (fun i => p i * ‖evalAt x₀ (v i)‖ ^ 2) (F ρ) :=
  (isStateSpace_schwartz 1 hħ).exists_density (continuous_evalAt hħ x₀)

variable {F : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → ℝ}
  (hF : ∀ (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) {κ : Type} (p : κ → ℝ)
    (v : κ → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)), (∀ i, 0 ≤ p i) →
    (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (schwartzInclusion 1 (v i)) x) (ρ.1 x)) →
      HasSum (fun i => p i * ‖evalAt x₀ (v i)‖ ^ 2) (F ρ))
include hF

/-- **Example 11, the bound** `ρ(x₀, x₀) ≤ ħ⁻¹ E[P² | ρ]^{1/2}`, with `E[P² | ρ] = M_P(ρ)`. -/
theorem positionDensity_le (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) :
    |ħ| * F ρ ≤
      √(meanSq (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ momOpN 1 ħ 0) ρ.1).toReal := by
  have h := isStateSpace_schwartz 1 hħ
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  set M := (meanSq (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ momOpN 1 ħ 0) ρ.1).toReal
  set a : κ → ℝ := fun i => ‖schwartzInclusion 1 (v i)‖
  set b : κ → ℝ := fun i => ‖schwartzInclusion 1 (momOpN 1 ħ 0 (v i))‖
  have e1 : ∀ (i : κ) (x : L2 (Fin 1)), ENNReal.ofReal (p i) * ‖x‖ₑ ^ 2 =
      ENNReal.ofReal (p i * ‖x‖ ^ 2) := fun i x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hp0 i)]
  have h1 : HasSum (fun i => p i * a i ^ 2) 1 := by
    have := tsum_weight_mul_enorm_sq ρ.2.1 hp0 hdec
    simp only [e1] at this
    have h := hasSum_toReal_of_tsum_ofReal (fun i => mul_nonneg (hp0 i) (sq_nonneg _)) this
      ENNReal.one_ne_top
    rwa [ENNReal.toReal_one] at h
  have h2 : HasSum (fun i => p i * b i ^ 2) M := by
    have := h.meanSq_eq_tsum_of_mem momOpN_mem_algebra hp0 hdec (v := v) fun _ _ => rfl
    simp only [e1] at this
    exact hasSum_toReal_of_tsum_ofReal (fun i => mul_nonneg (hp0 i) (sq_nonneg _)) this.symm
      (ρ.2.2 _ momOpN_mem_algebra)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨C, -, hC, hsum⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg Real.HolderConjugate.two_two
    zero_le_one (Real.sqrt_nonneg M) (f := fun i => √(p i) * a i) (g := fun i => √(p i) * b i)
    (fun i => by positivity) (fun i => by positivity)
    (by
      convert h1 using 1
      · funext i; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hp0 i)]
      · norm_num)
    (by
      convert h2 using 1
      · funext i; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hp0 i)]
      · rw [Real.rpow_two, Real.sq_sqrt hM])
  have hle : ∀ i, |ħ| * (p i * ‖evalAt x₀ (v i)‖ ^ 2) ≤ √(p i) * a i * (√(p i) * b i) := fun i => by
    have := abs_mul_norm_sq_evalAt_le (ħ := ħ) (v i) x₀
    calc |ħ| * (p i * ‖evalAt x₀ (v i)‖ ^ 2) = p i * (|ħ| * ‖v i x₀‖ ^ 2) := by
          rw [evalAt_apply]; ring
      _ ≤ p i * (a i * b i) := mul_le_mul_of_nonneg_left this (hp0 i)
      _ = √(p i) * a i * (√(p i) * b i) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp0 i)]
  have := hasSum_le hle ((hF ρ p v hp0 hdec).mul_left |ħ|) hsum
  linarith

/-- **Example 11.** The density at a point is not an observable on `𝓢(ℝ)`. -/
theorem positionDensity_not_isObservable :
    ¬ ∃ A : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] L2 (Fin 1),
      IsObservable (schwartzInclusion 1) A ∧
        ∀ ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ),
          (F ρ : ℂ) = expectation (schwartzInclusion 1) A ρ.1 :=
  fun hA => not_exists_inner_eq_evalAt x₀
    (((isStateSpace_schwartz 1 hħ).density_isObservable_iff hF (continuous_evalAt hħ x₀)).1 hA)

/-- **Example 11, the spread.** Every random variable with the mean `ρ(x₀, x₀)` has an infinite mean
square on every ensemble with `ρ(x₀, x₀) ≠ 0`. -/
theorem positionDensity_lintegral_eq_top
    {μ : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ)
    {ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)} (hρ : F ρ ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ = ⊤ :=
  (isStateSpace_schwartz 1 hħ).density_lintegral_eq_top hF (continuous_evalAt hħ x₀)
    (not_exists_inner_eq_evalAt x₀) hμ hm hρ

end QuantumEnsembles
