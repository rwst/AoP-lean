/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteEquiv
public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm

/-!
# Anisotropic oscillators on the Schwartz space

For `aᵢ, bᵢ > 0` and a real `γ ≥ 0` let `Δ = γ + ∑ᵢ (aᵢ xᵢ² - bᵢ ∂ᵢ²)` on `𝓢(ℝ^ι)`. The dilation
`f ↦ f(x₁/s₁, …, x_d/s_d)` with `sᵢ² = √(bᵢ/aᵢ)` transforms it into
`γ + ∑ᵢ ωᵢ (xᵢ² - ∂ᵢ²)` with `ωᵢ = √(aᵢ bᵢ)`. This operator is diagonal in the Hermite basis, with
the eigenvalues `λ_α = γ + ∑ᵢ ωᵢ (2 αᵢ + 1)`.

## Main definitions

* `SchwartzMap.anisoOscillatorCLM γ a b`: the operator `γ + ∑ᵢ (aᵢ xᵢ² - bᵢ ∂ᵢ²)`;
* `SchwartzMap.anisoEigenvalue γ ω α`: the numbers `γ + ∑ᵢ ωᵢ (2 αᵢ + 1)`.

## Main results

* `SchwartzMap.exists_hilbertBasis_anisoOscillatorCLM`: there is a Hilbert basis of `L²(ℝ^ι)` of
  Schwartz functions that are eigenvectors, with the eigenvalues `λ_α`;
* `SchwartzMap.exists_oscillatorSeminorm_le_anisoOscillatorCLM_pow`: the norms `‖Δ^k f‖` bound all
  continuous seminorms of the Schwartz space.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace LineDeriv ENNReal

@[expose] public noncomputable section

namespace SchwartzMap

variable {ι : Type*} [Fintype ι]

set_option hygiene false in
local notation "Eι" => EuclideanSpace ℝ ι

/-! ### Linear changes of variables in `L²` -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- A linear change of variables multiplies the inner product of `L²` by a constant `κ`, and the
norm by `√κ`. -/
lemma exists_inner_toLp_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f g : 𝓢(E, ℂ),
      ⟪(compCLMOfContinuousLinearEquiv ℂ e f).toLp 2 (volume : Measure E),
        (compCLMOfContinuousLinearEquiv ℂ e g).toLp 2⟫_ℂ = κ * ⟪f.toLp 2 volume, g.toLp 2⟫_ℂ ∧
      ‖(compCLMOfContinuousLinearEquiv ℂ e f).toLp 2 (volume : Measure E)‖ =
        √κ * ‖f.toLp 2 (volume : Measure E)‖ := by
  suffices h : ∃ κ : ℝ, 0 < κ ∧ ∀ f g : 𝓢(E, ℂ),
      ⟪(compCLMOfContinuousLinearEquiv ℂ e f).toLp 2 (volume : Measure E),
        (compCLMOfContinuousLinearEquiv ℂ e g).toLp 2⟫_ℂ =
          κ * ⟪f.toLp 2 volume, g.toLp 2⟫_ℂ by
    obtain ⟨κ, hκ, h⟩ := h
    refine ⟨κ, hκ, fun f g => ⟨h f g, ?_⟩⟩
    have h1 := h f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖(compCLMOfContinuousLinearEquiv ℂ e f).toLp 2 (volume : Measure E)‖ ^ 2 =
        κ * ‖f.toLp 2 (volume : Measure E)‖ ^ 2 := by
      simp only [coe_algebraMap] at h1
      exact_mod_cast h1
    rw [← Real.sqrt_sq (norm_nonneg (toLp _ _ _)), h2, Real.sqrt_mul hκ.le,
      Real.sqrt_sq (norm_nonneg _)]
  have hmap : ((volume : Measure E).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  set c := ((volume : Measure E).map e).addHaarScalarFactor volume
  have hc : (volume : Measure E).map e = c • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hc0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨c, hc0, fun f g => ?_⟩
  have hin : ∀ u v : 𝓢(E, ℂ), ⟪u.toLp 2 (volume : Measure E), v.toLp 2⟫_ℂ =
      ∫ x, ⟪u x, v x⟫_ℂ := fun u v => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp two_ne_zero volume, v.coeFn_toLp two_ne_zero volume] with x h1 h2
    rw [h1, h2]
  rw [hin, hin]
  have h1 : ∫ x, ⟪compCLMOfContinuousLinearEquiv ℂ e f x,
      compCLMOfContinuousLinearEquiv ℂ e g x⟫_ℂ = ∫ y, ⟪f y, g y⟫_ℂ ∂(volume.map e) :=
    (e.toHomeomorph.measurableEmbedding.integral_map (fun y => ⟪f y, g y⟫_ℂ)).symm
  rw [h1, hc, integral_smul_nnreal_measure]
  rfl

end ChangeOfVariables

variable [DecidableEq ι]

/-! ### The operator and its eigenvalues -/

/-- The operator `Δ = γ + ∑ᵢ (aᵢ xᵢ² - bᵢ ∂ᵢ²)`. -/
def anisoOscillatorCLM (γ : ℝ) (a b : ι → ℝ) : 𝓢(Eι, ℂ) →L[ℂ] 𝓢(Eι, ℂ) :=
  (γ : ℂ) • ContinuousLinearMap.id ℂ _ +
    ∑ i, ((a i : ℂ) • (coordMulCLM i).comp (coordMulCLM i) -
      (b i : ℂ) • (coordDerivCLM i).comp (coordDerivCLM i))

lemma anisoOscillatorCLM_apply (γ : ℝ) (a b : ι → ℝ) (f : 𝓢(Eι, ℂ)) :
    anisoOscillatorCLM γ a b f = (γ : ℂ) • f +
      ∑ i, ((a i : ℂ) • coordMulCLM i (coordMulCLM i f) -
        (b i : ℂ) • coordDerivCLM i (coordDerivCLM i f)) := by
  simp [anisoOscillatorCLM]

omit [DecidableEq ι] in
/-- The eigenvalues `λ_α = γ + ∑ᵢ ωᵢ (2 αᵢ + 1)`. -/
def anisoEigenvalue (γ : ℝ) (ω : ι → ℝ) (α : ι → ℕ) : ℝ := γ + ∑ i, ω i * (2 * α i + 1)

lemma hermiteCoeff_anisoOscillatorCLM (γ : ℝ) (ω : ι → ℝ) (α : ι → ℕ) (f : 𝓢(Eι, ℂ)) :
    hermiteCoeff α (anisoOscillatorCLM γ ω ω f) =
      (anisoEigenvalue γ ω α : ℂ) * hermiteCoeff α f := by
  have h : ∀ i, hermiteCoeff α (coordMulCLM i (coordMulCLM i f)) -
      hermiteCoeff α (coordDerivCLM i (coordDerivCLM i f)) =
        (2 * (α i : ℂ) + 1) * hermiteCoeff α f := by
    intro i
    have := hermiteCoeff_ladderCLM α i f
    rw [ladderCLM_apply, map_add, map_sub] at this
    linear_combination this
  rw [anisoOscillatorCLM_apply, map_add, map_smul, map_sum]
  simp only [map_sub, map_smul, smul_eq_mul, ← mul_sub, h, anisoEigenvalue]
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hermiteCoeff_anisoOscillatorCLM_pow (γ : ℝ) (ω : ι → ℝ) (k : ℕ) (α : ι → ℕ) (f : 𝓢(Eι, ℂ)) :
    hermiteCoeff α ((anisoOscillatorCLM γ ω ω ^ k) f) =
      (anisoEigenvalue γ ω α : ℂ) ^ k * hermiteCoeff α f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hermiteCoeff_anisoOscillatorCLM, ih]
    ring

/-! ### The dilation -/

/-- The map `x ↦ (s₁ x₁, …, s_d x_d)`, for `sᵢ ≠ 0`. -/
def coordScale (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) : Eι ≃L[ℝ] Eι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun i => s i * x i
      invFun := fun x => WithLp.toLp 2 fun i => (s i)⁻¹ * x i
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun c x => by ext; simp; ring
      left_inv := fun x => by ext i; simp [hs i]
      right_inv := fun x => by ext i; simp [hs i] }

omit [DecidableEq ι] in
lemma coordScale_apply (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) (x : Eι) (i : ι) :
    coordScale s hs x i = s i * x i := rfl

variable {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)

omit [Fintype ι] [DecidableEq ι] in
include ha hb in
/-- The inverse length scale `√(aᵢ/ωᵢ)`, with `ωᵢ = √(aᵢ bᵢ)`. -/
lemma exists_scale : ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ ∀ i, a i = √(a i * b i) * s i ^ 2 ∧
    b i * s i ^ 2 = √(a i * b i) := by
  have hω : ∀ i, 0 < √(a i * b i) := fun i => Real.sqrt_pos.2 (mul_pos (ha i) (hb i))
  refine ⟨fun i => √(a i / √(a i * b i)), fun i => Real.sqrt_pos.2 (div_pos (ha i) (hω i)),
    fun i => ?_⟩
  have h := (hω i).ne'
  have h2 : √(a i * b i) * √(a i * b i) = a i * b i :=
    Real.mul_self_sqrt (mul_pos (ha i) (hb i)).le
  rw [Real.sq_sqrt (div_pos (ha i) (hω i)).le]
  refine ⟨by field_simp, ?_⟩
  rw [← mul_div_assoc, div_eq_iff h, h2, mul_comm]

/-- The dilation transforms `γ + ∑ᵢ ωᵢ (xᵢ² - ∂ᵢ²)` into `γ + ∑ᵢ (aᵢ xᵢ² - bᵢ ∂ᵢ²)`. -/
lemma anisoOscillatorCLM_compCLM (γ : ℝ) {a b ω s : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (h1 : ∀ i, a i = ω i * s i ^ 2) (h2 : ∀ i, b i * s i ^ 2 = ω i) (f : 𝓢(Eι, ℂ)) :
    anisoOscillatorCLM γ a b (compCLMOfContinuousLinearEquiv ℂ (coordScale s hs) f) =
      compCLMOfContinuousLinearEquiv ℂ (coordScale s hs) (anisoOscillatorCLM γ ω ω f) := by
  set D := compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (coordScale s hs)
  have hM : ∀ i (f : 𝓢(Eι, ℂ)), (s i : ℂ) • coordMulCLM i (D f) = D (coordMulCLM i f) := by
    intro i f
    ext x
    have h3 : D (coordMulCLM i f) x = (coordMulCLM i f) (coordScale s hs x) := rfl
    have h4 : D f x = f (coordScale s hs x) := rfl
    rw [h3, smul_apply, coordMulCLM_apply, coordMulCLM_apply, h4, coordScale_apply]
    push_cast
    rw [smul_eq_mul]
    ring
  have hd : ∀ i (f : 𝓢(Eι, ℂ)), coordDerivCLM i (D f) = (s i : ℂ) • D (coordDerivCLM i f) := by
    intro i f
    ext x
    have he : coordScale s hs (EuclideanSpace.single i 1) =
        s i • (EuclideanSpace.single i 1 : Eι) := by
      ext j
      rw [coordScale_apply]
      by_cases hj : j = i <;> simp [hj]
    have h3 : coordDerivCLM i (D f) = ∂_{(EuclideanSpace.single i 1 : Eι)} (D f) := rfl
    rw [h3, lineDerivOp_compCLMOfContinuousLinearEquiv, he]
    have h4 : ∂_{s i • (EuclideanSpace.single i 1 : Eι)} f =
        s i • ∂_{(EuclideanSpace.single i 1 : Eι)} f := LineDeriv.lineDerivOp_left_smul _ _ _
    rw [h4]
    rfl
  rw [anisoOscillatorCLM_apply, anisoOscillatorCLM_apply, map_add, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, map_smul, ← hM, ← hM, hd, map_smul, hd, map_smul, smul_smul, smul_smul,
    smul_smul, smul_smul]
  congr 2
  · rw [h1]; push_cast; ring
  · rw [← h2]; push_cast; ring

lemma anisoOscillatorCLM_pow_compCLM (γ : ℝ) {a b ω s : ι → ℝ} (hs : ∀ i, s i ≠ 0)
    (h1 : ∀ i, a i = ω i * s i ^ 2) (h2 : ∀ i, b i * s i ^ 2 = ω i) (m : ℕ) (f : 𝓢(Eι, ℂ)) :
    (anisoOscillatorCLM γ a b ^ m) (compCLMOfContinuousLinearEquiv ℂ (coordScale s hs) f) =
      compCLMOfContinuousLinearEquiv ℂ (coordScale s hs) ((anisoOscillatorCLM γ ω ω ^ m) f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact anisoOscillatorCLM_compCLM γ hs h1 h2 _

omit [DecidableEq ι] in
/-- `ω₀ (2|α| + d) ≤ λ_α` if `γ ≥ 0` and `ωᵢ ≥ ω₀`. -/
lemma mul_oscillatorEigenvalue_le {γ ω₀ : ℝ} {ω : ι → ℝ} (hγ : 0 ≤ γ) (hω : ∀ i, ω₀ ≤ ω i)
    (α : ι → ℕ) : 2 * ω₀ * oscillatorEigenvalue ι α ≤ anisoEigenvalue γ ω α := by
  have h : 2 * ω₀ * oscillatorEigenvalue ι α = ∑ i, ω₀ * (2 * (α i : ℝ) + 1) := by
    rw [oscillatorEigenvalue, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h, anisoEigenvalue]
  have h1 : ∑ i, ω₀ * (2 * (α i : ℝ) + 1) ≤ ∑ i, ω i * (2 * (α i : ℝ) + 1) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hω i) (by positivity)
  linarith

/-- `(2 ω₀)^m ‖H^m g‖ ≤ ‖(γ + ∑ᵢ ωᵢ (xᵢ² - ∂ᵢ²))^m g‖` if `γ ≥ 0` and `ωᵢ ≥ ω₀ ≥ 0`. -/
lemma pow_mul_oscillatorSeminorm_le {γ ω₀ : ℝ} {ω : ι → ℝ} (hγ : 0 ≤ γ) (h₀ : 0 ≤ ω₀)
    (hω : ∀ i, ω₀ ≤ ω i) (m : ℕ) (g : 𝓢(Eι, ℂ)) : (2 * ω₀) ^ m * oscillatorSeminorm ι m g ≤
      ‖((anisoOscillatorCLM γ ω ω ^ m) g).toLp 2 (volume : Measure Eι)‖ := by
  have h0 : (0 : ℝ) ≤ (2 * ω₀) ^ m := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ENNReal.ofReal_mul h0,
    oscillatorSeminorm_apply, ofReal_norm, ofReal_norm,
    ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← tsum_enorm_hermiteCoeff_sq,
    ← tsum_enorm_hermiteCoeff_sq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [hermiteCoeff_oscillatorCLM_pow, hermiteCoeff_anisoOscillatorCLM_pow, ← mul_pow]
  gcongr
  have h2 := mul_oscillatorEigenvalue_le hγ hω α
  have h3 : 0 ≤ 2 * ω₀ * oscillatorEigenvalue ι α :=
    mul_nonneg (by positivity) (oscillatorEigenvalue_nonneg α)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h0, norm_mul, norm_mul, ← mul_assoc,
    norm_pow, norm_pow, Complex.norm_of_nonneg (oscillatorEigenvalue_nonneg α),
    Complex.norm_of_nonneg (h3.trans h2), ← mul_pow]
  gcongr

include ha hb in
/-- **An eigenbasis of Schwartz functions.** `L²(ℝ^ι)` has a Hilbert basis of Schwartz functions
`φ_α` with `Δ φ_α = λ_α φ_α`, where `λ_α = γ + ∑ᵢ √(aᵢ bᵢ) (2 αᵢ + 1)`. -/
theorem exists_hilbertBasis_anisoOscillatorCLM (γ : ℝ) :
    ∃ (β : HilbertBasis (ι → ℕ) ℂ (Lp ℂ 2 (volume : Measure Eι))) (φ : (ι → ℕ) → 𝓢(Eι, ℂ)),
      ∀ α, (φ α).toLp 2 = β α ∧ anisoOscillatorCLM γ a b (φ α) =
        (anisoEigenvalue γ (fun i => √(a i * b i)) α : ℂ) • φ α := by
  obtain ⟨s, hs, h⟩ := exists_scale ha hb
  set D := compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (coordScale s fun i => (hs i).ne')
  obtain ⟨κ, hκ, hin⟩ := exists_inner_toLp_compCLMOfContinuousLinearEquiv
    (coordScale s fun i => (hs i).ne')
  have hκ' : (√κ : ℂ) * √κ = κ := by
    rw [← ofReal_mul, Real.mul_self_sqrt hκ.le]
  have hκ0 : (√κ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hκ).ne'
  set φ : (ι → ℕ) → 𝓢(Eι, ℂ) := fun α => (√κ : ℂ)⁻¹ • D (hermitePi α)
  have hφ : ∀ α, (φ α).toLp 2 (volume : Measure Eι) =
      (√κ : ℂ)⁻¹ • (D (hermitePi α)).toLp 2 := fun α =>
    map_smul (toLpCLM ℂ ℂ 2 (volume : Measure Eι)) _ _
  have hon : Orthonormal ℂ fun α => (φ α).toLp 2 (volume : Measure Eι) := by
    classical
    rw [orthonormal_iff_ite]
    intro α β
    have h1 := orthonormal_iff_ite.1 (hermitePiBasis (ι := ι)).orthonormal α β
    rw [hφ, hφ, inner_smul_left, inner_smul_right, (hin _ _).1, toLp_hermitePi, toLp_hermitePi, h1,
      map_inv₀, conj_ofReal, ← hκ']
    split_ifs
    · field_simp
    · simp
  have hsp : (Submodule.span ℂ (Set.range fun α => (φ α).toLp 2 (volume : Measure Eι)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have hw' : ∀ α, ⟪w, (D (hermitePi α)).toLp 2⟫_ℂ = 0 := fun α => by
      have h1 : ⟪w, (φ α).toLp 2⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self α)) hw
      rw [hφ, inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hκ0)
    -- `⟨w, D f⟩ = 0` for every Schwartz function `f`
    have hD : ∀ f : 𝓢(Eι, ℂ), ⟪w, (D f).toLp 2⟫_ℂ = 0 := fun f => by
      have hs := (hermitePiBasis (ι := ι)).hasSum_repr (f.toLp 2 volume)
      have h3 : ∀ t : Finset (ι → ℕ), ‖⟪w, (D f).toLp 2⟫_ℂ‖ ≤ ‖w‖ * (√κ *
          ‖f.toLp 2 volume -
            ∑ α ∈ t, hermitePiBasis.repr (f.toLp 2 volume) α • hermitePiBasis α‖) := by
        intro t
        set c := hermitePiBasis.repr (f.toLp 2 volume)
        set g := f - ∑ α ∈ t, c α • hermitePi α with hg
        have h4 : g.toLp 2 (volume : Measure Eι) =
            f.toLp 2 (volume : Measure Eι) - ∑ α ∈ t, c α • hermitePiBasis α := by
          change toLpCLM ℂ ℂ 2 volume g = _
          rw [hg, map_sub, map_sum]
          simp only [map_smul]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [toLpCLM_apply, toLp_hermitePi]
        have h5 : ⟪w, (D g).toLp 2⟫_ℂ = ⟪w, (D f).toLp 2⟫_ℂ := by
          have h6 : (D g).toLp 2 (volume : Measure Eι) =
              (D f).toLp 2 (volume : Measure Eι) -
                ∑ α ∈ t, c α • (D (hermitePi α)).toLp 2 (volume : Measure Eι) := by
            change toLpCLM ℂ ℂ 2 volume (D g) = _
            rw [hg, map_sub, map_sub, map_sum, map_sum]
            simp only [map_smul]
            rfl
          rw [h6, inner_sub_right, inner_sum]
          simp [inner_smul_right, hw']
        rw [← h5, ← h4, ← (hin g g).2]
        exact norm_inner_le_norm _ _
      have h7 : Filter.Tendsto (fun t : Finset (ι → ℕ) => ‖w‖ * (√κ *
          ‖f.toLp 2 volume - ∑ α ∈ t, hermitePiBasis.repr (f.toLp 2 volume) α • hermitePiBasis α‖))
          Filter.atTop (nhds 0) := by
        have h8 : Filter.Tendsto (fun t : Finset (ι → ℕ) =>
            ∑ α ∈ t, hermitePiBasis.repr (f.toLp 2 volume) α • hermitePiBasis α)
            Filter.atTop (nhds (f.toLp 2 volume)) := hs
        have h9 := (tendsto_const_nhds (x := f.toLp 2 volume)).sub h8
        simpa using (h9.norm.const_mul √κ).const_mul ‖w‖
      exact norm_le_zero_iff.1 (ge_of_tendsto' h7 h3)
    have hd : DenseRange fun f : 𝓢(Eι, ℂ) => f.toLp 2 (volume : Measure Eι) :=
      denseRange_toLpCLM (by norm_num)
    refine hd.eq_zero_of_inner_left ℂ fun f => ?_
    have h9 := hD (compCLMOfContinuousLinearEquiv ℂ (coordScale s fun i => (hs i).ne').symm f)
    have h10 : D (compCLMOfContinuousLinearEquiv ℂ (coordScale s fun i => (hs i).ne').symm f) =
        f := by
      ext x
      exact congrArg f ((coordScale s fun i => (hs i).ne').symm_apply_apply x)
    rwa [h10] at h9
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hsp, φ, fun α => ⟨?_, ?_⟩⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  · have h1 : anisoOscillatorCLM γ (fun i => √(a i * b i)) (fun i => √(a i * b i))
        (hermitePi α) = (anisoEigenvalue γ (fun i => √(a i * b i)) α : ℂ) • hermitePi α := by
      refine eq_of_hermiteCoeff_eq fun β => ?_
      rw [hermiteCoeff_anisoOscillatorCLM, map_smul, smul_eq_mul, hermiteCoeff_hermitePi]
      split_ifs with hβ
      · rw [hβ]
      · simp
    change anisoOscillatorCLM γ a b ((√κ : ℂ)⁻¹ • D (hermitePi α)) = _
    rw [map_smul, anisoOscillatorCLM_compCLM γ _ (fun i => (h i).1) fun i => (h i).2, h1, map_smul,
      smul_comm]

/-- A continuous linear map `T` of the Schwartz space satisfies `‖H^k (T g)‖ ≤ C ‖H^m g‖`. -/
lemma exists_oscillatorSeminorm_apply_le [Nonempty ι] (T : 𝓢(Eι, ℂ) →L[ℂ] 𝓢(Eι, ℂ)) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ g, oscillatorSeminorm ι k (T g) ≤ C * oscillatorSeminorm ι m g := by
  have hq : Continuous ((oscillatorSeminorm ι k).comp T.toLinearMap) := by
    rw [Seminorm.coe_comp]
    exact (continuous_oscillatorSeminorm k).comp T.continuous
  obtain ⟨m, C, hC, h⟩ := exists_le_oscillatorSeminorm _ hq
  refine ⟨m, C, hC, fun g => ?_⟩
  have h1 := h g
  rwa [Seminorm.comp_apply] at h1

include ha hb in
/-- **The powers of `Δ` bound every seminorm.** For every `k` there are `m` and `C` with
`‖H^k f‖ ≤ C ‖Δ^m f‖`, where `H` is the isotropic oscillator. -/
theorem exists_oscillatorSeminorm_le_anisoOscillatorCLM_pow [Nonempty ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (k : ℕ) : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(Eι, ℂ), oscillatorSeminorm ι k f ≤
      C * ‖((anisoOscillatorCLM γ a b ^ m) f).toLp 2 (volume : Measure Eι)‖ := by
  obtain ⟨s, hs, h⟩ := exists_scale ha hb
  set e := coordScale s fun i => (hs i).ne'
  set D := compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e
  set D' := compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e.symm
  obtain ⟨κ, hκ, hin⟩ := exists_inner_toLp_compCLMOfContinuousLinearEquiv e
  have hDD : ∀ f, D (D' f) = f := fun f => by
    ext x
    exact congrArg f (e.symm_apply_apply x)
  -- `g ↦ ‖H^k (D g)‖` is a continuous seminorm
  obtain ⟨m, C, hC, hm⟩ := exists_oscillatorSeminorm_apply_le D k
  set ω : ι → ℝ := fun i => √(a i * b i)
  have hω : ∀ i, 0 < ω i := fun i => Real.sqrt_pos.2 (mul_pos (ha i) (hb i))
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ω
  -- `‖H^m g‖ ≤ (2 ω₀)^{-m} ‖Δ'^m g‖`
  have h1 := pow_mul_oscillatorSeminorm_le hγ (hω i₀).le hi₀ m
  have hM : 0 < (2 * ω i₀) ^ m := pow_pos (mul_pos two_pos (hω i₀)) m
  have hκ0 := Real.sqrt_pos.2 hκ
  have key : ∀ {M r x y z w : ℝ}, 0 < M → 0 < r → x ≤ C * y → M * y ≤ z → w = r * z →
      x ≤ C * M⁻¹ * r⁻¹ * w := by
    intro M r x y z w hM hr h2 h3 h4
    calc x ≤ C * y := h2
      _ ≤ C * (M⁻¹ * z) := by
        gcongr
        rwa [inv_mul_eq_div, le_div_iff₀ hM, mul_comm]
      _ = _ := by rw [h4]; field_simp
  refine ⟨m, C * ((2 * ω i₀) ^ m)⁻¹ * (√κ)⁻¹, mul_nonneg (mul_nonneg hC (inv_nonneg.2 hM.le))
    (inv_nonneg.2 hκ0.le), fun f => ?_⟩
  have h2 := hm (D' f)
  rw [hDD] at h2
  refine key hM hκ0 h2 (h1 (D' f)) ?_
  rw [← (hin _ f).2, ← anisoOscillatorCLM_pow_compCLM γ _ (fun i => (h i).1) (fun i => (h i).2)]
  exact congrArg (fun g => ‖((anisoOscillatorCLM γ a b ^ m) g).toLp 2 (volume : Measure Eι)‖)
    (hDD f).symm

end SchwartzMap
