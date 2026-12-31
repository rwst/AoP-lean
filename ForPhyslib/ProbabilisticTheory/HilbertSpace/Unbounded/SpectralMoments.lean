/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralIntegral.SpecTheorem

/-!
# The first and second moments of a spectral measure

For a spectral measure `P` on `ℝ` and a vector `x`, let `μₓ(S) = ⟨x, P(S) x⟩` be the diagonal
measure, and `T = ∫ λ dP` the self-adjoint operator on the vectors with `∫ λ² dμₓ < ∞`
(`maximalSpectralIntegral`). PhyslibAlpha gives `‖T x‖² = ∫ λ² dμₓ`. Here:

* the mean: `re ⟨x, T x⟩ = ∫ λ dμₓ`;
* the diagonal measure of `T x` is `λ² μₓ`;
* the powers: `‖Tᵏ x‖² = ∫ λ²ᵏ dμₓ` if `x, T x, …, Tᵏ⁻¹ x` are in the domain.

The mean is first proved for bounded integrals `∫ f dP` with a real `f`, by polarization:
`2 re ⟨x, (∫ f dP) x⟩ = ‖(∫ (f + 1) dP) x‖² - ‖(∫ f dP) x‖² - ‖x‖²`, and then for `T` by the
truncations `∫ λ 1_{|λ| ≤ n} dP`.

## Main results

* `WOTSpectralMeasure.re_inner_boundedIntegral`,
  `WOTSpectralMeasure.re_inner_maximalSpectralIntegral`: the mean;
* `WOTSpectralMeasure.diagonalMeasure_maximalSpectralIntegral`: `μ_{T x} = λ² μₓ`;
* `WOTSpectralMeasure.diagonalMeasure_iterate`, `WOTSpectralMeasure.ofReal_norm_sq_iterate`: the
  powers.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Bounded

variable {α : Type*} [MeasurableSpace α] [Nonempty α] (μS : WOTSpectralMeasure α H)

/-- **The mean of a bounded integral**: `re ⟨x, (∫ f dP) x⟩ = ∫ f dμₓ` for a bounded real `f`. -/
theorem re_inner_boundedIntegral {g : α → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ a, ‖g a‖ ≤ C)
    {f : α → ℝ} (hgf : ∀ a, g a = f a) (x : H) :
    (⟪x, boundedIntegral μS g hg hgb x⟫_ℂ).re = ∫ a, f a ∂μS.diagonalMeasure x := by
  have h1b : ∃ C : ℝ, ∀ _ : α, ‖(1 : ℂ)‖ ≤ C := ⟨‖(1 : ℂ)‖, fun _ => le_rfl⟩
  have hadd := boundedIntegral_add μS hg measurable_const hgb h1b
  have hone := boundedIntegral_const μS (H := H) (α := α) (1 : ℂ)
  have hn1 := boundedIntegral_norm_sq_eq_integral μS (hg.add measurable_const) (by
    obtain ⟨C, hC⟩ := hgb
    exact ⟨C + ‖(1 : ℂ)‖, fun a => (norm_add_le _ _).trans (add_le_add (hC a) le_rfl)⟩) x
  have hn0 := boundedIntegral_norm_sq_eq_integral μS hg hgb x
  rw [hadd, hone, one_smul] at hn1
  change ‖boundedIntegral μS g hg hgb x + x‖ ^ 2 = _ at hn1
  rw [norm_add_sq (𝕜 := ℂ)] at hn1
  obtain ⟨C, hC⟩ := hgb
  have hfC : ∀ a, |f a| ≤ C := fun a => by
    have := hC a; rwa [hgf, Complex.norm_real, Real.norm_eq_abs] at this
  have hfm : Measurable f := by
    have : f = fun a => (g a).re := funext fun a => by rw [hgf, Complex.ofReal_re]
    rw [this]; exact Complex.measurable_re.comp hg
  have hint : ∀ c : ℝ, ∀ k : ℕ, Integrable (fun a => (f a + c) ^ k) (μS.diagonalMeasure x) :=
    fun c k => Integrable.of_bound ((hfm.add_const c).pow_const k).aestronglyMeasurable
      ((C + |c|) ^ k) (.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (add_le_add (hfC a) le_rfl)) k)
  have e1 : ∀ a, ‖g a + 1‖ ^ 2 = (f a + 1) ^ 2 := fun a => by
    rw [hgf, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have e0 : ∀ a, ‖g a‖ ^ 2 = (f a + 0) ^ 2 := fun a => by
    rw [hgf, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_zero]
  simp only [Pi.add_apply, e1] at hn1
  simp only [e0] at hn0
  have hx : ‖x‖ ^ 2 = ∫ a, (f a + 0) ^ 0 ∂μS.diagonalMeasure x := by
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, diagonalMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hsq : ∀ a, (f a + 1) ^ 2 = (f a + 0) ^ 2 + 2 * (f a + 0) ^ 1 + (f a + 0) ^ 0 := fun a => by
    ring
  simp only [hsq] at hn1
  rw [integral_add (f := fun a => (f a + 0) ^ 2 + 2 * (f a + 0) ^ 1)
    (g := fun a => (f a + 0) ^ 0) ((hint 0 2).add ((hint 0 1).const_mul 2)) (hint 0 0),
    integral_add (f := fun a => (f a + 0) ^ 2) (g := fun a => 2 * (f a + 0) ^ 1) (hint 0 2)
      ((hint 0 1).const_mul 2), integral_const_mul, ← hn0, ← hx] at hn1
  have h2 : RCLike.re ⟪boundedIntegral μS g hg ⟨C, hC⟩ x, x⟫_ℂ =
      (⟪x, boundedIntegral μS g hg ⟨C, hC⟩ x⟫_ℂ).re := by
    rw [← inner_conj_symm]; rfl
  simp only [pow_one, add_zero] at hn1
  linarith

end Bounded

variable (μS : WOTSpectralMeasure ℝ H)

lemma integrable_of_mem_domain {x : H} (hx : x ∈ (maximalSpectralIntegral μS).domain) :
    Integrable (fun r : ℝ => r ^ 2) (μS.diagonalMeasure x) := hx

lemma integrable_id_of_mem_domain {x : H} (hx : x ∈ (maximalSpectralIntegral μS).domain) :
    Integrable (fun r : ℝ => r) (μS.diagonalMeasure x) := by
  refine ((integrable_of_mem_domain μS hx).add (integrable_const 1)).mono'
    measurable_id.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg r, sq_abs r]

lemma abs_realTruncationFunction_le (n : ℕ) (r : ℝ) : |realTruncationFunction n r| ≤ |r| := by
  by_cases hr : r ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
  · rw [realTruncationFunction, Set.indicator_of_mem hr, id]
  · rw [realTruncationFunction, Set.indicator_of_notMem hr, abs_zero]; exact abs_nonneg r

lemma tendsto_realTruncationFunction (r : ℝ) :
    Tendsto (fun n : ℕ => realTruncationFunction n r) atTop (𝓝 r) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [truncationFunction_eventually_eq r] with n hn
  rw [← realTruncationFunction_complex_eq] at hn
  exact_mod_cast (show ((realTruncationFunction n r : ℝ) : ℂ) = (r : ℂ) from hn)

lemma tendsto_truncationIntegral {x : H} (hx : x ∈ (maximalSpectralIntegral μS).domain) :
    Tendsto (fun n : ℕ => truncationIntegral μS n x) atTop
      (𝓝 (maximalSpectralIntegral μS ⟨x, hx⟩)) :=
  truncationLimit_tendsto μS ⟨x, hx⟩

/-- **The mean**: `re ⟨x, T x⟩ = ∫ λ dμₓ` for `T = ∫ λ dP` and `x` in its domain. -/
theorem re_inner_maximalSpectralIntegral {x : H}
    (hx : x ∈ (maximalSpectralIntegral μS).domain) :
    (⟪x, maximalSpectralIntegral μS ⟨x, hx⟩⟫_ℂ).re = ∫ r, r ∂μS.diagonalMeasure x := by
  have h1 : Tendsto (fun n : ℕ => (⟪x, truncationIntegral μS n x⟫_ℂ).re) atTop
      (𝓝 (⟪x, maximalSpectralIntegral μS ⟨x, hx⟩⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := x)).inner (tendsto_truncationIntegral μS hx))
  have h2 : ∀ n : ℕ, (⟪x, truncationIntegral μS n x⟫_ℂ).re =
      ∫ r, realTruncationFunction n r ∂μS.diagonalMeasure x := fun n =>
    re_inner_boundedIntegral μS (truncationFunction_measurable n) (truncationFunction_bounded n)
      (fun r => by rw [← realTruncationFunction_complex_eq]) x
  have h3 : Tendsto (fun n : ℕ => ∫ r, realTruncationFunction n r ∂μS.diagonalMeasure x) atTop
      (𝓝 (∫ r, r ∂μS.diagonalMeasure x)) :=
    tendsto_integral_of_dominated_convergence (fun r => |r|)
      (fun n => (realTruncationFunction_measurable n).aestronglyMeasurable)
      (integrable_id_of_mem_domain μS hx).abs
      (fun n => .of_forall fun r => by
        rw [Real.norm_eq_abs]; exact abs_realTruncationFunction_le n r)
      (.of_forall tendsto_realTruncationFunction)
  exact tendsto_nhds_unique (h1.congr h2) h3

lemma norm_truncationFunction_sq (n : ℕ) (r : ℝ) :
    ‖truncationFunction n r‖ ^ 2 = (Set.Icc (-(n : ℝ)) n).indicator (fun r => r ^ 2) r := by
  by_cases hr : r ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
  · rw [truncationFunction, Set.indicator_of_mem hr, Set.indicator_of_mem hr, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · rw [truncationFunction, Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, norm_zero,
      sq, mul_zero]

/-- **The diagonal measure of `T x`** is `λ² μₓ`. -/
theorem diagonalMeasure_maximalSpectralIntegral {x : H}
    (hx : x ∈ (maximalSpectralIntegral μS).domain) :
    μS.diagonalMeasure (maximalSpectralIntegral μS ⟨x, hx⟩) =
      (μS.diagonalMeasure x).withDensity fun r => ENNReal.ofReal (r ^ 2) := by
  ext S hS
  rw [withDensity_apply _ hS]
  have h1 : ∀ n : ℕ, μS.diagonalMeasure (truncationIntegral μS n x) S =
      ∫⁻ r in S, ENNReal.ofReal ((Set.Icc (-(n : ℝ)) n).indicator (fun r => r ^ 2) r)
        ∂μS.diagonalMeasure x := fun n => by
    rw [truncationIntegral, diagonalMeasure_boundedIntegral_eq_withDensity, withDensity_apply _ hS]
    simp_rw [norm_truncationFunction_sq]
  have h2 : Tendsto (fun n : ℕ => μS.diagonalMeasure (truncationIntegral μS n x) S) atTop
      (𝓝 (μS.diagonalMeasure (maximalSpectralIntegral μS ⟨x, hx⟩) S)) := by
    simp_rw [μS.diagonalMeasure_apply_eq_norm_sq _ _ hS]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine ((continuous_pow 2).tendsto _).comp ((continuous_norm.tendsto _).comp ?_)
    exact ((ContinuousLinearMapWOT.toCLM (μS S)).continuous.tendsto _).comp
      (tendsto_truncationIntegral μS hx)
  have h3 : Tendsto (fun n : ℕ => ∫⁻ r in S, ENNReal.ofReal
      ((Set.Icc (-(n : ℝ)) n).indicator (fun r => r ^ 2) r) ∂μS.diagonalMeasure x) atTop
      (𝓝 (∫⁻ r in S, ENNReal.ofReal (r ^ 2) ∂μS.diagonalMeasure x)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (.of_forall fun r => ?_)
      (.of_forall fun r => ?_)
    · exact (ENNReal.measurable_ofReal.comp
        ((measurable_id.pow_const 2).indicator measurableSet_Icc)).aemeasurable
    · intro m n hmn
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Set.Icc (-(m : ℝ)) m ⊆ Set.Icc (-(n : ℝ)) n := Set.Icc_subset_Icc
        (neg_le_neg (by exact_mod_cast hmn)) (by exact_mod_cast hmn)
      exact Set.indicator_le_indicator_of_subset hsub (fun r => sq_nonneg r) r
    · refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |r|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hr : r ∈ Set.Icc (-(n : ℝ)) n :=
        abs_le.1 (hN.trans (by exact_mod_cast hn))
      rw [Set.indicator_of_mem hr]
  exact tendsto_nhds_unique h2 (h3.congr fun n => (h1 n).symm)

/-- **The powers**: if `y (i + 1) = T (y i)`, then the diagonal measure of `y k` is
`λ²ᵏ μ_{y 0}`. -/
theorem diagonalMeasure_iterate {y : ℕ → H}
    (hy : ∀ i, ∃ h : y i ∈ (maximalSpectralIntegral μS).domain,
      maximalSpectralIntegral μS ⟨y i, h⟩ = y (i + 1)) (k : ℕ) :
    μS.diagonalMeasure (y k) =
      (μS.diagonalMeasure (y 0)).withDensity fun r => ENNReal.ofReal (r ^ (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h, hT⟩ := hy k
    rw [← hT, diagonalMeasure_maximalSpectralIntegral μS h, ih, ← withDensity_mul]
    · congr 1
      funext r
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by rw [pow_mul]; positivity), ← pow_add]
      ring_nf
    · exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    · exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)

/-- `‖Tᵏ x‖² = ∫ λ²ᵏ dμₓ`. -/
theorem ofReal_norm_sq_iterate {y : ℕ → H}
    (hy : ∀ i, ∃ h : y i ∈ (maximalSpectralIntegral μS).domain,
      maximalSpectralIntegral μS ⟨y i, h⟩ = y (i + 1)) (k : ℕ) :
    ENNReal.ofReal (‖y k‖ ^ 2) =
      ∫⁻ r, ENNReal.ofReal (r ^ (2 * k)) ∂μS.diagonalMeasure (y 0) := by
  rw [← μS.diagonalMeasure_univ, diagonalMeasure_iterate μS hy k,
    withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

end PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure
