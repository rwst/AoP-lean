/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralMoments
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# The spectral measure of `T.adjointT`

Let `T : H → K` be closable and densely defined, and let `P` be a spectral measure on `ℝ` whose
operator `∫ λ dP` is `T.adjointT` (von Neumann's theorem: `T.adjointT` is self-adjoint if `T` is
closed). For every vector `x` the diagonal measure `μₓ` lives on `[0, ∞)`, and for `x` in the
domain of `T` (not only of `T.adjointT`) the mean of `μₓ` is the value of the form:

`∫ λ dμₓ = ‖T x‖²`.

This is the mean energy of a state in the *form domain* of a Hamiltonian `T.adjointT`.

The proof uses the cutoffs `yₙ = P([-n, n]) x` in the domain of `T.adjointT`:
`‖T yₙ‖² = re ⟨T yₙ, T x⟩ = ∫_{[-n, n]} λ dμₓ`, so `‖T (x - yₙ)‖² = re ⟨T (x - yₙ), T x⟩`. As
`x - yₙ → 0` and `T (x - yₙ)` stays bounded, this tends to `0` (test against the dense domain of
`T.adjoint`).

## Main results

* `WOTSpectralMeasure.diagonalMeasure_Iio_eq_zero`: `μₓ((-∞, 0)) = 0`;
* `WOTSpectralMeasure.lintegral_diagonalMeasure_eq_norm_sq`: `∫ λ dμₓ = ‖T x‖²` in `[0, ∞]`;
* `WOTSpectralMeasure.integral_diagonalMeasure_eq_norm_sq`: the same as a Bochner integral;
* `WOTSpectralMeasure.mem_domain_iff_lintegral_ne_top`: `x` is in the domain of `∫ λ dP` iff
  `∫ λ² dμₓ < ∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (μS : WOTSpectralMeasure ℝ H)

/-- Equal partial maps agree at every point of their domains. -/
lemma _root_.LinearPMap.apply_eq_of_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {f g : E →ₗ.[ℂ] F} (h : f = g) (x : E) (hf : x ∈ f.domain)
    (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
  subst h; rfl

/-- `x` is in the domain of `∫ λ dP` iff `∫ λ² dμₓ < ∞`. -/
theorem mem_domain_iff_lintegral_ne_top (x : H) :
    x ∈ (maximalSpectralIntegral μS).domain ↔
      ∫⁻ r, ENNReal.ofReal (r ^ 2) ∂μS.diagonalMeasure x ≠ ⊤ := by
  change Integrable (fun r : ℝ => r ^ 2) _ ↔ _
  rw [← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal (.of_forall fun r => sq_nonneg r)]
  exact ⟨fun h => h.2, fun h => ⟨(measurable_id.pow_const 2).aestronglyMeasurable, h⟩⟩

section Cutoff

variable {B : Set ℝ}

lemma indicator_one_bound : ∃ C : ℝ, ∀ a : ℝ, ‖B.indicator (fun _ => (1 : ℂ)) a‖ ≤ C :=
  ⟨1, fun a => by by_cases ha : a ∈ B <;> simp [ha]⟩

/-- The cutoff `1_B(∫ λ dP) x`. -/
def cutoffVec (hB : MeasurableSet B) (x : H) : H :=
  boundedIntegral μS (B.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hB)
    indicator_one_bound x

lemma cutoffVec_def (hB : MeasurableSet B) (x : H) : cutoffVec μS hB x =
    boundedIntegral μS (B.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hB)
      indicator_one_bound x := rfl

lemma cutoffVec_eq (hB : MeasurableSet B) (x : H) : cutoffVec μS hB x = μS B x := by
  rw [cutoffVec, boundedIntegral_indicator μS hB]

lemma measurable_mul_indicator (hB : MeasurableSet B) :
    Measurable fun a : ℝ => (a : ℂ) * B.indicator (fun _ => (1 : ℂ)) a :=
  Complex.measurable_ofReal.mul (measurable_const.indicator hB)

variable {C : ℝ}

lemma norm_mul_indicator_le (hC : 0 ≤ C) (hBC : B ⊆ Set.Icc (-C) C) (a : ℝ) :
    ‖(a : ℂ) * B.indicator (fun _ => (1 : ℂ)) a‖ ≤ C := by
  by_cases ha : a ∈ B
  · rw [Set.indicator_of_mem ha, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 (hBC ha)
  · rw [Set.indicator_of_notMem ha, mul_zero, norm_zero]; exact hC

lemma cutoffVec_mem_domain (hB : MeasurableSet B) (hC : 0 ≤ C) (hBC : B ⊆ Set.Icc (-C) C)
    (x : H) :
    cutoffVec μS hB x ∈ (maximalSpectralIntegral μS).domain :=
  boundedMultiplier_mem_spectralSquareMomentDomain_of_bound (α := ℝ) μS
    (measurable_const.indicator hB) indicator_one_bound ⟨C, hC, norm_mul_indicator_le hC hBC⟩ x

/-- `re ⟨x, (∫ λ dP) yₙ⟩ = ∫_B λ dμₓ` for the cutoff `yₙ = 1_B(∫ λ dP) x`. -/
lemma re_inner_maximalSpectralIntegral_cutoffVec (hB : MeasurableSet B) (hC : 0 ≤ C)
    (hBC : B ⊆ Set.Icc (-C) C) (x : H) :
    (⟪x, maximalSpectralIntegral μS ⟨cutoffVec μS hB x, cutoffVec_mem_domain μS hB hC hBC x⟩⟫_ℂ).re
      = ∫ r in B, r ∂μS.diagonalMeasure x := by
  have h := maximalSpectralIntegral_apply_boundedMultiplier_of_bound μS
    (measurable_const.indicator hB) indicator_one_bound ⟨C, hC, norm_mul_indicator_le hC hBC⟩
    (measurable_mul_indicator hB) x
  have h' : maximalSpectralIntegral μS ⟨cutoffVec μS hB x, cutoffVec_mem_domain μS hB hC hBC x⟩ =
      _ := h
  rw [h', re_inner_boundedIntegral μS (measurable_mul_indicator hB)
    ⟨C, norm_mul_indicator_le hC hBC⟩ (f := B.indicator fun a => a) (fun a => by
      by_cases ha : a ∈ B <;> simp [ha]) x, integral_indicator hB]

/-- `re ⟨yₙ, (∫ λ dP) yₙ⟩ = ∫_B λ dμₓ`. -/
lemma re_inner_cutoffVec_maximalSpectralIntegral (hB : MeasurableSet B) (hC : 0 ≤ C)
    (hBC : B ⊆ Set.Icc (-C) C) (x : H) :
    (⟪cutoffVec μS hB x,
      maximalSpectralIntegral μS ⟨cutoffVec μS hB x, cutoffVec_mem_domain μS hB hC hBC x⟩⟫_ℂ).re
      = ∫ r in B, r ∂μS.diagonalMeasure x := by
  rw [re_inner_maximalSpectralIntegral, cutoffVec_def,
    diagonalMeasure_boundedIntegral_eq_withDensity]
  have : (fun a : ℝ => ENNReal.ofReal (‖B.indicator (fun _ => (1 : ℂ)) a‖ ^ 2)) =
      B.indicator 1 := funext fun a => by by_cases ha : a ∈ B <;> simp [ha]
  rw [this, withDensity_indicator_one hB]

end Cutoff

section AdjointComp

variable {T : H →ₗ.[ℂ] K} {B : Set ℝ} {C : ℝ}

lemma cutoffVec_mem_domain_T (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hB : MeasurableSet B) (hC : 0 ≤ C) (hBC : B ⊆ Set.Icc (-C) C) (x : H) :
    cutoffVec μS hB x ∈ T.domain :=
  T.adjointComp_domain_le (hS ▸ cutoffVec_mem_domain μS hB hC hBC x)

lemma maximalSpectralIntegral_eq_adjointComp (hS : maximalSpectralIntegral μS = T.adjointComp)
    (y : H) (hy : y ∈ (maximalSpectralIntegral μS).domain) :
    maximalSpectralIntegral μS ⟨y, hy⟩ = T.adjointComp ⟨y, hS ▸ hy⟩ :=
  LinearPMap.apply_eq_of_eq hS y hy _

/-- `‖T yₙ‖² = ∫_B λ dμₓ`. -/
lemma norm_sq_cutoffVec (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hd : Dense (T.domain : Set H)) (hB : MeasurableSet B) (hC : 0 ≤ C)
    (hBC : B ⊆ Set.Icc (-C) C) (x : H) :
    ‖T ⟨cutoffVec μS hB x, cutoffVec_mem_domain_T μS hS hB hC hBC x⟩‖ ^ 2 =
      ∫ r in B, r ∂μS.diagonalMeasure x := by
  have hy := cutoffVec_mem_domain μS hB hC hBC x
  have h1 := re_inner_cutoffVec_maximalSpectralIntegral μS hB hC hBC x
  rw [← inner_conj_symm, Complex.conj_re, maximalSpectralIntegral_eq_adjointComp μS hS _ hy,
    LinearPMap.inner_adjointComp hd _ (cutoffVec_mem_domain_T μS hS hB hC hBC x),
    inner_self_eq_norm_sq_to_K] at h1
  rw [← h1]
  norm_cast

/-- `re ⟨T yₙ, T x⟩ = ∫_B λ dμₓ` for `x` in the domain of `T`. -/
lemma re_inner_cutoffVec (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hd : Dense (T.domain : Set H)) (hB : MeasurableSet B) (hC : 0 ≤ C)
    (hBC : B ⊆ Set.Icc (-C) C) (x : T.domain) :
    (⟪T ⟨cutoffVec μS hB x, cutoffVec_mem_domain_T μS hS hB hC hBC x⟩, T x⟫_ℂ).re =
      ∫ r in B, r ∂μS.diagonalMeasure x := by
  have hy := cutoffVec_mem_domain μS hB hC hBC x
  have h1 := re_inner_maximalSpectralIntegral_cutoffVec μS hB hC hBC x
  rw [← inner_conj_symm, Complex.conj_re, maximalSpectralIntegral_eq_adjointComp μS hS _ hy,
    LinearPMap.inner_adjointComp hd _ x.2] at h1
  exact h1

/-- **The diagonal measures of `T.adjointT` live on `[0, ∞)`.** -/
theorem diagonalMeasure_Iio_eq_zero (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hd : Dense (T.domain : Set H)) (x : H) : μS.diagonalMeasure x (Set.Iio 0) = 0 := by
  have hU : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Set.Ico (-(n : ℝ)) 0 := by
    ext r
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨fun hr => ?_, fun ⟨_, h⟩ => h.2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    exact ⟨n, by linarith, hr⟩
  rw [hU]
  refine measure_iUnion_null fun n => ?_
  have hBC : Set.Ico (-(n : ℝ)) 0 ⊆ Set.Icc (-(n : ℝ)) n := fun r hr =>
    ⟨hr.1, hr.2.le.trans (Nat.cast_nonneg n)⟩
  have h := norm_sq_cutoffVec μS hS hd measurableSet_Ico (Nat.cast_nonneg n) hBC x
  have hint : IntegrableOn (fun r : ℝ => -r) (Set.Ico (-(n : ℝ)) 0) (μS.diagonalMeasure x) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ico_lt_top.ne
      measurable_neg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
  have h0 : ∫ r in Set.Ico (-(n : ℝ)) 0, -r ∂μS.diagonalMeasure x = 0 := by
    have hle : ∫ r in Set.Ico (-(n : ℝ)) 0, -r ∂μS.diagonalMeasure x ≤ 0 := by
      rw [integral_neg]; linarith [sq_nonneg ‖T ⟨_, cutoffVec_mem_domain_T μS hS measurableSet_Ico
        (Nat.cast_nonneg n) hBC x⟩‖]
    refine le_antisymm hle (setIntegral_nonneg measurableSet_Ico fun r hr => ?_)
    linarith [hr.2]
  have hnn : 0 ≤ᵐ[(μS.diagonalMeasure x).restrict (Set.Ico (-(n : ℝ)) 0)] fun r : ℝ => -r := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    simp only [Pi.zero_apply]; linarith [hr.2]
  rw [setIntegral_eq_zero_iff_of_nonneg_ae hnn hint, Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ico] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0] with r hr hmem
  have := hr hmem
  simp only [Pi.zero_apply, neg_eq_zero] at this
  exact (lt_irrefl 0) (this ▸ hmem.2)

lemma ae_nonneg_diagonalMeasure (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hd : Dense (T.domain : Set H)) (x : H) : ∀ᵐ r ∂μS.diagonalMeasure x, 0 ≤ r := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (diagonalMeasure_Iio_eq_zero μS hS hd x)]
    with r hr
  exact not_lt.1 hr

/-- The cutoff means `∫_{[-n, n]} λ dμₓ` tend to `‖T x‖²`, for `x` in the domain of `T`. -/
theorem tendsto_setIntegral_Icc [CompleteSpace K] (hS : maximalSpectralIntegral μS = T.adjointComp)
    (hd : Dense (T.domain : Set H)) (hc : T.IsClosable) (x : T.domain) :
    Tendsto (fun n : ℕ => ∫ r in Set.Icc (-(n : ℝ)) n, r ∂μS.diagonalMeasure x) atTop
      (𝓝 (‖T x‖ ^ 2)) := by
  set a : ℕ → ℝ := fun n => ∫ r in Set.Icc (-(n : ℝ)) n, r ∂μS.diagonalMeasure x
  have hyT := fun n : ℕ => cutoffVec_mem_domain_T μS hS measurableSet_Icc (Nat.cast_nonneg n)
    subset_rfl (x : H)
  let y : ℕ → T.domain := fun n => ⟨_, hyT n⟩
  have ha1 : ∀ n, ‖T (y n)‖ ^ 2 = a n := fun n =>
    norm_sq_cutoffVec μS hS hd measurableSet_Icc (Nat.cast_nonneg n) subset_rfl (x : H)
  have ha2 : ∀ n, (⟪T (y n), T x⟫_ℂ).re = a n := fun n =>
    re_inner_cutoffVec μS hS hd measurableSet_Icc (Nat.cast_nonneg n) subset_rfl x
  -- `w n = x - yₙ`
  have hw : ∀ n, (⟪T (x - y n), T x⟫_ℂ).re = ‖T x‖ ^ 2 - a n := fun n => by
    rw [LinearPMap.map_sub, inner_sub_left, Complex.sub_re, ha2, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hwn : ∀ n, ‖T (x - y n)‖ ^ 2 = ‖T x‖ ^ 2 - a n := fun n => by
    rw [LinearPMap.map_sub, @norm_sub_sq ℂ, inner_re_symm, RCLike.re_to_complex, ha2, ha1]
    ring
  have hle : ∀ n, ‖T (x - y n)‖ ≤ ‖T x‖ := fun n => by
    have h0 : 0 ≤ a n := ha1 n ▸ sq_nonneg _
    have h1 : ‖T (x - y n)‖ ^ 2 ≤ ‖T x‖ ^ 2 := by rw [hwn]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  -- `x - yₙ → 0`
  have hw0 : Tendsto (fun n => ((x - y n : T.domain) : H)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (x : H))).sub (spectralCutoff_tendsto μS (x : H))
    rw [sub_self] at h
    refine h.congr fun n => ?_
    simp only [Submodule.coe_sub, y, cutoffVec_eq]
    rfl
  -- `re ⟨T (x - yₙ), T x⟩ → 0`, tested against the dense domain of `T.adjoint`
  have hweak : Tendsto (fun n => (⟪T (x - y n), T x⟫_ℂ).re) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M := ‖T x‖
    obtain ⟨v, hv, hvd⟩ := (LinearPMap.dense_adjoint_domain hc).exists_dist_lt (T x)
      (show 0 < ε / (2 * (M + 1)) by positivity)
    let v' : T.adjoint.domain := ⟨v, hv⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw0 (ε / (2 * (‖T.adjoint v'‖ + 1))) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hN' := hN n hn
    rw [dist_zero_right] at hN'
    have hadj : ⟪T (x - y n), v⟫_ℂ = ⟪((x - y n : T.domain) : H), T.adjoint v'⟫_ℂ := by
      rw [← inner_conj_symm, ← LinearPMap.adjoint_isFormalAdjoint hd v' (x - y n),
        inner_conj_symm]
    have h1 : ‖⟪T (x - y n), v⟫_ℂ‖ ≤ ε / 2 := by
      rw [hadj]
      refine (norm_inner_le_norm _ _).trans ?_
      have := hN'.le
      calc ‖((x - y n : T.domain) : H)‖ * ‖T.adjoint v'‖
          ≤ ε / (2 * (‖T.adjoint v'‖ + 1)) * (‖T.adjoint v'‖ + 1) := by
            gcongr; linarith [norm_nonneg (T.adjoint v')]
        _ = ε / 2 := by field_simp
    have h2 : ‖⟪T (x - y n), T x - v⟫_ℂ‖ < ε / 2 := by
      refine (norm_inner_le_norm _ _).trans_lt ?_
      rw [dist_eq_norm] at hvd
      calc ‖T (x - y n)‖ * ‖T x - v‖ ≤ M * ‖T x - v‖ := by gcongr; exact hle n
        _ ≤ M * (ε / (2 * (M + 1))) := by gcongr
        _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg (T x)]
    rw [Real.dist_eq, sub_zero]
    calc |(⟪T (x - y n), T x⟫_ℂ).re| ≤ ‖⟪T (x - y n), T x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖⟪T (x - y n), v⟫_ℂ + ⟪T (x - y n), T x - v⟫_ℂ‖ := by
        rw [← inner_add_right, add_sub_cancel]
      _ ≤ ‖⟪T (x - y n), v⟫_ℂ‖ + ‖⟪T (x - y n), T x - v⟫_ℂ‖ := norm_add_le _ _
      _ < ε := by linarith
  have h := (tendsto_const_nhds (x := ‖T x‖ ^ 2)).sub hweak
  rw [sub_zero] at h
  exact h.congr fun n => by rw [hw]; ring

/-- **The mean of `T.adjointT` in the domain of `T`**: `∫ λ dμₓ = ‖T x‖²`, in `[0, ∞]`. -/
theorem lintegral_diagonalMeasure_eq_norm_sq [CompleteSpace K]
    (hS : maximalSpectralIntegral μS = T.adjointComp) (hd : Dense (T.domain : Set H))
    (hc : T.IsClosable) (x : T.domain) :
    ∫⁻ r, ENNReal.ofReal r ∂μS.diagonalMeasure x = ENNReal.ofReal (‖T x‖ ^ 2) := by
  have h0 := ae_nonneg_diagonalMeasure μS hS hd x
  have h1 : ∀ n : ℕ, ENNReal.ofReal (∫ r in Set.Icc (-(n : ℝ)) n, r ∂μS.diagonalMeasure x) =
      (μS.diagonalMeasure x).withDensity (fun r => ENNReal.ofReal r) (spectralCutoffSet n) :=
    fun n => by
      rw [spectralCutoffSet, withDensity_apply _ measurableSet_Icc,
        ofReal_integral_eq_lintegral_ofReal]
      · exact Measure.integrableOn_of_bounded (M := n) measure_Icc_lt_top.ne
          measurable_id.aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
            rw [Real.norm_eq_abs]; exact abs_le.2 hr)
      · exact ae_restrict_of_ae h0
  have h2 := tendsto_measure_iUnion_atTop
    (μ := (μS.diagonalMeasure x).withDensity fun r => ENNReal.ofReal r) spectralCutoffSet_mono
  rw [spectralCutoffSet_iUnion, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  refine tendsto_nhds_unique h2 ?_
  exact ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_setIntegral_Icc μS hS hd hc x)).congr h1

/-- **The mean of `T.adjointT` in the domain of `T`**: `λ` is `μₓ`-integrable and
`∫ λ dμₓ = ‖T x‖²`. -/
theorem integral_diagonalMeasure_eq_norm_sq [CompleteSpace K]
    (hS : maximalSpectralIntegral μS = T.adjointComp) (hd : Dense (T.domain : Set H))
    (hc : T.IsClosable) (x : T.domain) :
    Integrable (fun r : ℝ => r) (μS.diagonalMeasure x) ∧
      ∫ r, r ∂μS.diagonalMeasure x = ‖T x‖ ^ 2 := by
  have h0 := ae_nonneg_diagonalMeasure μS hS hd x
  have h1 := lintegral_diagonalMeasure_eq_norm_sq μS hS hd hc x
  refine ⟨⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 ?_⟩, ?_⟩
  · rw [h1]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 measurable_id.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (sq_nonneg _)]

end AdjointComp

end PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure
