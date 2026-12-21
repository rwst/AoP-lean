/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The deficiency equation of `X³P + PX³`

With `P = -iħ d/dx`, the operator `T = X³P + PX³` acts as `T ψ = -iħ (2t³ψ' + 3t²ψ)`. The
equation `2t³ h' + 3t² h - h = 0` has the solution

`h(t) = (t²)^{-3/4} e^{-1/(4t²)}`,

which vanishes at `0` with all derivatives and decays like `|t|^{-3/2}` at `±∞`. So `h`
restricted to `t > 0` is square integrable, and `T† h = -iħ h`. The equation
`2t³ψ' + 3t²ψ - ψ = f` with `f` smooth and supported away from `0` has the solution
`ψ = h ∫₀ᵗ f w`, `w = 1/(2t³h)`, and `ψ` has compact support if `∫ f w = 0` on each half-line. The weight `w` grows like `|t|^{-3/2}` at `0`
and is not square integrable there; this makes the other deficiency space zero.

This file has the analysis on `ℝ`.

## Main results

* `CubicDeficiency.hasDerivAt_cubicRoot`, `CubicDeficiency.cubicRoot_ode`: `h` solves the equation;
* `CubicDeficiency.continuous_cubicRoot`, `CubicDeficiency.cubicRoot_le`: `0 ≤ h ≤ 4`;
* `CubicDeficiency.integrableOn_cubicRoot_sq`: `∫_0^∞ h² < ∞`;
* `CubicDeficiency.integral_Ioi_mul_cubicRoot`: `∫_0^∞ (2t³χ' + 3t²χ + χ) h = 0`, that is,
  `T† h = -iħ h`;
* `CubicDeficiency.exists_cubic_solution`: `2t³ψ' + 3t²ψ - ψ = f` has a smooth compactly supported
  solution if `∫ f w = 0` on both half-lines;
* `CubicDeficiency.ae_eq_zero_of_cubic`: a square-integrable `U` annihilated by all such `f`
  vanishes, i.e. `ker (T† - iħ) = 0`.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace CubicDeficiency

/-- `h(t) = (t²)^{-3/4} e^{-1/(4t²)}`, with `h(0) = 0`. -/
def cubicRoot (t : ℝ) : ℝ := (t ^ 2) ^ (-3 / 4 : ℝ) * Real.exp (-1 / (4 * t ^ 2))

lemma cubicRoot_zero : cubicRoot 0 = 0 := by simp [cubicRoot]

lemma cubicRoot_pos {t : ℝ} (ht : t ≠ 0) : 0 < cubicRoot t :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma cubicRoot_nonneg (t : ℝ) : 0 ≤ cubicRoot t :=
  mul_nonneg (Real.rpow_nonneg (sq_nonneg t) _) (Real.exp_pos _).le

/-- `h' = h (1 - 3t²) / (2t³)`. -/
lemma hasDerivAt_cubicRoot {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt cubicRoot (cubicRoot t * (1 - 3 * t ^ 2) / (2 * t ^ 3)) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h1 : HasDerivAt (fun t : ℝ => (t ^ 2) ^ (-3 / 4 : ℝ))
      (2 * t * (-3 / 4) * (t ^ 2) ^ (-3 / 4 - 1 : ℝ)) t := by
    have := ((hasDerivAt_pow 2 t).rpow_const (p := (-3 / 4 : ℝ)) (Or.inl ht2))
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => -1 / (4 * t ^ 2)) (1 / (2 * t ^ 3)) t := by
    have := (((hasDerivAt_pow 2 t).const_mul 4).inv (by positivity)).neg
    convert this using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp; ring
  have h3 := h1.mul h2.exp
  convert h3 using 1
  · rfl
  · rw [Real.rpow_sub_one ht2, cubicRoot]
    field_simp
    ring

/-- **The equation**: `2t³ h' + 3t² h - h = 0`. -/
lemma cubicRoot_ode {t : ℝ} (ht : t ≠ 0) :
    2 * t ^ 3 * (cubicRoot t * (1 - 3 * t ^ 2) / (2 * t ^ 3)) + 3 * t ^ 2 * cubicRoot t -
      cubicRoot t = 0 := by
  field_simp
  ring

/-- `h(t) ≤ 4 (t²)^{1/4}`, from `e^{-s} ≤ 1/s`. -/
lemma cubicRoot_le_rpow (t : ℝ) : cubicRoot t ≤ 4 * (t ^ 2) ^ (1 / 4 : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cubicRoot_zero]
  have ht2 : 0 < t ^ 2 := by positivity
  have he : Real.exp (-1 / (4 * t ^ 2)) ≤ 4 * t ^ 2 := by
    have := Real.add_one_le_exp (1 / (4 * t ^ 2))
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (4 * t ^ 2)⁻¹ = 1 / (4 * t ^ 2) := by rw [one_div]
      _ ≤ _ := by linarith
  calc cubicRoot t ≤ (t ^ 2) ^ (-3 / 4 : ℝ) * (4 * t ^ 2) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht2.le _)
    _ = 4 * ((t ^ 2) ^ (-3 / 4 : ℝ) * (t ^ 2) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 4 * (t ^ 2) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add ht2]; norm_num

lemma cubicRoot_le_rpow' (t : ℝ) : cubicRoot t ≤ (t ^ 2) ^ (-3 / 4 : ℝ) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (sq_nonneg t) _)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

lemma continuous_cubicRoot : Continuous cubicRoot := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, cubicRoot_zero]
    have h0 : Tendsto (fun t : ℝ => 4 * (t ^ 2) ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => 4 * (t ^ 2) ^ (1 / 4 : ℝ) :=
        continuous_const.mul ((continuous_pow 2).rpow_const fun _ => Or.inr (by norm_num))
      simpa using this.tendsto 0
    exact squeeze_zero cubicRoot_nonneg cubicRoot_le_rpow h0
  · exact (hasDerivAt_cubicRoot ht).continuousAt

/-- `0 ≤ h ≤ 4`. -/
lemma cubicRoot_le (t : ℝ) : cubicRoot t ≤ 4 := by
  rcases le_total (t ^ 2) 1 with h | h
  · refine (cubicRoot_le_rpow t).trans ?_
    have : (t ^ 2) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (sq_nonneg t) h (by norm_num)
    linarith
  · refine (cubicRoot_le_rpow' t).trans ?_
    exact (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)).trans (by norm_num)

/-- **`h` is square integrable on `t > 0`.** -/
lemma integrableOn_cubicRoot_sq : IntegrableOn (fun t => cubicRoot t ^ 2) (Ioi 0) := by
  have hm : Continuous fun t => cubicRoot t ^ 2 := continuous_cubicRoot.pow 2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · exact (hm.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) one_pos).mono'
      hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (cubicRoot_nonneg t)]
    calc cubicRoot t ^ 2 ≤ ((t ^ 2) ^ (-3 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (cubicRoot_nonneg t) (cubicRoot_le_rpow' t) 2
      _ = t ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg t), ← Real.rpow_natCast t 2,
            ← Real.rpow_mul (by linarith)]
          norm_num

/-! ### The vector `h` of a deficiency space -/

/-- **`h` solves the adjoint equation on `t > 0`**: `∫_0^∞ (2t³χ' + 3t²χ + χ) h = 0` for a `C¹`
function `χ` with `t³χ(t) → 0` and an integrable `2t³χ' + 3t²χ + χ`. -/
theorem integral_Ioi_mul_cubicRoot {χ χ' : ℝ → ℂ} (hd : ∀ t, HasDerivAt χ (χ' t) t)
    (hint : Integrable fun t => 2 * t ^ 3 * χ' t + 3 * t ^ 2 * χ t + χ t)
    (hlim : Tendsto (fun t : ℝ => (t : ℂ) ^ 3 * χ t) atTop (𝓝 0)) :
    ∫ t in Ioi 0, (2 * t ^ 3 * χ' t + 3 * t ^ 2 * χ t + χ t) * (cubicRoot t : ℂ) = 0 := by
  set F : ℝ → ℂ := fun t => 2 * (t : ℂ) ^ 3 * χ t * (cubicRoot t : ℂ)
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hFc : Continuous F := by
    have := Complex.continuous_ofReal.comp continuous_cubicRoot
    simp only [F]; fun_prop
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F
      ((2 * t ^ 3 * χ' t + 3 * t ^ 2 * χ t + χ t) * (cubicRoot t : ℂ)) t := fun t ht => by
    have ht0 : t ≠ 0 := (ne_of_lt ht).symm
    have h1 : HasDerivAt (fun t : ℝ => 2 * (t : ℂ) ^ 3) (6 * (t : ℂ) ^ 2) t := by
      have h := ((hasDerivAt_id t).ofReal_comp.pow 3).const_mul (2 : ℂ)
      simp only [id] at h
      convert h using 1
      push_cast; ring
    have h2 := (hasDerivAt_cubicRoot ht0).ofReal_comp
    have h3 := (h1.mul (hd t)).mul h2
    convert h3 using 1
    simp only [Pi.mul_apply]
    have e : (cubicRoot t : ℂ) * ((1 : ℂ) - 3 * (t : ℂ) ^ 2) / (2 * (t : ℂ) ^ 3) *
        (2 * (t : ℂ) ^ 3) = (cubicRoot t : ℂ) * (1 - 3 * (t : ℂ) ^ 2) := by
      field_simp
    push_cast
    linear_combination (-(χ t)) * e
  have hFint : IntegrableOn
      (fun t => (2 * t ^ 3 * χ' t + 3 * t ^ 2 * χ t + χ t) * (cubicRoot t : ℂ)) (Ioi 0) :=
    (hint.mul_bdd (c := 4)
      (Complex.continuous_ofReal.comp continuous_cubicRoot).aestronglyMeasurable
      (.of_forall fun t => by
        rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (cubicRoot_nonneg t)]
        exact cubicRoot_le t)).integrableOn
  have hFlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t : ℝ => 8 * ‖(t : ℂ) ^ 3 * χ t‖) (fun t => ?_) ?_
    · simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cubicRoot_nonneg t)]
      have := cubicRoot_le t
      rw [show ‖(2 : ℂ)‖ = 2 by simp]
      nlinarith [norm_nonneg ((t : ℂ) ^ 3), norm_nonneg (χ t), cubicRoot_nonneg t,
        mul_nonneg (norm_nonneg ((t : ℂ) ^ 3)) (norm_nonneg (χ t))]
    · simpa using (hlim.norm.const_mul 8)
  have := integral_Ioi_of_hasDerivAt_of_tendsto hFc.continuousWithinAt hF hFint hFlim
  rw [this]
  simp [F, cubicRoot_zero]

/-! ### Solving `2t³ψ' + 3t²ψ - ψ = f` -/

/-- The weight `w = 1/(2t³h)`. -/
def cubicWeight (t : ℝ) : ℝ := 1 / (2 * t ^ 3 * cubicRoot t)

lemma mul_cubicWeight {t : ℝ} (ht : t ≠ 0) : 2 * t ^ 3 * cubicRoot t * cubicWeight t = 1 := by
  have := (cubicRoot_pos ht).ne'
  rw [cubicWeight, mul_one_div_cancel (by positivity)]

lemma contDiffAt_cubicRoot {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ cubicRoot t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  change ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2) ^ (-3 / 4 : ℝ) * Real.exp (-1 / (4 * t ^ 2))) t
  have hp : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 2) t := by fun_prop
  exact (hp.rpow_const_of_ne ht2).mul
    (Real.contDiff_exp.contDiffAt.comp t
      (contDiffAt_const.div (contDiffAt_const.mul hp) (mul_ne_zero four_ne_zero ht2)))

lemma contDiffAt_cubicWeight {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ cubicWeight t := by
  have hp : ContDiffAt ℝ ∞ (fun t : ℝ => 2 * t ^ 3) t := by fun_prop
  exact contDiffAt_const.div (hp.mul (contDiffAt_cubicRoot ht))
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 ht)) (cubicRoot_pos ht).ne')

/-- **The equation `2t³ψ' + 3t²ψ - ψ = f`** has a smooth compactly supported solution if `f` is
smooth, compactly supported away from `0`, and `∫ f w = 0` on both half-lines: `ψ = h ∫₀ᵗ f w`. -/
theorem exists_cubic_solution {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (hpos : ∫ t in Ioi 0, f t * cubicWeight t = 0)
    (hneg : ∫ t in Iic 0, f t * cubicWeight t = 0) :
    ∃ ψ ψ' : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ t, HasDerivAt ψ (ψ' t) t) ∧
      ∀ t, 2 * t ^ 3 * ψ' t + 3 * t ^ 2 * ψ t - ψ t = f t := by
  set g : ℝ → ℝ := fun t => f t * cubicWeight t
  have hg0 : ∀ t ∉ tsupport f, g =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with s hs
    simp only [g, hs, Pi.zero_apply, zero_mul]
  have hgc : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ tsupport f
    · exact hf.contDiffAt.mul (contDiffAt_cubicWeight fun h => hf0 (h ▸ ht))
    · exact contDiffAt_const.congr_of_eventuallyEq (hg0 t ht)
  have hfz : ∀ t ∉ tsupport f, f t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
  -- `f = 0` near `0` and outside `[-R, R]`
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport f).isOpen_compl 0 hf0
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  have hfR : ∀ t, R < |t| → f t = 0 := fun t ht => hfz t fun h => by
    have := hR h
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hK : ∀ t, HasDerivAt K (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.continuous.intervalIntegrable 0 t)
      (hgc.continuous.stronglyMeasurableAtFilter _ _) hgc.continuous.continuousAt
  have hderiv : deriv K = g := funext fun t => (hK t).deriv
  have hKc : ContDiff ℝ ∞ K :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hK t).differentiableAt, hderiv ▸ hgc⟩
  have hK0 : ∀ t, |t| < δ → K t = 0 := fun t ht => by
    simp only [K]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
      intervalIntegral.integral_zero]
    have hs' : |s| < δ := by
      rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · rw [abs_lt] at ht ⊢; constructor <;> linarith
    simp only [g, hfz s fun h => hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]) h,
      zero_mul]
  have hKR : ∀ t, R < |t| → K t = 0 := fun t ht => by
    have hgR : ∀ s, R < |s| → g s = 0 := fun s hs => by simp only [g, hfR s hs, zero_mul]
    rcases lt_or_ge 0 t with h0 | h0
    · rw [abs_of_pos h0] at ht
      simp only [K]
      rw [intervalIntegral.integral_of_le h0.le, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_Ioi Ioc_subset_Ioi_self fun s hs => hgR s ?_]
      · exact hpos
      have : t < s := by by_contra h; exact hs.2 ⟨hs.1, not_lt.1 h⟩
      rw [abs_of_pos (hs.1 : (0 : ℝ) < s)]; linarith
    · rw [abs_of_nonpos h0] at ht
      simp only [K]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h0,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
          (fun s (hs : s ∈ Ioc t 0) => hs.2) fun s hs => hgR s ?_]
      · rw [hneg, neg_zero]
      have : s ≤ t := by by_contra h; exact hs.2 ⟨lt_of_not_ge h, hs.1⟩
      rw [abs_of_nonpos (by linarith [hs.1] : s ≤ 0)]; linarith
  refine ⟨fun t => cubicRoot t * K t,
    fun t => cubicRoot t * (1 - 3 * t ^ 2) / (2 * t ^ 3) * K t + cubicRoot t * g t, ?_, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : |t| < δ
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      have : Metric.ball 0 δ ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
      filter_upwards [this] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      simp [hK0 s hs]
    · have ht0 : t ≠ 0 := fun h => ht (by rw [h, abs_zero]; exact hδ)
      exact (contDiffAt_cubicRoot ht0).mul hKc.contDiffAt
  · refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    have : R < |t| := by
      by_contra h
      exact ht (abs_le.1 (not_lt.1 h))
    simp [hKR t this]
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · have hz : (fun t => cubicRoot t * K t) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        simp [hK0 s hs]
      have := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
      simpa [cubicRoot_zero] using this
    · exact (hasDerivAt_cubicRoot ht).mul (hK t)
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [cubicRoot_zero, hfz 0 hf0]
    · have h1 := mul_cubicWeight ht
      have h2 := cubicRoot_ode ht
      simp only [g]
      linear_combination (K t) * h2 + (f t) * h1

/-! ### The other deficiency space is zero -/

/-- A smooth function times `w` is smooth if it is supported away from `0`. -/
lemma contDiff_mul_cubicWeight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : (0 : ℝ) ∉ tsupport f) :
    ContDiff ℝ ∞ fun t => f t * cubicWeight t :=
  contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ tsupport f
    · exact hf.contDiffAt.mul (contDiffAt_cubicWeight fun h => hf0 (h ▸ ht))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with s hs
      simp only [hs, Pi.zero_apply, zero_mul]

lemma abs_cubicWeight_ge {t : ℝ} (ht : t ≠ 0) : (t ^ 2) ^ (-3 / 4 : ℝ) / 2 ≤ |cubicWeight t| := by
  have hh := cubicRoot_pos ht
  have ht2 : 0 < t ^ 2 := by positivity
  rw [cubicWeight, abs_div, abs_one, abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hh,
    le_div_iff₀ (by positivity)]
  have h1 : |t| ^ 3 = (t ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← sq_abs t, ← Real.rpow_natCast (|t|) 2, ← Real.rpow_mul (abs_nonneg t),
      ← Real.rpow_natCast (|t|) 3]
    norm_num
  calc (t ^ 2) ^ (-3 / 4 : ℝ) / 2 * (2 * |t| ^ 3 * cubicRoot t)
      ≤ (t ^ 2) ^ (-3 / 4 : ℝ) / 2 * (2 * |t| ^ 3 * (t ^ 2) ^ (-3 / 4 : ℝ)) := by
        gcongr; exact cubicRoot_le_rpow' t
    _ = (t ^ 2) ^ (-3 / 4 + (3 / 2 + -3 / 4) : ℝ) := by
        rw [h1, Real.rpow_add ht2, Real.rpow_add ht2]; ring
    _ = 1 := by norm_num

lemma integrableOn_rpow_of_ae_eq {U : ℝ → ℂ} (hU : MemLp U 2) {c : ℂ} (hc : c ≠ 0) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJ0 : ∀ t ∈ J, t ≠ 0) (h : ∀ᵐ t, t ∈ J → U t = c * cubicWeight t) :
    IntegrableOn (fun t : ℝ => (t ^ 2) ^ (-3 / 2 : ℝ)) J := by
  have hi : Integrable fun t => ‖U t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  refine ((hi.integrableOn (s := J)).const_mul (4 / ‖c‖ ^ 2)).mono'
    ((measurable_id.pow_const 2).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hJ, ae_restrict_of_ae h] with t htJ ht
  rw [ht htJ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg t) _)]
  have h1 := abs_cubicWeight_ge (hJ0 t htJ)
  have h2 : (t ^ 2) ^ (-3 / 2 : ℝ) = ((t ^ 2) ^ (-3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((t ^ 2) ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul (sq_nonneg t)]; norm_num
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  rw [h2, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [Real.rpow_nonneg (sq_nonneg t) (-3 / 4 : ℝ)]

/-- **`w` is not square integrable at `0`**: if `U = c w` on a half-line next to `0` and `U ∈ L²`,
then `c = 0`. -/
lemma eq_zero_of_ae_eq_mul_cubicWeight {U : ℝ → ℂ} (hU : MemLp U 2) {c : ℂ} {S : Set ℝ}
    (hS : S = Ioi 0 ∨ S = Iio 0) (h : ∀ᵐ t, t ∈ S → U t = c * cubicWeight t) : c = 0 := by
  by_contra hc
  rcases hS with rfl | rfl
  · have hint := integrableOn_rpow_of_ae_eq hU hc measurableSet_Ioo (fun t ht => ht.1.ne')
      (h.mono fun t ht ht' => ht (Ioo_subset_Ioi_self ht') : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → _)
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -3) one_pos).1
      (hint.congr_fun (fun t ht => by
      simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num) measurableSet_Ioo)
    norm_num at this
  · have hint := integrableOn_rpow_of_ae_eq hU hc measurableSet_Ioo (fun t ht => ht.2.ne)
      (h.mono fun t ht ht' => ht (Ioo_subset_Iio_self ht') : ∀ᵐ t, t ∈ Ioo (-1 : ℝ) 0 → _)
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ => (t ^ 2) ^ (-3 / 2 : ℝ))
      (s := Ioo (-1) 0)
    rw [Set.neg_preimage, Set.neg_Ioo, neg_neg, neg_zero] at hneg
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -3) one_pos).1
      ((hneg.2 hint).congr_fun
      (fun t ht => by
        simp only [Function.comp_apply, neg_sq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num) measurableSet_Ioo)
    norm_num at this

lemma integrable_mul_cubicWeight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) : Integrable fun t => f t * cubicWeight t :=
  (contDiff_mul_cubicWeight hf hf0).continuous.integrable_of_hasCompactSupport hfc.mul_right

/-- If `∫ f U = 0` for all test functions `f` on `S` with `∫ f w = 0`, then `U = c w` on `S`. -/
lemma exists_const_of_annihilates {S : Set ℝ} (hS : IsOpen S) (hS0 : (0 : ℝ) ∉ S) {x₁ : ℝ}
    (hx₁ : x₁ ∈ S) {U : ℝ → ℂ} (hU : LocallyIntegrable U)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ S →
      ∫ t, f t * cubicWeight t = 0 → ∫ t, (f t : ℂ) * U t = 0) :
    ∃ c : ℂ, ∀ᵐ t, t ∈ S → U t = c * cubicWeight t := by
  have hS0' : ∀ {f : ℝ → ℝ}, tsupport f ⊆ S → (0 : ℝ) ∉ tsupport f := fun hf h0 => hS0 (hf h0)
  have hIU : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable fun t => (f t : ℂ) * U t := fun hf hfc => by
    simpa [Complex.real_smul] using hU.integrable_smul_left_of_hasCompactSupport hf.continuous hfc
  -- a test function `g₀` on `S` with `∫ g₀ w = 1`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS x₁ hx₁
  let b : ContDiffBump x₁ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbS : tsupport b ⊆ S := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  set g₁ : ℝ → ℝ := fun t => b t * cubicWeight t
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_mul_cubicWeight b.contDiff (hS0' hbS)
  have hg₁c : HasCompactSupport g₁ := b.hasCompactSupport.mul_right
  have hg₁S : tsupport g₁ ⊆ S := (tsupport_mul_subset_left).trans hbS
  set a := ∫ t, g₁ t * cubicWeight t
  have ha : 0 < a := by
    have hx0 : x₁ ≠ 0 := fun h0 => hS0 (h0 ▸ hx₁)
    have hcont : Continuous fun t => g₁ t * cubicWeight t :=
      (contDiff_mul_cubicWeight hg₁ (hS0' hg₁S)).continuous
    have hnn : 0 ≤ fun t => g₁ t * cubicWeight t := fun t => by
      simp only [g₁, Pi.zero_apply, mul_assoc]
      exact mul_nonneg (b.nonneg) (mul_self_nonneg _)
    refine (integral_pos_iff_support_of_nonneg hnn
      (hcont.integrable_of_hasCompactSupport hg₁c.mul_right)).2 ?_
    refine Measure.measure_pos_of_mem_nhds (x := x₁) _ (hcont.continuousAt.eventually_ne ?_)
    simp only [g₁, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [b]; linarith)),
      one_mul]
    have := cubicRoot_pos hx0
    simp only [cubicWeight]
    exact mul_self_ne_zero.2 (one_div_ne_zero (by positivity))
  set g₀ : ℝ → ℝ := fun t => a⁻¹ * g₁ t
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_const.mul hg₁
  have hg₀c : HasCompactSupport g₀ := hg₁c.mul_left
  have hg₀S : tsupport g₀ ⊆ S := (tsupport_mul_subset_right).trans hg₁S
  have hg₀1 : ∫ t, g₀ t * cubicWeight t = 1 := by
    simp only [g₀, mul_assoc, integral_const_mul]
    exact inv_mul_cancel₀ ha.ne'
  set c : ℂ := ∫ t, (g₀ t : ℂ) * U t
  -- `∫ g U = (∫ g w) c`
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ S →
      ∫ t, (g t : ℂ) * U t = (∫ t, g t * cubicWeight t : ℝ) * c := fun g hg hgc hgS => by
    set ag := ∫ t, g t * cubicWeight t
    have hf := h (fun t => g t - ag * g₀ t) (hg.sub (contDiff_const.mul hg₀))
      (hgc.sub hg₀c.mul_left) (by
        refine (closure_mono (Function.support_sub _ _)).trans ?_
        rw [closure_union]
        exact union_subset hgS ((closure_mono (Function.support_mul_subset_right _ _)).trans hg₀S))
      (by
        simp only [sub_mul, mul_assoc]
        rw [integral_sub (integrable_mul_cubicWeight hg hgc (hS0' hgS))
          ((integrable_mul_cubicWeight hg₀ hg₀c (hS0' hg₀S)).const_mul ag), integral_const_mul,
          hg₀1, mul_one]
        exact sub_self _)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc] at hf
    rw [integral_sub (hIU hg hgc) ((hIU hg₀ hg₀c).const_mul _), integral_const_mul,
      sub_eq_zero] at hf
    exact hf
  refine ⟨c, ?_⟩
  have hw : ContinuousOn (fun t => c * (cubicWeight t : ℂ)) S := fun t ht =>
    (continuous_const.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
      (contDiffAt_cubicWeight fun h0 => hS0 (h0 ▸ ht)).continuousAt)).continuousWithinAt
  have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hU.locallyIntegrableOn S).sub (hw.locallyIntegrableOn hS.measurableSet))
    fun g hg hgc hgS => by
      have hgw : Integrable fun t => c * ((g t * cubicWeight t : ℝ) : ℂ) :=
        ((integrable_mul_cubicWeight hg hgc (hS0' hgS)).ofReal (𝕜 := ℂ)).const_mul c
      have e1 : ∫ t, g t • (U t - c * (cubicWeight t : ℂ)) =
          ∫ t, ((g t : ℂ) * U t - c * ((g t * cubicWeight t : ℝ) : ℂ)) :=
        integral_congr_ae (.of_forall fun t => by
          simp only [Complex.real_smul, Complex.ofReal_mul]; ring)
      rw [show (fun x => g x • (U - fun t => c * (cubicWeight t : ℂ)) x) =
          fun t => g t • (U t - c * (cubicWeight t : ℂ)) from rfl,
        e1, integral_sub (hIU hg hgc) hgw, integral_const_mul, integral_complex_ofReal,
        key g hg hgc hgS]
      ring
  filter_upwards [hz] with t ht hS'
  exact sub_eq_zero.1 (ht hS')

/-- **The deficiency space `ker (T† - iħ)` is zero**, on `ℝ`: an `L²` function with `∫ f U = 0` for
every `f = 2t³ψ' + 3t²ψ - ψ` (`f` smooth, supported away from `0`, `∫ f w = 0` on both
half-lines) vanishes. -/
theorem ae_eq_zero_of_cubic {U : ℝ → ℂ} (hU : MemLp U 2)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (0 : ℝ) ∉ tsupport f →
      ∫ t in Ioi 0, f t * cubicWeight t = 0 → ∫ t in Iic 0, f t * cubicWeight t = 0 →
        ∫ t, (f t : ℂ) * U t = 0) :
    U =ᵐ[volume] 0 := by
  have hloc := hU.locallyIntegrable one_le_two
  have side : ∀ S : Set ℝ, (S = Ioi 0 ∨ S = Iio 0) → ∀ᵐ t, t ∈ S → U t = 0 := by
    intro S hS
    have hSo : IsOpen S := by rcases hS with rfl | rfl; exacts [isOpen_Ioi, isOpen_Iio]
    have hS0 : (0 : ℝ) ∉ S := by rcases hS with rfl | rfl <;> simp
    have hx : (if S = Ioi 0 then (1 : ℝ) else -1) ∈ S := by
      rcases hS with rfl | rfl
      · simp
      · have : Iio (0 : ℝ) ≠ Ioi 0 := fun h => by
          have := h ▸ (show (-1 : ℝ) ∈ Iio 0 by norm_num); norm_num at this
        simp [this]
    obtain ⟨c, hc⟩ := exists_const_of_annihilates hSo hS0 hx hloc fun f hf hfc hfS hfw => by
      have hf0 : (0 : ℝ) ∉ tsupport f := fun h0 => hS0 (hfS h0)
      have hz : ∀ t ∉ S, f t * cubicWeight t = 0 := fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport fun h => ht (hfS h), zero_mul]
      have hS' : ∀ T : Set ℝ, MeasurableSet T → (T = Ioi 0 ∨ T = Iic 0) →
          ∫ t in T, f t * cubicWeight t = 0 := by
        intro T hT hT'
        by_cases hST : S ⊆ T
        · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t fun h => ht (hST h),
            hfw]
        · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t fun htS => hST ?_
          rcases hS with rfl | rfl <;> rcases hT' with rfl | rfl
          · exact absurd subset_rfl hST
          · exact absurd ((show (0 : ℝ) < t from htS).not_ge ht) id
          · exact absurd ((show t < 0 from htS).not_gt ht) id
          · exact absurd (Iio_subset_Iic_self) hST
      exact h f hf hfc hf0 (hS' _ measurableSet_Ioi (Or.inl rfl))
        (hS' _ measurableSet_Iic (Or.inr rfl))
    have hc0 := eq_zero_of_ae_eq_mul_cubicWeight hU hS hc
    filter_upwards [hc] with t ht htS
    rw [ht htS, hc0, zero_mul]
  filter_upwards [side _ (Or.inl rfl), side _ (Or.inr rfl),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))] with t h1 h2 h3
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact h2 ht
  · exact absurd ht h3
  · exact h1 ht

end CubicDeficiency
