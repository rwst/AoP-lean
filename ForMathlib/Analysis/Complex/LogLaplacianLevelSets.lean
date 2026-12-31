/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Integral.MeanInequalities
public import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
public import TauCeti.Analysis.BoundedVariation.LevelSurface
public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.MeasureTheory.Function.Coarea.DistributionFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Level sets of a function with `Δ log u = -4π`

Let `u : ℂ → ℝ` be `C¹`, with superlevel sets `{u > t}` of finite area for `t > 0`, and write
`μ(t) = |{u > t}|` for its distribution function. Assume the *divergence bound*
`∫_{u = t} |∇u| dH¹ ≤ 4 π t μ(t)` for almost every `t > 0`, stated on the regular part
`{∇u ≠ 0}` of the level set (the integrand vanishes off it).

Under these hypotheses, for almost every `t > 0` below the supremum of `u`, three facts

* the isoperimetric inequality `4 π μ(t) ≤ P({u > t})²`,
* `P({u > t}) = H¹({u = t})`, whose critical part is null,
* Cauchy–Schwarz on the level set,

give `∫_{u = t, ∇u ≠ 0} |∇u|⁻¹ dH¹ ≥ 1 / t`. The left side is at most `-μ'(t)` (TauCeti), so
`-μ'(t) ≥ 1 / t`. Integrating the a.e. derivative of the monotone function `-μ` shows that
`μ(t) + log t` is antitone on `(0, T]` whenever `u` exceeds every level below `T`, hence
`μ(t) ≥ log (T / t)`. Neither absolute continuity of `μ` nor real analyticity of `u` is used.

This is Lemma 12 of Frank, in the normalization `u = |F|² e^{-π|z|²}` of Nicola and Tilli, with
Green's theorem on smooth superlevel sets replaced by the divergence bound.

The last section proves the divergence bound, with equality, when `u` is `C²`, nonnegative,
tends to `0` at infinity, and satisfies `Δ log u = -4π` where `u > 0` (as `u = |F|² e^{-π|z|²}`
does for `F` entire). Integration by parts against `Φ(u)`, with `Φ' = ψ` continuous and
vanishing near `0`, gives `∫ ψ(u) |∇u|² / u = 4π ∫ Φ(u)`. The coarea formula and the layer cake
turn this into `∫ ψ(τ) L(τ) / τ dτ = 4π ∫ ψ(τ) μ(τ) dτ` for the level integrals `L`. Monotone
approximation of indicators gives the same on intervals, and the uniqueness of measures with
equal values on intervals gives `L(τ) = 4π τ μ(τ)` for almost every `τ > 0`.

## Main results

* `Complex.ae_ofReal_inv_le_setLIntegral_inv_enorm_fderiv`;
* `Complex.ae_inv_le_neg_deriv_volumeReal`;
* `Complex.antitoneOn_volumeReal_setOf_lt_add_log`;
* `Complex.log_div_le_volumeReal_setOf_lt`;
* `Complex.integral_mul_sq_norm_fderiv_div_eq`;
* `Complex.ae_setLIntegral_enorm_fderiv_eq`.

## References

* R. L. Frank, *Sharp inequalities for coherent states and their optimizers*,
  arXiv:2210.14798.
* F. Nicola, P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  arXiv:2106.03423.
-/

open MeasureTheory Set Filter Module Real
open scoped ENNReal

@[expose] public section

namespace Complex

variable {u : ℂ → ℝ}

/-- **The level integral is at least `1 / t`.** For `u : ℂ → ℝ` of class `C¹` with superlevel
sets of finite measure, assume the divergence bound
`∫_{u = t} |∇u| dH¹ ≤ 4 π t |{u > t}|` for almost every `t > 0`. Then for almost every `t > 0`
below the supremum of `u`, `∫_{u = t, ∇u ≠ 0} |∇u|⁻¹ dH¹ ≥ 1 / t`. The proof combines the
isoperimetric inequality with Cauchy–Schwarz on the level set. -/
theorem ae_ofReal_inv_le_setLIntegral_inv_enorm_fderiv (hu : ContDiff ℝ 1 u)
    (hfin : ∀ t, 0 < t → volume {z | t < u z} ≠ ∞)
    (hdiv : ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤
        ENNReal.ofReal (4 * π * t) * volume {z | t < u z}) :
    ∀ᵐ t, 0 < t → (∃ z, t < u z) →
      ENNReal.ofReal t⁻¹ ≤
        ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ⁻¹ ∂μHE[1] := by
  have hL : LocallyLipschitz u := hu.locallyLipschitz
  have hreg : {z | DifferentiableAt ℝ u z ∧ Function.Surjective (fderiv ℝ u z)} =
      {z | fderiv ℝ u z ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, (hu.differentiable one_ne_zero) z, true_and]
    rw [← ContinuousLinearMap.coe_coe, LinearMap.surjective_iff_ne_zero, Ne, Ne,
      ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
  have hper := hL.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure ⊤
  have hnull := hL.ae_restrict_inter_setOf_regular_preimage_eq (univ : Set ℂ)
  simp only [finrank_real_complex, finrank_self, Nat.reduceSub] at hper hnull
  filter_upwards [hper, hnull, hdiv] with t hper hnull hdiv ht ⟨z₀, hz₀⟩
  set S := {z | t < u z} with hS_def
  set E := {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t} with hE_def
  have hS : IsOpen S := isOpen_lt continuous_const hu.continuous
  have hS0 : volume S ≠ 0 := hS.measure_ne_zero volume ⟨z₀, hz₀⟩
  have hSfin := hfin t ht
  -- the isoperimetric inequality: `4 π |S| ≤ P(S)²`
  have hiso := hS.measurableSet.nullMeasurableSet
    |>.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow_of_two_le hSfin (by simp)
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)] at hiso
  simp only [finrank_real_complex] at hiso
  -- the perimeter is the length of the regular part of the level set
  have hPE : TauCeti.perimeter volume ⊤ S = μHE[1] E := by
    rw [hper]
    have := congrArg (fun ν : Measure ℂ ↦ ν univ) hnull
    simpa [hreg, E] using this
  have hE : MeasurableSet E :=
    ((measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ u)).inter
      ((measurableSet_singleton t).preimage hu.continuous.measurable)
  -- Cauchy–Schwarz on `E`
  have hCS := ENNReal.measure_univ_sq_le_lintegral_inv_mul_lintegral
    (ν := μHE[1].restrict E) (g := fun z ↦ ‖fderiv ℝ u z‖ₑ)
    (measurable_fderiv ℝ u).eNorm.aemeasurable
    ((ae_restrict_iff' hE).2 (Eventually.of_forall fun z hz ↦
      (eNorm_ne_zero (E := ℂ →L[ℝ] ℝ)).2 hz.1))
    (Eventually.of_forall fun z ↦ eNorm_ne_top)
  rw [Measure.restrict_apply_univ] at hCS
  have hI : ∫⁻ z in E, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤ ENNReal.ofReal (4 * π * t) * volume S :=
    hdiv ht
  set m := ∫⁻ z in E, ‖fderiv ℝ u z‖ₑ⁻¹ ∂μHE[1]
  set c := ENNReal.ofReal (4 * π) * volume S with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by simp [pi_pos]) hS0
  have hctop : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin
  have key : 1 * c ≤ (m * ENNReal.ofReal t) * c := by
    calc 1 * c = c := one_mul c
      _ ≤ μHE[1] E ^ 2 := by
        rw [← hPE]
        refine le_trans (le_of_eq ?_) (by simpa using hiso)
        rw [hc, ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ m * ∫⁻ z in E, ‖fderiv ℝ u z‖ₑ ∂μHE[1] := hCS
      _ ≤ m * (ENNReal.ofReal (4 * π * t) * volume S) := by gcongr
      _ = (m * ENNReal.ofReal t) * c := by
        rw [hc, mul_comm (4 * π) t, ENNReal.ofReal_mul ht.le]
        ring
  have h1 := (ENNReal.mul_le_mul_iff_left hc0 hctop).1 key
  rw [ENNReal.ofReal_inv_of_pos ht]
  exact ENNReal.inv_le_iff_le_mul (fun _ ↦ by simpa using ht) (by simp) |>.2 (by
    simpa [mul_comm] using h1)

/-- Under the hypotheses of `ae_ofReal_inv_le_setLIntegral_inv_enorm_fderiv`, the distribution
function `μ(t) = |{u > t}|` satisfies `-μ'(t) ≥ 1 / t` for almost every `t > 0` below the
supremum of `u`. -/
theorem ae_inv_le_neg_deriv_volumeReal (hu : ContDiff ℝ 1 u)
    (hfin : ∀ t, 0 < t → volume {z | t < u z} ≠ ∞)
    (hdiv : ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤
        ENNReal.ofReal (4 * π * t) * volume {z | t < u z}) :
    ∀ᵐ t, 0 < t → (∃ z, t < u z) →
      t⁻¹ ≤ -deriv (fun s ↦ volume.real {z | s < u z}) t := by
  have hm := ae_setLIntegral_inv_enorm_fderiv_le_ofReal_neg_deriv (h := u) hfin
  simp only [finrank_real_complex, Nat.reduceSub] at hm
  filter_upwards [hm, ae_ofReal_inv_le_setLIntegral_inv_enorm_fderiv hu hfin hdiv]
    with t hm hl ht hz
  have := (hl ht hz).trans (hm ht)
  rw [ENNReal.ofReal_le_ofReal_iff'] at this
  exact this.resolve_right (by simpa using ht)

/-- **Frank's monotonicity lemma.** Under the hypotheses of
`ae_ofReal_inv_le_setLIntegral_inv_enorm_fderiv`, if every level below `T` is exceeded by `u`,
then `t ↦ |{u > t}| + log t` is antitone on `(0, T]`. -/
theorem antitoneOn_volumeReal_setOf_lt_add_log (hu : ContDiff ℝ 1 u)
    (hfin : ∀ t, 0 < t → volume {z | t < u z} ≠ ∞)
    (hdiv : ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤
        ENNReal.ofReal (4 * π * t) * volume {z | t < u z})
    {T : ℝ} (hT : ∀ t < T, ∃ z, t < u z) :
    AntitoneOn (fun t ↦ volume.real {z | t < u z} + Real.log t) (Ioc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h12
  set μ : ℝ → ℝ := fun s ↦ volume.real {z | s < u z} with hμ
  have ht₂0 : 0 < t₂ := ht₁.1.trans_le h12
  have hmono : MonotoneOn (-μ) (uIcc t₁ t₂) := by
    rw [uIcc_of_le h12]
    intro a ha b _ hab
    exact neg_le_neg (measureReal_mono (fun z hz ↦ lt_of_le_of_lt hab hz)
      (hfin a (ht₁.1.trans_le ha.1)))
  have hint := hmono.intervalIntegrable_deriv
  have hftc := hmono.intervalIntegral_deriv_mem_uIcc
  have hd : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂), s⁻¹ ≤ deriv (-μ) s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_inv_le_neg_deriv_volumeReal hu hfin hdiv] with s hs hs'
    rw [deriv.neg]
    exact hs (ht₁.1.trans hs'.1) (hT s (hs'.2.trans_le ht₂.2))
  have hlog : Real.log (t₂ / t₁) ≤ ∫ s in t₁..t₂, deriv (-μ) s := by
    rw [← integral_inv_of_pos ht₁.1 ht₂0]
    refine intervalIntegral.integral_mono_ae_restrict h12
      (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id) hint hd
    rw [uIcc_of_le h12] at hx
    exact (ht₁.1.trans_le hx.1).ne'
  have hub : ∫ s in t₁..t₂, deriv (-μ) s ≤ μ t₁ - μ t₂ := by
    have hle : (-μ) t₁ ≤ (-μ) t₂ := hmono left_mem_uIcc right_mem_uIcc h12
    have := Set.mem_uIcc.1 hftc
    simp only [Pi.neg_apply] at this hle
    rcases this with h | h <;> linarith [h.1, h.2]
  rw [Real.log_div ht₂0.ne' ht₁.1.ne'] at hlog
  simp only [μ] at hub
  linarith

/-- Under the hypotheses of `antitoneOn_volumeReal_setOf_lt_add_log`,
`|{u > t}| ≥ log (T / t)` for `0 < t ≤ T`. -/
theorem log_div_le_volumeReal_setOf_lt (hu : ContDiff ℝ 1 u)
    (hfin : ∀ t, 0 < t → volume {z | t < u z} ≠ ∞)
    (hdiv : ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] ≤
        ENNReal.ofReal (4 * π * t) * volume {z | t < u z})
    {T : ℝ} (hT : ∀ t < T, ∃ z, t < u z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Real.log (T / t) ≤ volume.real {z | t < u z} := by
  have h := antitoneOn_volumeReal_setOf_lt_add_log hu hfin hdiv hT ht
    ⟨ht.1.trans_le ht.2, le_rfl⟩ ht.2
  have h0 : 0 ≤ volume.real {z | T < u z} := measureReal_nonneg
  rw [Real.log_div (ht.1.trans_le ht.2).ne' ht.1.ne']
  simp only at h
  linarith

section Divergence

open InnerProductSpace Topology
open scoped Laplacian

/-- The squared norm of a real functional on `ℂ` is the sum of the squares of its values at
`1` and `I`. -/
theorem sq_norm_eq_sq_apply_one_add_sq_apply_I (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = L 1 ^ 2 + L I ^ 2 := by
  set w := (toDual ℝ ℂ).symm L
  have hL : L = toDual ℝ ℂ w := by simp [w]
  have hn : ‖L‖ = ‖w‖ := by rw [hL, LinearIsometryEquiv.norm_map]
  rw [hn, hL, toDual_apply_apply, toDual_apply_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.inner]
  ring

/-- For `u` tending to `0` at infinity, the superlevel sets `{t ≤ u}` with `t > 0` are compact. -/
theorem isCompact_setOf_le_of_tendsto_cocompact (hc : Continuous u)
    (hdecay : Tendsto u (cocompact ℂ) (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    IsCompact {z | t ≤ u z} := by
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hdecay.eventually (gt_mem_nhds ht))
  refine hK.of_isClosed_subset (isClosed_le continuous_const hc) fun z hz ↦ ?_
  by_contra hzK
  exact absurd (show u z < t from hKc hzK) (not_lt.2 hz)

/-- Where `u > 0`, the directional derivatives of `∇u / u` sum to the Laplacian of `log u`. -/
theorem fderiv_div_add_fderiv_div_eq_laplacian_log (hu : ContDiff ℝ 2 u) {z : ℂ}
    (hz : 0 < u z) :
    fderiv ℝ (fun w ↦ fderiv ℝ u w 1 / u w) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ u w I / u w) z I =
      Δ (fun w ↦ Real.log (u w)) z := by
  set F : ℂ → ℝ := fun w ↦ Real.log (u w)
  have hP : IsOpen {w | 0 < u w} := isOpen_lt continuous_const hu.continuous
  have hFd : ∀ w, 0 < u w → fderiv ℝ F w = (u w)⁻¹ • fderiv ℝ u w := fun w hw ↦
    (((hu.differentiable two_ne_zero) w).hasFDerivAt.log hw.ne').fderiv
  have hF2 : ContDiffAt ℝ 2 F z := (hu.contDiffAt).log hz.ne'
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ u w v / u w) z v = fderiv ℝ (fderiv ℝ F) z v v := by
    have heq : (fun w ↦ fderiv ℝ u w v / u w) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ F w v := by
      filter_upwards [hP.mem_nhds hz] with w hw
      rw [hFd w hw]
      simp [div_eq_inv_mul]
    rw [heq.fderiv_eq, fderiv_clm_apply hdF (differentiableAt_const v)]
    simp
  rw [key, key, laplacian_eq_iteratedFDeriv_complexPlane]
  show _ = iteratedFDeriv ℝ 2 F z ![1, 1] + iteratedFDeriv ℝ 2 F z ![I, I]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp

/-- A function vanishing where `u < t₀` (with `t₀ > 0`) and continuous where `u > 0` is
continuous. -/
theorem continuous_of_continuousOn_pos_of_eq_zero (hc : Continuous u) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {h : ℂ → ℝ} (hpos : ContinuousOn h {z | 0 < u z}) (hzero : ∀ z, u z < t₀ → h z = 0) :
    Continuous h := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_or_ge 0 (u z) with hz | hz
  · exact hpos.continuousAt ((isOpen_lt continuous_const hc).mem_nhds hz)
  · have : h =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (show u z < t₀ by linarith)]
        with w hw
      exact hzero w hw
    exact continuousAt_const.congr this.symm

/-- A continuous function vanishing below `t₀ > 0` has vanishing primitive below `t₀`. -/
theorem intervalIntegral_eq_zero_of_le {ψ : ℝ → ℝ} {t₀ : ℝ} (hψ0 : ∀ x ≤ t₀, ψ x = 0)
    (ht₀ : 0 < t₀) {x : ℝ} (hx : x ≤ t₀) : ∫ s in 0..x, ψ s = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hψ0 s ?_)]
  · simp
  · exact (Set.mem_uIcc.1 hs).elim (fun h ↦ h.2.trans hx) (fun h ↦ h.2.trans ht₀.le)

/-- A function vanishing where `u < t₀` (with `t₀ > 0`) and continuous where `u > 0` is
integrable, if `u` tends to `0` at infinity. -/
theorem integrable_of_continuousOn_pos_of_eq_zero (hc : Continuous u)
    (hdecay : Tendsto u (cocompact ℂ) (𝓝 0)) {t₀ : ℝ} (ht₀ : 0 < t₀) {h : ℂ → ℝ}
    (hpos : ContinuousOn h {z | 0 < u z}) (hzero : ∀ z, u z < t₀ → h z = 0) : Integrable h :=
  (continuous_of_continuousOn_pos_of_eq_zero hc ht₀ hpos hzero).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_setOf_le_of_tendsto_cocompact hc hdecay ht₀)
      fun z hz ↦ hzero z (not_le.1 hz))

/-- **The divergence identity, tested.** Let `u : ℂ → ℝ` be `C²`, tending to `0` at infinity,
with `Δ log u = -4π` where `u > 0`. For `ψ` continuous and vanishing on `(-∞, t₀]` with
`t₀ > 0`, and `Φ(x) = ∫₀ˣ ψ`: `∫ ψ(u) |∇u|² / u = 4π ∫ Φ(u)`. -/
theorem integral_mul_sq_norm_fderiv_div_eq (hu : ContDiff ℝ 2 u)
    (hdecay : Tendsto u (cocompact ℂ) (𝓝 0))
    (hΔ : ∀ z, 0 < u z → Δ (fun w ↦ Real.log (u w)) z = -4 * π)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t₀ : ℝ} (ht₀ : 0 < t₀) (hψ0 : ∀ x ≤ t₀, ψ x = 0) :
    ∫ z, ψ (u z) * ‖fderiv ℝ u z‖ ^ 2 / u z = 4 * π * ∫ z, ∫ s in 0..u z, ψ s := by
  have hc := hu.continuous
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  set Φ : ℝ → ℝ := fun x ↦ ∫ s in 0..x, ψ s with hΦ_def
  have hΦd : ∀ x, HasDerivAt Φ (ψ x) x := fun x ↦ (hψ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΦ0 : ∀ x ≤ t₀, Φ x = 0 := by
    intro x hx
    simp only [hΦ_def]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hψ0 s ?_)]
    · simp
    · exact (Set.mem_uIcc.1 hs).elim (fun h ↦ h.2.trans hx) (fun h ↦ h.2.trans ht₀.le)
  set K := {z | t₀ ≤ u z} with hK_def
  have hK : IsCompact K := isCompact_setOf_le_of_tendsto_cocompact hc hdecay ht₀
  set f : ℂ → ℝ := fun z ↦ Φ (u z) with hf_def
  have hfd : ∀ z, HasFDerivAt f (ψ (u z) • fderiv ℝ u z) z := fun z ↦
    (hΦd (u z)).comp_hasFDerivAt z (hd z).hasFDerivAt
  have hfdiff : Differentiable ℝ f := fun z ↦ (hfd z).differentiableAt
  have hfv : ∀ z v, fderiv ℝ f z v = ψ (u z) * fderiv ℝ u z v := fun z v ↦ by
    rw [(hfd z).fderiv]; simp
  have hfz : ∀ z, u z < t₀ → f z = 0 := fun z hz ↦ hΦ0 _ hz.le
  have htsf : tsupport f ⊆ K := closure_minimal
    (fun z hz ↦ by by_contra h; exact hz (hfz z (not_le.1 h))) (isClosed_le continuous_const hc)
  have hKP : K ⊆ {z | 0 < u z} := fun z hz ↦ ht₀.trans_le hz
  have hP : IsOpen {z | 0 < u z} := isOpen_lt continuous_const hc
  have hint : ∀ h : ℂ → ℝ, ContinuousOn h {z | 0 < u z} → (∀ z, u z < t₀ → h z = 0) →
      Integrable h := fun h hcont hzero ↦
    (continuous_of_continuousOn_pos_of_eq_zero hc ht₀ hcont hzero).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ hzero z (not_le.1 hz))
  -- the fields `g v = ∂ᵥ u / u`
  set g : ℂ → ℂ → ℝ := fun v w ↦ fderiv ℝ u w v / u w with hg_def
  have hgC : ∀ v, ContDiffOn ℝ 1 (g v) {z | 0 < u z} := fun v ↦ by
    have h1 : ContDiff ℝ 1 (fun w ↦ fderiv ℝ u w v) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact h1.contDiffOn.div (hu.of_le (by norm_num)).contDiffOn fun w hw ↦ ne_of_gt hw
  have hgcont : ∀ v, ContinuousOn (g v) {z | 0 < u z} := fun v ↦ (hgC v).continuousOn
  have hg'cont : ∀ v, ContinuousOn (fun z ↦ fderiv ℝ (g v) z v) {z | 0 < u z} := fun v ↦
    ((hgC v).continuousOn_fderiv_of_isOpen hP le_rfl).clm_apply continuousOn_const
  have hgdiff : ∀ v, ∀ z ∈ tsupport f, DifferentiableAt ℝ (g v) z := fun v z hz ↦
    ((hgC v).differentiableOn one_ne_zero z (hKP (htsf hz))).differentiableAt
      (hP.mem_nhds (hKP (htsf hz)))
  have hDu : ∀ v, Continuous fun z ↦ fderiv ℝ u z v := fun v ↦
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hI1 : ∀ v, Integrable fun z ↦ fderiv ℝ f z v * g v z := fun v ↦ by
    simp_rw [hfv]
    exact hint _ (((hψ.comp hc).mul (hDu v)).continuousOn.mul (hgcont v))
      fun z hz ↦ by simp [hψ0 _ hz.le]
  have hI2 : ∀ v, Integrable fun z ↦ f z * fderiv ℝ (g v) z v := fun v ↦
    hint _ (hfdiff.continuous.continuousOn.mul (hg'cont v)) fun z hz ↦ by simp [hfz z hz]
  have hI3 : ∀ v, Integrable fun z ↦ f z * g v z := fun v ↦
    hint _ (hfdiff.continuous.continuousOn.mul (hgcont v)) fun z hz ↦ by simp [hfz z hz]
  have hibp : ∀ v, ∫ z, f z * fderiv ℝ (g v) z v = -∫ z, fderiv ℝ f z v * g v z := fun v ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI1 v) (hI2 v) (hI3 v)
      (fun z _ ↦ hfdiff z) (hgdiff v)
  have hsum2 : ∀ z, f z * fderiv ℝ (g 1) z 1 + f z * fderiv ℝ (g I) z I = -4 * π * f z := by
    intro z
    rcases lt_or_ge 0 (u z) with hz | hz
    · rw [← mul_add]
      have := fderiv_div_add_fderiv_div_eq_laplacian_log hu hz
      rw [hΔ z hz] at this
      simp only [hg_def]
      rw [this]
      ring
    · rw [hfz z (by linarith)]
      ring
  have hsum1 : ∀ z, fderiv ℝ f z 1 * g 1 z + fderiv ℝ f z I * g I z =
      ψ (u z) * ‖fderiv ℝ u z‖ ^ 2 / u z := by
    intro z
    rw [hfv, hfv, sq_norm_eq_sq_apply_one_add_sq_apply_I]
    simp only [hg_def]
    ring
  calc ∫ z, ψ (u z) * ‖fderiv ℝ u z‖ ^ 2 / u z
      = ∫ z, (fderiv ℝ f z 1 * g 1 z + fderiv ℝ f z I * g I z) := by simp_rw [hsum1]
    _ = (∫ z, fderiv ℝ f z 1 * g 1 z) + ∫ z, fderiv ℝ f z I * g I z := integral_add (hI1 1) (hI1 I)
    _ = -((∫ z, f z * fderiv ℝ (g 1) z 1) + ∫ z, f z * fderiv ℝ (g I) z I) := by
        rw [hibp 1, hibp I]; ring
    _ = -∫ z, (f z * fderiv ℝ (g 1) z 1 + f z * fderiv ℝ (g I) z I) := by
        rw [integral_add (hI2 1) (hI2 I)]
    _ = 4 * π * ∫ z, f z := by
        simp_rw [hsum2]
        rw [integral_const_mul]
        ring

/-- Under the hypotheses of `integral_mul_sq_norm_fderiv_div_eq`, with `ψ ≥ 0`: the level
integrals `L(τ) = ∫_{u = τ, ∇u ≠ 0} |∇u| dH¹` satisfy `∫ ψ(τ) L(τ) / τ = 4π ∫ ψ(τ) μ(τ)`. -/
theorem lintegral_ofReal_mul_inv_mul_setLIntegral_fiber_eq (hu : ContDiff ℝ 2 u)
    (h0 : ∀ z, 0 ≤ u z) (hdecay : Tendsto u (cocompact ℂ) (𝓝 0))
    (hΔ : ∀ z, 0 < u z → Δ (fun w ↦ Real.log (u w)) z = -4 * π)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψnn : ∀ x, 0 ≤ ψ x) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hψ0 : ∀ x ≤ t₀, ψ x = 0) :
    ∫⁻ τ, ENNReal.ofReal (ψ τ) * (ENNReal.ofReal τ⁻¹ *
        ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {τ}, ‖fderiv ℝ u z‖ₑ ∂μHE[1]) =
      ∫⁻ τ, ENNReal.ofReal (ψ τ) * (ENNReal.ofReal (4 * π) * volume {z | τ < u z}) := by
  have hc := hu.continuous
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  set R := {z | fderiv ℝ u z ≠ 0} with hR_def
  have hR : MeasurableSet R := (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ u)
  have hP : ∀ z, u z < t₀ → ψ (u z) = 0 := fun z hz ↦ hψ0 _ hz.le
  -- the integrand on `ℂ`
  set G : ℂ → ℝ := fun z ↦ ψ (u z) * ‖fderiv ℝ u z‖ ^ 2 / u z with hG_def
  have hGint : Integrable G := integrable_of_continuousOn_pos_of_eq_zero hc hdecay ht₀
    (((hψ.comp hc).mul ((hu.continuous_fderiv (by norm_num)).norm.pow 2)).continuousOn.div
      hc.continuousOn fun z hz ↦ ne_of_gt hz) fun z hz ↦ by simp [G, hP z hz]
  have hGnn : ∀ z, 0 ≤ G z := fun z ↦ div_nonneg (mul_nonneg (hψnn _) (sq_nonneg _)) (h0 z)
  -- coarea on the regular part
  have hgm : Measurable fun z ↦ ENNReal.ofReal (ψ (u z) / u z) * ‖fderiv ℝ u z‖ₑ :=
    ((hψ.comp hc).measurable.div hc.measurable).ennreal_ofReal.mul
      (measurable_fderiv ℝ u).eNorm
  have hco := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber (f := u)
    hR.nullMeasurableSet (fun z _ ↦ hd z) (fun z hz ↦ by
      rw [← ContinuousLinearMap.coe_coe, LinearMap.surjective_iff_ne_zero, Ne,
        ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
      exact hz) hgm.aemeasurable
  simp only [ContinuousLinearMap.normDet_adjoint_eq_norm, finrank_real_complex, finrank_self,
    Nat.reduceSub] at hco
  have hleft : ∫⁻ z in R, ENNReal.ofReal ‖fderiv ℝ u z‖ *
      (ENNReal.ofReal (ψ (u z) / u z) * ‖fderiv ℝ u z‖ₑ) = ENNReal.ofReal (∫ z, G z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hGnn),
      setLIntegral_congr_fun hR (g := fun z ↦ ENNReal.ofReal (G z)) (fun z _ ↦ ?_),
      setLIntegral_eq_of_support_subset]
    · intro z hz
      by_contra hzR
      have hzR' : fderiv ℝ u z = 0 := not_not.1 hzR
      exact hz (by simp [G, hzR'])
    · rw [← ofReal_norm, ← ENNReal.ofReal_mul (div_nonneg (hψnn _) (h0 z)),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      simp only [G]
      ring
  have hright : ∫⁻ y, ∫⁻ z in R ∩ u ⁻¹' {y},
      ENNReal.ofReal (ψ (u z) / u z) * ‖fderiv ℝ u z‖ₑ ∂μHE[1] =
      ∫⁻ τ, ENNReal.ofReal (ψ τ) * (ENNReal.ofReal τ⁻¹ *
        ∫⁻ z in R ∩ u ⁻¹' {τ}, ‖fderiv ℝ u z‖ₑ ∂μHE[1]) := by
    refine lintegral_congr fun τ ↦ ?_
    rw [setLIntegral_congr_fun (hR.inter ((measurableSet_singleton τ).preimage hc.measurable))
      (g := fun z ↦ ENNReal.ofReal (ψ τ / τ) * ‖fderiv ℝ u z‖ₑ)
      (fun z hz ↦ by rw [show u z = τ from hz.2]),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
      ENNReal.ofReal_mul (hψnn τ), mul_assoc]
  -- the layer cake for `Φ(u)`
  have hΦc : Continuous fun x ↦ ∫ s in 0..x, ψ s :=
    continuous_iff_continuousAt.2 fun x ↦ (hψ.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have hΦint : Integrable fun z ↦ ∫ s in 0..u z, ψ s :=
    integrable_of_continuousOn_pos_of_eq_zero hc hdecay ht₀ (hΦc.comp hc).continuousOn
      fun z hz ↦ intervalIntegral_eq_zero_of_le hψ0 ht₀ hz.le
  have hΦnn : ∀ z, 0 ≤ ∫ s in 0..u z, ψ s := fun z ↦
    intervalIntegral.integral_nonneg (h0 z) fun s _ ↦ hψnn s
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul volume (Eventually.of_forall h0)
    hc.aemeasurable (fun t _ ↦ hψ.intervalIntegrable 0 t) (Eventually.of_forall hψnn)
  have hmain := integral_mul_sq_norm_fderiv_div_eq hu hdecay hΔ hψ ht₀ hψ0
  calc _ = ∫⁻ y, ∫⁻ z in R ∩ u ⁻¹' {y},
        ENNReal.ofReal (ψ (u z) / u z) * ‖fderiv ℝ u z‖ₑ ∂μHE[1] := hright.symm
    _ = ENNReal.ofReal (∫ z, G z) := hco.symm.trans hleft
    _ = ENNReal.ofReal (4 * π) * ENNReal.ofReal (∫ z, ∫ s in 0..u z, ψ s) := by
        rw [hmain, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (4 * π) * ∫⁻ τ in Ioi 0, volume {z | τ < u z} * ENNReal.ofReal (ψ τ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hΦint (Eventually.of_forall hΦnn), hlc]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_eq_of_support_subset]
        · congr 1
          funext τ
          ring
        · intro τ hτ
          by_contra h
          exact hτ (by simp [hψ0 τ ((not_lt.1 h).trans ht₀.le)])

/-- **The divergence identity.** Let `u : ℂ → ℝ` be `C²` and nonnegative, tending to `0` at
infinity, with `Δ log u = -4π` where `u > 0`. Then for almost every `t > 0`,
`∫_{u = t, ∇u ≠ 0} |∇u| dH¹ = 4 π t |{u > t}|`. -/
theorem ae_setLIntegral_enorm_fderiv_eq (hu : ContDiff ℝ 2 u) (h0 : ∀ z, 0 ≤ u z)
    (hdecay : Tendsto u (cocompact ℂ) (𝓝 0))
    (hΔ : ∀ z, 0 < u z → Δ (fun w ↦ Real.log (u w)) z = -4 * π) :
    ∀ᵐ t, 0 < t → ∫⁻ z in {z | fderiv ℝ u z ≠ 0} ∩ u ⁻¹' {t}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] =
      ENNReal.ofReal (4 * π * t) * volume {z | t < u z} := by
  have hc := hu.continuous
  have hd : Differentiable ℝ u := hu.differentiable two_ne_zero
  set R := {z | fderiv ℝ u z ≠ 0} with hR_def
  have hR : MeasurableSet R := (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ u)
  have hfin : ∀ c, 0 < c → volume {z | c < u z} ≠ ∞ := fun c hc0 ↦
    ((isCompact_setOf_le_of_tendsto_cocompact hc hdecay hc0).measure_lt_top.trans_le'
      (measure_mono (show {z | c < u z} ⊆ {z | c ≤ u z} from
        fun z hz ↦ mem_ofPred.2 (le_of_lt (mem_ofPred.1 hz))))).ne
  set L : ℝ → ℝ≥0∞ := fun τ ↦ ∫⁻ z in R ∩ u ⁻¹' {τ}, ‖fderiv ℝ u z‖ₑ ∂μHE[1] with hL_def
  set A : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal τ⁻¹ * L τ with hA_def
  set B : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (4 * π) * volume {z | τ < u z} with hB_def
  have hLm : AEMeasurable L := by
    have := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt (F := ℝ) (f := u) volume
      hR.nullMeasurableSet (fun z _ ↦ (hd z).hasFDerivAt.hasFDerivWithinAt)
      (measurable_fderiv ℝ u).eNorm.aemeasurable
    simpa only [finrank_real_complex, finrank_self, Nat.reduceSub] using this
  have hAm : AEMeasurable A := measurable_inv.ennreal_ofReal.aemeasurable.mul hLm
  have hBm : Measurable B := measurable_const.mul (Antitone.measurable fun s t hst ↦
    measure_mono fun z (hz : t < u z) ↦ lt_of_le_of_lt hst hz)
  -- the identity on intervals, by monotone approximation of indicators
  have hint : ∀ a b, 0 < a → ∫⁻ τ in Ioo a b, A τ = ∫⁻ τ in Ioo a b, B τ := by
    intro a b ha
    set ψ : ℕ → ℝ → ℝ := fun n x ↦ min 1 (n * max 0 (min (x - a) (b - x))) with hψ_def
    have hψc : ∀ n, Continuous (ψ n) := fun n ↦ by simp only [ψ]; fun_prop
    have hψnn : ∀ n x, 0 ≤ ψ n x := fun n x ↦
      le_min zero_le_one (mul_nonneg n.cast_nonneg (le_max_left _ _))
    have hψ0 : ∀ n, ∀ x ≤ a, ψ n x = 0 := fun n x hx ↦ by
      have : max 0 (min (x - a) (b - x)) = 0 :=
        max_eq_left ((min_le_left _ _).trans (by linarith))
      simp [ψ, this]
    have hmono : ∀ x, Monotone fun n : ℕ ↦ ENNReal.ofReal (ψ n x) := fun x m n hmn ↦
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) (le_max_left _ _)))
    have hsup : ∀ x, ⨆ n, ENNReal.ofReal (ψ n x) = (Ioo a b).indicator 1 x := by
      intro x
      by_cases hx : x ∈ Ioo a b
      · have hy : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
        obtain ⟨N, hN⟩ := exists_nat_gt (min (x - a) (b - x))⁻¹
        rw [indicator_of_mem hx, Pi.one_apply]
        refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.2 (min_le_left _ _))
          (le_iSup_of_le N ?_)
        have h1 : 1 ≤ N * max 0 (min (x - a) (b - x)) := by
          rw [max_eq_right hy.le]
          calc (1 : ℝ) = (min (x - a) (b - x))⁻¹ * min (x - a) (b - x) :=
                (inv_mul_cancel₀ hy.ne').symm
            _ ≤ N * min (x - a) (b - x) := mul_le_mul_of_nonneg_right hN.le hy.le
        simp [ψ, min_eq_left h1]
      · rw [indicator_of_notMem hx]
        have : max 0 (min (x - a) (b - x)) = 0 := by
          refine max_eq_left (not_lt.1 fun h ↦ hx ⟨?_, ?_⟩)
          · linarith [lt_min_iff.1 h]
          · linarith [lt_min_iff.1 h]
        simp [ψ, this]
    have hψB := fun n ↦ lintegral_ofReal_mul_inv_mul_setLIntegral_fiber_eq hu h0 hdecay hΔ
      (hψc n) (hψnn n) ha (hψ0 n)
    have key : ∀ F : ℝ → ℝ≥0∞, ∫⁻ τ, ⨆ n, ENNReal.ofReal (ψ n τ) * F τ =
        ∫⁻ τ in Ioo a b, F τ := by
      intro F
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun τ ↦ ?_
      rw [← ENNReal.iSup_mul, hsup τ]
      by_cases hτ : τ ∈ Ioo a b <;> simp [hτ]
    have hψm : ∀ n, AEMeasurable fun τ ↦ ENNReal.ofReal (ψ n τ) := fun n ↦
      (hψc n).measurable.ennreal_ofReal.aemeasurable
    have hmono' : ∀ F : ℝ → ℝ≥0∞, ∀ᵐ τ, Monotone fun n ↦ ENNReal.ofReal (ψ n τ) * F τ :=
      fun F ↦ ae_of_all _ fun τ m n hmn ↦ mul_le_mul_left (hmono τ hmn) _
    calc ∫⁻ τ in Ioo a b, A τ = ∫⁻ τ, ⨆ n, ENNReal.ofReal (ψ n τ) * A τ := (key A).symm
      _ = ⨆ n, ∫⁻ τ, ENNReal.ofReal (ψ n τ) * A τ :=
          lintegral_iSup' (fun n ↦ (hψm n).mul hAm) (hmono' A)
      _ = ⨆ n, ∫⁻ τ, ENNReal.ofReal (ψ n τ) * B τ := by
          congr 1
          funext n
          exact hψB n
      _ = ∫⁻ τ, ⨆ n, ENNReal.ofReal (ψ n τ) * B τ :=
          (lintegral_iSup' (fun n ↦ (hψm n).mul hBm.aemeasurable) (hmono' B)).symm
      _ = ∫⁻ τ in Ioo a b, B τ := key B
  -- from intervals to almost everywhere
  have hc_ae : ∀ c : ℝ, 0 < c → ∀ᵐ τ, c < τ → A τ = B τ := by
    intro c hc0
    have hIoc : ∀ (F : ℝ → ℝ≥0∞) (a b : ℝ),
        volume.withDensity ((Ioi c).indicator F) (Ioc a b) = ∫⁻ τ in Ioo (a ⊔ c) b, F τ := by
      intro F a b
      rw [withDensity_apply _ measurableSet_Ioc, setLIntegral_indicator measurableSet_Ioi,
        inter_comm, Ioc_inter_Ioi, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hfinB : ∀ a b : ℝ, volume.withDensity ((Ioi c).indicator B) (Ioc a b) ≠ ∞ := by
      intro a b
      rw [hIoc]
      refine ne_top_of_le_ne_top (b := ∫⁻ τ in Ioo (a ⊔ c) b,
        ENNReal.ofReal (4 * π) * volume {z | c < u z}) ?_
        (setLIntegral_mono measurable_const fun τ hτ ↦ ?_)
      · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin c hc0))
          ENNReal.ofReal_ne_top
      · exact mul_le_mul_right (measure_mono (show {z | τ < u z} ⊆ {z | c < u z} from
          fun z hz ↦ (le_sup_right.trans_lt hτ.1).trans hz)) _
    have heq : volume.withDensity ((Ioi c).indicator A) =
        volume.withDensity ((Ioi c).indicator B) := by
      have hab : ∀ a b : ℝ, volume.withDensity ((Ioi c).indicator A) (Ioc a b) =
          volume.withDensity ((Ioi c).indicator B) (Ioc a b) := by
        intro a b
        rw [hIoc, hIoc]
        rcases lt_or_ge (a ⊔ c) b with h | h
        · exact hint _ _ (hc0.trans_le le_sup_right)
        · simp [Ioo_eq_empty (not_lt.2 h)]
      exact Measure.ext_of_Ioc' _ _ (fun a b _ ↦ (hab a b).symm ▸ hfinB a b)
        fun a b _ ↦ hab a b
    have := (withDensity_eq_iff_of_sigmaFinite (hAm.indicator measurableSet_Ioi)
      (hBm.aemeasurable.indicator measurableSet_Ioi)).1 heq
    filter_upwards [this] with τ hτ hcτ
    simpa [indicator_of_mem (show τ ∈ Ioi c from hcτ)] using hτ
  have hall : ∀ᵐ τ, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < τ → A τ = B τ :=
    ae_all_iff.2 fun n ↦ hc_ae _ Nat.one_div_pos_of_nat
  filter_upwards [hall] with τ hτ hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hAB := hτ n hn
  have h1 : ENNReal.ofReal τ * ENNReal.ofReal τ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc L τ = ENNReal.ofReal τ * A τ := by simp only [A]; rw [← mul_assoc, h1, one_mul]
    _ = ENNReal.ofReal τ * B τ := by rw [hAB]
    _ = ENNReal.ofReal (4 * π * τ) * volume {z | τ < u z} := by
        simp only [B]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_comm τ]

end Divergence

end Complex
