/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Function.L2Multiplication
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.CayleySpectralData.SpecTheorem
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Flow.StoneInvariance

/-!
# Self-adjoint operators that an isometry turns into multiplication operators

Let `T` be a self-adjoint operator on `H` with the spectral measure `P`, and let `U : H → L²(ν)` be
a linear isometry, not necessarily onto, that turns `T` into the multiplication by a measurable real
function `a`: `U (T x) = a U x` for `x` in the domain of `T`. Then `U` turns the spectral projection
`P(B)` into the multiplication by the indicator function of `a ∈ B`,

`U (P(B) x) = 1_{a ∈ B} U x`,

and the probability distribution of the values of `T` in the state `x` is the distribution of `a`
for the density `|U x|²`.

**The proof.** By uniqueness of the solutions of the Schrödinger equation, `U e^{itT} = e^{ita} U`.
So `∫ e^{itλ} dμₓ(λ) = ⟨x, e^{itT} x⟩ = ∫ e^{ita} |U x|² dν`, and the two distributions have the
same characteristic function. In particular `‖P(B) x‖² = ∫_{a ∈ B} |U x|² dν`. For `y = P(B) x` this
says that `U y` vanishes outside of `a ∈ B`, and for `z = x - P(B) x` that `U z` vanishes on
`a ∈ B`.

## Main results

* `inner_boundedIntegral`: `⟨x, (∫ g dP) x⟩ = ∫ g dμₓ` for a bounded complex `g`;
* `expIntegral_mulOp`: `U e^{itT} x = e^{ita} U x`;
* `diagonalMeasure_eq_map`: the distribution of the values of `T` in the state `x`;
* `coeFn_spectralProjection`: `U (P(B) x) = 1_{a ∈ B} U x`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

open WOTSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace WOTSpectralMeasure

variable {α : Type*} [MeasurableSpace α] [Nonempty α] (μS : WOTSpectralMeasure α H)

/-- `re ⟨x, (∫ g dP) x⟩ = ∫ re g dμₓ` for a bounded complex `g`. -/
theorem re_inner_boundedIntegral_complex {g : α → ℂ} (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ a, ‖g a‖ ≤ C) (x : H) :
    (⟪x, boundedIntegral μS g hg hgb x⟫_ℂ).re = ∫ a, (g a).re ∂μS.diagonalMeasure x := by
  have h1b : ∃ C : ℝ, ∀ _ : α, ‖(1 : ℂ)‖ ≤ C := ⟨‖(1 : ℂ)‖, fun _ => le_rfl⟩
  have hgb1 : ∃ C : ℝ, ∀ a, ‖(g + (fun _ => (1 : ℂ)) : α → ℂ) a‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgb
    exact ⟨C + ‖(1 : ℂ)‖, fun a => (norm_add_le _ _).trans (add_le_add (hC a) le_rfl)⟩
  have hadd := boundedIntegral_add μS hg measurable_const hgb h1b
  have hone := boundedIntegral_const μS (H := H) (α := α) (1 : ℂ)
  have hn1 := boundedIntegral_norm_sq_eq_integral μS (hg.add measurable_const) hgb1 x
  have hn0 := boundedIntegral_norm_sq_eq_integral μS hg hgb x
  have hnx := boundedIntegral_norm_sq_eq_integral μS (measurable_const (a := (1 : ℂ))) h1b x
  rw [hadd, hone, one_smul] at hn1
  rw [hone, one_smul] at hnx
  change ‖boundedIntegral μS g hg hgb x + x‖ ^ 2 = _ at hn1
  change ‖x‖ ^ 2 = _ at hnx
  rw [norm_add_sq (𝕜 := ℂ)] at hn1
  have ⟨C, hC⟩ := hgb
  have hi0 : Integrable (fun a => ‖g a‖ ^ 2) (μS.diagonalMeasure x) :=
    Integrable.of_bound (hg.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (.of_forall fun a => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC a) 2)
  have hi1 : Integrable (fun a => 2 * (g a).re) (μS.diagonalMeasure x) :=
    Integrable.of_bound ((Complex.measurable_re.comp hg).const_mul 2).aestronglyMeasurable (2 * C)
      (.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC a)) zero_le_two)
  have h1 : ∀ a, ‖(g + (fun _ => (1 : ℂ)) : α → ℂ) a‖ ^ 2 =
      ‖g a‖ ^ 2 + 2 * (g a).re + ‖(1 : ℂ)‖ ^ 2 :=
    fun a => by
      rw [Pi.add_apply, norm_add_sq (𝕜 := ℂ)]
      simp
  simp only [h1] at hn1
  have hi2 : Integrable (fun a => ‖g a‖ ^ 2 + 2 * (g a).re) (μS.diagonalMeasure x) := hi0.add hi1
  rw [integral_add hi2 (integrable_const _), integral_add hi0 hi1, integral_const_mul,
    ← hn0, ← hnx] at hn1
  have h2 : RCLike.re ⟪boundedIntegral μS g hg hgb x, x⟫_ℂ =
      (⟪x, boundedIntegral μS g hg hgb x⟫_ℂ).re := by
    rw [← inner_conj_symm, RCLike.conj_re]
    rfl
  rw [h2] at hn1
  linarith

/-- **The mean of a bounded integral**: `⟨x, (∫ g dP) x⟩ = ∫ g dμₓ` for a bounded complex `g`. -/
theorem inner_boundedIntegral {g : α → ℂ} (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ a, ‖g a‖ ≤ C) (x : H) :
    ⟪x, boundedIntegral μS g hg hgb x⟫_ℂ = ∫ a, g a ∂μS.diagonalMeasure x := by
  have hgb' : ∃ C : ℝ, ∀ a, ‖-Complex.I * g a‖ ≤ C := by
    simpa [norm_mul] using hgb
  have hint : Integrable g (μS.diagonalMeasure x) := by
    obtain ⟨C, hC⟩ := hgb
    exact Integrable.of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have hsmul := boundedIntegral_smul μS (-Complex.I) hg hgb
  have h1 := re_inner_boundedIntegral_complex μS hg hgb x
  have h2 := re_inner_boundedIntegral_complex μS (hg.const_mul (-Complex.I)) hgb' x
  have h3 : boundedIntegral μS (fun a => -Complex.I * g a) (hg.const_mul (-Complex.I)) hgb' x =
      -Complex.I • boundedIntegral μS g hg hgb x := by
    exact congrArg (fun A : H →WOT[ℂ] H => A x) hsmul
  rw [h3, inner_smul_right] at h2
  have h4 : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
  simp only [h4] at h2
  refine Complex.ext ?_ ?_
  · rw [h1, ← RCLike.re_eq_complex_re, ← integral_re hint]
  · rw [h2, ← RCLike.im_eq_complex_im, ← integral_im hint]

end WOTSpectralMeasure

section Intertwiner

/-- `∫ |f|² dν = ‖f‖²` in `[0, ∞]`. -/
lemma lintegral_eNorm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} (f : Lp ℂ 2 ν) :
    ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν = ‖f‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {a : α → ℝ} (ha : Measurable a)
  {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (U : H →ₗᵢ[ℂ] Lp ℂ 2 ν)
  (hU : ∀ x y, (x, y) ∈ T.graph → (U x, U y) ∈ (L2.mulOp a : Lp ℂ 2 ν →ₗ.[ℂ] Lp ℂ 2 ν).graph)
include ha hU

local notation "P" => cayleyRealSpectralMeasure T hT

/-- **`U e^{itT} = e^{ita} U`.** (`mulEvolution ha t` is the multiplication by `e^{-ita}`.) -/
theorem expIntegral_mulOp (t : ℝ) (x : H) :
    U (expIntegral P t x) = L2.mulEvolution ha (-t) (U x) := by
  set D := cayleyDomainAwareSelfAdjointSpectralTheorem T hT
  have hden : Dense (T.domain : Set H) := hT.dense_domain
  -- it is enough to consider the domain of `T`
  have hc1 : Continuous fun x => U (expIntegral P t x) :=
    U.continuous.comp (ContinuousLinearMapWOT.toCLM (expIntegral P t)).continuous
  have hc2 : Continuous fun x => L2.mulEvolution ha (-t) (U x) :=
    (L2.mulEvolution ha (-t)).continuous.comp U.continuous
  refine congrFun (Continuous.ext_on hden hc1 hc2 fun x hx => ?_) x
  refine (L2.dense_mulDomain (μ := ν) ha).eq_of_inner_right ℂ fun z₀ hz₀ => ?_
  set z := L2.mulEvolution ha t z₀ with hzdef
  have hz : z ∈ L2.mulDomain a := (L2.mulEvolution_mem_mulDomain_iff ha t).2 hz₀
  -- `⟨e^{isa} z, U e^{isT} x⟩` does not depend on `s`
  have key : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ⟪L2.mulEvolution ha (-s) z,
      U (D.expUnitaryGroup s x)⟫_ℂ) 0 s := fun s => by
    have d1 := (L2.hasDerivAt_mulEvolution ha hz (-s)).scomp s (hasDerivAt_neg s)
    have d2 := (U.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (D.expUnitaryGroup_hasDerivAt ⟨x, hx⟩ s)
    refine (HasDerivAt.inner ℂ d1 d2).congr_deriv ?_
    have hm := D.expUnitaryGroup_translate_mem ⟨x, hx⟩ s
    have hy := hU _ _ ((LinearPMap.mem_graph_iff _).2
      ⟨⟨_, hm⟩, rfl, D.expUnitaryGroup_translate ⟨x, hx⟩ s⟩)
    obtain ⟨⟨w, hw⟩, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1 hy
    have hzs := (L2.mulEvolution_mem_mulDomain_iff ha (-s)).2 hz
    have hsym := L2.inner_mulOp_left (a := a) ⟨_, hzs⟩ ⟨w, hw⟩
    simp only at hw1 hw2
    subst hw1
    rw [hw2] at hsym
    have h1 : D.expUnitaryGroup s (Complex.I • T ⟨x, hx⟩) =
        Complex.I • D.expUnitaryGroup s (T ⟨x, hx⟩) :=
      map_smul (ContinuousLinearMapWOT.toCLM (D.expUnitaryGroup s)) _ _
    change ⟪_, U (D.expUnitaryGroup s (Complex.I • T ⟨x, hx⟩))⟫_ℂ + ⟪_, _⟫_ℂ = 0
    rw [h1, map_smul, inner_smul_right, neg_one_smul, neg_neg, inner_smul_left, Complex.conj_I]
    have h3 : ∀ p q : ℂ, q = p → Complex.I * p + -Complex.I * q = 0 := by
      rintro p _ rfl
      ring
    exact h3 _ _ hsym
  have hconst := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
    (fun s => (key s).deriv) t 0
  have h0 : D.expUnitaryGroup 0 x = x := by
    rw [D.expUnitaryGroup_zero]
    rfl
  simp only [h0, neg_zero, L2.mulEvolution_zero, LinearIsometryEquiv.coe_refl, id] at hconst
  have h1 : L2.mulEvolution ha (-t) z = z₀ := (L2.mulEvolution ha t).symm_apply_apply z₀
  rw [h1] at hconst
  refine hconst.trans ?_
  rw [hzdef, LinearIsometryEquiv.inner_map_eq_flip]
  rfl

/-- **The distribution of the values of `T`** in the state `x` is the distribution of `a` for the
density `|U x|²`. -/
theorem diagonalMeasure_eq_map (x : H) :
    (P).diagonalMeasure x = (ν.withDensity fun y => ‖U x y‖ₑ ^ 2).map a := by
  have hf : AEMeasurable (fun y => ‖U x y‖ₑ ^ 2) ν :=
    (Lp.aestronglyMeasurable (U x)).eNorm.pow_const 2
  have h1 : IsFiniteMeasure (ν.withDensity fun y => ‖U x y‖ₑ ^ 2) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_eNorm_sq]
    exact (ENNReal.pow_ne_top eNorm_ne_top).lt_top⟩
  have h2 : IsFiniteMeasure ((P).diagonalMeasure x) := ⟨by
    rw [diagonalMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map ha.aemeasurable
    (by fun_prop), integral_withDensity_eq_integral_toReal_smul₀ hf (.of_forall fun y => by
      exact (ENNReal.pow_ne_top eNorm_ne_top).lt_top)]
  have h3 := inner_boundedIntegral P (expFunction_measurable t) (expFunction_bounded t) x
  have h4 : ⟪x, expIntegral P t x⟫_ℂ = ⟪U x, L2.mulEvolution ha (-t) (U x)⟫_ℂ := by
    rw [← expIntegral_mulOp ha hT U hU, U.inner_map_map]
  have h5 : ∫ y, expFunction t y ∂(P).diagonalMeasure x = ⟪U x, L2.mulEvolution ha (-t) (U x)⟫_ℂ :=
    h3.symm.trans h4
  have h6 : ∀ y : ℝ, expFunction t y = Complex.exp (t * y * Complex.I) := fun y => by
    rw [expFunction]
    push_cast
    rfl
  simp only [h6] at h5
  rw [h5, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [L2.coeFn_mulEvolution ha (-t) (U x)] with y hy
  rw [hy, RCLike.inner_apply, ENNReal.toReal_pow, toReal_eNorm, Complex.real_smul, lp.phase]
  have h7 : (starRingEnd ℂ) (U x y) * U x y = ((‖U x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [mul_assoc, mul_comm (U x y), h7, mul_comm]
  congr 2
  push_cast
  ring

/-- `‖P(B) x‖² = ∫_{a ∈ B} |U x|² dν`. -/
theorem setLIntegral_enorm_sq (x : H) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ y in a ⁻¹' B, ‖U x y‖ₑ ^ 2 ∂ν = ‖(P) B x‖ₑ ^ 2 := by
  have h1 : (P).diagonalMeasure x B = (ν.withDensity fun y => ‖U x y‖ₑ ^ 2).map a B := by
    rw [diagonalMeasure_eq_map ha hT U hU x]
  rw [diagonalMeasure_apply_eq_norm_sq _ _ _ hB, Measure.map_apply ha hB,
    withDensity_apply _ (ha hB)] at h1
  rw [← h1, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **`U` turns the spectral projections into indicator functions**: `U (P(B) x) = 1_{a ∈ B} U x`.
-/
theorem coeFn_spectralProjection (x : H) {B : Set ℝ} (hB : MeasurableSet B) :
    U ((P) B x) =ᵐ[ν] (a ⁻¹' B).indicator (U x) := by
  have hBa := ha hB
  have hidem : ∀ z, (P) B ((P) B z) = (P) B z := fun z =>
    congrArg (fun A : H →WOT[ℂ] H => A z) ((P).isStarProjection B).isIdempotentElem
  -- `U (P(B) x)` vanishes outside of `a ∈ B`
  have h1 : ∀ᵐ y ∂ν, y ∈ (a ⁻¹' B)ᶜ → U ((P) B x) y = 0 := by
    have h2 := setLIntegral_enorm_sq ha hT U hU ((P) B x) hB
    rw [hidem, ← U.eNorm_map ((P) B x), ← lintegral_eNorm_sq] at h2
    have h3 : ∫⁻ y in a ⁻¹' B, ‖U ((P) B x) y‖ₑ ^ 2 ∂ν ≠ ⊤ := by
      rw [setLIntegral_enorm_sq ha hT U hU _ hB]
      exact ENNReal.pow_ne_top eNorm_ne_top
    have h4 : ∫⁻ y in (a ⁻¹' B)ᶜ, ‖U ((P) B x) y‖ₑ ^ 2 ∂ν = 0 := by
      refine (ENNReal.add_right_inj h3).1 ?_
      rw [add_zero, lintegral_add_compl _ hBa, ← h2]
    rw [lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable _).eNorm.pow_const 2).restrict] at h4
    refine (ae_restrict_iff' hBa.compl).1 (h4.mono fun y hy => ?_)
    simpa using hy
  -- `U (x - P(B) x)` vanishes on `a ∈ B`
  have h2 : ∀ᵐ y ∂ν, y ∈ a ⁻¹' B → U (x - (P) B x) y = 0 := by
    have h3 := setLIntegral_enorm_sq ha hT U hU (x - (P) B x) hB
    have h4 : (P) B (x - (P) B x) = 0 := by
      have h5 : (P) B (x - (P) B x) = (P) B x - (P) B ((P) B x) :=
        map_sub (ContinuousLinearMapWOT.toCLM ((P) B)) _ _
      rw [h5, hidem, sub_self]
    rw [h4, eNorm_zero, zero_pow two_ne_zero,
      lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable _).eNorm.pow_const 2).restrict] at h3
    refine (ae_restrict_iff' hBa).1 (h3.mono fun y hy => ?_)
    simpa using hy
  have h3 := Lp.coeFn_sub (U x) (U ((P) B x))
  rw [← map_sub] at h3
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  by_cases hy : y ∈ a ⁻¹' B
  · rw [Set.indicator_of_mem hy]
    rw [h2 hy, Pi.sub_apply] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  · rw [Set.indicator_of_notMem hy, h1 hy]

end Intertwiner

end PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
