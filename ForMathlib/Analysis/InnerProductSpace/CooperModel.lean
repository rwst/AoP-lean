/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.CogeneratorWold
public import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.Analysis.SpecialFunctions.Laguerre.HilbertBasis
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Cooper's model: the right shift on `L²((0, ∞); K)`

For a real Hilbert space `K`, `L²((0, ∞); K)` is realized as the subspace `halfLineLp K` of
`L²(ℝ; K)` of functions vanishing on `(-∞, 0]`, and the right shift semigroup
`(S t f)(x) = f (x - t)` as the restriction of the translations of `L²(ℝ; K)` to it. Its
cogenerator `T = I - 2 ∫₀^∞ e^{-t} S t dt` is the unilateral shift in the Laguerre basis
`ℓₙ(x) = √2 e^{-x} Lₙ(2x)`: `T (ℓₙ ⊗ w) = ℓₙ₊₁ ⊗ w`. So `f ↦ ∑ n, ℓₙ ⊗ f n` identifies
`ℓ²(ℕ; K)` with `L²((0, ∞); K)` and the unilateral right shift with `T`.

The resolvent `∫₀^∞ e^{-t} S t dt` is convolution with `e^{-t} 1_{t > 0}` (TauCeti's
`integral_smul_translateLp_ae_eq_convolution`), and `T ℓₙ = ℓₙ₊₁` reduces to the calculus identity
`∫₀ˣ e^{-(x-s)} ℓₙ(s) ds = (ℓₙ(x) - ℓₙ₊₁(x)) / 2`, which follows from `L'ₙ₊₁ = L'ₙ - Lₙ`. The
functions `ℓₙ` are TauCeti's Laguerre Hilbert basis `Lₙ(x) e^{-x/2}` of `L²((0, ∞))`, extended by
zero and dilated by `2`. Their completeness for `K`-valued functions is reduced to the scalar case
through `x ↦ ⟪w, f x⟫`, without assuming `K` separable.

## Main definitions

* `CooperModel.halfLineLp K`: `L²((0, ∞); K)` inside `L²(ℝ; K)`.
* `CooperModel.rightShiftSemigroup K`: the right shift semigroup on it.
* `CooperModel.laguerreLp n w`: `ℓₙ ⊗ w`.
* `CooperModel.laguerreShiftEquiv`: `ℓ²(ℕ; K) ≃ₗᵢ[ℝ] L²((0, ∞); K)`, `f ↦ ∑ n, ℓₙ ⊗ f n`.

## Main results

* `CooperModel.integral_exp_mul_laguerreFun`: the calculus identity above.
* `CooperModel.cogenerator_translation_laguerreLp`: `T (ℓₙ ⊗ w) = ℓₙ₊₁ ⊗ w`.
* `CooperModel.eq_zero_of_inner_laguerreLp`: the `ℓₙ ⊗ w` are complete in `L²((0, ∞); K)`.
* `CooperModel.modelCogenerator_laguerreShiftEquiv`: the cogenerator of the right shift is the
  unilateral shift in the Laguerre basis.

## References

* J. L. B. Cooper, *One-parameter semigroups of isometric operators in Hilbert space*,
  Ann. of Math. 48 (1947), 827–842.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Section III.9.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial
open scoped InnerProductSpace NNReal ENNReal lp Convolution

namespace CooperModel

/-! ### The rescaled Laguerre functions -/

/-- `L'ₙ₊₁ = L'ₙ - Lₙ` for the simple Laguerre polynomials. -/
lemma derivative_laguerre_zero_succ (n : ℕ) :
    derivative (laguerre (0 : ℝ) (n + 1)) =
      derivative (laguerre (0 : ℝ) n) - laguerre (0 : ℝ) n := by
  cases n with
  | zero => simp [laguerre_one, laguerre_zero]
  | succ n =>
    rw [derivative_laguerre, derivative_laguerre, laguerre_add_one_sub (0 : ℝ) n]
    ring

/-- The rescaled Laguerre function `√2 e^{-x} Lₙ(2x)`, without the cut-off at `0`. -/
noncomputable def laguerreFun (n : ℕ) (x : ℝ) : ℝ :=
  √2 * Real.exp (-x) * (laguerre (0 : ℝ) n).eval (2 * x)

lemma continuous_laguerreFun (n : ℕ) : Continuous (laguerreFun n) :=
  (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
    ((Polynomial.continuous (laguerre (0 : ℝ) n)).comp (continuous_const.mul continuous_id))

/-- **The convolution identity behind `T ℓₙ = ℓₙ₊₁`:**
`∫₀ˣ e^{-(x-s)} ℓₙ(s) ds = (ℓₙ(x) - ℓₙ₊₁(x)) / 2`. -/
lemma integral_exp_mul_laguerreFun (n : ℕ) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.exp (-(x - s)) * laguerreFun n s =
      (laguerreFun n x - laguerreFun (n + 1) x) / 2 := by
  set P := laguerre (0 : ℝ) n
  set Q := laguerre (0 : ℝ) (n + 1)
  set g : ℝ → ℝ := fun s => √2 / 2 * (P.eval (2 * s) - Q.eval (2 * s))
  have hcomp (R : ℝ[X]) (s : ℝ) :
      HasDerivAt (fun s => R.eval (2 * s)) (R.derivative.eval (2 * s) * 2) s := by
    have h := (Polynomial.hasDerivAt R (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
    simp only [mul_one] at h
    exact h
  have hg (s : ℝ) : HasDerivAt g (√2 * P.eval (2 * s)) s := by
    convert ((hcomp P s).sub (hcomp Q s)).const_mul (√2 / 2) using 1
    simp only [Q, derivative_laguerre_zero_succ, eval_sub]
    ring
  have hftc : ∫ s in (0 : ℝ)..x, √2 * P.eval (2 * s) = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
      ((continuous_const.mul ((Polynomial.continuous P).comp (continuous_const.mul continuous_id))
        ).intervalIntegrable _ _)
  have hg0 : g 0 = 0 := by simp [g, P, Q, eval_zero_laguerre_zero_left]
  have hint : ∫ s in (0 : ℝ)..x, Real.exp (-(x - s)) * laguerreFun n s =
      Real.exp (-x) * ∫ s in (0 : ℝ)..x, √2 * P.eval (2 * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [laguerreFun, P]
    rw [show -(x - s) = -x + s by ring, Real.exp_add, Real.exp_neg s]
    field_simp
  rw [hint, hftc, hg0, sub_zero]
  simp only [g, laguerreFun, P, Q]
  ring

/-! ### The translation semigroup on `L²(ℝ; K)` and the half-line subspace -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable (K) in
/-- The right translations `(S t f)(x) = f (x - t)` on `L²(ℝ; K)`, a C₀-semigroup. -/
noncomputable def translationSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp K 2 (volume : Measure ℝ)) where
  toFun t := (volume.translateLp 2 (-(t : ℝ)) : Lp K 2 volume ≃ₗᵢ[ℝ] Lp K 2 volume)
  map_zero' := by
    ext1 f
    simp [Measure.translateLp_zero]
  map_add' s t := by
    ext1 f
    change volume.translateLp 2 (-((s + t : ℝ≥0) : ℝ)) f =
      volume.translateLp 2 (-(s : ℝ)) (volume.translateLp 2 (-(t : ℝ)) f)
    rw [NNReal.coe_add, neg_add, Measure.translateLp_add]
    rfl
  continuousAt_zero' f :=
    ((Measure.continuous_translateLp ENNReal.ofNat_ne_top f).comp
      (continuous_neg.comp NNReal.continuous_coe)).continuousAt

lemma translationSemigroup_apply (t : ℝ≥0) (f : Lp K 2 (volume : Measure ℝ)) :
    translationSemigroup K t f = volume.translateLp 2 (-(t : ℝ)) f := rfl

lemma coeFn_translationSemigroup (t : ℝ≥0) (f : Lp K 2 (volume : Measure ℝ)) :
    ⇑(translationSemigroup K t f) =ᵐ[volume] fun x => f (x - t) := by
  filter_upwards [Measure.coeFn_translateLp (mu := volume) (-(t : ℝ)) f] with x hx
  rw [translationSemigroup_apply, hx, Function.comp_apply, sub_eq_add_neg]

lemma norm_translationSemigroup (t : ℝ≥0) (f : Lp K 2 (volume : Measure ℝ)) :
    ‖translationSemigroup K t f‖ = ‖f‖ := by
  rw [translationSemigroup_apply]
  exact LinearIsometryEquiv.norm_map _ f

variable (K) in
/-- `L²((0, ∞); K)`, as the functions in `L²(ℝ; K)` that vanish on `(-∞, 0]`. -/
def halfLineLp : Submodule ℝ (Lp K 2 (volume : Measure ℝ)) where
  carrier := {f | ∀ᵐ x, x ∉ Ioi (0 : ℝ) → f x = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx h hx
    rw [h, Pi.add_apply, hfx hx, hgx hx, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero K 2 (volume : Measure ℝ)] with x h _
    rw [h, Pi.zero_apply]
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x hfx h hx
    rw [h, Pi.smul_apply, hfx hx, smul_zero]

lemma mem_halfLineLp {f : Lp K 2 (volume : Measure ℝ)} :
    f ∈ halfLineLp K ↔ ∀ᵐ x, x ∉ Ioi (0 : ℝ) → f x = 0 := Iff.rfl

lemma isClosed_halfLineLp : IsClosed (halfLineLp K : Set (Lp K 2 (volume : Measure ℝ))) :=
  Lp.isClosed_setOf_ae_notMem_imp_eq_zero (Ioi 0)

variable [CompleteSpace K]

instance : CompleteSpace (halfLineLp K) := isClosed_halfLineLp.completeSpace_coe

omit [CompleteSpace K] in
lemma translationSemigroup_mem_halfLineLp (t : ℝ≥0) (f : Lp K 2 (volume : Measure ℝ))
    (hf : f ∈ halfLineLp K) : translationSemigroup K t f ∈ halfLineLp K := by
  filter_upwards [coeFn_translationSemigroup t f,
    (measurePreserving_add_right volume (-(t : ℝ))).quasiMeasurePreserving.ae hf] with x h1 h2 hx
  rw [h1]
  refine h2 ?_
  simp only [mem_Ioi, not_lt] at hx ⊢
  linarith [t.coe_nonneg]

variable (K) in
/-- **The model**: the right shift semigroup on `L²((0, ∞); K)`. -/
noncomputable def rightShiftSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (halfLineLp K) :=
  (translationSemigroup K).restrict (K := halfLineLp K)
    fun t f hf => translationSemigroup_mem_halfLineLp t f hf

omit [CompleteSpace K] in
lemma coe_rightShiftSemigroup (t : ℝ≥0) (f : halfLineLp K) :
    ((rightShiftSemigroup K t f : halfLineLp K) : Lp K 2 (volume : Measure ℝ)) =
      translationSemigroup K t f := by
  unfold rightShiftSemigroup
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.coe_restrict_apply _ _ t f

omit [CompleteSpace K] in
lemma norm_rightShiftSemigroup (t : ℝ≥0) (f : halfLineLp K) :
    ‖rightShiftSemigroup K t f‖ = ‖f‖ := by
  change ‖((rightShiftSemigroup K t f : halfLineLp K) : Lp K 2 (volume : Measure ℝ))‖ =
    ‖(f : Lp K 2 (volume : Measure ℝ))‖
  rw [coe_rightShiftSemigroup, norm_translationSemigroup]

/-! ### The resolvent of the translation semigroup is a convolution -/

/-- The kernel `e^{-t}` on `t > 0`, zero elsewhere. -/
noncomputable def expKernel (t : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) t

lemma integrable_expKernel : Integrable expKernel := by
  unfold expKernel
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa using exp_neg_integrableOn_Ioi 0 one_pos

omit [CompleteSpace K] in
lemma resolvent_translationSemigroup_ae {ω M : ℝ}
    (hb : (translationSemigroup K).HasGrowthBound ω M) (hω : ω < 1) {g : ℝ → K}
    (hg : MemLp g 2 volume) :
    ⇑((translationSemigroup K).resolvent hb 1 hω (hg.toLp g)) =ᵐ[volume]
      expKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  have h : (translationSemigroup K).resolvent hb 1 hω (hg.toLp g) =
      ∫ y, expKernel y • volume.translateLp 2 (-y) (hg.toLp g) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_apply,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [expKernel, indicator_of_mem hy, one_mul,
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        translationSemigroup_apply, Real.coe_toNNReal _ (le_of_lt hy)]
    · simp [expKernel, indicator_of_notMem hy]
  rw [h]
  exact TauCeti.integral_smul_translateLp_ae_eq_convolution ENNReal.ofNat_ne_top
    integrable_expKernel hg

/-- The scalar convolution `e^{-t} 1_{t>0} ⋆ 1_{(0,∞)} ℓₙ`. -/
lemma integral_expKernel_mul_laguerre (n : ℕ) (x : ℝ) :
    ∫ y, expKernel y * (Ioi (0 : ℝ)).indicator (laguerreFun n) (x - y) =
      (Ioi (0 : ℝ)).indicator (fun x => (laguerreFun n x - laguerreFun (n + 1) x) / 2) x := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hx' : 0 ≤ x := le_of_lt hx
    have hpt : (fun y => expKernel y * (Ioi (0 : ℝ)).indicator (laguerreFun n) (x - y)) =
        (Ioo 0 x).indicator fun y => Real.exp (-y) * laguerreFun n (x - y) := by
      ext y
      by_cases hy : y ∈ Ioo 0 x
      · have h1 : y ∈ Ioi (0 : ℝ) := hy.1
        have h2 : x - y ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith [hy.2]
        simp [expKernel, indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        simp only [mem_Ioo, not_and_or, not_lt] at hy
        rcases hy with hy | hy
        · simp [expKernel, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) by simpa using hy)]
        · simp [indicator_of_notMem (show x - y ∉ Ioi (0 : ℝ) by simp; linarith)]
    rw [hpt, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx', indicator_of_mem hx,
      ← integral_exp_mul_laguerreFun]
    have := intervalIntegral.integral_comp_sub_left
      (fun s => Real.exp (-(x - s)) * laguerreFun n s) (a := 0) (b := x) x
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    exact this
  · rw [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    simp only [mem_Ioi, not_lt] at hx
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · have : x - y ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt]; linarith [mem_Ioi.mp hy]
      simp [indicator_of_notMem this]
    · simp [expKernel, indicator_of_notMem hy]

lemma convolution_expKernel_laguerre (n : ℕ) (w : K) (x : ℝ) :
    (expKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => (Ioi (0 : ℝ)).indicator (laguerreFun n) y • w) x =
      (Ioi (0 : ℝ)).indicator (fun x => (laguerreFun n x - laguerreFun (n + 1) x) / 2) x • w := by
  rw [convolution_def, ← integral_expKernel_mul_laguerre, ← integral_smul_const]
  congr 1 with y
  simp [smul_smul, mul_comm]


/-! ### The Laguerre basis of `L²((0, ∞))` -/

/-- The Hilbert basis `Lₙ(x) e^{-x/2}` of `L²((0, ∞))`. -/
noncomputable def laguerreBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  (Polynomial.exists_hilbertBasis_laguerreFunction (𝕜 := ℝ) (α := 0) (by norm_num)).choose

lemma laguerreBasis_ae (n : ℕ) :
    ⇑(laguerreBasis n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => (laguerre (0 : ℝ) n).eval x * Real.exp (-x / 2) := by
  filter_upwards [(Polynomial.exists_hilbertBasis_laguerreFunction (𝕜 := ℝ) (α := 0)
    (by norm_num)).choose_spec n] with x hx
  have hG : Real.Gamma ((n : ℝ) + 0 + 1) / n.factorial = 1 := by
    rw [add_zero, Real.Gamma_nat_eq_factorial, div_self (by positivity)]
  rw [laguerreBasis, hx, hG]
  simp

/-- Extension by zero to `ℝ` followed by the dilation `u ↦ √2 u(2 ·)`. -/
noncomputable def laguerreEmbed :
    Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ((volume : Measure ℝ).dilateLp (F := ℝ) ℝ 2 (1 / 2 : ℝ) (by norm_num)).toLinearIsometry.comp
    (TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioi.nullMeasurableSet)

lemma rpow_half_neg_half : (1 / 2 : ℝ) ^ (-((1 : ℝ) / 2)) = √2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]

lemma laguerreEmbed_ae {h : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))} {u : ℝ → ℝ}
    (hu : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → h x = u x) :
    ⇑(laguerreEmbed h) =ᵐ[volume] fun x => √2 * (Ioi (0 : ℝ)).indicator u (2 * x) := by
  have hE : ⇑(TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioi.nullMeasurableSet h)
      =ᵐ[volume] (Ioi (0 : ℝ)).indicator u := by
    filter_upwards [TauCeti.coeFn_extendByZeroRestrict ℝ measurableSet_Ioi.nullMeasurableSet h,
      hu] with x hx hux
    rw [hx]
    by_cases hmem : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, hux hmem]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  filter_upwards [Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (by norm_num : (0 : ℝ) < 1 / 2) hE]
    with x hx
  rw [laguerreEmbed, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, hx]
  simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [rpow_half_neg_half]
  congr 2
  norm_num

/-- The scalar Laguerre function `ℓₙ = 1_{(0,∞)} √2 e^{-x} Lₙ(2x)` in `L²(ℝ)`. -/
noncomputable def laguerreScalar (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  laguerreEmbed (laguerreBasis n)

lemma laguerreScalar_ae (n : ℕ) :
    ⇑(laguerreScalar n) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (laguerreFun n) := by
  have hu := (ae_restrict_iff' measurableSet_Ioi).mp (laguerreBasis_ae n)
  filter_upwards [laguerreEmbed_ae hu] with x hx
  rw [laguerreScalar, hx]
  by_cases hmem : x ∈ Ioi (0 : ℝ)
  · have h2 : 2 * x ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi] at hmem ⊢; linarith
    rw [indicator_of_mem h2, indicator_of_mem hmem, laguerreFun]
    rw [show -(2 * x) / 2 = -x by ring]
    ring
  · have h2 : 2 * x ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hmem ⊢; linarith
    rw [indicator_of_notMem h2, indicator_of_notMem hmem, mul_zero]

lemma inner_laguerreScalar (m n : ℕ) :
    ⟪laguerreScalar m, laguerreScalar n⟫_ℝ = if m = n then 1 else 0 := by
  rw [laguerreScalar, laguerreScalar, LinearIsometry.inner_map_map]
  exact orthonormal_iff_ite.mp laguerreBasis.orthonormal m n

lemma laguerreEmbed_mem_halfLineLp (h : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    laguerreEmbed h ∈ halfLineLp ℝ := by
  have hu : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → h x = h x := Eventually.of_forall fun _ _ => rfl
  filter_upwards [laguerreEmbed_ae hu] with x hx hmem
  have h2 : 2 * x ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hmem ⊢; linarith
  rw [hx, indicator_of_notMem h2, mul_zero]

lemma exists_laguerreEmbed_eq {g : Lp ℝ 2 (volume : Measure ℝ)} (hg : g ∈ halfLineLp ℝ) :
    ∃ h, laguerreEmbed h = g := by
  set D := (volume : Measure ℝ).dilateLp (F := ℝ) ℝ 2 (1 / 2 : ℝ) (by norm_num)
  set u := D.symm g
  have hu : u ∈ halfLineLp ℝ := by
    have hg' : ⇑g =ᵐ[volume] (Ioi (0 : ℝ)).indicator g := by
      filter_upwards [hg] with x hx
      by_cases hmem : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem, hx hmem]
    have hsymm : u = (volume : Measure ℝ).dilateLp (F := ℝ) ℝ 2 (1 / 2 : ℝ)⁻¹ (by norm_num) g := by
      simp only [u, D, Measure.dilateLp_symm]
    filter_upwards [hsymm ▸ Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ)
      (by norm_num : (0 : ℝ) < (1 / 2)⁻¹) hg'] with x hx hmem
    have h2 : ((1 / 2 : ℝ)⁻¹)⁻¹ • x ∉ Ioi (0 : ℝ) := by
      simp only [mem_Ioi, not_lt, smul_eq_mul] at hmem ⊢; norm_num; linarith
    rw [hx, indicator_of_notMem h2, smul_zero]
  refine ⟨MeasureTheory.LpToLpRestrictCLM ℝ ℝ ℝ volume 2 (Ioi 0) u, ?_⟩
  have hE : TauCeti.extendByZeroRestrict ℝ volume measurableSet_Ioi.nullMeasurableSet
      (MeasureTheory.LpToLpRestrictCLM ℝ ℝ ℝ volume 2 (Ioi 0) u) = u := by
    rw [TauCeti.extendByZeroRestrict_apply]
    exact TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero ℝ
      measurableSet_Ioi.nullMeasurableSet hu
  rw [laguerreEmbed, LinearIsometry.coe_comp, Function.comp_apply, hE,
    LinearIsometryEquiv.coe_toLinearIsometry]
  exact D.apply_symm_apply g

/-- The scalar Laguerre functions are complete in `L²((0, ∞))`. -/
lemma eq_zero_of_inner_laguerreScalar {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : g ∈ halfLineLp ℝ) (h : ∀ n, ⟪laguerreScalar n, g⟫_ℝ = 0) : g = 0 := by
  obtain ⟨u, rfl⟩ := exists_laguerreEmbed_eq hg
  have hcoef : ∀ n, ⟪laguerreBasis n, u⟫_ℝ = 0 := fun n => by
    have := h n
    rwa [laguerreScalar, LinearIsometry.inner_map_map] at this
  have hsum := laguerreBasis.hasSum_repr u
  simp only [HilbertBasis.repr_apply_apply, hcoef, zero_smul] at hsum
  rw [hsum.unique hasSum_zero, map_zero]

/-! ### Vector-valued Laguerre functions -/

/-- `ℓₙ ⊗ w`, the function `x ↦ ℓₙ(x) w` in `L²(ℝ; K)`. -/
noncomputable def laguerreLp (n : ℕ) (w : K) : Lp K 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ w).compLp (laguerreScalar n)

omit [CompleteSpace K] in
lemma laguerreLp_ae (n : ℕ) (w : K) :
    ⇑(laguerreLp n w) =ᵐ[volume] fun x => (Ioi (0 : ℝ)).indicator (laguerreFun n) x • w := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ w)
    (laguerreScalar n), laguerreScalar_ae n] with x h1 h2
  rw [laguerreLp, h1, ContinuousLinearMap.toSpanSingleton_apply, h2]

omit [CompleteSpace K] in
lemma laguerreLp_mem_halfLineLp (n : ℕ) (w : K) : laguerreLp n w ∈ halfLineLp K := by
  filter_upwards [laguerreLp_ae n w] with x hx hmem
  rw [hx, indicator_of_notMem hmem, zero_smul]

omit [CompleteSpace K] in
lemma memLp_laguerre (n : ℕ) (w : K) :
    MemLp (fun x => (Ioi (0 : ℝ)).indicator (laguerreFun n) x • w) 2 volume :=
  (Lp.memLp (laguerreLp n w)).ae_eq (laguerreLp_ae n w)

omit [CompleteSpace K] in
lemma laguerreLp_eq_toLp (n : ℕ) (w : K) : laguerreLp n w = (memLp_laguerre n w).toLp _ :=
  Lp.ext ((laguerreLp_ae n w).trans (memLp_laguerre n w).coeFn_toLp.symm)

omit [CompleteSpace K] in
lemma inner_laguerreLp (m n : ℕ) (v w : K) :
    ⟪laguerreLp m v, laguerreLp n w⟫_ℝ =
      ⟪laguerreScalar m, laguerreScalar n⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ v)
    (laguerreScalar m), ContinuousLinearMap.coeFn_compLp
    (ContinuousLinearMap.toSpanSingleton ℝ w) (laguerreScalar n)] with x h1 h2
  simp only [laguerreLp]
  rw [h1, h2]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left,
    real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  ring

omit [CompleteSpace K] in
lemma norm_laguerreLp (n : ℕ) (w : K) : ‖laguerreLp n w‖ = ‖w‖ := by
  have h := inner_laguerreLp n n w w
  simp only [inner_laguerreScalar, ↓reduceIte, one_mul] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [CompleteSpace K] in
/-- A strongly measurable function orthogonal a.e. to every vector vanishes a.e.; unlike
`MeasureTheory.ae_eq_zero_of_forall_inner`, no separability of `K` is needed. -/
lemma ae_eq_zero_of_forall_inner_of_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → K} (hf : AEStronglyMeasurable f μ)
    (h : ∀ c : K, ∀ᵐ x ∂μ, ⟪c, f x⟫_ℝ = 0) : f =ᵐ[μ] 0 := by
  obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
  obtain ⟨D, hDc, hsub⟩ := ht
  have hD : ∀ᵐ x ∂μ, ∀ c ∈ D, ⟪c, f x⟫_ℝ = 0 := (ae_ball_iff hDc).mpr fun c _ => h c
  filter_upwards [hD, hft] with x hx hxt
  have hclosed : IsClosed {c : K | ⟪c, f x⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hmem : f x ∈ {c : K | ⟪c, f x⟫_ℝ = 0} :=
    closure_minimal (fun c hc => hx c hc) hclosed (hsub hxt)
  exact inner_self_eq_zero.mp hmem

omit [CompleteSpace K] in
/-- The functions `ℓₙ ⊗ w` are complete in `L²((0, ∞); K)`. -/
lemma eq_zero_of_inner_laguerreLp {g : Lp K 2 (volume : Measure ℝ)} (hg : g ∈ halfLineLp K)
    (h : ∀ n w, ⟪laguerreLp n w, g⟫_ℝ = 0) : g = 0 := by
  have hw : ∀ w : K, (innerSL ℝ w).compLp g = 0 := fun w => by
    refine eq_zero_of_inner_laguerreScalar ?_ fun n => ?_
    · filter_upwards [hg, ContinuousLinearMap.coeFn_compLp (innerSL ℝ w) g] with x hx h1 hmem
      rw [h1, hx hmem, map_zero]
    · rw [← h n w, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ w) g,
        ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ w)
          (laguerreScalar n)] with x h1 h2
      simp only [laguerreLp]
      rw [h1, h2]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left,
        innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
      ring
  refine Lp.ext ((ae_eq_zero_of_forall_inner_of_aestronglyMeasurable
    (Lp.aestronglyMeasurable g) fun c => ?_).trans (Lp.coeFn_zero K 2 volume).symm)
  have h0 := Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
  rw [← hw c] at h0
  filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ c) g, h0] with x h1 h2
  rw [← innerSL_apply_apply, ← h1, h2, Pi.zero_apply]

/-! ### The model as `ℓ²(ℕ; K)` -/

/-- `w ↦ ℓₙ ⊗ w`, a linear isometry into `L²((0, ∞); K)`. -/
noncomputable def laguerreIsometry (n : ℕ) : K →ₗᵢ[ℝ] halfLineLp K where
  toFun w := ⟨laguerreLp n w, laguerreLp_mem_halfLineLp n w⟩
  map_add' v w := Subtype.ext (by
    simp only [laguerreLp, ContinuousLinearMap.toSpanSingleton_add,
      ContinuousLinearMap.add_compLp, Submodule.coe_add])
  map_smul' c w := Subtype.ext (by
    simp only [laguerreLp, ContinuousLinearMap.toSpanSingleton_smul,
      ContinuousLinearMap.smul_compLp, Submodule.coe_smul, RingHom.id_apply])
  norm_map' w := norm_laguerreLp n w

omit [CompleteSpace K] in
lemma coe_laguerreIsometry (n : ℕ) (w : K) :
    (laguerreIsometry n w : Lp K 2 (volume : Measure ℝ)) = laguerreLp n w := rfl

omit [CompleteSpace K] in
lemma orthogonalFamily_laguerre :
    OrthogonalFamily ℝ (fun _ : ℕ => K) fun n => laguerreIsometry (K := K) n := by
  intro m n hmn v w
  change ⟪laguerreLp m v, laguerreLp n w⟫_ℝ = 0
  simp only [inner_laguerreLp, inner_laguerreScalar, hmn, ↓reduceIte, zero_mul]

lemma isHilbertSum_laguerre :
    IsHilbertSum ℝ (fun _ : ℕ => K) fun n => laguerreIsometry (K := K) n := by
  refine IsHilbertSum.mk orthogonalFamily_laguerre ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  have h : ∀ n w, ⟪laguerreLp n w, (x : Lp K 2 (volume : Measure ℝ))⟫_ℝ = 0 := fun n w => by
    have := hx _ (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ w))
    rwa [Submodule.coe_inner, LinearIsometry.coe_toLinearMap, coe_laguerreIsometry] at this
  exact Subtype.ext (eq_zero_of_inner_laguerreLp x.2 h)

/-- **The Laguerre model**: `f ↦ ∑ n, ℓₙ ⊗ f n`, from `ℓ²(ℕ; K)` onto `L²((0, ∞); K)`. -/
noncomputable def laguerreShiftEquiv : ℓ^2(ℕ, K) ≃ₗᵢ[ℝ] halfLineLp K :=
  (isHilbertSum_laguerre (K := K)).linearIsometryEquiv.symm

lemma hasSum_laguerreShiftEquiv (f : ℓ^2(ℕ, K)) :
    HasSum (fun n => laguerreIsometry n (f n)) (laguerreShiftEquiv f) :=
  (isHilbertSum_laguerre (K := K)).hasSum_linearIsometryEquiv_symm f

/-! ### The cogenerator of the right shift is the shift in the Laguerre basis -/

open TauCeti.Semigroups.StronglyContinuousSemigroup in
/-- `T ℓₙ = ℓₙ₊₁` for the cogenerator of the translations on `L²(ℝ; K)`. -/
lemma cogenerator_translation_laguerreLp (n : ℕ) (w : K) :
    (translationSemigroup K).cogenerator (hasGrowthBound_of_norm_map norm_translationSemigroup)
      zero_lt_one (laguerreLp n w) = laguerreLp (n + 1) w := by
  rw [cogenerator_apply]
  have hR := resolvent_translationSemigroup_ae
    (hasGrowthBound_of_norm_map norm_translationSemigroup) zero_lt_one (memLp_laguerre n w)
  rw [← laguerreLp_eq_toLp] at hR
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (laguerreLp n w) ((2 : ℝ) • (translationSemigroup K).resolvent
      (hasGrowthBound_of_norm_map norm_translationSemigroup) 1 zero_lt_one (laguerreLp n w)),
    Lp.coeFn_smul (2 : ℝ) ((translationSemigroup K).resolvent
      (hasGrowthBound_of_norm_map norm_translationSemigroup) 1 zero_lt_one (laguerreLp n w)),
    hR, laguerreLp_ae n w, laguerreLp_ae (n + 1) w] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3,
    convolution_expKernel_laguerre, h4, h5]
  by_cases hmem : x ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hmem, smul_smul, ← sub_smul]
    congr 1
    ring
  · simp [indicator_of_notMem hmem]

open TauCeti.Semigroups.StronglyContinuousSemigroup in
/-- The cogenerator of the right shift on `L²((0, ∞); K)`. -/
noncomputable abbrev modelCogenerator : halfLineLp K →L[ℝ] halfLineLp K :=
  (rightShiftSemigroup K).cogenerator (hasGrowthBound_of_norm_map norm_rightShiftSemigroup)
    zero_lt_one

open TauCeti.Semigroups.StronglyContinuousSemigroup in
lemma coe_modelCogenerator (f : halfLineLp K) :
    (modelCogenerator f : Lp K 2 (volume : Measure ℝ)) =
      (translationSemigroup K).cogenerator (hasGrowthBound_of_norm_map norm_translationSemigroup)
        zero_lt_one f := by
  unfold modelCogenerator rightShiftSemigroup
  exact coe_cogenerator_restrict_apply _ _ _ _ _ _ f

lemma modelCogenerator_laguerreIsometry (n : ℕ) (w : K) :
    modelCogenerator (laguerreIsometry n w) = laguerreIsometry (n + 1) w :=
  Subtype.ext (by rw [coe_modelCogenerator, coe_laguerreIsometry, coe_laguerreIsometry,
    cogenerator_translation_laguerreLp])

/-- **The cogenerator of the right shift on `L²((0, ∞); K)` is the unilateral shift in the
Laguerre basis.** -/
theorem modelCogenerator_laguerreShiftEquiv (f : ℓ^2(ℕ, K)) :
    modelCogenerator (laguerreShiftEquiv f) = laguerreShiftEquiv (lp.rightShift ℝ K 2 f) := by
  have h₁ := modelCogenerator.hasSum (hasSum_laguerreShiftEquiv f)
  have h₂ := (hasSum_nat_add_iff' 1).mpr (hasSum_laguerreShiftEquiv (lp.rightShift ℝ K 2 f))
  simp only [lp.rightShift_apply_succ, Finset.range_one, Finset.sum_singleton,
    lp.rightShift_apply_zero, map_zero, sub_zero] at h₂
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  rw [modelCogenerator_laguerreIsometry]

end CooperModel
