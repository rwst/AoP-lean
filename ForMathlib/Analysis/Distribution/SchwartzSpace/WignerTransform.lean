/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.Fourier.IntegrableUniqueness

/-!
# The Wigner transform

The Wigner transform of a function `K` on `V × V`, for a Euclidean space `V` of dimension `d`, is
`W(x, p) = (2π)⁻ᵈ ∫ K(x + s/2, x - s/2) e^{-i⟨p, s⟩} ds`. It is the invertible linear change of
variables `(x, s) ↦ (x + s/2, x - s/2)` followed by a Fourier transform in the second variable, so
it is an automorphism of the Schwartz space of `V × V`. For the kernel of an operator `ρ` with
`ħ = 1` it is the Wigner function of `ρ`.

## Main definitions

* `wignerTransform K`: the transform of a function;
* `SchwartzMap.wignerTransformCLM`: the transform as a continuous linear map on the Schwartz space.

## Main results

* `SchwartzMap.wignerTransformCLM_bijective`: it is a bijection of the Schwartz space;
* `wignerTransform_ae_eq`: functions that agree almost everywhere have Wigner transforms that agree
  almost everywhere;
* `exists_schwartz_ae_eq_wignerTransform_iff`: if `s ↦ K(x + s/2, x - s/2)` is integrable for almost
  all `x`, then `K` is a Schwartz function iff its Wigner transform is one (almost everywhere).
-/

open MeasureTheory SchwartzMap WithLp Module
open scoped SchwartzMap InnerProductSpace FourierTransform Real

@[expose] public noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The Wigner transform** `W(x, p) = (2π)⁻ᵈ ∫ K(x + s/2, x - s/2) e^{-i⟨p, s⟩} ds` of a function
`K` on `V × V`. -/
def wignerTransform (K : V × V → ℂ) (z : V × V) : ℂ :=
  ((2 * π) ^ finrank ℝ V : ℂ)⁻¹ *
    ∫ s : V, K (z.1 + (2⁻¹ : ℝ) • s, z.1 - (2⁻¹ : ℝ) • s) * Complex.exp (-(Complex.I * ⟪z.2, s⟫_ℝ))

variable (V) in
/-- The change of variables `(x, s) ↦ (x + s/2, x - s/2)`. -/
def wignerShear : (V × V) ≃L[ℝ] V × V where
  toFun z := (z.1 + (2⁻¹ : ℝ) • z.2, z.1 - (2⁻¹ : ℝ) • z.2)
  invFun z := ((2⁻¹ : ℝ) • (z.1 + z.2), z.1 - z.2)
  map_add' x y := by ext <;> simp <;> module
  map_smul' c x := by ext <;> simp <;> module
  left_inv z := by ext <;> simp <;> module
  right_inv z := by ext <;> simp <;> module
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Wigner transform is a Fourier transform in `s`, up to units. -/
lemma wignerTransform_eq_fourier (K : V × V → ℂ) (z : V × V) :
    wignerTransform K z = ((2 * π) ^ finrank ℝ V : ℂ)⁻¹ *
      𝓕 (fun s : V => K (wignerShear V (z.1, s))) ((2 * π)⁻¹ • z.2) := by
  rw [wignerTransform, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  change K (wignerShear V (z.1, s)) * _ = _
  beta_reduce
  rw [smul_eq_mul, mul_comm, inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  field_simp

namespace SchwartzMap

variable (V) in
/-- The change of units `(x, p) ↦ (x, p / 2π)`. -/
def wignerScale : (V × V) ≃L[ℝ] WithLp 2 (V × V) :=
  ((ContinuousLinearEquiv.refl ℝ V).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity)))).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm

/-- **The Wigner transform** as a continuous linear map on the Schwartz space of `V × V`. -/
def wignerTransformCLM : 𝓢(V × V, ℂ) →L[ℂ] 𝓢(V × V, ℂ) :=
  ((2 * π) ^ finrank ℝ V : ℂ)⁻¹ • (compCLMOfContinuousLinearEquiv ℂ (wignerScale V)).comp
    (partialFourierSnd.comp (compCLMOfContinuousLinearEquiv ℂ
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V V).trans (wignerShear V))))

@[simp]
theorem coe_wignerTransformCLM (f : 𝓢(V × V, ℂ)) :
    ⇑(wignerTransformCLM f) = wignerTransform f := by
  ext z
  rw [wignerTransform_eq_fourier]
  change _ * (partialFourierSnd (compCLMOfContinuousLinearEquiv ℂ
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V V).trans (wignerShear V)) f)) (wignerScale V z) = _
  rw [coe_partialFourierSnd, Real.partialFourierSnd_apply]
  rfl

/-- Composition with a linear equivalence is a bijection of Schwartz spaces. -/
lemma compCLMOfContinuousLinearEquiv_bijective {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] (g : D ≃L[ℝ] E) :
    Function.Bijective (compCLMOfContinuousLinearEquiv ℂ g : 𝓢(E, ℂ) → 𝓢(D, ℂ)) :=
  Function.bijective_iff_has_inverse.2 ⟨compCLMOfContinuousLinearEquiv ℂ g.symm,
    fun f => by ext x; simp, fun f => by ext x; simp⟩

/-- **The Wigner transform is a bijection of the Schwartz space** of `V × V`. -/
theorem wignerTransformCLM_bijective :
    Function.Bijective (wignerTransformCLM : 𝓢(V × V, ℂ) → 𝓢(V × V, ℂ)) := by
  have hc : ((2 * π) ^ finrank ℝ V : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))
  exact (MulAction.bijective (Units.mk0 _ hc)).comp
    ((compCLMOfContinuousLinearEquiv_bijective (wignerScale V)).comp
      (partialFourierSnd_bijective.comp (compCLMOfContinuousLinearEquiv_bijective _)))

end SchwartzMap

/-! ### Functions defined almost everywhere -/

/-- The change of variables and its inverse map null sets to null sets. -/
lemma quasiMeasurePreserving_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] E) : QuasiMeasurePreserving e μ μ :=
  Measure.LinearMap.quasiMeasurePreserving μ (e.toLinearEquiv : E →ₗ[ℝ] E)
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

/-- If `K = K'` almost everywhere, then for almost every `x`, `W(x, p) = W'(x, p)` for all `p`. -/
lemma ae_forall_wignerTransform_eq {K K' : V × V → ℂ} (h : K =ᵐ[volume] K') :
    ∀ᵐ x : V, ∀ p : V, wignerTransform K (x, p) = wignerTransform K' (x, p) := by
  have h1 := (quasiMeasurePreserving_continuousLinearEquiv (volume.prod volume : Measure (V × V))
    (wignerShear V)).ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx p
  rw [wignerTransform, wignerTransform]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hx] with s hs
  exact congrArg (· * _) hs

/-- Functions that agree almost everywhere have Wigner transforms that agree almost everywhere. -/
theorem wignerTransform_ae_eq {K K' : V × V → ℂ} (h : K =ᵐ[volume] K') :
    wignerTransform K =ᵐ[volume] wignerTransform K' :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_forall_wignerTransform_eq h)).mono fun z hz => hz z.2

/-- **The Wigner transform determines the function**, if the functions `s ↦ K(x + s/2, x - s/2)` are
integrable for almost all `x`. -/
theorem ae_eq_of_wignerTransform_ae_eq {K K' : V × V → ℂ} (hK : Measurable K) (hK' : Measurable K')
    (hi : ∀ᵐ x, Integrable fun s => K (wignerShear V (x, s)))
    (hi' : ∀ᵐ x, Integrable fun s => K' (wignerShear V (x, s)))
    (h : wignerTransform K =ᵐ[volume] wignerTransform K') : K =ᵐ[volume] K' := by
  have hc : ((2 * π) ^ finrank ℝ V : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))
  have key : ∀ᵐ x : V, ∀ᵐ s : V, K (wignerShear V (x, s)) = K' (wignerShear V (x, s)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h, hi, hi'] with x hx h1 h2
    refine h1.ae_eq_of_fourier_eq h2 ?_
    -- the Fourier transforms are continuous and agree almost everywhere
    have hs : Continuous fun p : V => (2 * π)⁻¹ • p := by fun_prop
    have h3 := (Continuous.ae_eq_iff_eq volume (h1.continuous_fourier.comp hs)
      (h2.continuous_fourier.comp hs)).1 (by
        filter_upwards [hx] with p hp
        rw [wignerTransform_eq_fourier, wignerTransform_eq_fourier] at hp
        exact mul_left_cancel₀ hc hp)
    funext q
    have h4 := congrFun h3 ((2 * π) • q)
    simpa only [Function.comp_apply, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
      using h4
  have hm := (wignerShear V).continuous.measurable
  have h5 : ∀ᵐ z : V × V, K (wignerShear V z) = K' (wignerShear V z) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hK.comp hm) (hK'.comp hm))).2 key
  filter_upwards [(quasiMeasurePreserving_continuousLinearEquiv
    (volume.prod volume : Measure (V × V)) (wignerShear V).symm).ae h5] with z hz
  simpa using hz

/-- **Schwartz functions and the Wigner transform.** If the functions `s ↦ K(x + s/2, x - s/2)` are
integrable for almost all `x`, then `K` is almost everywhere equal to a Schwartz function iff its
Wigner transform is. -/
theorem exists_schwartz_ae_eq_wignerTransform_iff {K : V × V → ℂ} (hK : Measurable K)
    (hi : ∀ᵐ x, Integrable fun s => K (wignerShear V (x, s))) :
    (∃ f : 𝓢(V × V, ℂ), f =ᵐ[volume] wignerTransform K) ↔ ∃ f : 𝓢(V × V, ℂ), f =ᵐ[volume] K := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := wignerTransformCLM_bijective.2 g
    rw [coe_wignerTransformCLM] at hg
    refine ⟨f, ae_eq_of_wignerTransform_ae_eq f.continuous.measurable hK (.of_forall fun x => ?_)
      hi hg⟩
    refine ((sliceRightCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (wignerShear V) f)).integrable
      (μ := volume)).congr (.of_forall fun s => ?_)
    rw [sliceRightCLM_apply]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨wignerTransformCLM f, ?_⟩
    rw [coe_wignerTransformCLM]
    exact wignerTransform_ae_eq hf
