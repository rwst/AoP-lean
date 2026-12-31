/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Function.L2Multiplication
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Physlib.QuantumMechanics.Operators.Unbounded
public import Physlib.QuantumMechanics.Operators.UnitaryConj
import ForMathlib.Analysis.Distribution.TemperateGrowth
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The Laplacian on `L²` as a self-adjoint operator

For a finite-dimensional real inner product space `V` and a real `c`, the operator `-c Δ` on
`L²(V)` is the Fourier multiplier `c (2π)² ‖ξ‖²` on its maximal domain. For `c > 0` this domain is
the Sobolev space `H²(V)`.

## Main definitions

* `MeasureTheory.L2.negLaplacian V c`: the operator `-c Δ`.

## Main results

* `MeasureTheory.L2.isSelfAdjoint_negLaplacian`: it is self-adjoint.
* `MeasureTheory.L2.negLaplacian_toLp`: on Schwartz functions it is `f ↦ -c Δ f`.
* `MeasureTheory.L2.exists_schwartz_tendsto_negLaplacian`: the Schwartz functions are a core.
-/

open SchwartzMap Filter Topology
open scoped Laplacian InnerProductSpace FourierTransform

@[expose] public noncomputable section

namespace MeasureTheory.L2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `-c Δ` on `L²(V)`, as the Fourier multiplier `c (2π)² ‖ξ‖²` on its maximal domain. -/
def negLaplacian (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (c : ℝ) :
    Lp ℂ 2 (volume : Measure V) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.unitaryConj
    (mulOp fun ξ : V => c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2))

/-- `-c Δ` is self-adjoint. -/
theorem isSelfAdjoint_negLaplacian (c : ℝ) : IsSelfAdjoint (negLaplacian V c) :=
  LinearPMap.unitaryConj_isSelfAdjoint (isSelfAdjoint_mulOp (by fun_prop)) _

/-- The Fourier transform of `-c Δ f`. -/
lemma fourier_neg_smul_laplacian (c : ℝ) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (-c • Δ f) ξ = ((c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, smul_apply, smul_apply,
    smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- `negLaplacian V c` on a Schwartz function. -/
theorem negLaplacian_toLp (c : ℝ) (f : 𝓢(V, ℂ)) : ∃ h : f.toLp 2 volume ∈ (negLaplacian V c).domain,
    negLaplacian V c ⟨f.toLp 2 volume, h⟩ = (-c • Δ f).toLp 2 volume := by
  have e : Lp.fourierTransformₗᵢ V ℂ (f.toLp 2 volume) = (𝓕 f).toLp 2 volume := toLp_fourier_eq f
  have e' : Lp.fourierTransformₗᵢ V ℂ ((-c • Δ f).toLp 2 volume) = (𝓕 (-c • Δ f)).toLp 2 volume :=
    toLp_fourier_eq _
  have hae : ((𝓕 (-c • Δ f)).toLp 2 volume : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume]
      fun ξ => ((c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        ((𝓕 f).toLp 2 volume : Lp ℂ 2 (volume : Measure V)) ξ := by
    filter_upwards [coeFn_toLp (𝓕 (-c • Δ f)) two_ne_zero volume,
        coeFn_toLp (𝓕 f) two_ne_zero volume] with ξ h1 h2
    rw [h1, h2, fourier_neg_smul_laplacian]
  have h : f.toLp 2 volume ∈ (negLaplacian V c).domain := by
    refine LinearIsometryEquiv.mem_unitaryConj_domain_iff.2 ?_
    rw [LinearIsometryEquiv.symm_symm]
    rw [e]
    exact (Lp.memLp _).ae_eq hae
  refine ⟨h, ?_⟩
  change (Lp.fourierTransformₗᵢ V ℂ).symm
    (mulOp _ ⟨Lp.fourierTransformₗᵢ V ℂ (f.toLp 2 volume), h⟩) = _
  rw [LinearIsometryEquiv.symm_apply_eq, e']
  refine Lp.ext ((coeFn_mulOp _ _).trans ?_)
  refine EventuallyEq.trans (.of_forall fun ξ => ?_) hae.symm
  change _ * (Lp.fourierTransformₗᵢ V ℂ (f.toLp 2 volume)) ξ = _
  rw [e]

/-- The Schwartz functions are a core of `negLaplacian V c`. -/
theorem exists_schwartz_tendsto_negLaplacian {c : ℝ} (hc : 0 < c) (f : (negLaplacian V c).domain) :
    ∃ s : ℕ → 𝓢(V, ℂ), Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 (f : Lp ℂ 2 volume)) ∧
      Tendsto (fun n => (-c • Δ (s n)).toLp 2 volume) atTop (𝓝 (negLaplacian V c f)) := by
  set u := Lp.fourierTransformₗᵢ V ℂ
  set m : V → ℝ := fun ξ => c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  have hm0 (ξ : V) : 0 ≤ m ξ := by positivity
  set g : Lp ℂ 2 (volume : Measure V) := u f
  set mg : Lp ℂ 2 (volume : Measure V) := mulOp m ⟨g, f.2⟩
  have hmg : mg =ᵐ[volume] fun ξ => (m ξ : ℂ) * g ξ := coeFn_mulOp m ⟨g, f.2⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → 𝓢(V, ℂ),
      Tendsto (fun n => (t n).toLp 2 volume) atTop (𝓝 (g + mg)) := by
    have hd : DenseRange (toLpCLM ℂ ℂ 2 (volume : Measure V)) :=
      denseRange_toLpCLM ENNReal.ofNat_ne_top
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_seq_limit.1 (hd (g + mg))
    choose t ht using hy
    exact ⟨t, hy'.congr fun n => (ht n).symm⟩
  -- the resolvent weight `(1 + m)⁻¹`
  have hq : (fun ξ : V => (1 + m ξ)⁻¹).HasTemperateGrowth := by
    have h := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V)
      (√c * (2 * Real.pi)) (-1)
    convert h using 2 with ξ
    rw [Real.rpow_neg_one, mul_pow, Real.sq_sqrt hc.le]
    simp only [m]; ring
  set s : ℕ → 𝓢(V, ℂ) := fun n => smulLeftCLM ℂ (fun ξ : V => (1 + m ξ)⁻¹) (t n)
  have hs (n) (ξ : V) : s n ξ = ((1 + m ξ)⁻¹ : ℝ) • t n ξ := smulLeftCLM_apply_apply hq _ _
  refine ⟨fun n => 𝓕⁻ (s n), ?_, ?_⟩
  · have : Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub ((s n).toLp 2 volume) g, coeFn_toLp (s n) two_ne_zero volume,
        Lp.coeFn_sub ((t n).toLp 2 volume) (g + mg), coeFn_toLp (t n) two_ne_zero volume,
        Lp.coeFn_add g mg, hmg] with ξ h1 h2 h3 h4 h5 h6
      rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4, h5, Pi.add_apply, h6, hs]
      have hp : 0 < 1 + m ξ := by linarith [hm0 ξ]
      have e : ((1 + m ξ)⁻¹ : ℝ) • t n ξ - g ξ =
          ((1 + m ξ)⁻¹ : ℝ) • (t n ξ - (g ξ + m ξ * g ξ)) := by
        have hp' : (1 + (m ξ : ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
        simp only [Complex.real_smul]; push_cast; field_simp
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [hm0 ξ]))
    have h2 := (u.symm.continuous.tendsto g).comp this
    rw [show u.symm g = f from u.symm_apply_apply _] at h2
    refine h2.congr fun n => ?_
    exact toLp_fourierInv_eq (s n)
  · have : Tendsto (fun n => (𝓕 (-c • Δ (𝓕⁻ (s n)))).toLp 2 volume) atTop (𝓝 mg) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub ((𝓕 (-c • Δ (𝓕⁻ (s n)))).toLp 2 volume) mg,
        coeFn_toLp (𝓕 (-c • Δ (𝓕⁻ (s n)))) two_ne_zero volume,
        Lp.coeFn_sub ((t n).toLp 2 volume) (g + mg), coeFn_toLp (t n) two_ne_zero volume,
        Lp.coeFn_add g mg, hmg] with ξ h1 h2 h3 h4 h5 h6
      rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4, h5, Pi.add_apply, h6,
        fourier_neg_smul_laplacian, FourierTransform.fourier_fourierInv_eq, hs]
      have hp : 0 < 1 + m ξ := by linarith [hm0 ξ]
      have e : (m ξ : ℂ) * ((1 + m ξ)⁻¹ : ℝ) • t n ξ - m ξ * g ξ =
          (m ξ * (1 + m ξ)⁻¹ : ℝ) • (t n ξ - (g ξ + m ξ * g ξ)) := by
        have hp' : (1 + (m ξ : ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
        simp only [Complex.real_smul]; push_cast; field_simp
      change ‖(m ξ : ℂ) * ((1 + m ξ)⁻¹ : ℝ) • t n ξ - m ξ * g ξ‖ ≤ _
      rw [e, norm_smul, Real.norm_of_nonneg (mul_nonneg (hm0 ξ) (by positivity))]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← div_eq_mul_inv, div_le_one hp]
      linarith
    have h2 := (u.symm.continuous.tendsto mg).comp this
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, LinearIsometryEquiv.symm_apply_eq]
    exact (toLp_fourier_eq _).symm

/-- The real part of the `L²` inner product of Schwartz functions. -/
lemma re_inner_toLp_toLp (f g : 𝓢(V, ℂ)) :
    RCLike.re ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [inner_def, ← integral_re (integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp f two_ne_zero volume, coeFn_toLp g two_ne_zero volume] with x h1 h2
  rw [h1, h2]
  rfl

/-- The `L²` norm of a Schwartz function. -/
lemma norm_sq_toLp (f : 𝓢(V, ℂ)) : ‖f.toLp 2 volume‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp f two_ne_zero volume] with x h1
  rw [h1]

/-- The kinetic form on Schwartz functions. -/
lemma re_inner_toLp_neg_smul_laplacian (c : ℝ) (f : 𝓢(V, ℂ)) :
    RCLike.re ⟪f.toLp 2 volume, (-c • Δ f).toLp 2 volume⟫_ℂ = c * -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  rw [re_inner_toLp_toLp, mul_neg, ← neg_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact real_inner_smul_right _ _ _

/- The definition by the Fourier transform is used only in this file. Without this line the
unifier unfolds it when it compares domains. -/
attribute [irreducible] negLaplacian

end MeasureTheory.L2
