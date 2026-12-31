/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.EnergyIntegral
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import FreeField.DistributionBound
public import FreeField.FieldConfigurations
public import FreeField.FieldDynamics

/-!
# The free scalar field at a point

Proposition 23 (2) and (3) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for `m > 0`.

In the quantum theory only the averages `φ(g) = ∫ g(x) φ(x) d³x` of the field over space are
operators. The value `φ(x)` at a point is a statistical quantity: every ensemble `ρ` over `V` has an
average `φ_ρ(x)` of the field at `x`.

**The classical field of an ensemble.** `φ_ρ` is a real Schwartz function: it is smooth, and it and
all its derivatives fall off faster than every power of the distance. For real `g`,
`E[φ(g)|ρ] = ∫ g(x) φ_ρ(x) d³x`. And `ρ ↦ φ_ρ(x)` respects mixing and is continuous.

**The bound.** `|φ_ρ(x)| ≤ E[dΓ((ħω)³)|ρ]^{1/2} / √(4π ħ m c⁵)`   (Eq. (32)).

**The spread.** No observable on `V` has the average `φ_ρ(x)`. If the outcomes of a measurement have
this mean on every ensemble over `V`, then their mean square is infinite on every ensemble over `V`,
also in the vacuum.

The functional behind `φ(x)` is `T(f) = (ω^{-1/2} f)(x)`, on the functions `f ∈ 𝓢(ℝ³)`. In terms of
the momentum it is `(2πħ)^{-3/2} ∫ e^{ip·x/ħ} ω(p)^{-1/2} f̂(p) d³p`, and `∑ⱼ |T(eⱼ)|² = ∞` because
`∫ d³p/ω(p) = ∞`.

## Main definitions

* `pointFunctional c m ħ x`: the functional `f ↦ (ω^{-1/2} f)(x)`;
* `classicalField c m ρ = φ_ρ`, an element of `𝓢(ℝ³, ℝ)`.

## Main results

* `hasSum_classicalField`: `φ_ρ(x) = √(2ħ) Re ∑ᵢ pᵢ ⟨ψᵢ, a(ζ_x) ψᵢ⟩`;
* `respectsMixing_classicalField`, `continuous_classicalField`, `expectation_fieldAt`,
  `abs_classicalField_le`: **Proposition 23 (2)**;
* `not_isObservable_classicalField`, `lintegral_classicalField_eq_top`: **Proposition 23 (3)**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity FourierTransform
open scoped InnerProductSpace SchwartzMap ComplexConjugate ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The functional `f ↦ (ω^{-1/2} f)(x)` -/

/-- The functional `f ↦ (ω^{-1/2} f)(x)` on the one-particle states. -/
def pointFunctional (c m ħ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : OneParticle modeValue →ₗ[ℂ] ℂ where
  toFun f := omegaPos c m ħ (-(1 / 2)) (oneParticleEquiv.symm f) x
  map_add' f g := by rw [map_add, map_add]; rfl
  map_smul' z f := by rw [map_smul, map_smul]; rfl

lemma pointFunctional_apply (x : EuclideanSpace ℝ (Fin 3)) (f : OneParticle modeValue) :
    pointFunctional c m ħ x f = omegaPos c m ħ (-(1 / 2)) (oneParticleEquiv.symm f) x := rfl

lemma oneParticleEquiv_symm_toOneParticle (g : 𝓢₃) :
    oneParticleEquiv.symm (toOneParticle g) = g := by
  rw [← oneParticleEquiv_apply, LinearEquiv.symm_apply_apply]

lemma continuous_pointFunctional (x : EuclideanSpace ℝ (Fin 3)) :
    letI := diagonalTopology modeValue; Continuous (pointFunctional c m ħ x) := by
  refine continuous_oneParticle_iff.2 ⟨(BoundedContinuousFunction.evalCLM ℂ x).comp
    ((toBoundedContinuousFunctionCLM ℂ (EuclideanSpace ℝ (Fin 3)) ℂ).comp
      (omegaPos c m ħ (-(1 / 2)))), fun g => ?_⟩
  rw [pointFunctional_apply, oneParticleEquiv_symm_toOneParticle]
  rfl

/-- **From the momentum to the position**: `g(x) = (2πħ)^{-3/2} ∫ e^{ip·x/ħ} ĝ(p) d³p`. -/
theorem eq_integral_toMomentum (hħ : 0 < ħ) (g : 𝓢₃) (x : EuclideanSpace ℝ (Fin 3)) :
    g x = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ p, cexp ((⟪p, x⟫_ℝ / ħ : ℝ) * I) * toMomentum hħ g p := by
  have ha : 0 < 2 * Real.pi * ħ := by positivity
  have h1 : g x = ∫ ξ : EuclideanSpace ℝ (Fin 3),
      cexp ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) * I) * 𝓕 g ξ := by
    have h2 : (𝓕⁻ (𝓕 g) : 𝓢₃) x = g x := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [← h2, fourierInv_coe, Real.fourierInv_eq']
    rfl
  have h3 := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun ξ : EuclideanSpace ℝ (Fin 3) => cexp ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) * I) * 𝓕 g ξ) ha.le
  rw [finrank_euclideanSpace_fin, ← h1] at h3
  set a := 2 * Real.pi * ħ with hadef
  have h4 : ∀ p : EuclideanSpace ℝ (Fin 3), cexp ((⟪p, x⟫_ℝ / ħ : ℝ) * I) * toMomentum hħ g p =
      ((a ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        (cexp ((2 * Real.pi * ⟪a⁻¹ • p, x⟫_ℝ : ℝ) * I) * 𝓕 g (a⁻¹ • p)) := fun p => by
    have h5 : 2 * Real.pi * ⟪a⁻¹ • p, x⟫_ℝ = ⟪p, x⟫_ℝ / ħ := by
      rw [real_inner_smul_left, hadef]
      field_simp
    rw [h5, toMomentum_apply]
    ring
  simp only [h4]
  rw [integral_const_mul, h3, real_smul, ← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul]
  have h6 : a ^ (-(3 / 2 : ℝ)) * a ^ (-(3 / 2 : ℝ)) * a ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← Real.rpow_add ha]
    norm_num
  rw [h6, ofReal_one, one_mul]

section Mass

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)
include hc hm hħ

/-- The functional in terms of the momentum:
`(ω^{-1/2} f)(x) = (2πħ)^{-3/2} ∫ e^{ip·x/ħ} ω(p)^{-1/2} f̂(p) d³p`. -/
lemma pointFunctional_eq_integral (x : EuclideanSpace ℝ (Fin 3)) (f : OneParticle modeValue) :
    pointFunctional c m ħ x f = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ p, cexp ((⟪p, x⟫_ℝ / ħ : ℝ) * I) *
        (((frequency c m ħ p ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * fromModes hħ f p) := by
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  rw [oneParticleEquiv_apply, pointFunctional_apply, oneParticleEquiv_symm_toOneParticle,
    eq_integral_toMomentum hħ, toMomentum_omegaPos hc hm hħ, fromModes_toOneParticle]
  simp only [omegaPow_apply hc hm hħ]

/-- `|(ω^{-1/2} f)(x)| ≤ (2πħ)^{-3/2} ∫ ω(p)^{-1/2} |f̂(p)| d³p`. -/
lemma norm_pointFunctional_le (x : EuclideanSpace ℝ (Fin 3)) (f : OneParticle modeValue) :
    ‖pointFunctional c m ħ x f‖ ≤ (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) *
      ∫ p, frequency c m ħ p ^ (-(1 / 2) : ℝ) * ‖fromModes hħ f p‖ := by
  rw [pointFunctional_eq_integral hc hm hħ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    (Real.rpow_nonneg (by positivity) _)
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (frequency_pos hc hm hħ p).le _)]

/-! ### The norm of the functional is infinite -/

omit hc hm hħ in
/-- The volume of the ball with radius `R` in the space of the momenta. -/
private lemma volume_real_ball {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) = R ^ 3 * (Real.pi * 4 / 3) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]

omit hm in
lemma frequency_le {R : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ R) :
    frequency c m ħ p ≤ (c * R + |m| * c ^ 2) / ħ := by
  refine div_le_div_of_nonneg_right ?_ hħ.le
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  rw [Relativity.energy]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ‖p‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have h2 : 0 ≤ c * R * (|m| * c ^ 2) := by positivity
  have h3 : (|m| * c ^ 2) ^ 2 = m ^ 2 * c ^ 4 := by rw [mul_pow, sq_abs]; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]

/-- **`∑ⱼ |T(eⱼ)|² = ∞`** for the functional `T(f) = (ω^{-1/2} f)(x)`: the vector that belongs to
the field at a point is not in the Hilbert space. -/
theorem tsum_pointFunctional_mode (x : EuclideanSpace ℝ (Fin 3)) :
    ∑' j, ‖pointFunctional c m ħ x (mode modeValue j)‖ₑ ^ 2 = ⊤ := by
  by_contra hfin
  set T := pointFunctional c m ħ x
  set S := ∑' j, ‖T (mode modeValue j)‖ₑ ^ 2 with hS
  -- the functional would be bounded in the Hilbert space
  have hb : ∀ f : OneParticle modeValue, ‖T f‖ ^ 2 ≤
      S.toReal * ‖schwartzInclusion 3 (fromModes hħ f)‖ ^ 2 := fun f => by
    have h1 := hasSum_apply_basisState modeValue_nonneg
      (continuous_pointFunctional (c := c) (m := m) (ħ := ħ) x) f
    have h2 := (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans (sq_tsum_enorm_mul_le
      (w := fun _ => 1) (fun _ => one_pos) (fun j => T (mode modeValue j)) (coeff f))
    simp only [inv_one, ENNReal.ofReal_one, one_mul] at h2
    have h3 : ∑' j, ‖coeff f j‖ₑ ^ 2 = ‖diagonalInclusion modeValue f‖ₑ ^ 2 := by
      rw [enorm_sq_eq_tsum]
      rfl
    rw [h1.tsum_eq, h3, ← hS, ← ENNReal.ofReal_toReal hfin, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rwa [norm_fromModes]
  set C := (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) with hC
  have hC0 : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  set v := Real.pi * 4 / 3 with hv
  have hv0 : 0 < v := by positivity
  -- test functions with momenta of size `R`
  have key : ∀ R : ℝ, 0 < R → C ^ 2 * v * R ^ 3 ≤ 8 * S.toReal * ((c * R + |m| * c ^ 2) / ħ) :=
    fun R hR => by
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R, 2 * R, hR, by linarith⟩
    let u : 𝓢₃ := (b.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap
      (ofRealCLM.contDiff.comp b.contDiff)
    have hu : ∀ p, u p = b p := fun p => rfl
    -- the bump function with the phase that cancels `e^{ip·x/ħ}`
    have hθ : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => -(⟪q.2, x⟫_ℝ / ħ)).HasTemperateGrowth := by
      have h1 : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => -(⟪q.2, x⟫_ℝ / ħ)) =
          ⇑((-ħ⁻¹) • (innerSL ℝ x).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) := funext fun q => by
        change _ = -ħ⁻¹ * ⟪x, q.2⟫_ℝ
        rw [real_inner_comm, div_eq_mul_inv]
        ring
      rw [h1]
      exact ContinuousLinearMap.hasTemperateGrowth _
    set w : 𝓢₃ := phaseCLM (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => -(⟪q.2, x⟫_ℝ / ħ)) 0 u with hw
    have hwp : ∀ p, w p = cexp ((-(⟪p, x⟫_ℝ / ħ) : ℝ) * I) * b p := fun p => by
      rw [hw, phaseCLM_apply hθ, hu]
    set f := (fromModes hħ).symm w
    have hf : fromModes hħ f = w := LinearEquiv.apply_symm_apply _ _
    set Ω := (c * R + |m| * c ^ 2) / ħ with hΩ
    have hΩ0 : 0 < Ω := by have := abs_pos.2 hm; positivity
    have hωc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => frequency c m ħ p ^ (-(1 / 2) : ℝ) :=
      (hasTemperateGrowth_frequency_rpow hc hm hħ _).1.continuous
    -- the value of the functional
    have h1 : T f = ((C * ∫ p, frequency c m ħ p ^ (-(1 / 2) : ℝ) * b p : ℝ) : ℂ) := by
      rw [pointFunctional_eq_integral hc hm hħ, hf, ofReal_mul, ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only
      have h2 : cexp ((⟪p, x⟫_ℝ / ħ : ℝ) * I) * cexp ((-(⟪p, x⟫_ℝ / ħ) : ℝ) * I) = 1 := by
        rw [← Complex.exp_add, ← add_mul, ← ofReal_add, add_neg_cancel, ofReal_zero, zero_mul,
          Complex.exp_zero]
      rw [hwp, ofReal_mul]
      linear_combination ((frequency c m ħ p ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * (b p : ℂ) * h2
    have hint : Integrable fun p => frequency c m ħ p ^ (-(1 / 2) : ℝ) * b p :=
      (hωc.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
    have h2 : Ω ^ (-(1 / 2) : ℝ) * (R ^ 3 * v) ≤
        ∫ p, frequency c m ħ p ^ (-(1 / 2) : ℝ) * b p := by
      have hnn : ∀ p, 0 ≤ frequency c m ħ p ^ (-(1 / 2) : ℝ) * b p := fun p =>
        mul_nonneg (Real.rpow_nonneg (frequency_pos hc hm hħ p).le _) b.nonneg
      refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball 0 R) hint (.of_forall hnn))
      rw [hv, ← volume_real_ball hR.le, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
        measurableSet_ball fun p hp => ?_
      have hp' : ‖p‖ ≤ R := (mem_ball_zero_iff.1 hp).le
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp'), mul_one]
      exact Real.rpow_le_rpow_of_nonpos (frequency_pos hc hm hħ p) (frequency_le hc hħ hp')
        (by norm_num)
    -- the norm
    have h3 : ‖schwartzInclusion 3 w‖ ^ 2 ≤ 8 * (R ^ 3 * v) := by
      rw [L2.norm_sq_eq_integral]
      have h4 : ∫ p, ‖schwartzInclusion 3 w p‖ ^ 2 = ∫ p, b p ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [w.coeFn_toLp two_ne_zero volume] with p hp
        change ‖(w.toLp 2 : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ ^ 2 = _
        rw [hp, hwp, norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      rw [h4]
      have h5 : ∀ p, p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R) → b p ^ 2 = 0 :=
        fun p hp => by
          have h6 : p ∉ Function.support b := by rwa [b.support_eq]
          rw [Function.notMem_support.1 h6, zero_pow two_ne_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h5]
      have h6 : 8 * (R ^ 3 * v) = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * R),
          (1 : ℝ) := by
        rw [setIntegral_const, volume_real_ball (by positivity), smul_eq_mul, mul_one, hv]
        ring
      rw [h6]
      refine setIntegral_mono_on
        ((b.continuous.pow 2).integrable_of_hasCompactSupport ?_).integrableOn
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun p _ => ?_
      · exact b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      · exact pow_le_one₀ b.nonneg b.le_one
    have h4 := hb f
    rw [h1, hf, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
    have h5 : (C * (Ω ^ (-(1 / 2) : ℝ) * (R ^ 3 * v))) ^ 2 ≤ S.toReal * (8 * (R ^ 3 * v)) :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 hC0.le) 2).trans
        (h4.trans (mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg))
    have h6 : (Ω ^ (-(1 / 2) : ℝ)) ^ 2 = Ω⁻¹ := by
      rw [← Real.rpow_mul_natCast hΩ0.le, ← Real.rpow_neg_one]
      norm_num
    rw [mul_pow, mul_pow, h6] at h5
    have h7 : 0 < R ^ 3 * v := by positivity
    have h8 : C ^ 2 * (Ω⁻¹ * (R ^ 3 * v) ^ 2) = C ^ 2 * v * R ^ 3 / Ω * (R ^ 3 * v) := by
      field_simp
    have h9 : S.toReal * (8 * (R ^ 3 * v)) = 8 * S.toReal * (R ^ 3 * v) := by ring
    rw [h8, h9] at h5
    exact (div_le_iff₀ hΩ0).1 (le_of_mul_le_mul_right h5 h7)
  -- `R³` is not bounded by a multiple of `1 + R`
  set A := C ^ 2 * v with hA
  have hA0 : 0 < A := by positivity
  set B := 8 * S.toReal * ((c + |m| * c ^ 2) / ħ) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 := key (1 + B / A) (by positivity)
  set R := 1 + B / A with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have h2 : 8 * S.toReal * ((c * R + |m| * c ^ 2) / ħ) ≤ B * R := by
    have h7 : (c * R + |m| * c ^ 2) / ħ ≤ (c + |m| * c ^ 2) / ħ * R := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hħ.le
      have : 0 ≤ |m| * c ^ 2 := by positivity
      nlinarith
    calc _ ≤ 8 * S.toReal * ((c + |m| * c ^ 2) / ħ * R) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = B * R := by rw [hB]; ring
  have h3 : A * R = A + B := by
    rw [hR]
    field_simp
  have h4 : A * R ^ 3 = (A + B) * R ^ 2 := by rw [← h3]; ring
  have h5 : B * R ≤ B * R ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hB0
    nlinarith
  have h6 : 0 < A * R ^ 2 := by positivity
  linarith

/-! ### The bound of the functional -/

/-- `⟨f, (ħω)³ f⟩ = ∫ (ħω)³ |f̂|² d³p`. -/
lemma re_inner_energyOne_pow_three (f : OneParticle modeValue) :
    (⟪diagonalInclusion modeValue f, diagonalInclusion modeValue ((energyOne c m ħ ^ 3) f)⟫_ℂ).re =
      ħ ^ 3 * ∫ p, (frequency c m ħ p ^ (3 / 2 : ℝ) * ‖fromModes hħ f p‖) ^ 2 := by
  have h1 : ∀ f, fromModes hħ (energyOne c m ħ f) =
      (ħ : ℂ) • omegaPow 3 c m ħ 1 (fromModes hħ f) := fun f => by
    obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
    rw [oneParticleEquiv_apply, energyOne_toOneParticle, map_smul, fromModes_toOneParticle,
      fromModes_toOneParticle, toMomentum_omegaPos hc hm hħ]
  have h2 : fromModes hħ ((energyOne c m ħ ^ 3) f) =
      ((ħ ^ 3 : ℝ) : ℂ) • omegaPow 3 c m ħ (3 / 2) (omegaPow 3 c m ħ (3 / 2) (fromModes hħ f)) := by
    rw [pow_succ, pow_two, mul_apply_eq_comp, mul_apply_eq_comp, h1, h1, h1, map_smul, map_smul,
      map_smul, smul_smul, smul_smul, omegaPow_omegaPow hc hm hħ, omegaPow_omegaPow hc hm hħ,
      omegaPow_omegaPow hc hm hħ]
    congr 2
    · push_cast
      ring
    · norm_num
  rw [← inner_fromModes hħ, h2, map_smul, inner_smul_right, ← inner_omegaPow hc hm hħ,
    inner_self_eq_norm_sq_to_K]
  set g := omegaPow 3 c m ħ (3 / 2) (fromModes hħ f) with hg
  have h3 : ((ħ ^ 3 : ℝ) : ℂ) * ((‖schwartzInclusion 3 g‖ : ℝ) : ℂ) ^ 2 =
      ((ħ ^ 3 * ‖schwartzInclusion 3 g‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  refine (congrArg Complex.re h3).trans ?_
  rw [ofReal_re, L2.norm_sq_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp two_ne_zero volume] with p hp
  change ‖(g.toLp 2 : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ ^ 2 = _
  rw [hp, hg, omegaPow_apply hc hm hħ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (frequency_pos hc hm hħ p).le _)]

omit hm in
/-- **The bound of the functional**: `|(ω^{-1/2} f)(x)|² ≤ ⟨f, (ħω)³ f⟩ / (8π ħ² m c⁵)`. -/
theorem norm_pointFunctional_sq_le (hm : 0 < m) (x : EuclideanSpace ℝ (Fin 3))
    (f : OneParticle modeValue) : ‖pointFunctional c m ħ x f‖ ^ 2 ≤
      (8 * Real.pi * ħ ^ 2 * m * c ^ 5)⁻¹ * (⟪diagonalInclusion modeValue f,
        diagonalInclusion modeValue ((energyOne c m ħ ^ 3) f)⟫_ℂ).re := by
  have hω := frequency_pos (n := 3) hc hm.ne' hħ
  set u := fromModes hħ f with hu
  -- the two factors in the inequality of Cauchy and Schwarz
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => (frequency c m ħ p ^ 2)⁻¹ with hF
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => frequency c m ħ p ^ (3 / 2 : ℝ) * ‖u p‖ with hG
  have hF2 : ∀ p, F p ^ 2 = ħ ^ 4 * (Relativity.energy c m p ^ 4)⁻¹ := fun p => by
    rw [hF]
    simp only
    rw [frequency]
    field_simp
  have hFc : Continuous F := by
    refine Continuous.inv₀ ?_ fun p => (pow_pos (hω p) 2).ne'
    exact (hasTemperateGrowth_frequency hc hm.ne').1.continuous.pow 2
  have hFm : MemLp F 2 := by
    refine (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 ?_
    simp only [hF2]
    exact (integrable_energy_pow_four_inv hc hm).const_mul _
  have hGm : MemLp G 2 := by
    refine ((omegaPow 3 c m ħ (3 / 2) u).memLp 2 two_ne_zero volume).norm.ae_eq (.of_forall fun p
        => ?_)
    rw [omegaPow_apply hc hm.ne' hħ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hω p).le _)]
  have hFG : ∀ p, frequency c m ħ p ^ (-(1 / 2) : ℝ) * ‖u p‖ = F p * G p := fun p => by
    simp only [hF, hG]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_neg (hω p).le, ← Real.rpow_add (hω p)]
    norm_num
  have hF0 : ∀ p, 0 ≤ F p := fun p => inv_nonneg.2 (pow_pos (hω p) 2).le
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (Real.rpow_nonneg (hω p).le _) (norm_nonneg _)
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hF0) (.of_forall hG0) (by simpa using hFm) (by simpa using hGm)
  simp only [Real.rpow_two] at h1
  have h2 : (∫ p, F p * G p) ^ 2 ≤ (∫ p, F p ^ 2) * ∫ p, G p ^ 2 := by
    have h3 := pow_le_pow_left₀ (integral_nonneg fun p => mul_nonneg (hF0 p) (hG0 p)) h1 2
    rwa [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)] at h3
  have h3 : ∫ p, F p ^ 2 = ħ ^ 4 * (Real.pi ^ 2 / (m * c ^ 5)) := by
    simp only [hF2]
    rw [integral_const_mul, integral_energy_pow_four_inv hc hm]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_pointFunctional_le hc hm.ne' hħ x f) 2
  simp only [← hu, hFG] at h4
  rw [re_inner_energyOne_pow_three hc hm.ne' hħ, ← hu]
  change _ ≤ _ * (ħ ^ 3 * ∫ p, G p ^ 2)
  refine h4.trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
  have h5 : ((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((2 * Real.pi * ħ) ^ 3)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg
      (by positivity)]
    norm_num
  rw [h3, h5]
  generalize ∫ p, G p ^ 2 = J
  field_simp
  ring

end Mass

/-! ### The classical field of an ensemble -/

variable (ρ : Ensembles (incl modeValue) (fieldObs modeValue ħ))

variable (c m) in
/-- **The classical field `φ_ρ` of an ensemble `ρ` over `V`**: a real Schwartz function of the
position. It is `√(2ħ) Re ω^{-1/2} f` for the one-particle state `f` with the amplitudes `E[aⱼ|ρ]`.
-/
def classicalField : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
  √(2 * ħ) • postcompCLM reCLM (omegaPos c m ħ (-(1 / 2)) (oneParticleEquiv.symm (meanState ρ)))

lemma classicalField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    classicalField c m ρ x = fieldQuantity (pointFunctional c m ħ x) ρ := rfl

/-- **`φ_ρ(x) = √(2ħ) Re ∑ᵢ pᵢ ⟨ψᵢ, a(ζ_x) ψᵢ⟩`** for every decomposition of `ρ`. -/
theorem hasSum_classicalField (x : EuclideanSpace ℝ (Fin 3)) {κ : Type*} {p : κ → ℝ}
    (hp : ∀ i, 0 ≤ p i) {v : κ → FockSpace modeValue}
    (hdec : ∀ y, HasSum (fun i => (p i : ℂ) • Wigner.proj (incl modeValue (v i)) y) (ρ.1 y)) :
    HasSum (fun i => p i * (√(2 * ħ) * (⟪incl modeValue (v i), incl modeValue
      (annihilationDist _ (continuous_pointFunctional (c := c) (m := m) (ħ := ħ) x) (v i))⟫_ℂ).re))
        (classicalField c m ρ x) :=
  hasSum_fieldQuantity (continuous_pointFunctional x) ρ hp hdec

/-- **Proposition 23 (2)**: `ρ ↦ φ_ρ(x)` respects mixing. -/
theorem respectsMixing_classicalField (x : EuclideanSpace ℝ (Fin 3)) : RespectsMixing
    fun ρ : Ensembles (incl modeValue) (fieldObs modeValue ħ) => classicalField c m ρ x :=
  respectsMixing_fieldQuantity (continuous_pointFunctional x)

/-- **Proposition 23 (2)**: `ρ ↦ φ_ρ(x)` is continuous on the ensembles over `V`. -/
theorem continuous_classicalField (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun ρ : Ensembles (incl modeValue) (fieldObs modeValue ħ) =>
      classicalField c m ρ x :=
  continuous_fieldQuantity (continuous_pointFunctional x)

section Mass

variable (hc : 0 < c) (hħ : 0 < ħ)
include hc hħ

/-- **Proposition 23 (2)**: `E[φ(g)|ρ] = ∫ g(x) φ_ρ(x) d³x` for real `g ∈ 𝓢(ℝ³)`. -/
theorem expectation_fieldAt (hm : m ≠ 0) {g : 𝓢₃} (hg : ∀ x, conj (g x) = g x) :
    expectation (incl modeValue) (incl modeValue ∘ₗ fieldAt c m ħ g) ρ.1 =
      ((∫ x, (g x).re * classicalField c m ρ x : ℝ) : ℂ) := by
  obtain ⟨u, hu⟩ := oneParticleEquiv.surjective (meanState ρ)
  have hu' : oneParticleEquiv.symm (meanState ρ) = u := by rw [← hu, LinearEquiv.symm_apply_apply]
  rw [oneParticleEquiv_apply] at hu
  rw [fieldAt, expectation_field ρ hħ.le, fieldQuantity, innerFunctional_apply, ← hu,
    inner_toOneParticle, inner_omegaPos hc hm hħ]
  congr 1
  set w := omegaPos c m ħ (-(1 / 2)) u with hw
  have h1 : ⟪schwartzInclusion 3 g, schwartzInclusion 3 w⟫_ℂ = ∫ x, ⟪g x, w x⟫_ℂ :=
    inner_toL2_toL2_eq g w volume
  have hint : Integrable fun x => ⟪g x, w x⟫_ℂ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (g.toLp 2 volume) (w.toLp 2 volume)).congr ?_
    filter_upwards [g.coeFn_toLp two_ne_zero volume, w.coeFn_toLp two_ne_zero volume] with x h2 h3
    rw [h2, h3]
  rw [h1, ← RCLike.re_eq_complex_re, ← integral_re hint, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 : classicalField c m ρ x = √(2 * ħ) * (w x).re := by
    rw [classicalField_apply, fieldQuantity, pointFunctional_apply, hu']
  simp only
  rw [h2, RCLike.inner_apply, hg, ← conj_eq_iff_re.1 (hg x), RCLike.re_eq_complex_re,
    mul_comm (w x), re_ofReal_mul, ofReal_re]
  ring

/-- `(ħω)³` is a symmetric one-particle operator. -/
lemma inner_energyOne_pow (hm : m ≠ 0) (k : ℕ) (f g : OneParticle modeValue) :
    ⟪diagonalInclusion modeValue ((energyOne c m ħ ^ k) f), diagonalInclusion modeValue g⟫_ℂ =
      ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue ((energyOne c m ħ ^ k) g)⟫_ℂ := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, inner_energyOne hc hm hħ, ← mul_apply_eq_comp, ← pow_succ',
      ← pow_succ]

lemma isBoundedOneBody_energyOne_pow (hm : m ≠ 0) (k : ℕ) :
    IsBoundedOneBody (energyOne c m ħ ^ k) :=
  isBoundedOneBody_of_inner (inner_energyOne_pow hc hħ hm k)

/-- **Proposition 23 (2), Eq. (32)**: `|φ_ρ(x)| ≤ E[dΓ((ħω)³)|ρ]^{1/2} / √(4π ħ m c⁵)`. -/
theorem abs_classicalField_le (hm : 0 < m) (x : EuclideanSpace ℝ (Fin 3)) :
    |classicalField c m ρ x| ≤ √(expectation (incl modeValue) (incl modeValue ∘ₗ
      dGamma (energyOne c m ħ ^ 3) (isBoundedOneBody_energyOne_pow hc hħ hm.ne' 3)) ρ.1).re /
        √(4 * Real.pi * ħ * m * c ^ 5) := by
  have h1 := norm_apply_meanState_sq_le (continuous_pointFunctional x) ρ
    (isBoundedOneBody_energyOne_pow hc hħ hm.ne' 3) (inner_energyOne_pow hc hħ hm.ne' 3)
    (norm_pointFunctional_sq_le hc hħ hm x)
  set E := (expectation (incl modeValue) (incl modeValue ∘ₗ
      dGamma (energyOne c m ħ ^ 3) (isBoundedOneBody_energyOne_pow hc hħ hm.ne' 3)) ρ.1).re
  rw [← Real.sqrt_div' _ (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, classicalField_apply, fieldQuantity, mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : (pointFunctional c m ħ x (meanState ρ)).re ^ 2 ≤
      ‖pointFunctional c m ħ x (meanState ρ)‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
  refine (mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- **Proposition 23 (3)**: there is no observable `A` on `V` with `φ_ρ(x) = E[A|ρ]` for all
ensembles `ρ` over `V`. -/
theorem not_isObservable_classicalField (hm : m ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ A : FockSpace modeValue →ₗ[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ), IsObservable (incl modeValue) A ∧
      ∀ ρ : Ensembles (incl modeValue) (fieldObs modeValue ħ),
        (classicalField c m ρ x : ℂ) = expectation (incl modeValue) A ρ.1 :=
  not_isObservable_fieldQuantity (continuous_pointFunctional x) hħ
    (tsum_pointFunctional_mode hc hm hħ x)

/-- **Proposition 23 (3), infinite spread**: if the outcomes of a measurement have the mean `φ_ρ(x)`
on every ensemble `ρ` over `V`, then their mean square is infinite on every ensemble over `V`. -/
theorem lintegral_classicalField_eq_top (hm : m ≠ 0) (x : EuclideanSpace ℝ (Fin 3))
    {μ : Ensembles (incl modeValue) (fieldObs modeValue ħ) → Measure ℝ} (hμ : IsRandomVariable μ)
    (hmean : ∀ ρ, Integrable (fun y => y) (μ ρ) ∧ classicalField c m ρ x = ∫ y, y ∂μ ρ) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ρ = ⊤ :=
  lintegral_fieldQuantity_eq_top (continuous_pointFunctional x) ρ hħ
    (tsum_pointFunctional_mode hc hm hħ x) hμ hmean

end Mass

end QuantumEnsembles.FreeField
