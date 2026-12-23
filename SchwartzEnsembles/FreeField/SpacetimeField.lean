/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.TransitionState
public import SchwartzEnsembles.FreeField.WightmanDomain
public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod

/-!
# The free scalar field averaged over space and time

Proposition 23 (1) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and a part of Theorem 8 (4) of the note "The dynamics of the free
massive scalar field" (`book-problems/QF1/QF1-op1.tex`).

For `F ∈ 𝒮(ℝ⁴)` the averaged field is `φ[F] = √(ħ/2) (a†(w_F) + a(w_{F̄}))` with the one-particle
state

`ŵ_F(p) = ω(p)^{-1/2} (2πħ)^{-3/2} ∫ e^{-i(p·x - ħω(p) t)/ħ} F(t, x) dt d³x`.

The integral is a Schwartz function of four variables, restricted to the energies and momenta of a
particle of mass `m`. For `m ≠ 0` the restriction is smooth, so `w_F ∈ 𝒮`. The matrix elements of
`φ[F]` are the integrals over the time of those of the field `φ(t, F(t, ·))`.

Every state in `𝒮` is a `w_F`. So the fields `φ[F]` generate Wightman's domain from the vacuum, and
the fields at one fixed time do the same.

## Main definitions

* `spacetimeState hc hm hħ F`: the one-particle state `w_F`;
* `spacetimeField hc hm hħ F`: the averaged field `φ[F]`;
* `fieldAtC c m ħ g`: the field `φ(g)` at a fixed time, linear in a complex function `g`;
* `evolveV hc hm hħ t`: the time evolution as a map from `V` to `V`.

## Main results

* `fromModes_spacetimeState`: the formula for `w_F`, **Eq. (26)** of the note;
* `inner_spacetimeField`: `⟨χ, φ[F] ψ⟩ = ∫ ⟨U(t) χ, φ(F(t, ·)) U(t) ψ⟩ dt` for `χ, ψ ∈ V`;
* `surjective_spacetimeState`: every state in `𝒮` is a `w_F`;
* `span_fieldState_spacetimeField`, `span_fieldState_fieldAtC`: **Proposition 23 (1)**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity FourierTransform WithLp
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The Schwartz space `𝓢(ℝ⁴)` of complex functions `F(t, x)` of the time and the position. -/
local notation "𝓢₄" => 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### Functions of the time and the position -/

/-- The function `F(t, x)` on the Euclidean space `ℝ⁴`. -/
def toEuclid : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ]
    𝓢(WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)), ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3)))

lemma toEuclid_apply (F : 𝓢₄) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toEuclid F (toLp 2 (t, x)) = F (t, x) := rfl

lemma surjective_toEuclid : Function.Surjective toEuclid := fun G =>
  ⟨compCLMOfContinuousLinearEquiv ℂ
    (prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).symm G, by ext; rfl⟩

/-- The function `F(t, ·)` of the position. -/
abbrev atTime (t : ℝ) (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := sliceRightCLM ℂ t F

lemma conjCLM_atTime (t : ℝ) (F : 𝓢₄) : conjCLM (atTime t F) = atTime t (conjCLM F) := by
  ext x
  rw [conjCLM_apply, sliceRightCLM_apply, sliceRightCLM_apply, conjCLM_apply]

/-- `(t, p) ↦ F̂(t, ·)(p)`, the Fourier transform in the position, is in `𝓢(ℝ⁴)`. -/
def spaceTransform (hħ : 0 < ħ) (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ) :=
  (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) • compCLMOfContinuousLinearEquiv ℂ
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (momentumScale hħ).symm).trans
      (prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).symm)
        (partialFourierSnd (toEuclid F))

lemma spaceTransform_apply (hħ : 0 < ħ) (F : 𝓢₄) (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    spaceTransform hħ F (t, p) = toMomentum hħ (atTime t F) p := by
  have h1 : partialFourierSnd (toEuclid F) (toLp 2 (t, (2 * Real.pi * ħ)⁻¹ • p)) =
      𝓕 (atTime t F) ((2 * Real.pi * ħ)⁻¹ • p) := by
    rw [coe_partialFourierSnd, Real.partialFourierSnd_apply, fourier_coe, coe_sliceRightCLM]
    rfl
  rw [toMomentum_apply, ← h1]
  rfl

/-! ### The restriction to the energies of a particle -/

section Mass

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The energy and the momentum of a particle with the momentum `p`, as the argument of the Fourier
transform: `(-ω(p) / 2π, p / 2πħ)`. -/
def shellPoint (c m ħ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  toLp 2 (-(frequency c m ħ p * (2 * Real.pi)⁻¹), (2 * Real.pi * ħ)⁻¹ • p)

lemma hasTemperateGrowth_prodMk_frequency {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : f.HasTemperateGrowth) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (fun p => (f p, L p)).HasTemperateGrowth := by
  have h1 := ((ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth.comp
    hf).add (((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp L).hasTemperateGrowth)
  convert h1 using 1
  funext p
  simp

include hc hm in
lemma hasTemperateGrowth_shellPoint : (shellPoint c m ħ).HasTemperateGrowth := by
  have h1 := hasTemperateGrowth_prodMk_frequency
    ((hasTemperateGrowth_frequency (ħ := ħ) hc hm).mul (.const (2 * Real.pi)⁻¹)).neg
      ((2 * Real.pi * ħ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
  exact (prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.hasTemperateGrowth.comp h1

include hħ in
lemma norm_le_shellPoint (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ 2 * Real.pi * ħ * (1 + ‖shellPoint c m ħ p‖) ^ 1 := by
  have ha : 0 < 2 * Real.pi * ħ := by positivity
  have h1 : ‖(2 * Real.pi * ħ)⁻¹ • p‖ ≤ ‖shellPoint c m ħ p‖ := by
    exact WithLp.norm_snd_le _ (shellPoint c m ħ p)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha] at h1
  rw [pow_one]
  nlinarith

/-- The Fourier transform of `F` at the energies and momenta of a particle:
`p ↦ (2πħ)^{-3/2} ∫ e^{-i(p·x - ħω(p) t)/ħ} F(t, x) dt d³x`. For `m ≠ 0` it is in `𝒮`. -/
def shellTransform (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
    compCLM ℂ (hasTemperateGrowth_shellPoint hc hm) ⟨1, _, norm_le_shellPoint (c := c) (m := m) hħ⟩
      (𝓕 (toEuclid F))

lemma shellTransform_apply (F : 𝓢₄) (p : EuclideanSpace ℝ (Fin 3)) :
    shellTransform hc hm hħ F p = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      𝓕 (toEuclid F) (shellPoint c m ħ p) := rfl

/-- The Fourier transform in the position, integrated over the time with `e^{iω(p)t}`. -/
theorem shellTransform_eq_integral (F : 𝓢₄) (p : EuclideanSpace ℝ (Fin 3)) :
    shellTransform hc hm hħ F p =
      ∫ t : ℝ, cexp ((frequency c m ħ p * t : ℝ) * I) * toMomentum hħ (atTime t F) p := by
  have h1 : (𝓕 (toEuclid F) : 𝓢(WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)), ℂ)) (shellPoint c m ħ p) =
      ∫ t : ℝ, cexp ((frequency c m ħ p * t : ℝ) * I) *
        𝓕 (atTime t F) ((2 * Real.pi * ħ)⁻¹ • p) := by
    rw [fourier_coe, Real.fourier_eq_partialFourierFst_partialFourierSnd (toEuclid F).integrable,
      Real.partialFourierFst_apply, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Real.partialFourierSnd_apply, smul_eq_mul]
    congr 2
    · have h2 : -2 * Real.pi * ⟪t, (shellPoint c m ħ p).fst⟫_ℝ = frequency c m ħ p * t := by
        change -2 * Real.pi * (-(frequency c m ħ p * (2 * Real.pi)⁻¹) * t) = _
        have := Real.pi_ne_zero
        field_simp
      rw [h2]
    · rw [fourier_coe, coe_sliceRightCLM]
      rfl
  rw [shellTransform_apply, h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [toMomentum_apply]
  ring

/-- **The one-particle state `w_F`** of the note, `ŵ_F = ω^{-1/2} ∫ e^{iωt} F̂(t, ·) dt`. -/
def spacetimeState (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) : OneParticle modeValue :=
  (fromModes hħ).symm (omegaPow 3 c m ħ (-(1 / 2)) (shellTransform hc hm hħ F))

/-- `ĝ(p) = (2πħ)^{-3/2} ∫ e^{-ip·x/ħ} g(x) d³x`. -/
lemma toMomentum_eq_integral (g : 𝓢₃) (p : EuclideanSpace ℝ (Fin 3)) :
    toMomentum hħ g p = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ x, cexp ((-(⟪p, x⟫_ℝ / ħ) : ℝ) * I) * g x := by
  rw [toMomentum_apply, fourier_coe, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 : -2 * Real.pi * ⟪x, (2 * Real.pi * ħ)⁻¹ • p⟫_ℝ = -(⟪p, x⟫_ℝ / ħ) := by
    rw [real_inner_smul_right, real_inner_comm]
    have := Real.pi_ne_zero
    field_simp
  simp only [smul_eq_mul, h2]

/-- **Eq. (26) of the note**:
`ŵ_F(p) = ω(p)^{-1/2} (2πħ)^{-3/2} ∫ dt ∫ d³x e^{-i(p·x - ħω(p) t)/ħ} F(t, x)`. -/
theorem fromModes_spacetimeState (F : 𝓢₄) (p : EuclideanSpace ℝ (Fin 3)) :
    fromModes hħ (spacetimeState hc hm hħ F) p =
      ((frequency c m ħ p ^ (-(1 / 2) : ℝ) * (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 3),
          cexp ((-((⟪p, x⟫_ℝ - ħ * frequency c m ħ p * t) / ħ) : ℝ) * I) * F (t, x) := by
  rw [spacetimeState, LinearEquiv.apply_symm_apply, omegaPow_apply hc hm hħ,
    shellTransform_eq_integral, ofReal_mul, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [toMomentum_eq_integral hħ]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sliceRightCLM_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have := hħ.ne'
  push_cast
  field_simp
  ring

/-! ### Every state in `𝒮` is a `w_F` -/

/-- The map `(s, ξ) ↦ (s + ν(ξ), ξ)` for `ν = ω / 2π`. -/
def shear (c m ħ : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (q.1 + frequency c m ħ ((2 * Real.pi * ħ) • q.2) * (2 * Real.pi)⁻¹, q.2)

include hc hm in
lemma hasTemperateGrowth_shear : (shear c m ħ).HasTemperateGrowth := by
  have h1 := ((hasTemperateGrowth_frequency (ħ := ħ) (n := 3) hc hm).comp
    ((2 * Real.pi * ħ) • ContinuousLinearMap.snd ℝ ℝ
      (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth).mul (.const (2 * Real.pi)⁻¹)
  have h2 := (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth.add
    ((ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth.comp h1)
  convert h2 using 1
  funext q
  simp [shear, Prod.ext_iff]

include hc hm in
lemma exists_norm_le_shear :
    ∃ (k : ℕ) (C : ℝ), ∀ q, ‖q‖ ≤ C * (1 + ‖shear c m ħ q‖) ^ k := by
  have h1 := ((hasTemperateGrowth_frequency (ħ := ħ) (n := 3) hc hm).comp
    ((2 * Real.pi * ħ) • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth).mul (.const (2 * Real.pi)⁻¹)
  obtain ⟨k, C, hC⟩ := h1.2 0
  refine ⟨k + 1, 2 + |C|, fun q => ?_⟩
  have h2 := hC q.2
  rw [norm_iteratedFDeriv_zero] at h2
  set r := ‖shear c m ħ q‖
  have hr : 0 ≤ r := norm_nonneg _
  have h3 : ‖q.2‖ ≤ r := norm_snd_le (shear c m ħ q)
  have h4 : ‖q.1 + frequency c m ħ ((2 * Real.pi * ħ) • q.2) * (2 * Real.pi)⁻¹‖ ≤ r :=
    norm_fst_le (shear c m ħ q)
  have h5 : ‖q.1‖ ≤ r + |C| * (1 + r) ^ k := by
    have h6 : ‖frequency c m ħ ((2 * Real.pi * ħ) • q.2) * (2 * Real.pi)⁻¹‖ ≤
        |C| * (1 + r) ^ k := by
      refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
      gcongr
    have h7 := norm_sub_le (q.1 + frequency c m ħ ((2 * Real.pi * ħ) • q.2) * (2 * Real.pi)⁻¹)
      (frequency c m ħ ((2 * Real.pi * ħ) • q.2) * (2 * Real.pi)⁻¹)
    rw [add_sub_cancel_right] at h7
    linarith
  have h8 : (1 : ℝ) ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
  have h9 : ‖q‖ ≤ r + |C| * (1 + r) ^ k := by
    rw [Prod.norm_def]
    refine max_le h5 (h3.trans ?_)
    have : 0 ≤ |C| * (1 + r) ^ k := by positivity
    linarith
  refine h9.trans ?_
  rw [pow_succ]
  nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) (by positivity : 0 ≤ (1 + r) ^ k * r),
    mul_le_mul_of_nonneg_right h8 (by linarith : 0 ≤ 1 + r)]

/-- **Every state `f ∈ 𝒮` of one particle is a `w_F`.** The function
`(2πħ)^{3/2} ω^{1/2} f̂(p) η(E/ħ - ω)` is in `𝓢(ℝ⁴)`, for a smooth function `η` with `η(0) = 1` that
vanishes outside a bounded set, and `F` is its inverse Fourier transform. -/
theorem surjective_spacetimeState : Function.Surjective (spacetimeState hc hm hħ) := fun f => by
  have hC : (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
  set C : ℂ := (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) with hCdef
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let η : 𝓢(ℝ, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hη : η 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  let G : 𝓢₃ := C⁻¹ • compCLMOfContinuousLinearEquiv ℂ (momentumScale hħ)
    (omegaPow 3 c m ħ (1 / 2) (fromModes hħ f))
  let Ψ : 𝓢₄ := compCLM ℂ (hasTemperateGrowth_shear (ħ := ħ) hc hm) (exists_norm_le_shear hc hm)
    (prodSMul η G)
  obtain ⟨F, hF⟩ := surjective_toEuclid (𝓕⁻ (toEuclid Ψ))
  refine ⟨F, (fromModes hħ).injective ?_⟩
  rw [spacetimeState, LinearEquiv.apply_symm_apply]
  have h1 : shellTransform hc hm hħ F = omegaPow 3 c m ħ (1 / 2) (fromModes hħ f) := by
    ext p
    rw [shellTransform_apply, hF, FourierTransform.fourier_fourierInv_eq]
    have ha : (2 * Real.pi * ħ) ≠ 0 := by positivity
    have h2 : (2 * Real.pi * ħ) • (2 * Real.pi * ħ)⁻¹ • p = p := smul_inv_smul₀ ha p
    have h3 : shear c m ħ (-(frequency c m ħ p * (2 * Real.pi)⁻¹), (2 * Real.pi * ħ)⁻¹ • p) =
        (0, (2 * Real.pi * ħ)⁻¹ • p) := by
      rw [shear]
      simp only [h2, neg_add_cancel]
    have h4 : toEuclid Ψ (shellPoint c m ħ p) = C⁻¹ *
        omegaPow 3 c m ħ (1 / 2) (fromModes hħ f) p := by
      change prodSMul η G (shear c m ħ (-(frequency c m ħ p * (2 * Real.pi)⁻¹),
        (2 * Real.pi * ħ)⁻¹ • p)) = _
      rw [h3, prodSMul_apply, hη, one_smul]
      change C⁻¹ * omegaPow 3 c m ħ (1 / 2) (fromModes hħ f)
        ((2 * Real.pi * ħ) • (2 * Real.pi * ħ)⁻¹ • p) = _
      rw [h2]
    rw [h4, mul_inv_cancel_left₀ hC]
  rw [h1, omegaPow_omegaPow hc hm hħ, neg_add_cancel, omegaPow_zero hc hm hħ]

/-! ### The time evolution on `V` -/

/-- The time evolution `e^{-iωt}` of one particle on `𝒮`. -/
def evolveOne (c m : ℝ) (hħ : 0 < ħ) (t : ℝ) (f : OneParticle modeValue) : OneParticle modeValue :=
  (fromModes hħ).symm (evolutionCLM 3 c m ħ t (fromModes hħ f))

lemma diagonalInclusion_evolveOne (t : ℝ) (f : OneParticle modeValue) :
    diagonalInclusion modeValue (evolveOne c m hħ t f) =
      oneEvolution hc hm hħ t (diagonalInclusion modeValue f) := by
  refine (modesIsometry hħ).injective ?_
  rw [← schwartzInclusion_fromModes, evolveOne, LinearEquiv.apply_symm_apply,
    toLp_evolutionCLM hc hm, schwartzInclusion_fromModes, oneEvolution, conjGroup_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

include hc hm in
lemma evolveOne_neg (t : ℝ) (f : OneParticle modeValue) :
    evolveOne c m hħ t (evolveOne c m hħ (-t) f) = f := by
  refine diagonalInclusion_injective ?_
  rw [diagonalInclusion_evolveOne hc hm, diagonalInclusion_evolveOne hc hm,
    ← mul_apply_eq_comp, ← (oneEvolution hc hm hħ).map_add, add_neg_cancel,
    (oneEvolution hc hm hħ).map_zero, one_apply_eq_self]

/-- **The time evolution `U(t)` of the field as a map from `V` to `V`.** -/
def evolveV (t : ℝ) : Module.End ℂ (FockSpace modeValue) :=
  gammaV (u := (groupEquiv (oneEvolution hc hm hħ) t).toLinearIsometry)
    ((isControlledAction_oneEvolution hc hm hħ).exists_eq t)

lemma incl_evolveV (t : ℝ) (ψ : FockSpace modeValue) :
    incl modeValue (evolveV hc hm hħ t ψ) = fieldEvolution hc hm hħ t (incl modeValue ψ) :=
  incl_gammaV _ ψ

/-- `⟨U(t) χ, a†(f) U(t) ψ⟩ = ⟨χ, a†(e^{iωt} f) ψ⟩`. -/
lemma inner_evolveV_creation (t : ℝ) (χ ψ : FockSpace modeValue) (f : OneParticle modeValue) :
    ⟪incl modeValue (evolveV hc hm hħ t χ),
      incl modeValue (creation f (evolveV hc hm hħ t ψ))⟫_ℂ =
        ⟪incl modeValue χ, incl modeValue (creation (evolveOne c m hħ (-t) f) ψ)⟫_ℂ := by
  have h1 : evolveV hc hm hħ t (creation (evolveOne c m hħ (-t) f) ψ) =
      creation f (evolveV hc hm hħ t ψ) := by
    refine gammaV_creation _ ?_ ψ
    change _ = oneEvolution hc hm hħ t _
    rw [← diagonalInclusion_evolveOne, evolveOne_neg hc hm]
  rw [← h1]
  exact inner_gammaV _ _ _

/-! ### The averaged field -/

/-- **The field `φ(g)` at a fixed time, for a complex function `g`**: it is linear in `g`. -/
def fieldAtC (c m ħ : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (FockSpace modeValue) :=
  ((√(ħ / 2) : ℝ) : ℂ) • (creation (toOneParticle (omegaPos c m ħ (-(1 / 2)) g)) +
    annihilation (toOneParticle (omegaPos c m ħ (-(1 / 2)) (conjCLM g))))

/-- For a real function it is the field `φ(g)` of `FixedTime`. -/
lemma fieldAtC_of_real {g : 𝓢₃} (hg : ∀ x, conj (g x) = g x) :
    fieldAtC c m ħ g = fieldAt c m ħ g := by
  have h1 : conjCLM g = g := SchwartzMap.ext fun x => (conjCLM_apply g x).trans (hg x)
  rw [fieldAtC, h1, fieldAt, field, add_comm]

/-- **The field averaged over space and time**, `φ[F] = √(ħ/2) (a†(w_F) + a(w_{F̄}))`. -/
def spacetimeField (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) : Module.End ℂ (FockSpace modeValue) :=
  ((√(ħ / 2) : ℝ) : ℂ) • (creation (spacetimeState hc hm hħ F) +
    annihilation (spacetimeState hc hm hħ (conjCLM F)))

/-- For a real function `F` it is the field `Φ(w_F)`. -/
theorem spacetimeField_of_real {F : 𝓢₄} (hF : ∀ q, conj (F q) = F q) :
    spacetimeField hc hm hħ F = field ħ (spacetimeState hc hm hħ F) := by
  have h1 : conjCLM F = F := SchwartzMap.ext fun q => (conjCLM_apply F q).trans (hF q)
  rw [spacetimeField, h1, field, add_comm]

/-- `φ[F]` is continuous on `V`. -/
theorem continuous_spacetimeField (F : 𝓢₄) :
    Continuous[fockTopology modeValue, fockTopology modeValue] (spacetimeField hc hm hħ F) := by
  let := fockTopology modeValue
  have hp : WithSeminorms (seminormFamily (core (incl modeValue))
      fun _ : Unit => fockOp modeValue) := withSeminorms _ _
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact ((continuous_creation _).add (continuous_annihilation _)).const_smul _

/-- `φ[F̄]` is the adjoint of `φ[F]` on `V`. -/
theorem inner_spacetimeField_conj (F : 𝓢₄) (χ ψ : FockSpace modeValue) :
    ⟪incl modeValue (spacetimeField hc hm hħ (conjCLM F) χ), incl modeValue ψ⟫_ℂ =
      ⟪incl modeValue χ, incl modeValue (spacetimeField hc hm hħ F ψ)⟫_ℂ := by
  rw [spacetimeField, spacetimeField, conjCLM_conjCLM]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, conj_ofReal, inner_creation,
    inner_annihilation]
  ring

section Average

variable (v : OneParticle modeValue) (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ))

/-- The integrand `conj(v̂(p)) ω(p)^{-1/2} e^{iω(p)t} F̂(t, ·)(p)`. -/
private def kernel (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  conj (omegaPow 3 c m ħ (-(1 / 2)) (fromModes hħ v) q.2) *
    cexp ((frequency c m ħ q.2 * q.1 : ℝ) * I) * spaceTransform hħ F q

include hc hm in
private lemma integrable_kernel : Integrable (kernel (c := c) (m := m) hħ v F)
    ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  have h1 := (spaceTransform hħ F).integrable (μ := (volume : Measure ℝ).prod
    (volume : Measure (EuclideanSpace ℝ (Fin 3))))
  set a := omegaPow 3 c m ħ (-(1 / 2)) (fromModes hħ v)
  have hω : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => frequency c m ħ q.2 :=
    (hasTemperateGrowth_frequency hc hm).1.continuous.comp continuous_snd
  refine h1.bdd_mul (c := SchwartzMap.seminorm ℂ 0 0 a) ?_ (.of_forall fun q => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (Complex.continuous_conj.comp (a.continuous.comp continuous_snd)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hω.mul continuous_fst)).mul continuous_const))
  · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, RCLike.norm_conj]
    exact norm_le_seminorm ℂ a q.2

include hc hm in
private lemma inner_eq_integral_kernel (t : ℝ) :
    ⟪diagonalInclusion modeValue v, diagonalInclusion modeValue
      (evolveOne c m hħ (-t) (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t F))))⟫_ℂ =
        ∫ p, kernel (c := c) (m := m) hħ v F (t, p) := by
  rw [← inner_fromModes hħ, evolveOne, LinearEquiv.apply_symm_apply, fromModes_toOneParticle,
    toMomentum_omegaPos hc hm hħ]
  refine (inner_toL2_toL2_eq _ _ volume).trans (integral_congr_ae (.of_forall fun p => ?_))
  simp only [kernel, spaceTransform_apply, RCLike.inner_apply, evolutionCLM_apply hc hm,
    omegaPow_apply hc hm hħ, map_mul, conj_ofReal, mul_neg, neg_neg]
  ring

include hc hm in
/-- `t ↦ ⟨v, e^{iωt} ω^{-1/2} F(t, ·)⟩` is integrable. -/
lemma integrable_inner_evolveOne : Integrable fun t : ℝ =>
    ⟪diagonalInclusion modeValue v, diagonalInclusion modeValue
      (evolveOne c m hħ (-t) (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t F))))⟫_ℂ := by
  simp only [inner_eq_integral_kernel hc hm hħ v F]
  exact (integrable_kernel hc hm hħ v F).integral_prod_left

include hc hm in
private lemma integrable_conj_inner_evolveOne : Integrable fun t : ℝ =>
    conj ⟪diagonalInclusion modeValue v, diagonalInclusion modeValue
      (evolveOne c m hħ (-t) (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t F))))⟫_ℂ :=
  Complex.conjCLE.integrable_comp_iff.2 (integrable_inner_evolveOne hc hm hħ v F)

/-- **`∫ ⟨v, e^{iωt} ω^{-1/2} F(t, ·)⟩ dt = ⟨v, w_F⟩`.** -/
theorem integral_inner_evolveOne : ∫ t : ℝ,
    ⟪diagonalInclusion modeValue v, diagonalInclusion modeValue
      (evolveOne c m hħ (-t) (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t F))))⟫_ℂ =
        ⟪diagonalInclusion modeValue v,
          diagonalInclusion modeValue (spacetimeState hc hm hħ F)⟫_ℂ := by
  simp only [inner_eq_integral_kernel hc hm hħ v F]
  rw [integral_integral_swap (f := fun t p => kernel hħ v F (t, p))
    (integrable_kernel hc hm hħ v F), ← inner_fromModes hħ,
    spacetimeState, LinearEquiv.apply_symm_apply]
  refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_))
    (inner_toL2_toL2_eq _ _ volume).symm
  simp only [kernel, spaceTransform_apply, mul_assoc]
  rw [integral_const_mul, ← shellTransform_eq_integral hc hm hħ]
  simp only [RCLike.inner_apply, omegaPow_apply hc hm hħ, map_mul, conj_ofReal]
  ring

end Average

/-- The matrix element of the field at the time `t`, averaged with `F(t, ·)`. -/
lemma inner_evolveV_fieldAtC (F : 𝓢₄) (χ ψ : FockSpace modeValue) (t : ℝ) :
    ⟪incl modeValue (evolveV hc hm hħ t χ),
      incl modeValue (fieldAtC c m ħ (atTime t F) (evolveV hc hm hħ t ψ))⟫_ℂ =
    ((√(ħ / 2) : ℝ) : ℂ) *
      (⟪diagonalInclusion modeValue (transitionState χ ψ), diagonalInclusion modeValue
        (evolveOne c m hħ (-t) (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t F))))⟫_ℂ +
      conj ⟪diagonalInclusion modeValue (transitionState ψ χ), diagonalInclusion modeValue
        (evolveOne c m hħ (-t)
          (toOneParticle (omegaPos c m ħ (-(1 / 2)) (atTime t (conjCLM F)))))⟫_ℂ) := by
  rw [fieldAtC, conjCLM_atTime, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    inner_smul_right, inner_add_right, inner_evolveV_creation, inner_creation_eq_transitionState,
    ← inner_creation, ← inner_conj_symm (incl modeValue (creation _ _)), inner_evolveV_creation,
    inner_creation_eq_transitionState]

/-- `t ↦ ⟨U(t) χ, φ(F(t, ·)) U(t) ψ⟩` is integrable. -/
theorem integrable_inner_fieldAtC (F : 𝓢₄) (χ ψ : FockSpace modeValue) :
    Integrable fun t : ℝ => ⟪incl modeValue (evolveV hc hm hħ t χ),
      incl modeValue (fieldAtC c m ħ (atTime t F) (evolveV hc hm hħ t ψ))⟫_ℂ := by
  simp only [inner_evolveV_fieldAtC]
  exact ((integrable_inner_evolveOne hc hm hħ _ F).add
    (integrable_conj_inner_evolveOne hc hm hħ _ _)).const_mul _

/-- **`φ[F] = ∫ φ(t, F(t, ·)) dt`**, for the matrix elements between all states `χ, ψ ∈ V`, where
`φ(t, g) = U(t)† φ(g) U(t)` is the field at the time `t`. -/
theorem inner_spacetimeField (F : 𝓢₄) (χ ψ : FockSpace modeValue) :
    ⟪incl modeValue χ, incl modeValue (spacetimeField hc hm hħ F ψ)⟫_ℂ =
      ∫ t : ℝ, ⟪incl modeValue (evolveV hc hm hħ t χ),
        incl modeValue (fieldAtC c m ħ (atTime t F) (evolveV hc hm hħ t ψ))⟫_ℂ := by
  simp only [inner_evolveV_fieldAtC]
  rw [integral_const_mul, integral_add (integrable_inner_evolveOne hc hm hħ _ F)
    (integrable_conj_inner_evolveOne hc hm hħ _ _),
    integral_conj, integral_inner_evolveOne hc hm hħ, integral_inner_evolveOne hc hm hħ,
    spacetimeField, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    inner_smul_right, inner_add_right, inner_creation_eq_transitionState,
    inner_annihilation_eq_transitionState, inner_conj_symm]

/-! ### Proposition 23 (1) -/

/-- **Proposition 23 (1): Wightman's domain**, the set of the finite sums of the states
`φ[F₁] ⋯ φ[Fₖ] Ω` with `Fᵢ ∈ 𝓢(ℝ⁴)`, is the set of the finite sums of the states
`a†(f₁) ⋯ a†(fₙ) Ω` with `fᵢ ∈ 𝒮`. -/
theorem span_fieldState_spacetimeField :
    Submodule.span ℂ (Set.range (fieldState (spacetimeField hc hm hħ))) =
      wightmanDomain modeValue :=
  span_fieldState (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (fun _ => rfl)
    (surjective_spacetimeState hc hm hħ)

include hc hm hħ in
/-- **Proposition 23 (1): the fields `φ(g)` at one fixed time** are enough to obtain all states in
Wightman's domain from the vacuum. -/
theorem span_fieldState_fieldAtC :
    Submodule.span ℂ (Set.range (fieldState (fieldAtC c m ħ))) = wightmanDomain modeValue :=
  span_fieldState (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (fun _ => rfl)
    fun f => by
      obtain ⟨g, rfl⟩ := bijective_toOneParticle.2 f
      refine ⟨omegaPos c m ħ (1 / 2) g, ?_⟩
      rw [omegaPos_omegaPos hc hm hħ, neg_add_cancel, omegaPos_zero]

end Mass

end QuantumEnsembles.FreeField
