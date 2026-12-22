/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FixedTime

/-!
# One particle: functions of the position, functions of the momentum, and the modes

A state of one particle in `ℝ³` is given in three ways: by a function `g` of the position, by its
Fourier transform as a function of the momentum `p`,

`ĝ(p) = (2πħ)^{-3/2} ∫ e^{-ip·x/ħ} g(x) d³x`,

and by its amplitudes in the modes, the Hermite functions of the position. The mode model of the
field (`SchwartzEnsembles.FreeField.Basic`) uses the third, the time evolution and the Poincaré
group (`OneParticle`, `Poincare`) the second. This file relates them.

## Main definitions

* `toMomentum hħ`: the map `g ↦ ĝ`, as a linear bijection of `𝓢(ℝ³)`;
* `fromModes hħ`: the function of the momentum with given amplitudes in the modes, as a linear
  bijection of the one-particle states of the mode model and `𝓢(ℝ³)`;
* `modesIsometry hħ`: the unitary operator `ℓ² → L²(ℝ³)` which extends it.

## Main results

* `inner_toMomentum`: `g ↦ ĝ` preserves the inner product;
* `toMomentum_omegaPos`: it turns the operator `ωʳ` into the multiplication by `ω(p)ʳ`.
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

/-- The momentum `2πħ ξ` of the plane wave `e^{2πi ξ·x}`, as a function of `ξ`. -/
def momentumScale (hħ : 0 < ħ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi * ħ) (by positivity))

lemma momentumScale_apply (hħ : 0 < ħ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    momentumScale hħ ξ = (2 * Real.pi * ħ) • ξ := rfl

lemma momentumScale_symm_apply (hħ : 0 < ħ) (p : EuclideanSpace ℝ (Fin 3)) :
    (momentumScale hħ).symm p = (2 * Real.pi * ħ)⁻¹ • p := rfl

/-- `f ↦ f(p / 2πħ)`, as a linear bijection of `𝓢(ℝ³)`. -/
def scaleEquiv (hħ : 0 < ħ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ≃ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) where
  __ := (compCLMOfContinuousLinearEquiv ℂ (momentumScale hħ).symm).toLinearMap
  invFun := compCLMOfContinuousLinearEquiv ℂ (momentumScale hħ)
  left_inv f := by
    ext p
    exact congrArg f ((momentumScale hħ).symm_apply_apply p)
  right_inv f := by
    ext p
    exact congrArg f ((momentumScale hħ).apply_symm_apply p)

lemma scaleEquiv_apply (hħ : 0 < ħ) (f : 𝓢₃) (p : EuclideanSpace ℝ (Fin 3)) :
    scaleEquiv hħ f p = f ((2 * Real.pi * ħ)⁻¹ • p) := rfl

/-- **From functions of the position to functions of the momentum**:
`ĝ(p) = (2πħ)^{-3/2} ∫ e^{-ip·x/ħ} g(x) d³x`. -/
def toMomentum (hħ : 0 < ħ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ≃ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  ((fourierCLE ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)).toLinearEquiv.trans (scaleEquiv hħ)).trans
    (LinearEquiv.smulOfNeZero ℂ _ (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
      (ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'))

lemma toMomentum_apply (hħ : 0 < ħ) (g : 𝓢₃) (p : EuclideanSpace ℝ (Fin 3)) :
    toMomentum hħ g p = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      𝓕 g ((2 * Real.pi * ħ)⁻¹ • p) := rfl

/-- `g ↦ ĝ` preserves the inner product. -/
theorem inner_toMomentum (hħ : 0 < ħ) (f g : 𝓢₃) :
    ⟪schwartzInclusion 3 (toMomentum hħ f), schwartzInclusion 3 (toMomentum hħ g)⟫_ℂ =
      ⟪schwartzInclusion 3 f, schwartzInclusion 3 g⟫_ℂ := by
  have hF : ∀ f g : 𝓢₃, ⟪schwartzInclusion 3 f, schwartzInclusion 3 g⟫_ℂ =
      ∫ x, ⟪f x, g x⟫_ℂ := fun f g => inner_toL2_toL2_eq f g volume
  have ha : 0 < 2 * Real.pi * ħ := by positivity
  set a := 2 * Real.pi * ħ
  have h1 : (a ^ (-(3 / 2 : ℝ))) * (a ^ (-(3 / 2 : ℝ))) * a ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← Real.rpow_add ha]
    norm_num
  rw [hF, hF, ← integral_inner_fourier_fourier f g]
  have h2 := Measure.integral_comp_inv_smul_of_nonneg volume (fun ξ => ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ) ha.le
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : ∀ p, ⟪toMomentum hħ f p, toMomentum hħ g p⟫_ℂ =
      ((a ^ (-(3 / 2 : ℝ)) * a ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ⟪𝓕 f (a⁻¹ • p), 𝓕 g (a⁻¹ • p)⟫_ℂ := fun p => by
    simp only [toMomentum_apply, RCLike.inner_apply, map_mul, conj_ofReal]
    push_cast
    ring
  simp only [h3]
  rw [integral_const_mul, h2, real_smul, ← mul_assoc, ← ofReal_mul, h1, ofReal_one, one_mul]

/-- The operator `ωʳ` is the multiplication by `ω(p)ʳ`. -/
theorem toMomentum_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (g : 𝓢₃) :
    toMomentum hħ (omegaPos c m ħ r g) = omegaPow 3 c m ħ r (toMomentum hħ g) := by
  ext p
  have ha : (2 * Real.pi * ħ) ≠ 0 := by positivity
  rw [omegaPow_apply hc hm hħ, toMomentum_apply, toMomentum_apply, fourier_omegaPos hc hm hħ,
    omegaSymbol, smul_smul, mul_inv_cancel₀ ha, one_smul]
  ring

/-- The functions in `𝓢(ℝ³)` as one-particle states of the mode model. -/
def oneParticleEquiv : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ≃ₗ[ℂ] OneParticle modeValue :=
  LinearEquiv.ofBijective toOneParticle bijective_toOneParticle

lemma oneParticleEquiv_apply (g : 𝓢₃) : oneParticleEquiv g = toOneParticle g := rfl

/-- **The function of the momentum with given amplitudes in the modes.** -/
def fromModes (hħ : 0 < ħ) : OneParticle modeValue ≃ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  oneParticleEquiv.symm.trans (toMomentum hħ)

lemma fromModes_toOneParticle (hħ : 0 < ħ) (g : 𝓢₃) :
    fromModes hħ (toOneParticle g) = toMomentum hħ g := by
  rw [fromModes, LinearEquiv.trans_apply, ← oneParticleEquiv_apply, LinearEquiv.symm_apply_apply]

lemma inner_fromModes (hħ : 0 < ħ) (f g : OneParticle modeValue) :
    ⟪schwartzInclusion 3 (fromModes hħ f), schwartzInclusion 3 (fromModes hħ g)⟫_ℂ =
      ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue g⟫_ℂ := by
  obtain ⟨f, rfl⟩ := oneParticleEquiv.surjective f
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective g
  rw [oneParticleEquiv_apply, oneParticleEquiv_apply, fromModes_toOneParticle,
    fromModes_toOneParticle, inner_toMomentum, inner_toOneParticle]

lemma norm_fromModes (hħ : 0 < ħ) (f : OneParticle modeValue) :
    ‖schwartzInclusion 3 (fromModes hħ f)‖ = ‖diagonalInclusion modeValue f‖ := by
  have h2 := inner_fromModes hħ f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h2)

/-- **The unitary operator from the amplitudes in the modes to the functions of the momentum.** -/
def modesIsometry (hħ : 0 < ħ) : ℓ²(Fin 3 → ℕ, ℂ) ≃ₗᵢ[ℂ] L2 (Fin 3) :=
  (fromModes hħ).extendOfIsometry (diagonalInclusion modeValue) (schwartzInclusion 3)
    denseRange_diagonalInclusion (isStateSpace_schwartz 3 one_ne_zero).denseRange
    (norm_fromModes hħ)

lemma schwartzInclusion_fromModes (hħ : 0 < ħ) (f : OneParticle modeValue) :
    schwartzInclusion 3 (fromModes hħ f) = modesIsometry hħ (diagonalInclusion modeValue f) :=
  (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f).symm

end QuantumEnsembles.FreeField
