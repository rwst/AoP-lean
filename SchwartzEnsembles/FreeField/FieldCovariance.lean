/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.SpacetimeField

/-!
# The free scalar field is the same field for all inertial observers

Theorem 8 (4) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`).

A Poincaré transformation maps the point `x = (c t, x⃗)` of space and time to `Λ x + a`. Let `φ[F]`
be the field averaged with `F ∈ 𝒮(ℝ⁴)`, and `F'(x) = F(Λ⁻¹ (x - a))`. Then

`U(a, Λ) φ[F] U(a, Λ)† = φ[F']` (Eq. (10) of the note).

**The proof.** The phase `(E t - p·x)/ħ` does not change if the energy-momentum vector and `x` are
transformed together, and `|det Λ| = 1`. So the substitution `x = Λ y + a` in the integral for the
one-particle state `w_{F'}` gives `w_{F'} = u(a, Λ) w_F`. The rest is `Γ(u) a†(f) = a†(u f) Γ(u)`.

## Main definitions

* `spacetimeCoord hc`: the components `(c t, x⃗)` of the point `(t, x⃗)`;
* `frameTransform hc g F`: the function `F'`;
* `poincareV`, `poincareG`: `U(a, Λ)` as a map from `V` to `V`, and from `V_G` to `V_G`;
* `spacetimeFieldG`: the field `φ[F]` on `V_G`.

## Main results

* `poincare_spacetimeState`: `u(a, Λ) w_F = w_{F'}`;
* `poincareV_spacetimeField`: **Eq. (10)**, `U(a, Λ) φ[F] = φ[F'] U(a, Λ)` on `V`;
* `poincareV_conj_spacetimeField`: the same as `U(a, Λ) φ[F] U(a, Λ)⁻¹ = φ[F']`;
* `poincareG_spacetimeFieldG`, `continuous_spacetimeFieldG`: the same on `V_G`, where `φ[F]` is
  continuous.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity FourierTransform WithLp
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ⁴)` of complex functions `F(t, x)` of the time and the position. -/
local notation "𝓢₄" => 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)

/-- Space and time, with the inner product of `ℝ⁴`. -/
local notation "𝓦" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))

/-! ### Changes of the frame in space and time -/

/-- The components `x = (c t, x⃗)` of a point `(t, x⃗)` of space and time. -/
def spacetimeCoord (hc : 0 < c) : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (Fin 1 ⊕ Fin 3 → ℝ) where
  toFun q := Sum.elim (fun _ => c * q.1) q.2
  map_add' q r := by ext (i | i) <;> simp [mul_add]
  map_smul' s q := by ext (i | i) <;> simp [mul_left_comm]
  invFun v := (c⁻¹ * v (.inl 0), toLp 2 fun i => v (.inr i))
  left_inv q := by
    have := hc.ne'
    ext <;> simp [this]
  right_inv v := by
    have := hc.ne'
    ext (i | i)
    · rw [Fin.fin_one_eq_zero i]
      simp [this]
    · simp

@[simp] lemma spacetimeCoord_inl (hc : 0 < c) (q : ℝ × EuclideanSpace ℝ (Fin 3)) (i : Fin 1) :
    spacetimeCoord hc q (.inl i) = c * q.1 := rfl

@[simp] lemma spacetimeCoord_inr (hc : 0 < c) (q : ℝ × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spacetimeCoord hc q (.inr i) = q.2 i := rfl

/-- The Lorentz transformation `x ↦ Λ x` of the components. -/
def lorentzCoord (Λ : LorentzGroup 3) : (Fin 1 ⊕ Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 1 ⊕ Fin 3 → ℝ) :=
  Matrix.toLin'OfInv (M := (Λ⁻¹).1) (M' := Λ.1)
    (congrArg Subtype.val (inv_mul_cancel Λ)) (congrArg Subtype.val (mul_inv_cancel Λ))

lemma lorentzCoord_apply (Λ : LorentzGroup 3) (v : Fin 1 ⊕ Fin 3 → ℝ) :
    lorentzCoord Λ v = Λ.1.mulVec v := rfl

/-- The Lorentz transformation of space and time, as a map of the points `(t, x⃗)`. -/
def lorentzPoint (hc : 0 < c) (Λ : LorentzGroup 3) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (((spacetimeCoord hc).trans (lorentzCoord Λ)).trans
    (spacetimeCoord hc).symm).toContinuousLinearEquiv

/-- **The function `F'(x) = F(Λ⁻¹ (x - a))`.** -/
def frameTransform (hc : 0 < c) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ) :=
  (compSubConstCLM ℂ ((spacetimeCoord hc).symm g.1)).comp
    (compCLMOfContinuousLinearEquiv ℂ (lorentzPoint hc g.2.1).symm)

/-- **`F'(x) = F(Λ⁻¹ (x - a))`**, for the components `x = (c t, x⃗)`. -/
lemma frameTransform_apply (hc : 0 < c) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : frameTransform hc g F q =
      F ((spacetimeCoord hc).symm ((g.2⁻¹).1.1.mulVec (spacetimeCoord hc q - g.1))) := by
  change F ((spacetimeCoord hc).symm ((lorentzCoord g.2.1).symm (spacetimeCoord hc
    (q - (spacetimeCoord hc).symm g.1)))) = _
  rw [map_sub, LinearEquiv.apply_symm_apply]
  rfl

lemma frameTransform_apply_add (hc : 0 < c) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    frameTransform hc g F (lorentzPoint hc g.2.1 q + (spacetimeCoord hc).symm g.1) = F q := by
  change F ((lorentzPoint hc g.2.1).symm (lorentzPoint hc g.2.1 q + (spacetimeCoord hc).symm g.1 -
    (spacetimeCoord hc).symm g.1)) = _
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]

lemma conjCLM_frameTransform (hc : 0 < c) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    conjCLM (frameTransform hc g F) = frameTransform hc g (conjCLM F) := by
  ext q
  rw [conjCLM_apply, frameTransform_apply, frameTransform_apply, conjCLM_apply]

/-- The Lorentz transformation as a linear map of `ℝ⁴` with its inner product. -/
def lorentzEuclid (hc : 0 < c) (Λ : LorentzGroup 3) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).trans (spacetimeCoord hc)).trans
    (lorentzCoord Λ)).trans
      ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).trans (spacetimeCoord hc)).symm

lemma abs_det_lorentzEuclid (hc : 0 < c) (Λ : LorentzGroup 3) :
    |LinearMap.det (lorentzEuclid hc Λ : 𝓦 →ₗ[ℝ] 𝓦)| = 1 := by
  have h1 := LinearMap.det_conj (lorentzCoord Λ : (Fin 1 ⊕ Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 ⊕ Fin 3 → ℝ))
    ((WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).trans (spacetimeCoord hc)).symm
  have h2 : (lorentzCoord Λ : (Fin 1 ⊕ Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 ⊕ Fin 3 → ℝ)) =
      Matrix.mulVecLin Λ.1 := rfl
  have h3 : LinearMap.det (lorentzEuclid hc Λ : 𝓦 →ₗ[ℝ] 𝓦) = Λ.1.det := by
    rw [← Matrix.det_mulVecLin, ← h2, ← h1]
    rfl
  rw [h3]
  rcases LorentzGroup.det_eq_one_or_neg_one Λ with h | h <;> simp [h]

/-- A Lorentz transformation leaves the volume of space and time unchanged. -/
lemma measurePreserving_lorentzEuclid (hc : 0 < c) (Λ : LorentzGroup 3) :
    MeasurePreserving (lorentzEuclid hc Λ) (volume : Measure 𝓦) volume := by
  have h1 := abs_det_lorentzEuclid hc Λ
  have h2 : LinearMap.det (lorentzEuclid hc Λ : 𝓦 →ₗ[ℝ] 𝓦) ≠ 0 := fun h => by simp [h] at h1
  refine ⟨(lorentzEuclid hc Λ : 𝓦 →ₗ[ℝ] 𝓦).continuous_of_finiteDimensional.measurable, ?_⟩
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure 𝓦) h2
  rwa [abs_inv, h1, inv_one, ENNReal.ofReal_one, one_smul] at h3

/-- The substitution `x = Λ y + a` in an integral over space and time. -/
lemma integral_comp_lorentzEuclid_add (hc : 0 < c) (Λ : LorentzGroup 3) (b : 𝓦) (G : 𝓦 → ℂ) :
    ∫ x, G x = ∫ y, G (lorentzEuclid hc Λ y + b) := by
  have h1 := (measurePreserving_lorentzEuclid hc Λ).integral_comp
    (lorentzEuclid hc Λ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding fun x => G (x + b)
  exact (integral_add_right_eq_self G b).symm.trans h1.symm

/-! ### The one-particle states `w_F` -/

section Mass

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The phase of the integral for `w_F` is `(p⁰ x⁰ - p⃗·x⃗)/ħ`. -/
lemma inner_shellPoint (p : EuclideanSpace ℝ (Fin 3)) (y : 𝓦) :
    -2 * Real.pi * ⟪y, shellPoint c m ħ p⟫_ℝ =
      translationPhase (m * c) ħ (spacetimeCoord hc (ofLp y), p) := by
  have h1 : ⟪y, shellPoint c m ħ p⟫_ℝ = -(frequency c m ħ p * (2 * Real.pi)⁻¹) * y.fst +
      (2 * Real.pi * ħ)⁻¹ * ∑ i, y.snd i * p i := by
    rw [WithLp.prod_inner_apply]
    congr 1
    change ⟪y.snd, (2 * Real.pi * ħ)⁻¹ • p⟫_ℝ = _
    rw [real_inner_smul_right, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [h1, translationPhase, frequency, energy_eq hc.le]
  simp only [spacetimeCoord_inl, spacetimeCoord_inr]
  have := Real.pi_ne_zero
  change _ = (c * y.fst * energyMomentum (m * c) p - ∑ i, y.snd i * p i) / ħ
  field_simp
  ring

lemma translationPhase_add (μ : ℝ) (a b : Fin 1 ⊕ Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    translationPhase μ ħ (a + b, p) =
      translationPhase μ ħ (a, p) + translationPhase μ ħ (b, p) := by
  simp only [translationPhase, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The Fourier transform of `F'` at the energies and momenta of a particle is
`e^{i a·P(p)/ħ}` times that of `F` at the momentum `p'` with `P(p') = Λ⁻¹ P(p)`. -/
theorem shellTransform_frameTransform (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄)
    (p : EuclideanSpace ℝ (Fin 3)) : shellTransform hc hm hħ (frameTransform hc g F) p =
      cexp (translationPhase (m * c) ħ (g.1, p) * I) *
        shellTransform hc hm hħ F (boostMomentum (m * c) (g.2⁻¹).1.1 p) := by
  rw [shellTransform_apply, shellTransform_apply, mul_left_comm]
  congr 1
  rw [fourier_coe, fourier_coe, Real.fourier_eq', Real.fourier_eq',
    integral_comp_lorentzEuclid_add hc g.2.1 (toLp 2 ((spacetimeCoord hc).symm g.1)),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [inner_shellPoint hc, smul_eq_mul]
  have h1 : spacetimeCoord hc (ofLp (lorentzEuclid hc g.2.1 y +
      toLp 2 ((spacetimeCoord hc).symm g.1))) =
        g.2.1.1.mulVec (spacetimeCoord hc (ofLp y)) + g.1 := by
    rw [ofLp_add, map_add, LinearEquiv.apply_symm_apply]
    congr 1
    exact LinearEquiv.apply_symm_apply _ _
  have h2 : toEuclid (frameTransform hc g F) (lorentzEuclid hc g.2.1 y +
      toLp 2 ((spacetimeCoord hc).symm g.1)) = toEuclid F y :=
    frameTransform_apply_add hc g F (ofLp y)
  rw [h1, h2, translationPhase_add, translationPhase_boost, ofReal_add, add_mul, Complex.exp_add]
  ring

/-- `u(a, Λ) w_F = w_{F'}`, for the functions of the momentum. -/
theorem poincareCLM_spacetimeState (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    poincareCLM (mul_ne_zero hm hc.ne') ħ g (fromModes hħ (spacetimeState hc hm hħ F)) =
      fromModes hħ (spacetimeState hc hm hħ (frameTransform hc g F)) := by
  ext p
  rw [poincareCLM_apply, spacetimeState, spacetimeState, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, omegaPow_apply hc hm hħ, omegaPow_apply hc hm hħ,
    shellTransform_frameTransform]
  set q := boostMomentum (m * c) (g.2⁻¹).1.1 p
  have h1 : √(energyMomentum (m * c) q / energyMomentum (m * c) p) *
      frequency c m ħ q ^ (-(1 / 2) : ℝ) = frequency c m ħ p ^ (-(1 / 2) : ℝ) := by
    have hq := energyMomentum_pos (mul_ne_zero hm hc.ne') q
    have hp := energyMomentum_pos (mul_ne_zero hm hc.ne') p
    have h2 : energyMomentum (m * c) q / energyMomentum (m * c) p =
        frequency c m ħ q / frequency c m ħ p := by
      rw [frequency, frequency, energy_eq hc.le, energy_eq hc.le]
      have := hc.ne'
      have := hħ.ne'
      field_simp
    have h3 := frequency_pos hc hm hħ q
    rw [h2, sqrt_div_eq_rpow h3.le (frequency_pos hc hm hħ p).le, mul_right_comm,
      ← Real.rpow_add h3, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [← h1, ofReal_mul]
  ring

/-- **`u(a, Λ) w_F = w_{F'}`**. -/
theorem poincare_spacetimeState (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    diagonalInclusion modeValue (spacetimeState hc hm hħ (frameTransform hc g F)) =
      onePoincare (mul_ne_zero hm hc.ne') hħ g
        (diagonalInclusion modeValue (spacetimeState hc hm hħ F)) := by
  refine (modesIsometry hħ).injective ?_
  change _ = modesIsometry hħ ((modesIsometry hħ).symm (poincare _ ħ g (modesIsometry hħ _)))
  rw [LinearIsometryEquiv.apply_symm_apply, ← schwartzInclusion_fromModes,
    ← schwartzInclusion_fromModes, poincare_schwartz, poincareCLM_spacetimeState]

/-! ### The field -/

/-- **`U(a, Λ)` as a map from `V` to `V`.** -/
def poincareV (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) : Module.End ℂ (FockSpace modeValue) :=
  gammaV (u := (onePoincare (mul_ne_zero hm hc.ne') hħ g).toLinearIsometry)
    ((isControlledAction_onePoincare (mul_ne_zero hm hc.ne') hħ).exists_eq g)

lemma incl_poincareV (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (ψ : FockSpace modeValue) :
    incl modeValue (poincareV hc hm hħ g ψ) =
      fieldPoincare (mul_ne_zero hm hc.ne') hħ g (incl modeValue ψ) := incl_gammaV _ ψ

/-- `U(a, Λ)` maps `V` onto `V`. -/
lemma bijective_poincareV (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    Function.Bijective (poincareV hc hm hħ g) := by
  refine ⟨fun x y hxy => injective_diagonalInclusion _ ?_, fun ψ => ?_⟩
  · have h1 := congrArg (incl modeValue) hxy
    rw [incl_poincareV, incl_poincareV] at h1
    exact (fieldPoincare (mul_ne_zero hm hc.ne') hħ g).injective h1
  · obtain ⟨a, Λ⟩ := g
    refine ⟨poincareV hc hm hħ (-(Λ⁻¹).1.1.mulVec a, Λ⁻¹) ψ, injective_diagonalInclusion _ ?_⟩
    have h2 : a + Λ.1.1.mulVec (-(Λ⁻¹).1.1.mulVec a) = 0 := by
      have h3 : Λ.1.1 * (Λ⁻¹).1.1 = 1 := congrArg (fun M : orthochronous 3 => M.1.1)
        (mul_inv_cancel Λ)
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec, add_neg_cancel]
    change incl modeValue _ = incl modeValue ψ
    rw [incl_poincareV, incl_poincareV, fieldPoincare_mul, h2, mul_inv_cancel]
    have h4 : onePoincare (mul_ne_zero hm hc.ne') hħ (0, 1) =
        LinearIsometryEquiv.refl ℂ ℓ²(Fin 3 → ℕ, ℂ) := LinearIsometryEquiv.ext fun f => by
      change (modesIsometry hħ).symm (poincare _ ħ (0, 1) (modesIsometry hħ f)) = f
      rw [poincare_one, LinearIsometryEquiv.symm_apply_apply]
    change gamma (onePoincare (mul_ne_zero hm hc.ne') hħ (0, 1)).toLinearIsometry _ = _
    rw [h4]
    exact congrArg (fun T : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →ₗᵢ[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) =>
      T (incl modeValue ψ)) gamma_id

lemma poincareV_creation (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄)
    (ψ : FockSpace modeValue) :
    poincareV hc hm hħ g (creation (spacetimeState hc hm hħ F) ψ) =
      creation (spacetimeState hc hm hħ (frameTransform hc g F)) (poincareV hc hm hħ g ψ) :=
  gammaV_creation _ (poincare_spacetimeState hc hm hħ g F) ψ

lemma inner_poincareV (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (χ ψ : FockSpace modeValue) :
    ⟪incl modeValue (poincareV hc hm hħ g χ), incl modeValue (poincareV hc hm hħ g ψ)⟫_ℂ =
      ⟪incl modeValue χ, incl modeValue ψ⟫_ℂ := inner_gammaV _ χ ψ

lemma poincareV_annihilation (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄)
    (ψ : FockSpace modeValue) :
    poincareV hc hm hħ g (annihilation (spacetimeState hc hm hħ F) ψ) =
      annihilation (spacetimeState hc hm hħ (frameTransform hc g F)) (poincareV hc hm hħ g ψ) := by
  refine injective_diagonalInclusion _
    ((denseRange_diagonalInclusion (a := fockValue modeValue)).eq_of_inner_right (𝕜 := ℂ)
      fun χ => ?_)
  obtain ⟨χ, rfl⟩ := (bijective_poincareV hc hm hħ g).2 χ
  change ⟪incl modeValue _, incl modeValue _⟫_ℂ = ⟪incl modeValue _, incl modeValue _⟫_ℂ
  rw [inner_poincareV, ← inner_creation, ← inner_creation, ← poincareV_creation, inner_poincareV]

/-- **Theorem 8 (4), Eq. (10): the field is the same field for all inertial observers**,
`U(a, Λ) φ[F] = φ[F'] U(a, Λ)` with `F'(x) = F(Λ⁻¹ (x - a))`. It holds for complex functions `F`
too. -/
theorem poincareV_spacetimeField (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    poincareV hc hm hħ g * spacetimeField hc hm hħ F =
      spacetimeField hc hm hħ (frameTransform hc g F) * poincareV hc hm hħ g := by
  refine LinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, spacetimeField, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
    map_add, poincareV_creation, poincareV_annihilation, conjCLM_frameTransform]

/-- **Eq. (10) of the note**: `U(a, Λ) φ[F] U(a, Λ)⁻¹ = φ[F']` on `V`. -/
theorem poincareV_conj_spacetimeField (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    (LinearEquiv.ofBijective _ (bijective_poincareV hc hm hħ g)).conj (spacetimeField hc hm hħ F) =
      spacetimeField hc hm hħ (frameTransform hc g F) := by
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨ψ, rfl⟩ := (LinearEquiv.ofBijective _ (bijective_poincareV hc hm hħ g)).surjective ψ
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (poincareV_spacetimeField hc hm hħ g F) ψ

/-! ### The white noise space -/

/-- **The averaged field `φ[F]` on the white noise space `V_G`.** -/
def spacetimeFieldG (F : 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (WhiteNoiseSpace modeValue) :=
  ((√(ħ / 2) : ℝ) : ℂ) • (creationG (spacetimeState hc hm hħ F) +
    annihilationG (spacetimeState hc hm hħ (conjCLM F)))

/-- On `V_G` it is the restriction of the field on `V`. -/
lemma toFock_spacetimeFieldG (F : 𝓢₄) (ψ : WhiteNoiseSpace modeValue) :
    toFock modeValue (spacetimeFieldG hc hm hħ F ψ) =
      spacetimeField hc hm hħ F (toFock modeValue ψ) := by
  simp only [spacetimeFieldG, spacetimeField, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
    map_add, toFock_creationG, toFock_annihilationG]

/-- **Theorem 8 (4): `φ[F]` is continuous on `V_G`.** -/
theorem continuous_spacetimeFieldG (F : 𝓢₄) :
    Continuous[whiteNoiseTopology modeValue, whiteNoiseTopology modeValue]
      (spacetimeFieldG hc hm hħ F) := by
  let := whiteNoiseTopology modeValue
  have hp : WithSeminorms (seminormFamily (core (inclG modeValue))
      fun _ : Unit => prodOp modeValue) := withSeminorms _ _
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact ((continuous_creationG _).add (continuous_annihilationG _)).const_smul _

/-- **`U(a, Λ)` as a map from `V_G` to `V_G`.** -/
def poincareG (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    Module.End ℂ (WhiteNoiseSpace modeValue) :=
  restrictMap (fieldPoincare (mul_ne_zero hm hc.ne') hħ g).toLinearIsometry
    ((isControlledAction_fieldPoincareG (mul_ne_zero hm hc.ne') hħ).exists_eq g)

lemma inclG_poincareG (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (ψ : WhiteNoiseSpace modeValue) :
    inclG modeValue (poincareG hc hm hħ g ψ) =
      fieldPoincare (mul_ne_zero hm hc.ne') hħ g (inclG modeValue ψ) :=
  diagonalInclusion_restrictMap _ _ ψ

lemma toFock_poincareG (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (ψ : WhiteNoiseSpace modeValue) : toFock modeValue (poincareG hc hm hħ g ψ) =
      poincareV hc hm hħ g (toFock modeValue ψ) := by
  refine injective_diagonalInclusion _ ((diagonalInclusion_diagonalMap _ _).trans ?_)
  rw [inclG_poincareG]
  refine Eq.trans ?_ (incl_poincareV hc hm hħ g _).symm
  exact congrArg _ (diagonalInclusion_diagonalMap isPowerBounded_fockValue ψ).symm

/-- **Theorem 8 (4), Eq. (10), on the white noise space `V_G`.** -/
theorem poincareG_spacetimeFieldG (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (F : 𝓢₄) :
    poincareG hc hm hħ g * spacetimeFieldG hc hm hħ F =
      spacetimeFieldG hc hm hħ (frameTransform hc g F) * poincareG hc hm hħ g := by
  refine LinearMap.ext fun ψ => ?_
  have hinj : Function.Injective (toFock modeValue) := fun x y hxy =>
    injective_diagonalInclusion _ (by
      have h1 := congrArg (incl modeValue) hxy
      exact ((diagonalInclusion_diagonalMap _ x).symm.trans h1).trans
        (diagonalInclusion_diagonalMap _ y))
  refine hinj ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, toFock_poincareG, toFock_spacetimeFieldG,
    toFock_spacetimeFieldG, toFock_poincareG]
  exact LinearMap.congr_fun (poincareV_spacetimeField hc hm hħ g F) _

end Mass

end QuantumEnsembles.FreeField
