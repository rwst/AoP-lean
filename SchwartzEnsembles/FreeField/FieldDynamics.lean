/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldActions
public import SchwartzEnsembles.FreeField.MomentumRepresentation
public import SchwartzEnsembles.FreeField.OscillatorWhiteNoise
public import SchwartzEnsembles.FreeField.Poincare

/-!
# The dynamics of the free massive scalar field

The energy, the time evolution and the changes of the inertial frame of the free scalar field with a
mass `m > 0`, on the space `V` and on the white noise space `V_G`.

The energy of the field is `H = dΓ(ħω)`, the sum of the energies `ħω = √(c² p² + m² c⁴)` of the
particles. This file completes Proposition 14 of the note "The free massive scalar field as a
quantum vector space" (`book-problems/QF1/QF1.tex`): `H` is an observable on `V`, and

`[φ(g), H] = iħ π(g)`, `[π(g), H] = iħ φ(c² ∇² g - (m c²/ħ)² g)` (Eq. (16)),

so the field obeys the wave equation of Klein and Gordon.

The evolution in time is `Γ(e^{-iωt})`, and a Poincaré transformation acts by `Γ(U(a, Λ))`. The
results on one particle (`OneParticle`, `Poincare`) and Corollary 4 of the note "The dynamics of the
free massive scalar field" (`book-problems/QF1/QF1-op1.tex`) give its Theorems 5 and 8 for any
number of particles, except for the averages in Theorem 5 (3) and the explicit bound on
`Dᵏ U(a, Λ) ψ` by the same power `Dᵏ` in Theorem 8 (1). Other parts are in other files: the bound on
`Dᵏ U(t) ψ` in Theorem 5 (1), Eq. (4) of the note, in `EvolutionGrowth`, the generators `P`, `J` and
`K` in Theorem 8 (3) in `FieldGenerators`, and the fields averaged over space and time in
Theorem 8 (4) in `SpacetimeField` and `FieldCovariance`.

As in `FixedTime`, lengths are in units of the length `ℓ` in `h = ℓ² p²/ħ² + x²/ℓ²`.

## Main definitions

* `fieldEnergy`, `fieldEnergyG`: the energy `H` on `V` and on `V_G`;
* `fieldEvolution`: the unitary group `U(t) = Γ(e^{-iωt})`;
* `fieldPoincare`: the unitary operators `Γ(U(a, Λ))`.

## Main results

* `inner_fieldEnergy`, `continuous_fieldEnergy`: **Proposition 14 (1)** for `H`;
* `fieldAt_mul_fieldEnergy`, `momentumAt_mul_fieldEnergy`: **Eq. (16)**;
* `isGeneratedOn_fieldEvolution`, `isSelfAdjoint_fieldEnergy`, `hasDerivAt_fieldEvolution`:
  **Theorem 5 (2)**: `H` generates the evolution, and the Schrödinger equation holds in the
  topology of `V`; the same for `V_G`;
* `isControlledAction_fieldEvolution`, `continuous_fieldEvolution_act`: **Theorem 5 (1), (3)**: the
  evolution maps `V` to `V` and acts continuously on the ensembles; the same for `V_G`;
* `isControlledAction_fieldPoincare`, `continuous_fieldPoincare_act`, `fieldPoincare_mul`,
  `fieldPoincare_vacuum`, `fieldPoincare_time`: **Theorem 8 (1), (2)**: the Poincaré group acts on
  the states and on the ensembles of the field, and the vacuum is the same for all inertial
  observers.
-/

open Complex Filter Topology SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-! ### The commutators of the fields with `dΓ(b)` -/

section Commutators

universe u

variable {ι : Type u} [Countable ι] {h : ι → ℝ} [IsBoundedBelow h] [IsPowerSummable h] {ħ : ℝ}
  {b : Module.End ℂ (OneParticle h)}

/-- `[Φ(f), dΓ(b)] = i Π(b f)`, for a symmetric `b`. -/
theorem field_mul_dGamma (hb : IsBoundedOneBody b) (hs : ∀ f g, ⟪diagonalInclusion h (b f),
    diagonalInclusion h g⟫_ℂ = ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ)
    (f : OneParticle h) :
    field ħ f * dGamma b hb - dGamma b hb * field ħ f = I • momentum ħ (b f) :=
  commutator_sum (annihilation_mul_dGamma hb hs f) (dGamma_mul_creation hb f)

/-- `[Π(f), dΓ(b)] = -i Φ(b f)`, for a symmetric `b`. -/
theorem momentum_mul_dGamma (hb : IsBoundedOneBody b) (hs : ∀ f g, ⟪diagonalInclusion h (b f),
    diagonalInclusion h g⟫_ℂ = ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ)
    (f : OneParticle h) :
    momentum ħ f * dGamma b hb - dGamma b hb * momentum ħ f = -I • field ħ (b f) := by
  rw [momentum_eq_field, field_mul_dGamma hb hs, map_smul, momentum_eq_field, smul_smul, I_mul_I]
  have h1 := field_ofReal_smul (ħ := ħ) (-1) (b f)
  push_cast at h1
  rw [h1]
  module

end Commutators

variable {c m μ ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

instance : IsPowerSummable modeValue :=
  ⟨4, summable_modeValue_four.congr fun k => by
    rw [Real.rpow_neg (modeValue_nonneg k), Real.rpow_natCast]⟩

/-! ### The energy of the field -/

/-- The energy `ħω` of one particle, on the one-particle states of the mode model. -/
def energyOne (c m ħ : ℝ) : Module.End ℂ (OneParticle modeValue) :=
  oneParticleEquiv.toLinearMap ∘ₗ ((ħ : ℂ) • (omegaPos c m ħ 1).toLinearMap) ∘ₗ
    oneParticleEquiv.symm.toLinearMap

lemma energyOne_toOneParticle (g : 𝓢₃) :
    energyOne c m ħ (toOneParticle g) = (ħ : ℂ) • toOneParticle (omegaPos c m ħ 1 g) := by
  change oneParticleEquiv ((ħ : ℂ) • omegaPos c m ħ 1 (oneParticleEquiv.symm (oneParticleEquiv g)))
    = _
  rw [LinearEquiv.symm_apply_apply, map_smul, oneParticleEquiv_apply]

/-- `ħω` is symmetric. -/
lemma inner_energyOne (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (f g : OneParticle modeValue) :
    ⟪diagonalInclusion modeValue (energyOne c m ħ f), diagonalInclusion modeValue g⟫_ℂ =
      ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue (energyOne c m ħ g)⟫_ℂ := by
  obtain ⟨f, rfl⟩ := bijective_toOneParticle.surjective f
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective g
  rw [energyOne_toOneParticle, energyOne_toOneParticle, map_smul, map_smul, inner_smul_left,
    inner_smul_right, inner_toOneParticle, inner_toOneParticle, inner_omegaPos hc hm hħ,
    conj_ofReal]

lemma isBoundedOneBody_energyOne (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsBoundedOneBody (energyOne c m ħ) := isBoundedOneBody_of_inner (inner_energyOne hc hm hħ)

/-- **The energy `H = dΓ(ħω)` of the field**, on `V`. -/
def fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) : Module.End ℂ (FockSpace modeValue) :=
  dGamma (energyOne c m ħ) (isBoundedOneBody_energyOne hc hm hħ)

/-- The energy `H = dΓ(ħω)` of the field, on the white noise space `V_G`. -/
def fieldEnergyG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    Module.End ℂ (WhiteNoiseSpace modeValue) :=
  dGammaG (energyOne c m ħ) (isBoundedOneBody_energyOne hc hm hħ)

/-- **Proposition 14 (1): `H` is continuous on `V`.** -/
theorem continuous_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    letI := fockTopology modeValue; Continuous (fieldEnergy hc hm hħ) := continuous_dGamma _

/-- **Proposition 14 (1): `H` is symmetric on `V`.** -/
theorem inner_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (ψ φ : FockSpace modeValue) :
    ⟪incl modeValue (fieldEnergy hc hm hħ ψ), incl modeValue φ⟫_ℂ =
      ⟪incl modeValue ψ, incl modeValue (fieldEnergy hc hm hħ φ)⟫_ℂ :=
  inner_dGamma _ _ (inner_energyOne hc hm hħ) ψ φ

/-- Proposition 18 (3): `H` is continuous on `V_G`. -/
theorem continuous_fieldEnergyG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    letI := whiteNoiseTopology modeValue; Continuous (fieldEnergyG hc hm hħ) := continuous_dGammaG _

/-- Proposition 18 (3): `H` is symmetric on `V_G`. -/
theorem inner_fieldEnergyG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)
    (ψ φ : WhiteNoiseSpace modeValue) :
    ⟪inclG modeValue (fieldEnergyG hc hm hħ ψ), inclG modeValue φ⟫_ℂ =
      ⟪inclG modeValue ψ, inclG modeValue (fieldEnergyG hc hm hħ φ)⟫_ℂ :=
  inner_dGammaG _ _ (inner_energyOne hc hm hħ) ψ φ

/-- The energy of the vacuum is zero. -/
theorem fieldEnergy_vacuum (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    fieldEnergy hc hm hħ (occ modeValue 0) = 0 := dGamma_vacuum _

/-- **Eq. (16) of the note**: `[φ(g), H] = iħ π(g)`. So `π` is the rate of change of `φ`. -/
theorem fieldAt_mul_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (g : 𝓢₃) :
    fieldAt c m ħ g * fieldEnergy hc hm hħ - fieldEnergy hc hm hħ * fieldAt c m ħ g =
      (I * ħ) • momentumAt c m ħ g := by
  have h1 : (1 : ℝ) + -(1 / 2) = 1 / 2 := by norm_num
  rw [fieldAt, fieldEnergy, field_mul_dGamma _ (inner_energyOne hc hm hħ), energyOne_toOneParticle,
    omegaPos_omegaPos hc hm hħ, h1, momentum_eq_field, smul_comm I, field_ofReal_smul, smul_smul,
    momentumAt, momentum_eq_field]

open Laplacian in
/-- **Eq. (16) of the note, the wave equation**: `[π(g), H] = iħ φ(c² ∇² g - (m c²/ħ)² g)`. -/
theorem momentumAt_mul_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (g : 𝓢₃) :
    momentumAt c m ħ g * fieldEnergy hc hm hħ - fieldEnergy hc hm hħ * momentumAt c m ħ g =
      (I * ħ) • fieldAt c m ħ
        (((c ^ 2 : ℝ) : ℂ) • Δ g - (((m * c ^ 2 / ħ) ^ 2 : ℝ) : ℂ) • g) := by
  have h1 : (1 : ℝ) + 1 / 2 = -(1 / 2) + 2 := by norm_num
  have h2 : ((c ^ 2 : ℝ) : ℂ) • Δ g - (((m * c ^ 2 / ħ) ^ 2 : ℝ) : ℂ) • g =
      ((-1 : ℝ) : ℂ) • omegaPos c m ħ 2 g := by
    rw [omegaPos_two hc hm hħ]
    push_cast
    module
  rw [h2, momentumAt, fieldEnergy, momentum_mul_dGamma _ (inner_energyOne hc hm hħ),
    energyOne_toOneParticle, omegaPos_omegaPos hc hm hħ, h1, ← omegaPos_omegaPos hc hm hħ,
    field_ofReal_smul, fieldAt, map_smul, map_smul, field_ofReal_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ### The time evolution -/

/-- The energy of one particle, as an operator on the functions of the momentum. -/
lemma fromModes_energyOne (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    (fromModes hħ).symm.toLinearMap ∘ₗ particleEnergy 3 c m ∘ₗ (fromModes hħ).toLinearMap =
      energyOne c m ħ := by
  refine LinearMap.ext fun f => (fromModes hħ).injective ?_
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  change fromModes hħ ((fromModes hħ).symm (particleEnergy 3 c m (fromModes hħ (toOneParticle g))))
    = _
  rw [LinearEquiv.apply_symm_apply, energyOne_toOneParticle, map_smul, fromModes_toOneParticle,
    fromModes_toOneParticle, toMomentum_omegaPos hc hm hħ]
  ext p
  have h1 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  change _ = (ħ : ℂ) * omegaPow 3 c m ħ 1 (toMomentum hħ g) p
  rw [particleEnergy_apply hc hm, omegaPow_apply hc hm hħ, Real.rpow_one, frequency]
  push_cast
  field_simp

/-- The time evolution `e^{-iωt}` of one particle, for the amplitudes in the modes. -/
def oneEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    StronglyContinuousUnitaryGroup ℓ²(Fin 3 → ℕ, ℂ) :=
  conjGroup (modesIsometry hħ) (evolutionGroup 3 hc hm ħ)

lemma isGeneratedOn_oneEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsGeneratedOn ħ (diagonalInclusion modeValue) (energyOne c m ħ) (oneEvolution hc hm hħ) := by
  rw [← fromModes_energyOne hc hm hħ]
  exact (isGeneratedOn_evolution hc hm hħ.ne').transport _ (schwartzInclusion_fromModes hħ)

lemma isControlledAction_oneEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (diagonalInclusion modeValue) (fun _ : Unit => diagonalOp modeValue)
      (groupEquiv (oneEvolution hc hm hħ)) := by
  rw [oneEvolution, groupEquiv_conjGroup, groupEquiv_evolutionGroup]
  exact (isControlledAction_evolution hc hm hħ.ne').transport _ (isStateSpace_schwartz 3 hħ.ne')
    isStateSpace_diagonal (schwartzInclusion_fromModes hħ)

/-- **The time evolution `U(t) = Γ(e^{-iωt})` of the field.** -/
def fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    StronglyContinuousUnitaryGroup ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) :=
  gammaGroup (oneEvolution hc hm hħ)

/-- **Theorem 5 (1): the time evolution maps `V` to `V`**, with bounds that are locally uniform in
the time. -/
theorem isControlledAction_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (incl modeValue) (fieldObs modeValue ħ)
      (groupEquiv (fieldEvolution hc hm hħ)) := by
  rw [fieldEvolution, groupEquiv_gammaGroup]
  exact isControlledAction_gamma (isControlledAction_oneEvolution hc hm hħ)

/-- **Theorem 5 (1): the time evolution maps `V_G` to `V_G`**, with locally uniform bounds. -/
theorem isControlledAction_fieldEvolutionG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (inclG modeValue) (prodObs modeValue ħ)
      (groupEquiv (fieldEvolution hc hm hħ)) := by
  rw [fieldEvolution, groupEquiv_gammaGroup]
  exact isControlledAction_gammaG (isControlledAction_oneEvolution hc hm hħ)

/-- **Theorem 5 (2): `H` generates the time evolution on `V`.** -/
theorem isGeneratedOn_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsGeneratedOn ħ (incl modeValue) (fieldEnergy hc hm hħ) (fieldEvolution hc hm hħ) :=
  isGeneratedOn_gamma _ (isGeneratedOn_oneEvolution hc hm hħ)

/-- **Theorem 5 (2): `H` generates the time evolution on `V_G`.** -/
theorem isGeneratedOn_fieldEvolutionG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsGeneratedOn ħ (inclG modeValue) (fieldEnergyG hc hm hħ) (fieldEvolution hc hm hħ) :=
  isGeneratedOn_gammaG _ (isGeneratedOn_oneEvolution hc hm hħ)

/-- **Theorem 5 (2): the energy `H` is a generator on `V`**: its closure is self-adjoint. -/
theorem isSelfAdjoint_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsSelfAdjoint (closureOp (incl modeValue) (incl modeValue ∘ₗ fieldEnergy hc hm hħ)) :=
  (isGeneratedOn_fieldEvolution hc hm hħ).isSelfAdjoint hħ.ne' denseRange_diagonalInclusion

/-- **Theorem 5 (2): the energy `H` is a generator on `V_G`.** -/
theorem isSelfAdjoint_fieldEnergyG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    IsSelfAdjoint (closureOp (inclG modeValue) (inclG modeValue ∘ₗ fieldEnergyG hc hm hħ)) :=
  (isGeneratedOn_fieldEvolutionG hc hm hħ).isSelfAdjoint hħ.ne' denseRange_diagonalInclusion

/-- **Theorem 5 (2): the Schrödinger equation holds in the topology of `V`**: for `ψ(t) = U(t) ψ`
and every polynomial `A` of the defining observables, `d/dt A ψ(t) = A H ψ(t) / (iħ)`. -/
theorem hasDerivAt_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {ψ : FockSpace modeValue}
    {w : ℝ → FockSpace modeValue}
    (hw : ∀ t, incl modeValue (w t) = fieldEvolution hc hm hħ t (incl modeValue ψ)) (t : ℝ)
    {A : Module.End ℂ (FockSpace modeValue)} (hA : A ∈ algebra (fieldObs modeValue ħ)) :
    HasDerivAt (fun s => incl modeValue (A (w s)))
      ((I * ħ)⁻¹ • incl modeValue (A (fieldEnergy hc hm hħ (w t)))) t :=
  (isGeneratedOn_fieldEvolution hc hm hħ).hasDerivAt_orbit hħ.ne'
    (isControlledAction_fieldEvolution hc hm hħ) isStateSpace_fock hw t hA

/-- **Theorem 5 (2): the Schrödinger equation holds in the topology of `V_G`.** -/
theorem hasDerivAt_fieldEvolutionG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)
    {ψ : WhiteNoiseSpace modeValue} {w : ℝ → WhiteNoiseSpace modeValue}
    (hw : ∀ t, inclG modeValue (w t) = fieldEvolution hc hm hħ t (inclG modeValue ψ)) (t : ℝ)
    {A : Module.End ℂ (WhiteNoiseSpace modeValue)} (hA : A ∈ algebra (prodObs modeValue ħ)) :
    HasDerivAt (fun s => inclG modeValue (A (w s)))
      ((I * ħ)⁻¹ • inclG modeValue (A (fieldEnergyG hc hm hħ (w t)))) t :=
  (isGeneratedOn_fieldEvolutionG hc hm hħ).hasDerivAt_orbit hħ.ne'
    (isControlledAction_fieldEvolutionG hc hm hħ) isStateSpace_whiteNoise hw t hA

/-- **Theorem 5 (3): `(t, ρ) ↦ U(t) ρ U(t)†` is continuous on the ensembles over `V`.** It respects
mixing (`IsControlledAction.act_mix`) and leaves the entropy unchanged
(`IsControlledAction.entropy_act`). -/
theorem continuous_fieldEvolution_act (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    Continuous fun q : ℝ × Ensembles (incl modeValue) (fieldObs modeValue ħ) =>
      (isControlledAction_fieldEvolution hc hm hħ).act isStateSpace_fock q.1 q.2 :=
  (isControlledAction_fieldEvolution hc hm hħ).continuous_act isStateSpace_fock

/-- **Theorem 5 (3): the time evolution is continuous on the ensembles over `V_G`.** -/
theorem continuous_fieldEvolutionG_act (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    Continuous fun q : ℝ × Ensembles (inclG modeValue) (prodObs modeValue ħ) =>
      (isControlledAction_fieldEvolutionG hc hm hħ).act isStateSpace_whiteNoise q.1 q.2 :=
  (isControlledAction_fieldEvolutionG hc hm hħ).continuous_act isStateSpace_whiteNoise

/-! ### Changes of the inertial frame -/

/-- The Poincaré transformation of one particle, for the amplitudes in the modes. -/
def onePoincare (hμ : μ ≠ 0) (hħ : 0 < ħ) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    ℓ²(Fin 3 → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ) :=
  ((modesIsometry hħ).trans (poincare hμ ħ g)).trans (modesIsometry hħ).symm

lemma isControlledAction_onePoincare (hμ : μ ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (diagonalInclusion modeValue) (fun _ : Unit => diagonalOp modeValue)
      (onePoincare hμ hħ) :=
  (isControlledAction_poincare hμ hħ.ne').transport _ (isStateSpace_schwartz 3 hħ.ne')
    isStateSpace_diagonal (schwartzInclusion_fromModes hħ)

/-- **The Poincaré transformation `Γ(U(a, Λ))` of the field**, with the parameter `μ = m c`. -/
def fieldPoincare (hμ : μ ≠ 0) (hħ : 0 < ħ) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) := gammaEquiv (onePoincare hμ hħ g)

/-- **Theorem 8 (1): the Poincaré group maps `V` to `V`**, with locally uniform bounds. -/
theorem isControlledAction_fieldPoincare (hμ : μ ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (incl modeValue) (fieldObs modeValue ħ) (fieldPoincare hμ hħ) :=
  isControlledAction_gamma (isControlledAction_onePoincare hμ hħ)

/-- **Theorem 8 (1): the Poincaré group maps `V_G` to `V_G`**, with locally uniform bounds. -/
theorem isControlledAction_fieldPoincareG (hμ : μ ≠ 0) (hħ : 0 < ħ) :
    IsControlledAction (inclG modeValue) (prodObs modeValue ħ) (fieldPoincare hμ hħ) :=
  isControlledAction_gammaG (isControlledAction_onePoincare hμ hħ)

/-- **Theorem 8 (2): all inertial observers have the same ensembles of the field**: the Poincaré
group acts continuously on the ensembles over `V`. -/
theorem continuous_fieldPoincare_act (hμ : μ ≠ 0) (hħ : 0 < ħ) :
    Continuous fun q : ((Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) ×
      Ensembles (incl modeValue) (fieldObs modeValue ħ) =>
        (isControlledAction_fieldPoincare hμ hħ).act isStateSpace_fock q.1 q.2 :=
  (isControlledAction_fieldPoincare hμ hħ).continuous_act isStateSpace_fock

/-- The Poincaré group acts continuously on the ensembles over `V_G`. -/
theorem continuous_fieldPoincareG_act (hμ : μ ≠ 0) (hħ : 0 < ħ) :
    Continuous fun q : ((Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) ×
      Ensembles (inclG modeValue) (prodObs modeValue ħ) =>
        (isControlledAction_fieldPoincareG hμ hħ).act isStateSpace_whiteNoise q.1 q.2 :=
  (isControlledAction_fieldPoincareG hμ hħ).continuous_act isStateSpace_whiteNoise

/-- **Theorem 8 (1)**: `Γ(U(a, Λ)) Γ(U(a', Λ')) = Γ(U(a + Λ a', Λ Λ'))`. -/
theorem fieldPoincare_mul (hμ : μ ≠ 0) (hħ : 0 < ħ) (a a' : Fin 1 ⊕ Fin 3 → ℝ)
    (Λ Λ' : orthochronous 3) (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    fieldPoincare hμ hħ (a, Λ) (fieldPoincare hμ hħ (a', Λ') x) =
      fieldPoincare hμ hħ (a + Λ.1.1.mulVec a', Λ * Λ') x := by
  have h1 : (onePoincare hμ hħ (a', Λ')).trans (onePoincare hμ hħ (a, Λ)) =
      onePoincare hμ hħ (a + Λ.1.1.mulVec a', Λ * Λ') := LinearIsometryEquiv.ext fun f => by
    change (modesIsometry hħ).symm (poincare hμ ħ (a, Λ) (modesIsometry hħ
      ((modesIsometry hħ).symm (poincare hμ ħ (a', Λ') (modesIsometry hħ f))))) =
        (modesIsometry hħ).symm (poincare hμ ħ _ (modesIsometry hħ f))
    rw [LinearIsometryEquiv.apply_symm_apply, poincare_mul]
  rw [fieldPoincare, fieldPoincare, fieldPoincare, ← h1, gammaEquiv_trans]
  rfl

/-- **The vacuum is the same for all inertial observers.** -/
theorem fieldPoincare_vacuum (hμ : μ ≠ 0) (hħ : 0 < ħ)
    (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) :
    fieldPoincare hμ hħ g (incl modeValue (occ modeValue 0)) =
      incl modeValue (occ modeValue 0) := by
  rw [diagonalInclusion_basisState]
  exact gamma_vacuum _

/-- **The time evolution is a translation in time**: `U(t) = Γ(U((-c t, 0), 1))`. -/
theorem fieldPoincare_time (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    fieldPoincare (mul_ne_zero hm hc.ne') hħ (Pi.single (.inl 0) (-(c * t)), 1) x =
      fieldEvolution hc hm hħ t x := by
  have h1 : onePoincare (mul_ne_zero hm hc.ne') hħ (Pi.single (.inl 0) (-(c * t)), 1) =
      groupEquiv (oneEvolution hc hm hħ) t := LinearIsometryEquiv.ext fun f => by
    change (modesIsometry hħ).symm (poincare _ ħ _ (modesIsometry hħ f)) =
      (modesIsometry hħ).symm (evolution 3 hc hm ħ t (modesIsometry hħ f))
    rw [poincare_time]
  rw [fieldPoincare, h1]
  rfl

end QuantumEnsembles.FreeField
