/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.EnergyBounds
public import SchwartzEnsembles.FreeField.Oscillator
public import SchwartzEnsembles.FreeField.WightmanDomain

/-!
# The free scalar field: the space of the energy

This file is on the space `V_H` of the note "The free massive scalar field: time evolution and
changes of frame" (`book-problems/QF1/QF1-op1.tex`), section 9. It consists of
the states on which all powers of the energy `H` are finite. It is a quantum vector space on which
the fields act, but its ensembles can have infinite entropy, because the energy does not limit the
position of a particle.

## Main definitions

* `EnergySpace hc hm hħ`: the space `V_H`, with the inclusion `inclH` into Fock space;
* `toEnergySpace`: the inclusion of `V`;
* `fieldH`, `momentumH`: the fields `Φ(f)` and `Π(f)` on `V_H`, for `f ∈ 𝒮`;
* `energyObs`: the defining observables `Φ(ωⁱ eⱼ)`, `Π(ωⁱ eⱼ)`, `I` and `H`.

## Main results

* `exists_energySpace_iff`: `V_H` is the intersection of the domains of the powers of `H`;
* `isQuantumVectorSpace_energy`, `topology_energyObs`: **Proposition 12 (1)**: `V_H` is a quantum
  vector space with countably many defining observables, and the powers of `H` give its topology;
* `exists_poincare_energySpace`, `exists_poincare_eq_energySpace`: **Proposition 12 (2)**: the
  changes of the inertial frame map `V_H` onto `V_H`, with `‖Hᵏ Γ(u) ψ‖ ≤ e^{kη} ‖Hᵏ ψ‖`;
* `not_entropyCondition_energySpace`, `not_countCondition_energySpace`: **Proposition 12 (3)**;
* `range_incl_lt`: **Proposition 13 (3)**: `V ⊂ V_H`, and they are different;
* `exists_wightmanDomain_norm_lt`: **Proposition 13 (3)**: Wightman's domain is dense in `V_H`.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ} (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The Schwartz space `𝓢(ℝ³)` of complex functions. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- **The energy `H` as a self-adjoint operator** in Fock space. -/
abbrev energyOp : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →ₗ.[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) :=
  closureOp (incl modeValue) (incl modeValue ∘ₗ fieldEnergy hc hm hħ)

/-- **The space `V_H`** of the states on which all powers of the energy are finite. -/
abbrev EnergySpace : Type := powerSpace (energyOp hc hm hħ)

/-- The inclusion of `V_H` into Fock space. -/
abbrev inclH : EnergySpace hc hm hħ →ₗ[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) :=
  powerInclusion (energyOp hc hm hħ)

/-- `V_H` is the intersection of the domains of the powers of `H`. -/
theorem exists_energySpace_iff (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    (∃ x, inclH hc hm hħ x = ψ) ↔ ∀ k, ψ ∈ LinearPMap.domainPow (energyOp hc hm hħ) k :=
  range_powerInclusion ψ

/-- The time evolution on `V`, from which `V_H` is obtained. -/
lemma isGeneratedOn_energy :
    IsGeneratedOn ħ (incl modeValue) (fieldEnergy hc hm hħ) (fieldEvolution hc hm hħ) :=
  isGeneratedOn_fieldEvolution hc hm hħ

/-- **The inclusion of `V` into `V_H`.** -/
def toEnergySpace : FockSpace modeValue →ₗ[ℂ] EnergySpace hc hm hħ :=
  powerMap ((isGeneratedOn_energy hc hm hħ).mem_graph hħ.ne' denseRange_diagonalInclusion)

@[simp] lemma inclH_toEnergySpace (ψ : FockSpace modeValue) :
    inclH hc hm hħ (toEnergySpace hc hm hħ ψ) = incl modeValue ψ := rfl

/-- `V` is dense in `V_H`. -/
theorem denseRange_toEnergySpace : DenseRange (toEnergySpace hc hm hħ) :=
  (isGeneratedOn_energy hc hm hħ).denseRange_powerMap hħ.ne' denseRange_diagonalInclusion

/-! ### The observables -/

/-- The extension of an operator on `V` that is bounded by the powers of the energy. -/
def extendH {B : Module.End ℂ (FockSpace modeValue)}
    (hB : IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) B) :
    EnergySpace hc hm hħ →L[ℂ] EnergySpace hc hm hħ :=
  (isGeneratedOn_energy hc hm hħ).extendOp hħ.ne' denseRange_diagonalInclusion hB

lemma extendH_toEnergySpace {B : Module.End ℂ (FockSpace modeValue)}
    (hB : IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) B) (ψ : FockSpace modeValue) :
    extendH hc hm hħ hB (toEnergySpace hc hm hħ ψ) = toEnergySpace hc hm hħ (B ψ) :=
  (isGeneratedOn_energy hc hm hħ).extendOp_powerMap hħ.ne' denseRange_diagonalInclusion hB ψ

/-- **The field `Φ(f)` on `V_H`**, for every `f ∈ 𝒮`. It is continuous, and on `V` it is the field
of `Fields`. -/
def fieldH (f : OneParticle modeValue) : EnergySpace hc hm hħ →L[ℂ] EnergySpace hc hm hħ :=
  extendH hc hm hħ (isPowerBoundedBy_field hc hm hħ f)

/-- **The conjugate field `Π(f)` on `V_H`**, for every `f ∈ 𝒮`. -/
def momentumH (f : OneParticle modeValue) : EnergySpace hc hm hħ →L[ℂ] EnergySpace hc hm hħ :=
  extendH hc hm hħ (isPowerBoundedBy_momentum hc hm hħ f)

/-- **Proposition 12 (1): all `Φ(f)`, `f ∈ 𝒮`, map `V_H` to `V_H` continuously**, and extend the
fields on `V`. -/
theorem fieldH_toEnergySpace (f : OneParticle modeValue) (ψ : FockSpace modeValue) :
    fieldH hc hm hħ f (toEnergySpace hc hm hħ ψ) = toEnergySpace hc hm hħ (field ħ f ψ) :=
  extendH_toEnergySpace hc hm hħ _ ψ

/-- **Proposition 12 (1)**, for the conjugate fields. -/
theorem momentumH_toEnergySpace (f : OneParticle modeValue) (ψ : FockSpace modeValue) :
    momentumH hc hm hħ f (toEnergySpace hc hm hħ ψ) = toEnergySpace hc hm hħ (momentum ħ f ψ) :=
  extendH_toEnergySpace hc hm hħ _ ψ

/-- `Φ(f)` is symmetric on `V_H`. -/
theorem inner_fieldH (f : OneParticle modeValue) (x y : EnergySpace hc hm hħ) :
    ⟪inclH hc hm hħ (fieldH hc hm hħ f x), inclH hc hm hħ y⟫_ℂ =
      ⟪inclH hc hm hħ x, inclH hc hm hħ (fieldH hc hm hħ f y)⟫_ℂ :=
  (isGeneratedOn_energy hc hm hħ).inner_extendOp hħ.ne' denseRange_diagonalInclusion
    (isPowerBoundedBy_field hc hm hħ f) (isPowerBoundedBy_field hc hm hħ f) (inner_field f) x y

/-- `Π(f)` is symmetric on `V_H`. -/
theorem inner_momentumH (f : OneParticle modeValue) (x y : EnergySpace hc hm hħ) :
    ⟪inclH hc hm hħ (momentumH hc hm hħ f x), inclH hc hm hħ y⟫_ℂ =
      ⟪inclH hc hm hħ x, inclH hc hm hħ (momentumH hc hm hħ f y)⟫_ℂ :=
  (isGeneratedOn_energy hc hm hħ).inner_extendOp hħ.ne' denseRange_diagonalInclusion
    (isPowerBoundedBy_momentum hc hm hħ f) (isPowerBoundedBy_momentum hc hm hħ f)
    (inner_momentum f) x y

/-- The one-particle state `ωⁱ eⱼ`. -/
def omegaMode (c m ħ : ℝ) (p : ℕ × (Fin 3 → ℕ)) : OneParticle modeValue :=
  toOneParticle (omegaPos c m ħ p.1 (hermitePi p.2))

/-- The labels of the defining observables of `V_H`. -/
inductive EnergyIndex : Type
  | field (p : ℕ × (Fin 3 → ℕ))
  | momentum (p : ℕ × (Fin 3 → ℕ))
  | one
  | energy

/-- The observables `Φ(ωⁱ eⱼ)`, `Π(ωⁱ eⱼ)`, `I` and `H` on `V`. -/
def energyObsV : EnergyIndex → Module.End ℂ (FockSpace modeValue)
  | .field p => field ħ (omegaMode c m ħ p)
  | .momentum p => momentum ħ (omegaMode c m ħ p)
  | .one => 1
  | .energy => fieldEnergy hc hm hħ

lemma isPowerBoundedBy_energyObsV (a : EnergyIndex) :
    IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) (energyObsV hc hm hħ a) := by
  cases a with
  | field p => exact isPowerBoundedBy_field hc hm hħ _
  | momentum p => exact isPowerBoundedBy_momentum hc hm hħ _
  | one => exact isPowerBoundedBy_one
  | energy => exact isPowerBoundedBy_self

/-- **The defining observables `Φ(ωⁱ eⱼ)`, `Π(ωⁱ eⱼ)`, `I` and `H` of `V_H`.** -/
def energyObs (a : EnergyIndex) : Module.End ℂ (EnergySpace hc hm hħ) :=
  extendH hc hm hħ (isPowerBoundedBy_energyObsV hc hm hħ a)

lemma energyObs_toEnergySpace (a : EnergyIndex) (ψ : FockSpace modeValue) :
    energyObs hc hm hħ a (toEnergySpace hc hm hħ ψ) =
      toEnergySpace hc hm hħ (energyObsV hc hm hħ a ψ) :=
  extendH_toEnergySpace hc hm hħ _ ψ

/-- The energy observable is the restriction of the self-adjoint operator `H`. -/
lemma energyObs_energy : energyObs hc hm hħ .energy = powerShift (energyOp hc hm hħ) :=
  LinearMap.ext fun x => congrFun ((isGeneratedOn_energy hc hm hħ).extendOp_self hħ.ne'
    denseRange_diagonalInclusion) x

lemma inner_energyObsV (a : EnergyIndex) (ψ φ : FockSpace modeValue) :
    ⟪incl modeValue (energyObsV hc hm hħ a ψ), incl modeValue φ⟫_ℂ =
      ⟪incl modeValue ψ, incl modeValue (energyObsV hc hm hħ a φ)⟫_ℂ := by
  cases a with
  | field p => exact inner_field _ ψ φ
  | momentum p => exact inner_momentum _ ψ φ
  | one => rfl
  | energy => exact inner_fieldEnergy hc hm hħ ψ φ

/-- There are countably many defining observables. -/
instance : Countable EnergyIndex := by
  let f : EnergyIndex → Option (Option ((ℕ × (Fin 3 → ℕ)) ⊕ (ℕ × (Fin 3 → ℕ))))
    | .field p => some (some (.inl p))
    | .momentum p => some (some (.inr p))
    | .one => some none
    | .energy => none
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

/-- **Proposition 12 (1): `V_H` is a quantum vector space**, and Fock space is its Hilbert
completion. -/
theorem isStateSpace_energy : IsStateSpace (inclH hc hm hħ) (energyObs hc hm hħ) := by
  have := UniformSpace.secondCountable_of_separable ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)
  exact ((isGeneratedOn_energy hc hm hħ).isStateSpace_extend hħ.ne' denseRange_diagonalInclusion
    (isPowerBoundedBy_energyObsV hc hm hħ) (inner_energyObsV hc hm hħ) (a₀ := .energy) rfl).1

/-- **Proposition 12 (1): the powers of `H` generate the topology of `V_H`**: it is the topology of
the convergence of `ψ`, `H ψ`, `H² ψ`, … in Fock space. -/
theorem topology_energyObs : topology (core (inclH hc hm hħ)) (energyObs hc hm hħ) =
    topology (core (inclH hc hm hħ)) fun _ : Unit => powerShift (energyOp hc hm hħ) := by
  have := UniformSpace.secondCountable_of_separable ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)
  exact ((isGeneratedOn_energy hc hm hħ).isStateSpace_extend hħ.ne' denseRange_diagonalInclusion
    (isPowerBoundedBy_energyObsV hc hm hħ) (inner_energyObsV hc hm hħ) (a₀ := .energy) rfl).2.trans
      topology_powerSpace.symm

/-! ### The Lie algebra -/

section Algebra

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private lemma swap_comm {a b d : Module.End ℂ W} {z w w' : ℂ}
    (h1 : a * b - b * a = z • (w • d)) (h2 : w' = -w) : b * a - a * b = z • (w' • d) := by
  rw [h2, neg_smul, smul_neg, ← h1, neg_sub]

private lemma one_comm (a : Module.End ℂ W) : a * 1 - 1 * a = 0 := by simp

private lemma one_comm' (a : Module.End ℂ W) : 1 * a - a * 1 = 0 := by simp

private lemma self_comm (a : Module.End ℂ W) : a * a - a * a = 0 := sub_self _

end Algebra

/-- The modes are real functions of the position. -/
lemma conj_hermitePi (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    conj (hermitePi α x) = hermitePi α x := by
  rw [hermitePi_apply, hermitePiFun, map_prod]
  exact Finset.prod_congr rfl fun _ _ => conj_ofReal _

/-- The number `⟨ωⁱ eⱼ, ωᵏ eₗ⟩`, which is real. -/
def omegaInner (c m ħ : ℝ) (p q : ℕ × (Fin 3 → ℕ)) : ℝ :=
  ∫ x, (omegaPos c m ħ p.1 (hermitePi p.2) x).re * (omegaPos c m ħ q.1 (hermitePi q.2) x).re

include hc hm hħ in
lemma inner_omegaMode (p q : ℕ × (Fin 3 → ℕ)) :
    ⟪diagonalInclusion modeValue (omegaMode c m ħ p),
      diagonalInclusion modeValue (omegaMode c m ħ q)⟫_ℂ = (omegaInner c m ħ p q : ℂ) := by
  rw [omegaMode, omegaMode, inner_toOneParticle,
    inner_of_real (conj_omegaPos hc hm hħ _ (conj_hermitePi _))
      (conj_omegaPos hc hm hħ _ (conj_hermitePi _))]
  rfl

include hc hm hħ in
/-- `ħω` maps `ωⁱ eⱼ` to `ħ ωⁱ⁺¹ eⱼ`. -/
lemma energyOne_omegaMode (p : ℕ × (Fin 3 → ℕ)) :
    energyOne c m ħ (omegaMode c m ħ p) = (ħ : ℂ) • omegaMode c m ħ (p.1 + 1, p.2) := by
  rw [omegaMode, energyOne_toOneParticle, omegaPos_omegaPos hc hm hħ, omegaMode]
  congr 4
  push_cast
  ring

/-- The structure constants of the Lie algebra of the defining observables of `V_H`:
`[Φ(ωⁱ eⱼ), Π(ωᵏ eₗ)] = iħ ⟨ωⁱ eⱼ, ωᵏ eₗ⟩ I`, `[Φ(ωⁱ eⱼ), H] = iħ Π(ωⁱ⁺¹ eⱼ)` and
`[Π(ωⁱ eⱼ), H] = -iħ Φ(ωⁱ⁺¹ eⱼ)`. -/
def energyConst (c m ħ : ℝ) : EnergyIndex → EnergyIndex → EnergyIndex →₀ ℂ
  | .field p, .momentum q => Finsupp.single .one (omegaInner c m ħ p q : ℂ)
  | .momentum p, .field q => Finsupp.single .one (-(omegaInner c m ħ q p : ℂ))
  | .field p, .energy => Finsupp.single (.momentum (p.1 + 1, p.2)) 1
  | .energy, .field p => Finsupp.single (.momentum (p.1 + 1, p.2)) (-1)
  | .momentum p, .energy => Finsupp.single (.field (p.1 + 1, p.2)) (-1)
  | .energy, .momentum p => Finsupp.single (.field (p.1 + 1, p.2)) 1
  | _, _ => 0

lemma energyObsV_comm (a b : EnergyIndex) :
    energyObsV hc hm hħ a * energyObsV hc hm hħ b - energyObsV hc hm hħ b * energyObsV hc hm hħ a =
      (I * ħ) • Finsupp.linearCombination ℂ (energyObsV hc hm hħ) (energyConst c m ħ a b) := by
  have h1 : ∀ p q, field ħ (omegaMode c m ħ p) * momentum ħ (omegaMode c m ħ q) -
      momentum ħ (omegaMode c m ħ q) * field ħ (omegaMode c m ħ p) =
        (I * ħ) • ((omegaInner c m ħ p q : ℂ) • (1 : Module.End ℂ (FockSpace modeValue))) :=
    fun p q => by rw [field_mul_momentum hħ.le, inner_omegaMode hc hm hħ, ofReal_re]
  have h2 : ∀ p q, field ħ (omegaMode c m ħ p) * field ħ (omegaMode c m ħ q) -
      field ħ (omegaMode c m ħ q) * field ħ (omegaMode c m ħ p) = 0 := fun p q => by
    rw [field_mul_field hħ.le, inner_omegaMode hc hm hħ, ofReal_im, ofReal_zero, zero_smul,
      smul_zero]
  have h3 : ∀ p q, momentum ħ (omegaMode c m ħ p) * momentum ħ (omegaMode c m ħ q) -
      momentum ħ (omegaMode c m ħ q) * momentum ħ (omegaMode c m ħ p) = 0 := fun p q => by
    rw [momentum_eq_field, momentum_eq_field, field_mul_field hħ.le, map_smul, map_smul,
      inner_smul_left, inner_smul_right, inner_omegaMode hc hm hħ]
    have h4 : (conj I * (I * (omegaInner c m ħ p q : ℂ))).im = 0 := by simp
    rw [h4, ofReal_zero, zero_smul, smul_zero]
  have h4 : ∀ p, field ħ (omegaMode c m ħ p) * fieldEnergy hc hm hħ -
      fieldEnergy hc hm hħ * field ħ (omegaMode c m ħ p) =
        (I * ħ) • ((1 : ℂ) • momentum ħ (omegaMode c m ħ (p.1 + 1, p.2))) := fun p => by
    rw [one_smul, fieldEnergy, field_mul_dGamma _ (inner_energyOne hc hm hħ),
      energyOne_omegaMode hc hm hħ, momentum_eq_field, smul_comm I, field_ofReal_smul,
      smul_smul, ← momentum_eq_field]
  have h5 : ∀ p, momentum ħ (omegaMode c m ħ p) * fieldEnergy hc hm hħ -
      fieldEnergy hc hm hħ * momentum ħ (omegaMode c m ħ p) =
        (I * ħ) • ((-1 : ℂ) • field ħ (omegaMode c m ħ (p.1 + 1, p.2))) := fun p => by
    rw [fieldEnergy, momentum_mul_dGamma _ (inner_energyOne hc hm hħ),
      energyOne_omegaMode hc hm hħ, field_ofReal_smul, smul_smul, smul_smul]
    congr 1
    ring
  have h0 : (I * ħ) • Finsupp.linearCombination ℂ (energyObsV hc hm hħ) 0 = 0 := by
    rw [map_zero, smul_zero]
  cases a with
  | field p =>
    cases b with
    | field q => exact (h2 p q).trans h0.symm
    | momentum q =>
      refine (h1 p q).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
    | one => exact (one_comm _).trans h0.symm
    | energy =>
      refine (h4 p).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
  | momentum p =>
    cases b with
    | field q =>
      refine (swap_comm (h1 q p) rfl).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
    | momentum q => exact (h3 p q).trans h0.symm
    | one => exact (one_comm _).trans h0.symm
    | energy =>
      refine (h5 p).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
  | one =>
    cases b with
    | field q => exact (one_comm' _).trans h0.symm
    | momentum q => exact (one_comm' _).trans h0.symm
    | one => exact (self_comm _).trans h0.symm
    | energy => exact (one_comm' _).trans h0.symm
  | energy =>
    cases b with
    | field q =>
      refine (swap_comm (h4 q) rfl).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
    | momentum q =>
      refine (swap_comm (h5 q) (neg_neg 1).symm).trans ?_
      rw [energyConst, Finsupp.linearCombination_single]
      rfl
    | one => exact (one_comm _).trans h0.symm
    | energy => exact (self_comm _).trans h0.symm

/-- **Proposition 12 (1): `V_H` is a quantum vector space in the sense of the brief** "Physical
vector spaces for quantum mechanics", with the countably many defining observables `Φ(ωⁱ eⱼ)`,
`Π(ωⁱ eⱼ)`, `I` and `H`. -/
theorem isQuantumVectorSpace_energy : IsQuantumVectorSpace (core (inclH hc hm hħ))
    (energyObs hc hm hħ) ħ (energyConst c m ħ) where
  isSymmetric := (isStateSpace_energy hc hm hħ).inner_obs
  completeSpace := (isStateSpace_energy hc hm hħ).completeSpace
  secondCountableTopology := (isStateSpace_energy hc hm hħ).secondCountableTopology
  comm a b := by
    have hcont : ∀ a, Continuous (energyObs hc hm hħ a) := fun a =>
      (extendH hc hm hħ (isPowerBoundedBy_energyObsV hc hm hħ a)).continuous
    refine LinearMap.ext fun x => congrFun ((isGeneratedOn_energy hc hm hħ).eq_of_powerMap hħ.ne'
      denseRange_diagonalInclusion (f := ⇑(energyObs hc hm hħ a * energyObs hc hm hħ b -
        energyObs hc hm hħ b * energyObs hc hm hħ a)) (g := ⇑((I * ħ) •
          Finsupp.linearCombination ℂ (energyObs hc hm hħ) (energyConst c m ħ a b))) ?_ ?_
            fun ψ => ?_) x
    · exact ((hcont a).comp (hcont b)).sub ((hcont b).comp (hcont a))
    · simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      have h1 : ∀ s : Finset EnergyIndex, Continuous fun x => (I * ħ) •
          (∑ i ∈ s, energyConst c m ħ a b i • energyObs hc hm hħ i) x := fun s => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        exact (continuous_finsetSum _ fun i _ => (hcont i).const_smul
          (energyConst c m ħ a b i)).const_smul (I * ħ)
      exact h1 _
    · change (energyObs hc hm hħ a * energyObs hc hm hħ b -
        energyObs hc hm hħ b * energyObs hc hm hħ a) (toEnergySpace hc hm hħ ψ) =
          ((I * ħ) • Finsupp.linearCombination ℂ (energyObs hc hm hħ) (energyConst c m ħ a b))
            (toEnergySpace hc hm hħ ψ)
      have h1 := congrArg (toEnergySpace hc hm hħ)
        (LinearMap.congr_fun (energyObsV_comm hc hm hħ a b) ψ)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub, map_smul,
        Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, map_sum,
        energyObs_toEnergySpace] at h1 ⊢
      exact h1

/-! ### Proposition 12 (2) -/

/-- **Proposition 12 (2): the changes of the inertial frame map `V_H` to `V_H`**, and
`‖Hᵏ Γ(u) ψ‖ ≤ e^{kη} ‖Hᵏ ψ‖` with the rapidity `η`. The time evolution is a special case,
by `fieldPoincare_time`. -/
theorem exists_poincare_energySpace (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (x : EnergySpace hc hm hħ) : ∃ y : EnergySpace hc hm hħ,
      inclH hc hm hħ y = fieldPoincare (mul_ne_zero hm hc.ne') hħ g (inclH hc hm hħ x) ∧
        ∀ k, ‖inclH hc hm hħ ((powerShift (energyOp hc hm hħ) ^ k) y)‖ ≤
          Real.exp (rapidity g.2) ^ k *
            ‖inclH hc hm hħ ((powerShift (energyOp hc hm hħ) ^ k) x)‖ := by
  simp only [powerInclusion_pow]
  exact (isGeneratedOn_energy hc hm hħ).exists_extend_unitary hħ.ne' denseRange_diagonalInclusion
    (fun ψ => (isControlledAction_fieldPoincare (mul_ne_zero hm hc.ne') hħ).exists_eq g ψ)
    (fun k ψ φ hφ => norm_fieldEnergy_pow_poincare_le hc hm hħ g k hφ) x

/-- The inverse of a change of the inertial frame. -/
lemma fieldPoincare_symm {μ : ℝ} (hμ : μ ≠ 0) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) : (fieldPoincare hμ hħ g).symm x =
      fieldPoincare hμ hħ (-(g.2⁻¹).1.1.mulVec g.1, g.2⁻¹) x := by
  rw [fieldPoincare, gammaEquiv_symm, fieldPoincare]
  congr 2
  exact LinearIsometryEquiv.ext fun y => onePoincare_symm hħ hμ g y

/-- **Proposition 12 (2): the changes of the inertial frame map `V_H` onto `V_H`.** -/
theorem exists_poincare_eq_energySpace (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (y : EnergySpace hc hm hħ) : ∃ x : EnergySpace hc hm hħ,
      fieldPoincare (mul_ne_zero hm hc.ne') hħ g (inclH hc hm hħ x) = inclH hc hm hħ y := by
  obtain ⟨x, hx, -⟩ := exists_poincare_energySpace hc hm hħ (-(g.2⁻¹).1.1.mulVec g.1, g.2⁻¹) y
  refine ⟨x, ?_⟩
  rw [hx, ← fieldPoincare_symm, LinearIsometryEquiv.apply_symm_apply]

/-- **Proposition 12 (2): the time evolution maps `V_H` to `V_H`**, and the energy is conserved:
`‖Hᵏ U(t) ψ‖ = ‖Hᵏ ψ‖`. -/
theorem exists_evolution_energySpace (t : ℝ) (x : EnergySpace hc hm hħ) :
    ∃ y : EnergySpace hc hm hħ, inclH hc hm hħ y = fieldEvolution hc hm hħ t (inclH hc hm hħ x) ∧
      ∀ k, ‖inclH hc hm hħ ((powerShift (energyOp hc hm hħ) ^ k) y)‖ =
        ‖inclH hc hm hħ ((powerShift (energyOp hc hm hħ) ^ k) x)‖ := by
  have hG := isGeneratedOn_energy hc hm hħ
  have hj := denseRange_diagonalInclusion (a := fockValue modeValue)
  set U := fieldEvolution hc hm hħ
  refine ⟨⟨fun k => U t (x.1 k), fun k => ?_⟩, rfl, fun k => ?_⟩
  · refine (hG.mem_graph_iff_hasDerivAt hħ.ne' hj).2 ?_
    have h1 := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hG.mem_graph_iff_hasDerivAt hħ.ne' hj).1 (x.2 k))
    refine (h1.congr_deriv (map_smul (U t) _ _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    change (U s * U t) (x.1 k) = (U t * U s) (x.1 k)
    rw [← U.map_add, ← U.map_add, add_comm]
  · rw [powerInclusion_pow, powerInclusion_pow]
    exact Unitary.norm_map ⟨U t, U.mem_unitary t⟩ _

/-! ### Proposition 12 (3) -/

/-- **Proposition 12 (3): the entropy condition fails for `V_H`**, so some ensembles over `V_H` have
infinite entropy. -/
theorem not_entropyCondition_energySpace :
    ¬ EntropyCondition (inclH hc hm hħ) (energyObs hc hm hħ) := by
  obtain ⟨g, -, hg⟩ := not_entropyCondition_energy hc hm hħ
  refine hg (fun a => ⟨energyObsV hc hm hħ a, ?_, fun w ψ hw => ?_⟩) fun s =>
    ⟨toEnergySpace hc hm hħ (creation (g s) (occ modeValue 0)), rfl⟩
  · cases a with
    | field p => exact .field _
    | momentum p => exact .momentum _
    | one => exact .one
    | energy => exact .sum
  · exact (isGeneratedOn_energy hc hm hħ).powerInclusion_extendOp hħ.ne'
      denseRange_diagonalInclusion (isPowerBoundedBy_energyObsV hc hm hħ a) hw

/-- **Proposition 12 (3): the count condition fails for `V_H`.** -/
theorem not_countCondition_energySpace :
    ¬ CountCondition (inclH hc hm hħ) (energyObs hc hm hħ) :=
  not_countCondition_of_inclusion (isStateSpace_energy hc hm hħ) (toEnergySpace hc hm hħ)
    fun _ => rfl

/-! ### Proposition 13 (3) -/

/-- **Proposition 13 (3): `V ⊂ V_H`, and the two spaces are different**, because all ensembles over
`V` have finite entropy. -/
theorem range_incl_lt : LinearMap.range (incl modeValue) < LinearMap.range (inclH hc hm hħ) := by
  refine lt_of_le_of_ne ?_ fun heq => not_entropyCondition_energySpace hc hm hħ ?_
  · rintro _ ⟨ψ, rfl⟩
    exact ⟨toEnergySpace hc hm hħ ψ, rfl⟩
  -- if they were equal, the entropy condition would hold for `V_H`
  have h1 : ∀ x : EnergySpace hc hm hħ, ∃ ψ, incl modeValue ψ = inclH hc hm hħ x := fun x => by
    have h2 : inclH hc hm hħ x ∈ LinearMap.range (incl modeValue) := heq ▸ ⟨x, rfl⟩
    exact h2
  choose S hS using h1
  let S' : EnergySpace hc hm hħ →ₗ[ℂ] FockSpace modeValue :=
    { toFun := S
      map_add' := fun x y => diagonalInclusion_injective (by simp only [hS, map_add])
      map_smul' := fun z x => diagonalInclusion_injective (by
        simp only [hS, map_smul, RingHom.id_apply]) }
  obtain ⟨A, hA, hne⟩ := entropyCondition_modeValue (ħ := ħ)
  obtain ⟨C, hC, hle⟩ := (isStateSpace_fock (h := modeValue) (ħ := ħ)).exists_norm_le_of_intertwine
    (isStateSpace_energy hc hm hħ) (.id ℂ _) (S := S') hS hA
  refine ⟨C, hC, ne_top_of_le_ne_top hne (iSup_le fun n => iSup_le fun v => iSup_le fun hv => ?_)⟩
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_le_gibbsSum (j := incl modeValue)
    (incl modeValue ∘ₗ A) 1 Finset.univ (v := fun i => S' (v i)) ?_)
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [one_mul, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle (v i)) 2
  · have h2 : (fun i => incl modeValue (S' (v i))) = fun i => inclH hc hm hħ (v i) :=
      funext fun i => hS (v i)
    rw [h2]
    exact hv

/-- The energy `H` on Wightman's domain. -/
def energyW : Module.End ℂ (wightmanDomain modeValue) :=
  (fieldEnergy hc hm hħ).restrict fun _ hψ => dGamma_mem_wightmanDomain _ hψ

/-- The time evolution acts on Wightman's domain, and `H` generates it there. -/
lemma isGeneratedOn_wightmanDomain :
    IsGeneratedOn (V := wightmanDomain modeValue) ħ
      (incl modeValue ∘ₗ (wightmanDomain modeValue).subtype)
      (energyW hc hm hħ) (fieldEvolution hc hm hħ) where
  exists_eq t ψ := by
    obtain ⟨φ, hφ, h1⟩ := exists_gamma_mem_wightmanDomain (h' := modeValue)
      (u := (groupEquiv (oneEvolution hc hm hħ) t).toLinearIsometry)
      ((isControlledAction_oneEvolution hc hm hħ).exists_eq t) ψ.2
    exact ⟨⟨φ, hφ⟩, h1⟩
  hasDerivAt_zero ψ := (isGeneratedOn_energy hc hm hħ).hasDerivAt_zero ψ.1

lemma coe_energyW_pow (k : ℕ) (φ : wightmanDomain modeValue) :
    ((energyW hc hm hħ ^ k) φ).1 = (fieldEnergy hc hm hħ ^ k) φ.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

/-- The products of one-particle states span a dense subspace of Fock space. -/
lemma denseRange_wightmanDomain :
    DenseRange (incl modeValue ∘ₗ (wightmanDomain modeValue).subtype) := by
  refine (denseRange_prodComb modeValue).mono ?_
  rintro _ ⟨y, rfl⟩
  rw [prodComb, Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨∑ l ∈ y.support, y l • ⟨prodState modeValue l, prodState_mem_wightmanDomain l⟩, ?_⟩
  simp only [map_sum, map_smul]
  rfl

/-- **Proposition 13 (3): Wightman's domain is dense in `V_H`**, in the topology of the powers of
`H`: for every `ψ ∈ V_H`, `K` and `ε > 0` there is a `φ ∈ 𝓕_W` with `‖Hᵏ ψ - Hᵏ φ‖ < ε` for all
`k ≤ K`. The proof uses only that `𝓕_W` is dense in Fock space, and that the time evolution maps it
to itself. -/
theorem exists_wightmanDomain_norm_lt (x : EnergySpace hc hm hħ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ wightmanDomain modeValue, ∀ k ≤ K, ‖inclH hc hm hħ
      ((powerShift (energyOp hc hm hħ) ^ k) (x - toEnergySpace hc hm hħ φ))‖ < ε := by
  have hW := isGeneratedOn_wightmanDomain hc hm hħ
  -- the closure of `H` on Wightman's domain is the self-adjoint operator `H`
  obtain ⟨φ, hφ⟩ := hW.exists_norm_pow_sub_lt hħ.ne' denseRange_wightmanDomain
    ⟨x.1, fun k => (hW.mem_graph_iff_hasDerivAt hħ.ne' denseRange_wightmanDomain).2
      (((isGeneratedOn_energy hc hm hħ).mem_graph_iff_hasDerivAt hħ.ne'
        denseRange_diagonalInclusion).1 (x.2 k))⟩ K hε
  refine ⟨φ.1, φ.2, fun k hk => ?_⟩
  have h1 := hφ k hk
  rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_energyW_pow] at h1
  rw [powerInclusion_pow]
  exact h1

end QuantumEnsembles.FreeField
