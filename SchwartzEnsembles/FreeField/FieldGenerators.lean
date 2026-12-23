/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.PhaseSpaceEntropy
public import SchwartzEnsembles.FreeField.PoincareGenerators

/-!
# Momentum, angular momentum and the generators of the boosts of the field

Theorem 8 (3) of the note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`), for a mass `m > 0`. The observables of the field are the sums
over the particles

* `P = dΓ(p)`, the momentum;
* `J = dΓ(x × p)`, the angular momentum;
* `K = dΓ((E x + x E)/(2c²))`, the total energy, divided by `c²`, times the center of energy.

**Theorem.** They map `V` to `V` and `V_G` to `V_G`, are continuous and symmetric there, and their
combinations `P·a`, `J·θ`, `K·n` have self-adjoint closures. They generate the changes of the
inertial frame:

* `e^{P·a/(iħ)}` is the displacement by `a`;
* `e^{J·θ/(iħ)}` is the rotation about `θ` by the angle `|θ|`;
* `e^{-η c K·n/(iħ)}` is the boost in the direction `n` with the rapidity `η`.

On `V` and on `V_G`, `[Kᵢ, H] = iħ Pᵢ`.

The rotations and boosts are the Lorentz transformations `exp A` of `LorentzExponential`, which has
the formulas for them. More generally, `isGeneratedOn_fieldPoincareGroup` gives the generator of any
one-parameter subgroup of the Poincaré group, and `hasDerivAt_fieldPoincareGroup` says that the
equation `iħ d/ds ψ(s) = b ψ(s)` holds in the topology of `V`.

## Main definitions

* `sumOver hħ b hb`, `sumOverG hħ b hb`: the sum over the particles of an operator `b` on the
  functions of the momentum, on `V` and on `V_G`;
* `fieldMomentum`, `fieldAngularMomentum`, `fieldBoost`: `P`, `J`, `K` on `V`. The names on `V_G`
  end with `G`;
* `fieldPoincareGroup`: the unitary group of a one-parameter subgroup of the Poincaré group.

## Main results

* `isGeneratedOn_fieldMomentum`, `isGeneratedOn_fieldAngularMomentum`, `isGeneratedOn_fieldBoost`:
  the three groups;
* `isSelfAdjoint_fieldMomentum`, `isSelfAdjoint_fieldAngularMomentum`, `isSelfAdjoint_fieldBoost`:
  the observables are generators;
* `continuous_sumOver`, `inner_sumOver`: they are continuous and symmetric;
* `fieldBoost_mul_fieldEnergy`: `[Kᵢ, H] = iħ Pᵢ`;
* the same for `V_G`.
-/

open Complex Filter Topology SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-! ### The commutator of two sums over the particles -/

section Commutator

universe u

variable {ι : Type u} [Countable ι] {h : ι → ℝ}

/-- **`[dΓ(b), dΓ(b')] = dΓ([b, b'])`.** -/
theorem dGamma_mul_dGamma [IsBoundedBelow h] [IsPowerSummable h]
    {b b' b'' : Module.End ℂ (OneParticle h)} (hb : IsBoundedOneBody b) (hb' : IsBoundedOneBody b')
    (hb'' : IsBoundedOneBody b'') (hbb' : b * b' - b' * b = b'') :
    dGamma b hb * dGamma b' hb' - dGamma b' hb' * dGamma b hb = dGamma b'' hb'' := by
  let := fockTopology h
  have hp : WithSeminorms (seminormFamily (core (incl h)) fun _ : Unit => fockOp h) :=
    withSeminorms _ _
  have := hp.isTopologicalAddGroup
  refine end_eq_of_prodState (((continuous_dGamma hb).comp (continuous_dGamma hb')).sub
    ((continuous_dGamma hb').comp (continuous_dGamma hb))) (continuous_dGamma hb'') fun l => ?_
  induction l with
  | nil =>
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, prodState, dGamma_vacuum, map_zero, sub_zero]
  | cons f l ih =>
    have h1 := fun f ψ => LinearMap.congr_fun (dGamma_mul_creation hb f) ψ
    have h2 := fun f ψ => LinearMap.congr_fun (dGamma_mul_creation hb' f) ψ
    have h3 := fun f ψ => LinearMap.congr_fun (dGamma_mul_creation hb'' f) ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1 h2 h3 ih ⊢
    have h4 : creation (b (b' f)) (prodState h l) =
        creation (b'' f) (prodState h l) + creation (b' (b f)) (prodState h l) := by
      have h5 : b (b' f) = b'' f + b' (b f) := by
        rw [← hbb']
        exact (sub_add_cancel _ _).symm
      rw [h5]
      ext n
      simp only [coeff_creation_eq, coeff_add, add_mul, Finset.sum_add_distrib]
    rw [sub_eq_iff_eq_add] at ih
    rw [prodState, eq_add_of_sub_eq (h2 f _), eq_add_of_sub_eq (h1 f _), map_add, map_add,
      eq_add_of_sub_eq (h1 (b' f) _), eq_add_of_sub_eq (h1 f _), eq_add_of_sub_eq (h2 (b f) _),
      eq_add_of_sub_eq (h2 f _), eq_add_of_sub_eq (h3 f _), ih, map_add, h4]
    abel

/-- `[dΓ(b), dΓ(b')] = dΓ([b, b'])` on `V_G`. -/
theorem dGammaG_mul_dGammaG [IsBoundedBelowOne h] [IsPowerSummable h]
    {b b' b'' : Module.End ℂ (OneParticle h)} (hb : IsBoundedOneBody b) (hb' : IsBoundedOneBody b')
    (hb'' : IsBoundedOneBody b'') (hbb' : b * b' - b' * b = b'') :
    dGammaG b hb * dGammaG b' hb' - dGammaG b' hb' * dGammaG b hb = dGammaG b'' hb'' := by
  refine LinearMap.ext fun ψ => diagonalMap_injective isPowerBounded_fockValue ?_
  have h1 := LinearMap.congr_fun (dGamma_mul_dGamma hb hb' hb'' hbb') (toFock h ψ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, toFock_dGammaG] at h1 ⊢
  exact h1

end Commutator

variable {c m μ ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### Sums over the particles of operators on the functions of the momentum -/

/-- An operator on the functions of the momentum, as an operator on the amplitudes in the modes. -/
def inModes (hħ : 0 < ħ) (b : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (OneParticle modeValue) :=
  (fromModes hħ).symm.toLinearMap ∘ₗ b ∘ₗ (fromModes hħ).toLinearMap

lemma fromModes_inModes (hħ : 0 < ħ) (b : Module.End ℂ 𝓢₃) (f : OneParticle modeValue) :
    fromModes hħ (inModes hħ b f) = b (fromModes hħ f) :=
  (fromModes hħ).apply_symm_apply _

lemma IsSymmetricOnS.inner_inModes (hħ : 0 < ħ) {b : Module.End ℂ 𝓢₃} (hb : IsSymmetricOnS b)
    (f g : OneParticle modeValue) :
    ⟪diagonalInclusion modeValue (inModes hħ b f), diagonalInclusion modeValue g⟫_ℂ =
      ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue (inModes hħ b g)⟫_ℂ := by
  rw [← (modesIsometry hħ).inner_map_map, ← (modesIsometry hħ).inner_map_map,
    ← schwartzInclusion_fromModes, ← schwartzInclusion_fromModes, ← schwartzInclusion_fromModes,
    ← schwartzInclusion_fromModes, fromModes_inModes, fromModes_inModes]
  exact hb _ _

lemma IsSymmetricOnS.isBoundedOneBody_inModes (hħ : 0 < ħ) {b : Module.End ℂ 𝓢₃}
    (hb : IsSymmetricOnS b) : IsBoundedOneBody (inModes hħ b) :=
  isBoundedOneBody_of_inner (hb.inner_inModes hħ)

/-- **The sum of `b` over the particles**, on `V`, for a symmetric operator `b` on the functions of
the momentum. -/
def sumOver (hħ : 0 < ħ) (b : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hb : IsSymmetricOnS b) : Module.End ℂ (FockSpace modeValue) :=
  dGamma (inModes hħ b) (hb.isBoundedOneBody_inModes hħ)

/-- **The sum of `b` over the particles**, on the white noise space `V_G`. -/
def sumOverG (hħ : 0 < ħ) (b : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hb : IsSymmetricOnS b) : Module.End ℂ (WhiteNoiseSpace modeValue) :=
  dGammaG (inModes hħ b) (hb.isBoundedOneBody_inModes hħ)

section SumOver

variable {b b' : Module.End ℂ 𝓢₃}

/-- `dΓ(b)` is continuous on `V`. -/
theorem continuous_sumOver (hħ : 0 < ħ) (hb : IsSymmetricOnS b) :
    letI := fockTopology modeValue; Continuous (sumOver hħ b hb) := continuous_dGamma _

/-- `dΓ(b)` is continuous on `V_G`. -/
theorem continuous_sumOverG (hħ : 0 < ħ) (hb : IsSymmetricOnS b) :
    letI := whiteNoiseTopology modeValue; Continuous (sumOverG hħ b hb) := continuous_dGammaG _

/-- `dΓ(b)` is symmetric on `V`. -/
theorem inner_sumOver (hħ : 0 < ħ) (hb : IsSymmetricOnS b) (ψ φ : FockSpace modeValue) :
    ⟪incl modeValue (sumOver hħ b hb ψ), incl modeValue φ⟫_ℂ =
      ⟪incl modeValue ψ, incl modeValue (sumOver hħ b hb φ)⟫_ℂ :=
  inner_dGamma _ _ (hb.inner_inModes hħ) ψ φ

/-- `dΓ(b)` is symmetric on `V_G`. -/
theorem inner_sumOverG (hħ : 0 < ħ) (hb : IsSymmetricOnS b) (ψ φ : WhiteNoiseSpace modeValue) :
    ⟪inclG modeValue (sumOverG hħ b hb ψ), inclG modeValue φ⟫_ℂ =
      ⟪inclG modeValue ψ, inclG modeValue (sumOverG hħ b hb φ)⟫_ℂ :=
  inner_dGammaG _ _ (hb.inner_inModes hħ) ψ φ

lemma toFock_sumOverG (hħ : 0 < ħ) (hb : IsSymmetricOnS b) (ψ : WhiteNoiseSpace modeValue) :
    toFock modeValue (sumOverG hħ b hb ψ) = sumOver hħ b hb (toFock modeValue ψ) :=
  toFock_dGammaG _ ψ

lemma IsSymmetricOnS.smul_add_smul (hb : IsSymmetricOnS b) (hb' : IsSymmetricOnS b') (s t : ℝ) :
    IsSymmetricOnS ((s : ℂ) • b + (t : ℂ) • b') := fun f g => by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, hb f g, hb' f g]

lemma sumOver_smul_add_smul (hħ : 0 < ħ) (hb : IsSymmetricOnS b) (hb' : IsSymmetricOnS b')
    {b'' : Module.End ℂ 𝓢₃} (hb'' : IsSymmetricOnS b'') {s t : ℝ}
    (h : b'' = (s : ℂ) • b + (t : ℂ) • b') :
    sumOver hħ b'' hb'' = (s : ℂ) • sumOver hħ b hb + (t : ℂ) • sumOver hħ b' hb' := by
  refine dGamma_smul_add_smul _ _ _ (LinearMap.ext fun f => (fromModes hħ).injective ?_)
  simp only [h, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, fromModes_inModes]

/-- `dΓ` of a linear combination of three operators. -/
lemma sumOver_sum (hħ : 0 < ħ) {b : Fin 3 → Module.End ℂ 𝓢₃} (hb : ∀ i, IsSymmetricOnS (b i))
    (r : Fin 3 → ℝ) (h : IsSymmetricOnS (∑ i, (r i : ℂ) • b i)) :
    sumOver hħ _ h = ∑ i, (r i : ℂ) • sumOver hħ (b i) (hb i) := by
  have h1 := (hb 0).smul_add_smul (hb 1) (r 0) (r 1)
  have h2 : ∑ i, (r i : ℂ) • b i =
      ((1 : ℝ) : ℂ) • ((r 0 : ℂ) • b 0 + (r 1 : ℂ) • b 1) + (r 2 : ℂ) • b 2 := by
    rw [Fin.sum_univ_three, ofReal_one, one_smul]
  rw [sumOver_smul_add_smul hħ h1 (hb 2) h h2, sumOver_smul_add_smul hħ (hb 0) (hb 1) h1 rfl,
    ofReal_one, one_smul, Fin.sum_univ_three]

lemma sumOverG_sum (hħ : 0 < ħ) {b : Fin 3 → Module.End ℂ 𝓢₃} (hb : ∀ i, IsSymmetricOnS (b i))
    (r : Fin 3 → ℝ) (h : IsSymmetricOnS (∑ i, (r i : ℂ) • b i)) :
    sumOverG hħ _ h = ∑ i, (r i : ℂ) • sumOverG hħ (b i) (hb i) := by
  refine LinearMap.ext fun ψ => diagonalMap_injective isPowerBounded_fockValue ?_
  change toFock modeValue _ = toFock modeValue _
  rw [toFock_sumOverG, sumOver_sum hħ hb r h]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, toFock_sumOverG]

end SumOver

/-! ### The generators of the one-parameter subgroups of the Poincaré group -/

section PoincareGroup

variable {γ : ℝ → (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3} {α : Fin 1 ⊕ Fin 3 → ℝ}
  {A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}

/-- The generators are symmetric. -/
lemma isSymmetricOnS_poincareGenerator (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) :
    IsSymmetricOnS (poincareGenerator μ ħ α A) :=
  (isGeneratedOn_poincareGroup hμ hħ.ne' h).inner_apply hħ.ne'

/-- **The unitary group `s ↦ Γ(U(γ(s)))` of the field**, for a one-parameter subgroup `γ` of the
Poincaré group. -/
def fieldPoincareGroup (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) :
    StronglyContinuousUnitaryGroup ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) :=
  gammaGroup (conjGroup (modesIsometry hħ) (poincareGroup hμ hħ.ne' h))

lemma groupEquiv_fieldPoincareGroup (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) :
    groupEquiv (fieldPoincareGroup hμ hħ h) = fun s => fieldPoincare hμ hħ (γ s) := by
  rw [fieldPoincareGroup, groupEquiv_gammaGroup, groupEquiv_conjGroup, groupEquiv_poincareGroup]
  rfl

/-- The group consists of the Poincaré transformations of the field. -/
theorem fieldPoincareGroup_apply (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) (s : ℝ)
    (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    fieldPoincareGroup hμ hħ h s x = fieldPoincare hμ hħ (γ s) x :=
  LinearIsometryEquiv.congr_fun (congrFun (groupEquiv_fieldPoincareGroup hμ hħ h) s) x

/-- **Theorem 8 (3): the generator of any one-parameter subgroup of the Poincaré group** on `V` is
the sum over the particles of the generator for one particle. -/
theorem isGeneratedOn_fieldPoincareGroup (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) :
    IsGeneratedOn ħ (incl modeValue) (sumOver hħ (poincareGenerator μ ħ α A)
      (isSymmetricOnS_poincareGenerator hμ hħ h)) (fieldPoincareGroup hμ hħ h) :=
  isGeneratedOn_gamma _ ((isGeneratedOn_poincareGroup hμ hħ.ne' h).transport _
    (schwartzInclusion_fromModes hħ))

/-- **Theorem 8 (3): the generator of any one-parameter subgroup of the Poincaré group** on
`V_G`. -/
theorem isGeneratedOn_fieldPoincareGroupG (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A) :
    IsGeneratedOn ħ (inclG modeValue) (sumOverG hħ (poincareGenerator μ ħ α A)
      (isSymmetricOnS_poincareGenerator hμ hħ h)) (fieldPoincareGroup hμ hħ h) :=
  isGeneratedOn_gammaG _ ((isGeneratedOn_poincareGroup hμ hħ.ne' h).transport _
    (schwartzInclusion_fromModes hħ))

/-- **The derivative in the topology of `V`**: let `b` generate the transformations `Γ(U(γ(s)))`,
and `ψ(s) = Γ(U(γ(s))) ψ`. Then `d/ds D ψ(s) = D b ψ(s) / (iħ)` for every polynomial `D` of the
defining observables. -/
theorem hasDerivAt_fieldPoincareGroup (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A)
    {b : Module.End ℂ (FockSpace modeValue)}
    (hb : IsGeneratedOn ħ (incl modeValue) b (fieldPoincareGroup hμ hħ h))
    {ψ : FockSpace modeValue} {w : ℝ → FockSpace modeValue}
    (hw : ∀ s, incl modeValue (w s) = fieldPoincare hμ hħ (γ s) (incl modeValue ψ)) (s : ℝ)
    {D : Module.End ℂ (FockSpace modeValue)} (hD : D ∈ algebra (fieldObs modeValue ħ)) :
    HasDerivAt (fun s => incl modeValue (D (w s)))
      ((I * ħ)⁻¹ • incl modeValue (D (b (w s)))) s :=
  hb.hasDerivAt_orbit hħ.ne' (groupEquiv_fieldPoincareGroup hμ hħ h ▸
    (isControlledAction_fieldPoincare hμ hħ).comp h.continuous) isStateSpace_fock
      (fun s => (hw s).trans (fieldPoincareGroup_apply hμ hħ h s _).symm) s hD

/-- **The derivative in the topology of `V_G`.** -/
theorem hasDerivAt_fieldPoincareGroupG (hμ : μ ≠ 0) (hħ : 0 < ħ) (h : IsPoincareGroup γ α A)
    {b : Module.End ℂ (WhiteNoiseSpace modeValue)}
    (hb : IsGeneratedOn ħ (inclG modeValue) b (fieldPoincareGroup hμ hħ h))
    {ψ : WhiteNoiseSpace modeValue} {w : ℝ → WhiteNoiseSpace modeValue}
    (hw : ∀ s, inclG modeValue (w s) = fieldPoincare hμ hħ (γ s) (inclG modeValue ψ)) (s : ℝ)
    {D : Module.End ℂ (WhiteNoiseSpace modeValue)} (hD : D ∈ algebra (prodObs modeValue ħ)) :
    HasDerivAt (fun s => inclG modeValue (D (w s)))
      ((I * ħ)⁻¹ • inclG modeValue (D (b (w s)))) s :=
  hb.hasDerivAt_orbit hħ.ne' (groupEquiv_fieldPoincareGroup hμ hħ h ▸
    (isControlledAction_fieldPoincareG hμ hħ).comp h.continuous) isStateSpace_whiteNoise
      (fun s => (hw s).trans (fieldPoincareGroup_apply hμ hħ h s _).symm) s hD

end PoincareGroup

/-! ### Momentum, angular momentum and the generator of the boosts -/

/-- `-(1/c) n` is the direction for which the boosts are generated by `n·K`. -/
lemma poincareGenerator_boost' (hc : 0 < c) (hm : m ≠ 0) (n : Fin 3 → ℝ) :
    poincareGenerator (m * c) ħ 0 (boostGenerator fun i => -(n i / c)).1 =
      ∑ i, (n i : ℂ) • boostOp c m ħ i := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  rw [poincareGenerator_boost hc hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  field_simp

lemma isSymmetricOnS_posOpN (i : Fin 3) : IsSymmetricOnS (posOpN 3 i) :=
  (isStateSpace_schwartz 3 one_ne_zero).inner_obs (.pos i)

lemma sum_single_smul (b : Fin 3 → Module.End ℂ 𝓢₃) (i : Fin 3) :
    ∑ k, ((Pi.single i 1 : Fin 3 → ℝ) k : ℂ) • b k = b i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- The angular momentum of one particle is symmetric. -/
lemma isSymmetricOnS_angularMomentumOp (hħ : 0 < ħ) (i : Fin 3) :
    IsSymmetricOnS (angularMomentumOp ħ i) := by
  have h1 := isSymmetricOnS_poincareGenerator (μ := 1) one_ne_zero hħ
    (isPoincareGroup_lorentzExp (rotationGenerator (Pi.single i 1)))
  rwa [poincareGenerator_rotation one_ne_zero, sum_single_smul] at h1

/-- The generator of the boosts of one particle is symmetric. -/
lemma isSymmetricOnS_boostOp (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    IsSymmetricOnS (boostOp c m ħ i) := by
  have h1 := isSymmetricOnS_poincareGenerator (mul_ne_zero hm hc.ne') hħ
    (isPoincareGroup_lorentzExp (boostGenerator fun k => -((Pi.single i 1 : Fin 3 → ℝ) k / c)))
  rwa [poincareGenerator_boost' hc hm, sum_single_smul] at h1

/-- **The momentum `P = dΓ(p)` of the field**, on `V`. -/
def fieldMomentum (hħ : 0 < ħ) (i : Fin 3) : Module.End ℂ (FockSpace modeValue) :=
  sumOver hħ (posOpN 3 i) (isSymmetricOnS_posOpN i)

/-- **The angular momentum `J = dΓ(x × p)` of the field**, on `V`. -/
def fieldAngularMomentum (hħ : 0 < ħ) (i : Fin 3) : Module.End ℂ (FockSpace modeValue) :=
  sumOver hħ (angularMomentumOp ħ i) (isSymmetricOnS_angularMomentumOp hħ i)

/-- **The generator of the boosts `K = dΓ((E x + x E)/(2c²))` of the field**, on `V`. -/
def fieldBoost (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    Module.End ℂ (FockSpace modeValue) :=
  sumOver hħ (boostOp c m ħ i) (isSymmetricOnS_boostOp hc hm hħ i)

/-- The momentum `P = dΓ(p)` of the field, on `V_G`. -/
def fieldMomentumG (hħ : 0 < ħ) (i : Fin 3) : Module.End ℂ (WhiteNoiseSpace modeValue) :=
  sumOverG hħ (posOpN 3 i) (isSymmetricOnS_posOpN i)

/-- The angular momentum `J = dΓ(x × p)` of the field, on `V_G`. -/
def fieldAngularMomentumG (hħ : 0 < ħ) (i : Fin 3) : Module.End ℂ (WhiteNoiseSpace modeValue) :=
  sumOverG hħ (angularMomentumOp ħ i) (isSymmetricOnS_angularMomentumOp hħ i)

/-- The generator of the boosts `K = dΓ((E x + x E)/(2c²))` of the field, on `V_G`. -/
def fieldBoostG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    Module.End ℂ (WhiteNoiseSpace modeValue) :=
  sumOverG hħ (boostOp c m ħ i) (isSymmetricOnS_boostOp hc hm hħ i)

/-- From the generator of a subgroup to a combination of three observables of the field. -/
private lemma isGeneratedOn_sum (hμ : μ ≠ 0) (hħ : 0 < ħ)
    {γ : ℝ → (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3} {α : Fin 1 ⊕ Fin 3 → ℝ}
    {A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ} (h : IsPoincareGroup γ α A)
    {b : Fin 3 → Module.End ℂ 𝓢₃} (hb : ∀ i, IsSymmetricOnS (b i)) {r : Fin 3 → ℝ}
    (hr : poincareGenerator μ ħ α A = ∑ i, (r i : ℂ) • b i) :
    IsGeneratedOn ħ (incl modeValue) (∑ i, (r i : ℂ) • sumOver hħ (b i) (hb i))
        (fieldPoincareGroup hμ hħ h) ∧
      IsGeneratedOn ħ (inclG modeValue) (∑ i, (r i : ℂ) • sumOverG hħ (b i) (hb i))
        (fieldPoincareGroup hμ hħ h) := by
  have h0 := isSymmetricOnS_poincareGenerator hμ hħ h
  have h1 := isGeneratedOn_fieldPoincareGroup hμ hħ h
  have h2 := isGeneratedOn_fieldPoincareGroupG hμ hħ h
  simp only [hr] at h1 h2
  rw [hr] at h0
  exact ⟨sumOver_sum hħ hb r h0 ▸ h1, sumOverG_sum hħ hb r h0 ▸ h2⟩

/-- **Theorem 8 (3): `e^{s P·a/(iħ)}` is the displacement by `s a`**, on `V`. -/
theorem isGeneratedOn_fieldMomentum (hμ : μ ≠ 0) (hħ : 0 < ħ) (a : Fin 3 → ℝ) :
    IsGeneratedOn ħ (incl modeValue) (∑ i, (a i : ℂ) • fieldMomentum hħ i)
      (fieldPoincareGroup hμ hħ (isPoincareGroup_translation (Sum.elim 0 a))) :=
  (isGeneratedOn_sum hμ hħ _ isSymmetricOnS_posOpN (poincareGenerator_translation hμ a)).1

/-- **Theorem 8 (3): `e^{s P·a/(iħ)}` is the displacement by `s a`**, on `V_G`. -/
theorem isGeneratedOn_fieldMomentumG (hμ : μ ≠ 0) (hħ : 0 < ħ) (a : Fin 3 → ℝ) :
    IsGeneratedOn ħ (inclG modeValue) (∑ i, (a i : ℂ) • fieldMomentumG hħ i)
      (fieldPoincareGroup hμ hħ (isPoincareGroup_translation (Sum.elim 0 a))) :=
  (isGeneratedOn_sum hμ hħ _ isSymmetricOnS_posOpN (poincareGenerator_translation hμ a)).2

/-- **Theorem 8 (3): `e^{s J·θ/(iħ)}` is the rotation about `θ` by the angle `s|θ|`**, on `V`. For a
unit vector `θ` see `Relativity.lorentzExp_rotationGenerator_mulVec`. -/
theorem isGeneratedOn_fieldAngularMomentum (hμ : μ ≠ 0) (hħ : 0 < ħ) (θ : Fin 3 → ℝ) :
    IsGeneratedOn ħ (incl modeValue) (∑ i, (θ i : ℂ) • fieldAngularMomentum hħ i)
      (fieldPoincareGroup hμ hħ (isPoincareGroup_lorentzExp (rotationGenerator θ))) :=
  (isGeneratedOn_sum hμ hħ _ (isSymmetricOnS_angularMomentumOp hħ)
    (poincareGenerator_rotation hμ θ)).1

/-- **Theorem 8 (3): `e^{s J·θ/(iħ)}` is the rotation about `θ` by the angle `s|θ|`**, on `V_G`. -/
theorem isGeneratedOn_fieldAngularMomentumG (hμ : μ ≠ 0) (hħ : 0 < ħ) (θ : Fin 3 → ℝ) :
    IsGeneratedOn ħ (inclG modeValue) (∑ i, (θ i : ℂ) • fieldAngularMomentumG hħ i)
      (fieldPoincareGroup hμ hħ (isPoincareGroup_lorentzExp (rotationGenerator θ))) :=
  (isGeneratedOn_sum hμ hħ _ (isSymmetricOnS_angularMomentumOp hħ)
    (poincareGenerator_rotation hμ θ)).2

private lemma poincareGenerator_boost'' (hc : 0 < c) (hm : m ≠ 0) (n : Fin 3 → ℝ) :
    poincareGenerator (m * c) ħ 0 (boostGenerator n).1 =
      ∑ i, ((-(c * n i) : ℝ) : ℂ) • boostOp c m ħ i := by
  rw [poincareGenerator_boost hc hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- **Theorem 8 (3): `e^{-η c K·n/(iħ)}` is the boost in the direction `n` with the rapidity `η`**,
on `V`, for a unit vector `n`; see `Relativity.lorentzExp_boostGenerator_mulVec`. -/
theorem isGeneratedOn_fieldBoost (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (n : Fin 3 → ℝ) :
    IsGeneratedOn ħ (incl modeValue) (-(c : ℂ) • ∑ i, (n i : ℂ) • fieldBoost hc hm hħ i)
      (fieldPoincareGroup (mul_ne_zero hm hc.ne') hħ
        (isPoincareGroup_lorentzExp (boostGenerator n))) := by
  have h1 := (isGeneratedOn_sum (mul_ne_zero hm hc.ne') hħ
    (isPoincareGroup_lorentzExp (boostGenerator n)) (isSymmetricOnS_boostOp hc hm hħ)
      (poincareGenerator_boost'' hc hm n)).1
  have h2 : -(c : ℂ) • ∑ i, (n i : ℂ) • fieldBoost hc hm hħ i =
      ∑ i, ((-(c * n i) : ℝ) : ℂ) • fieldBoost hc hm hħ i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; push_cast; rw [neg_mul]
  rw [h2]
  exact h1

/-- **Theorem 8 (3): `e^{-η c K·n/(iħ)}` is the boost in the direction `n` with the rapidity `η`**,
on `V_G`. -/
theorem isGeneratedOn_fieldBoostG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (n : Fin 3 → ℝ) :
    IsGeneratedOn ħ (inclG modeValue) (-(c : ℂ) • ∑ i, (n i : ℂ) • fieldBoostG hc hm hħ i)
      (fieldPoincareGroup (mul_ne_zero hm hc.ne') hħ
        (isPoincareGroup_lorentzExp (boostGenerator n))) := by
  have h1 := (isGeneratedOn_sum (mul_ne_zero hm hc.ne') hħ
    (isPoincareGroup_lorentzExp (boostGenerator n)) (isSymmetricOnS_boostOp hc hm hħ)
      (poincareGenerator_boost'' hc hm n)).2
  have h2 : -(c : ℂ) • ∑ i, (n i : ℂ) • fieldBoostG hc hm hħ i =
      ∑ i, ((-(c * n i) : ℝ) : ℂ) • fieldBoostG hc hm hħ i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; push_cast; rw [neg_mul]
  rw [h2]
  exact h1

/-! ### They are generators -/

/-- **`P·a` is a generator on `V`**: its closure is self-adjoint. -/
theorem isSelfAdjoint_fieldMomentum (hħ : 0 < ħ) (a : Fin 3 → ℝ) : IsSelfAdjoint
    (closureOp (incl modeValue) (incl modeValue ∘ₗ ∑ i, (a i : ℂ) • fieldMomentum hħ i)) :=
  (isGeneratedOn_fieldMomentum one_ne_zero hħ a).isSelfAdjoint hħ.ne' denseRange_diagonalInclusion

/-- **`P·a` is a generator on `V_G`.** -/
theorem isSelfAdjoint_fieldMomentumG (hħ : 0 < ħ) (a : Fin 3 → ℝ) : IsSelfAdjoint
    (closureOp (inclG modeValue) (inclG modeValue ∘ₗ ∑ i, (a i : ℂ) • fieldMomentumG hħ i)) :=
  (isGeneratedOn_fieldMomentumG one_ne_zero hħ a).isSelfAdjoint hħ.ne' denseRange_diagonalInclusion

/-- **`J·θ` is a generator on `V`.** -/
theorem isSelfAdjoint_fieldAngularMomentum (hħ : 0 < ħ) (θ : Fin 3 → ℝ) : IsSelfAdjoint
    (closureOp (incl modeValue) (incl modeValue ∘ₗ ∑ i, (θ i : ℂ) • fieldAngularMomentum hħ i)) :=
  (isGeneratedOn_fieldAngularMomentum one_ne_zero hħ θ).isSelfAdjoint hħ.ne'
    denseRange_diagonalInclusion

/-- **`J·θ` is a generator on `V_G`.** -/
theorem isSelfAdjoint_fieldAngularMomentumG (hħ : 0 < ħ) (θ : Fin 3 → ℝ) : IsSelfAdjoint
    (closureOp (inclG modeValue)
      (inclG modeValue ∘ₗ ∑ i, (θ i : ℂ) • fieldAngularMomentumG hħ i)) :=
  (isGeneratedOn_fieldAngularMomentumG one_ne_zero hħ θ).isSelfAdjoint hħ.ne'
    denseRange_diagonalInclusion

/-- **`K·n` is a generator on `V`.** -/
theorem isSelfAdjoint_fieldBoost (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (n : Fin 3 → ℝ) :
    IsSelfAdjoint (closureOp (incl modeValue)
      (incl modeValue ∘ₗ ∑ i, (n i : ℂ) • fieldBoost hc hm hħ i)) :=
  (isGeneratedOn_sum (mul_ne_zero hm hc.ne') hħ (isPoincareGroup_lorentzExp _)
    (isSymmetricOnS_boostOp hc hm hħ) (poincareGenerator_boost' hc hm n)).1.isSelfAdjoint hħ.ne'
      denseRange_diagonalInclusion

/-- **`K·n` is a generator on `V_G`.** -/
theorem isSelfAdjoint_fieldBoostG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (n : Fin 3 → ℝ) :
    IsSelfAdjoint (closureOp (inclG modeValue)
      (inclG modeValue ∘ₗ ∑ i, (n i : ℂ) • fieldBoostG hc hm hħ i)) :=
  (isGeneratedOn_sum (mul_ne_zero hm hc.ne') hħ (isPoincareGroup_lorentzExp _)
    (isSymmetricOnS_boostOp hc hm hħ) (poincareGenerator_boost' hc hm n)).2.isSelfAdjoint hħ.ne'
      denseRange_diagonalInclusion

/-! ### The commutator of `K` and `H` -/

/-- `[Kᵢ, E] = iħ pᵢ` for one particle, in the modes. -/
private lemma inModes_boostOp_mul_energyOne (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    inModes hħ (boostOp c m ħ i) * energyOne c m ħ -
        energyOne c m ħ * inModes hħ (boostOp c m ħ i) = (I * ħ) • inModes hħ (posOpN 3 i) := by
  have h1 : energyOne c m ħ = inModes hħ (particleEnergy 3 c m) :=
    (fromModes_energyOne hc hm hħ).symm
  refine LinearMap.ext fun f => (fromModes hħ).injective ?_
  have h2 := LinearMap.congr_fun (boostOp_mul_particleEnergy (ħ := ħ) hc hm i) (fromModes hħ f)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h2
  simp only [h1, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub, map_smul,
    fromModes_inModes, h2]

private lemma isBoundedOneBody_smul (hħ : 0 < ħ) (i : Fin 3) :
    IsBoundedOneBody ((I * ħ : ℂ) • inModes hħ (posOpN 3 i)) := by
  refine isBoundedOneBody_of_inner (b' := (-(I * ħ) : ℂ) • inModes hħ (posOpN 3 i)) fun f g => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, inner_smul_left,
    inner_smul_right, (isSymmetricOnS_posOpN i).inner_inModes hħ, map_neg, map_mul, conj_I,
    conj_ofReal]
  ring

/-- **Theorem 8 (3): `[Kᵢ, H] = iħ Pᵢ`** on `V`. So the center of energy moves with the constant
velocity `c² P/H`. -/
theorem fieldBoost_mul_fieldEnergy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    fieldBoost hc hm hħ i * fieldEnergy hc hm hħ - fieldEnergy hc hm hħ * fieldBoost hc hm hħ i =
      (I * ħ) • fieldMomentum hħ i := by
  have hp := (isSymmetricOnS_posOpN i).isBoundedOneBody_inModes hħ
  refine (dGamma_mul_dGamma ((isSymmetricOnS_boostOp hc hm hħ i).isBoundedOneBody_inModes hħ)
    (isBoundedOneBody_energyOne hc hm hħ) (isBoundedOneBody_smul hħ i)
    (inModes_boostOp_mul_energyOne hc hm hħ i)).trans ?_
  refine (dGamma_smul_add_smul hp hp _ (s := I * ħ) (t := 0) ?_).trans ?_
  · rw [zero_smul, add_zero]
  · rw [zero_smul, add_zero]
    rfl

/-- **Theorem 8 (3): `[Kᵢ, H] = iħ Pᵢ`** on `V_G`. -/
theorem fieldBoostG_mul_fieldEnergyG (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i : Fin 3) :
    fieldBoostG hc hm hħ i * fieldEnergyG hc hm hħ -
        fieldEnergyG hc hm hħ * fieldBoostG hc hm hħ i = (I * ħ) • fieldMomentumG hħ i := by
  refine LinearMap.ext fun ψ => diagonalMap_injective isPowerBounded_fockValue ?_
  have h1 := LinearMap.congr_fun (fieldBoost_mul_fieldEnergy hc hm hħ i) (toFock modeValue ψ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub, map_smul,
    fieldBoostG, fieldMomentumG, fieldEnergyG, sumOverG, toFock_dGammaG] at h1 ⊢
  exact h1

end QuantumEnsembles.FreeField
