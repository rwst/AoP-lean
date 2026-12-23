/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

import ForPhyslib.QuantumMechanics.UnitaryEquivalence
public import SchwartzEnsembles.FreeField.FieldDynamics
public import SchwartzEnsembles.FreeField.OneBodyUnitary
public import SchwartzEnsembles.QuantumVectorSpace.PhaseSpaceFrames

/-!
# The free scalar field: the entropy, the momenta and the positions of the particles

Theorem 9 (4) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). For an ensemble `ρ` over `V` let `P = E[dΓ((p - p₀)²)|ρ]` and
`X = E[dΓ((x - x₀)²)|ρ]` be the sums over the particles of the mean square momentum and of the mean
square position, relative to fixed `p₀` and `x₀`. Then

`S(ρ) ≤ (4/3) (π⁴/240)^{1/4} 2^{3/4} (√(X P)/ħ)^{3/4}`, (Eq. (13))

and the constant is at most `1.7899`.

The modes are the Hermite functions of the position, in units of the length `ℓ` of the note. The
functions here are functions of the position, with `p = -iħ ∇`.

**The proof.** The note uses that `V` does not depend on `ℓ`, `x₀` and `p₀`. Here the ensemble is
changed and not the space. Let `u` be the unitary operator `(u f)(x) = s^{3/2} e^{-i p₀·y/ħ} f(y)`,
`y = s x + x₀`, on the one-particle states. It maps `𝒮` onto `𝒮`, and

`(p²/ħ² + x²) u = u (s² (p - p₀)²/ħ² + (x - x₀)²/s²)`.

So `ρ' = Γ(u) ρ Γ(u)†` is an ensemble over `V` with the entropy of `ρ` and with
`E[D|ρ'] = s² P/ħ² + X/s²`. The bound `S ≤ (4/3) (π⁴/240)^{1/4} E[D]^{3/4}` for `ρ'` holds for every
`s`, and the smallest value of `s² P/ħ² + X/s²` is `2 √(X P)/ħ`. The cases `P = 0` and `X = 0` need
no separate argument.

## Main definitions

* `positionSq x₀`, `momentumSq ħ p₀`: `(x - x₀)²` and `(p - p₀)²` for one particle;
* `sumPositionSq x₀`, `sumMomentumSq ħ p₀`: their sums `dΓ((x - x₀)²)`, `dΓ((p - p₀)²)` over all
  particles.

## Main results

* `exists_phaseSpaceEquiv`: the operator `u`;
* `exists_ensemble_moment_eq`: the ensemble `ρ'`;
* `entropy_le_sqrt_mul_rpow`: **Theorem 9 (4), Eq. (13)**;
* `entropy_le_sqrt_mul_rpow'`: Eq. (13) with the number `1.7899`.
-/

open Complex QuantumMechanics QuantumVectorSpaces SchwartzMap MeasureTheory Finsupp
open SchwartzEnsembles Heisenberg
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The space `ℝ³`. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin 3)

variable {ħ : ℝ}

/-! ### The square of the position and of the momentum of a particle -/

/-- `(x - x₀)²` for one particle. -/
def positionSq (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  ∑ i, (posOpN 3 i - (x₀ i : ℂ) • 1) * (posOpN 3 i - (x₀ i : ℂ) • 1)

/-- `(p - p₀)²` for one particle, with `p = -iħ ∇`. -/
def momentumSq (ħ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  ∑ i, (momOpN 3 ħ i - (p₀ i : ℂ) • 1) * (momOpN 3 ħ i - (p₀ i : ℂ) • 1)

/-- An operator on `𝓢(ℝ³)`, as an operator on the amplitudes in the modes. -/
def onModes (b : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (OneParticle modeValue) :=
  oneParticleEquiv.toLinearMap ∘ₗ b ∘ₗ oneParticleEquiv.symm.toLinearMap

lemma onModes_apply (b : Module.End ℂ 𝓢₃) (g : 𝓢₃) :
    onModes b (oneParticleEquiv g) = oneParticleEquiv (b g) := by
  change oneParticleEquiv (b (oneParticleEquiv.symm (oneParticleEquiv g))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `b` is symmetric on `𝓢(ℝ³)`. -/
def IsSymmetricOnS (b : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : Prop :=
  ∀ f g, ⟪schwartzInclusion 3 (b f), schwartzInclusion 3 g⟫_ℂ =
    ⟪schwartzInclusion 3 f, schwartzInclusion 3 (b g)⟫_ℂ

lemma isSymmetricOnS_sum_sq {b : Fin 3 → Module.End ℂ 𝓢₃} (hb : ∀ i, IsSymmetricOnS (b i))
    (c : Fin 3 → ℝ) : IsSymmetricOnS (∑ i, (b i - (c i : ℂ) • 1) * (b i - (c i : ℂ) • 1)) := by
  have h1 : ∀ i, IsSymmetricOnS (b i - (c i : ℂ) • 1) := fun i f g => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hb i f g,
      Complex.conj_ofReal]
  intro f g
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum, mul_apply_eq_comp]
  exact Finset.sum_congr rfl fun i _ => (h1 i _ _).trans (h1 i _ _)

lemma isSymmetricOnS_positionSq (x₀ : 𝓔) : IsSymmetricOnS (positionSq x₀) :=
  isSymmetricOnS_sum_sq
    (fun i => (isStateSpace_schwartz 3 (one_ne_zero (α := ℝ))).inner_obs (.pos i)) fun i => x₀ i

lemma isSymmetricOnS_momentumSq (hħ : ħ ≠ 0) (p₀ : 𝓔) : IsSymmetricOnS (momentumSq ħ p₀) :=
  isSymmetricOnS_sum_sq (fun i => (isStateSpace_schwartz 3 hħ).inner_obs (.mom i)) fun i => p₀ i

lemma IsSymmetricOnS.inner_onModes {b : Module.End ℂ 𝓢₃} (hb : IsSymmetricOnS b)
    (f g : OneParticle modeValue) :
    ⟪diagonalInclusion modeValue (onModes b f), diagonalInclusion modeValue g⟫_ℂ =
      ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue (onModes b g)⟫_ℂ := by
  obtain ⟨f, rfl⟩ := oneParticleEquiv.surjective f
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective g
  rw [onModes_apply, onModes_apply]
  simp only [oneParticleEquiv_apply, inner_toOneParticle]
  exact hb f g

lemma IsSymmetricOnS.isBoundedOneBody {b : Module.End ℂ 𝓢₃} (hb : IsSymmetricOnS b) :
    IsBoundedOneBody (onModes b) := isBoundedOneBody_of_inner hb.inner_onModes

/-- **The sum of `(x - x₀)²` over all particles.** -/
def sumPositionSq (x₀ : EuclideanSpace ℝ (Fin 3)) : Module.End ℂ (FockSpace modeValue) :=
  dGamma (onModes (positionSq x₀)) (isSymmetricOnS_positionSq x₀).isBoundedOneBody

/-- **The sum of `(p - p₀)²` over all particles.** -/
def sumMomentumSq (hħ : ħ ≠ 0) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ (FockSpace modeValue) :=
  dGamma (onModes (momentumSq ħ p₀)) (isSymmetricOnS_momentumSq hħ p₀).isBoundedOneBody

lemma IsSymmetricOnS.isObservable {b : Module.End ℂ 𝓢₃} (hb : IsSymmetricOnS b) :
    IsObservable (incl modeValue) (incl modeValue ∘ₗ dGamma (onModes b) hb.isBoundedOneBody) :=
  fun ψ φ => (inner_dGamma hb.isBoundedOneBody hb.isBoundedOneBody hb.inner_onModes ψ φ).symm

/-! ### The observable `h` -/

/-- `h = p²/ħ² + x²`, in units of the length `ℓ`. -/
theorem onModes_oscillator (hħ : ħ ≠ 0) :
    onModes (((ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ 0 + (1 : ℂ) • positionSq 0) =
      diagonalOp modeValue := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  rw [onModes_apply]
  ext α
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have h1 : (((ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ 0 + (1 : ℂ) • positionSq 0) g =
      anisoOscillatorCLM 0 (fun _ => 1) (fun _ => 1) g := by
    rw [anisoOscillatorCLM_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      momentumSq, positionSq, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum,
      one_smul, ← Finset.sum_add_distrib]
    push_cast
    rw [zero_smul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ g : 𝓢₃, momOpN 3 ħ i g = (-I * ħ) • coordDerivCLM i g := fun g => rfl
    have h3 : ∀ g : 𝓢₃, posOpN 3 i g = coordMulCLM i g := fun g => by
      ext x
      rw [coordMulCLM_apply, posOpN_apply]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero, one_smul]
    change (ħ : ℂ)⁻¹ ^ 2 • momOpN 3 ħ i (momOpN 3 ħ i g) + posOpN 3 i (posOpN 3 i g) = _
    have h4 : (ħ : ℂ)⁻¹ ^ 2 * ((-I * ħ) * (-I * ħ)) = -1 := by
      field_simp
      linear_combination I_sq
    rw [h2, h2, h3, h3, map_smul, smul_smul, smul_smul, mul_assoc ((ħ : ℂ)⁻¹ ^ 2), h4]
    module
  rw [h1, coeff_diagonalOp, oneParticleEquiv_apply, oneParticleEquiv_apply, coeff_toOneParticle,
    coeff_toOneParticle, hermiteCoeff_anisoOscillatorCLM, anisoEigenvalue, modeValue]
  congr 2
  simp only [one_mul, zero_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-! ### The change of the length scale and of the origins -/

/-- `(D f)(x) = c f(s x)`, with a constant `c` such that `D` preserves the norm. -/
lemma exists_scale_equiv {s : ℝ} (hs : 0 < s) : ∃ A : 𝓢₃ ≃ₗ[ℂ] 𝓢₃,
    (∀ f, ‖schwartzInclusion 3 (A f)‖ = ‖schwartzInclusion 3 f‖) ∧
    (∀ i f, posOpN 3 i (A f) = ((s⁻¹ : ℝ) : ℂ) • A (posOpN 3 i f)) ∧
    ∀ i f, momOpN 3 ħ i (A f) = (s : ℂ) • A (momOpN 3 ħ i f) := by
  let e : 𝓔 ≃L[ℝ] 𝓔 := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
  have he : ∀ x, e x = s • x := fun x => rfl
  obtain ⟨κ, hκ, hn⟩ := exists_inner_toLp_compCLMOfContinuousLinearEquiv e
  have hκ' : 0 < √κ := Real.sqrt_pos.2 hκ
  let A₀ : 𝓢₃ ≃ₗ[ℂ] 𝓢₃ :=
    { __ := (compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
      invFun := compCLMOfContinuousLinearEquiv ℂ e.symm
      left_inv := fun f => by
        ext p
        exact congrArg f (e.apply_symm_apply p)
      right_inv := fun f => by
        ext p
        exact congrArg f (e.symm_apply_apply p) }
  have hA₀ : ∀ f x, A₀ f x = f (s • x) := fun f x => rfl
  have hc : (((√κ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hκ'.ne')
  refine ⟨A₀.trans (LinearEquiv.smulOfNeZero ℂ _ _ hc), fun f => ?_, fun i f => ?_, fun i f => ?_⟩
  · change ‖schwartzInclusion 3 ((((√κ)⁻¹ : ℝ) : ℂ) • A₀ f)‖ = _
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hκ').le]
    have h1 : ‖schwartzInclusion 3 (A₀ f)‖ = √κ * ‖schwartzInclusion 3 f‖ := (hn f f).2
    rw [h1, inv_mul_cancel_left₀ hκ'.ne']
  · change posOpN 3 i ((((√κ)⁻¹ : ℝ) : ℂ) • A₀ f) = _ • (((√κ)⁻¹ : ℝ) : ℂ) • A₀ (posOpN 3 i f)
    rw [map_smul, smul_comm]
    congr 1
    ext x
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [posOpN_apply, _root_.smul_apply, hA₀, hA₀, posOpN_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    push_cast
    field_simp
  · change momOpN 3 ħ i ((((√κ)⁻¹ : ℝ) : ℂ) • A₀ f) = _ • (((√κ)⁻¹ : ℝ) : ℂ) • A₀ (momOpN 3 ħ i f)
    rw [map_smul, smul_comm]
    congr 1
    have h2 : ∀ g : 𝓢₃, momOpN 3 ħ i g = (-I * ħ) • LineDeriv.lineDerivOp (unitVec 3 i) g :=
      fun g => rfl
    have h3 : LineDeriv.lineDerivOp (unitVec 3 i) (A₀ f) =
        (s : ℂ) • A₀ (LineDeriv.lineDerivOp (unitVec 3 i) f) := by
      have h4 : LineDeriv.lineDerivOp (unitVec 3 i) (A₀ f) =
          compCLMOfContinuousLinearEquiv ℂ e (LineDeriv.lineDerivOp (e (unitVec 3 i)) f) :=
        lineDerivOp_compCLMOfContinuousLinearEquiv ℂ _ _ _
      rw [h4, he, LineDeriv.lineDerivOp_left_smul]
      rfl
    rw [h2, h3, h2, map_smul, smul_comm]

/-- **The change of the length scale and of the origins**: a linear bijection `A` of `𝓢(ℝ³)` that
preserves the norm, with `x A = A (x - x₀)/s` and `p A = s A (p - p₀)`. It is
`(A f)(x) = s^{3/2} e^{-i p₀·y/ħ} f(y)` with `y = s x + x₀`, up to a phase. -/
theorem exists_phaseSpaceEquiv (hħ : ħ ≠ 0) {s : ℝ} (hs : 0 < s) (x₀ p₀ : 𝓔) :
    ∃ A : 𝓢₃ ≃ₗ[ℂ] 𝓢₃, (∀ f, ‖schwartzInclusion 3 (A f)‖ = ‖schwartzInclusion 3 f‖) ∧
      (∀ i f, posOpN 3 i (A f) = ((s⁻¹ : ℝ) : ℂ) • A ((posOpN 3 i - (x₀ i : ℂ) • 1) f)) ∧
      ∀ i f, momOpN 3 ħ i (A f) = (s : ℂ) • A ((momOpN 3 ħ i - (p₀ i : ℂ) • 1) f) := by
  have hinj : Function.Injective (schwartzInclusion 3) := fun f g hfg => by
    have h1 := hfg
    exact injective_toLp 2 volume h1
  have hU := isPhaseSpaceInvariant_schwartz (n := 3) ħ
  let q : 𝓔 × 𝓔 × ℝ := (x₀, -(ħ⁻¹ • p₀), 0)
  obtain ⟨S, hS, -, -⟩ := (isStateSpace_schwartz 3 hħ).exists_equiv_of_intertwine
    (isStateSpace_schwartz 3 hħ) hinj hinj (schrodinger q) (hU.exists_eq q) fun w => by
      rw [schrodinger_symm]
      exact hU.exists_eq _ w
  obtain ⟨A, hA, hAx, hAp⟩ := exists_scale_equiv (ħ := ħ) hs
  have hobs : ∀ (a : ObsN 3) (f : 𝓢₃), obsN 3 ħ a (S f) =
      S (obsN 3 ħ a f + (phaseSpaceShift ħ a q : ℂ) • f) := fun a f => hinj (by
    rw [hU.obs_schrodinger a q (hS f), hS, (schwartzInclusion 3).map_add,
      (schwartzInclusion 3).map_smul]
    rfl)
  refine ⟨S.trans A, fun f => ?_, fun i f => ?_, fun i f => ?_⟩
  · rw [LinearEquiv.trans_apply, hA, hS, (schrodinger q).norm_map]
  · have h1 := hobs (.pos i) f
    rw [phaseSpaceShift_pos] at h1
    rw [LinearEquiv.trans_apply, hAx, LinearEquiv.trans_apply]
    refine congrArg (fun g => ((s⁻¹ : ℝ) : ℂ) • A g) (h1.trans (congrArg S ?_))
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_add_neg, ← neg_smul]
    push_cast
    rfl
  · have h1 := hobs (.mom i) f
    rw [phaseSpaceShift_mom] at h1
    rw [LinearEquiv.trans_apply, hAp, LinearEquiv.trans_apply]
    refine congrArg (fun g => (s : ℂ) • A g) (h1.trans (congrArg S ?_))
    have h2 : ħ * q.2.1 i = -p₀ i := by
      change ħ * (-(ħ⁻¹ • p₀)) i = _
      rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [h2, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_add_neg,
      ← neg_smul]
    push_cast
    rfl

/-- `(p²/ħ² + x²) A = A (s² (p - p₀)²/ħ² + (x - x₀)²/s²)`. -/
lemma oscillator_phaseSpace {s : ℝ} {x₀ p₀ : 𝓔} {A : 𝓢₃ ≃ₗ[ℂ] 𝓢₃}
    (hx : ∀ i f, posOpN 3 i (A f) = ((s⁻¹ : ℝ) : ℂ) • A ((posOpN 3 i - (x₀ i : ℂ) • 1) f))
    (hp : ∀ i f, momOpN 3 ħ i (A f) = (s : ℂ) • A ((momOpN 3 ħ i - (p₀ i : ℂ) • 1) f)) (f : 𝓢₃) :
    (((ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ 0 + (1 : ℂ) • positionSq 0) (A f) =
      A ((((s ^ 2 * ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ p₀ +
        ((s⁻¹ ^ 2 : ℝ) : ℂ) • positionSq x₀) f) := by
  have h1 : momentumSq ħ 0 (A f) = ((s ^ 2 : ℝ) : ℂ) • A (momentumSq ħ p₀ f) := by
    simp only [momentumSq, LinearMap.sum_apply, map_sum, Finset.smul_sum, mul_apply_eq_comp,
      PiLp.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, map_smul, hp, smul_smul]
    push_cast
    rw [sq]
  have h2 : positionSq 0 (A f) = ((s⁻¹ ^ 2 : ℝ) : ℂ) • A (positionSq x₀ f) := by
    simp only [positionSq, LinearMap.sum_apply, map_sum, Finset.smul_sum, mul_apply_eq_comp,
      PiLp.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, map_smul, hx, smul_smul]
    push_cast
    rw [sq]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, h2, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul, one_smul, smul_smul]
  push_cast
  rw [mul_comm]

/-! ### The change of the ensemble -/

variable {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}

/-- **The change of the ensemble.** For every `s > 0` there is an ensemble `ρ'` over `V` with the
entropy of `ρ` and with `E[D|ρ'] = s² P/ħ² + X/s²`. -/
theorem exists_ensemble_moment_eq (hħ : ħ ≠ 0) {s : ℝ} (hs : 0 < s) (x₀ p₀ : 𝓔)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    ∃ ρ', IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ' ∧
      vonNeumannEntropy ρ' = vonNeumannEntropy ρ ∧ moment (fockValue modeValue) 1 ρ' =
        s ^ 2 * ħ⁻¹ ^ 2 *
            (expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ p₀) ρ).re +
          s⁻¹ ^ 2 * (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re := by
  obtain ⟨A, hA, hx, hp⟩ := exists_phaseSpaceEquiv hħ hs x₀ p₀
  let B : OneParticle modeValue ≃ₗ[ℂ] OneParticle modeValue :=
    (oneParticleEquiv.symm.trans A).trans oneParticleEquiv
  have hB : ∀ g : 𝓢₃, B (oneParticleEquiv g) = oneParticleEquiv (A g) := fun g => by
    change oneParticleEquiv (A (oneParticleEquiv.symm (oneParticleEquiv g))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hnorm : ∀ g : 𝓢₃, ‖diagonalInclusion modeValue (oneParticleEquiv g)‖ =
      ‖schwartzInclusion 3 g‖ := fun g => by
    have h2 := inner_toOneParticle g g
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h2)
  have hBn : ∀ f, ‖diagonalInclusion modeValue (B f)‖ = ‖diagonalInclusion modeValue f‖ :=
    fun f => by
      obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
      rw [hB, hnorm, hnorm, hA]
  let u : ℓ²(Fin 3 → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ) :=
    B.extendOfIsometry (diagonalInclusion modeValue) (diagonalInclusion modeValue)
      denseRange_diagonalInclusion denseRange_diagonalInclusion hBn
  have hu : ∀ f, diagonalInclusion modeValue (B f) = u (diagonalInclusion modeValue f) :=
    fun f => (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f).symm
  have hS := isStateSpace_fock (h := modeValue) (ħ := ħ)
  have hmap : ∀ ψ, ∃ φ, incl modeValue φ = gammaEquiv u (incl modeValue ψ) :=
    MapsOneParticle.exists_fock fun f => ⟨B f, hu f⟩
  have hρ' : IsEnsemble (incl modeValue) (fieldObs modeValue ħ)
      ((gammaEquiv u).conjStarAlgEquiv ρ) :=
    (isControlledAction_const hS (G := Unit) hmap diagonalInclusion_injective).isEnsemble_conj hS
      () hρ
  refine ⟨_, hρ', hρ.1.vonNeumannEntropy_conjStarAlgEquiv, ?_⟩
  -- the one-particle operators
  set b₁ := ((ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ 0 + (1 : ℂ) • positionSq 0 with hb₁
  set b₂ := ((s ^ 2 * ħ⁻¹ ^ 2 : ℝ) : ℂ) • momentumSq ħ p₀ + ((s⁻¹ ^ 2 : ℝ) : ℂ) • positionSq x₀
    with hb₂
  have hsym : ∀ (r t : ℝ) (y z : 𝓔),
      IsSymmetricOnS ((r : ℂ) • momentumSq ħ y + (t : ℂ) • positionSq z) := fun r t y z f g => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      isSymmetricOnS_momentumSq hħ y f g, isSymmetricOnS_positionSq z f g]
  have hs₁ : IsSymmetricOnS b₁ := by
    have := hsym (ħ⁻¹ ^ 2) 1 0 0
    rwa [Complex.ofReal_one] at this
  have hs₂ : IsSymmetricOnS b₂ := hsym _ _ _ _
  have hD : dGamma (onModes b₁) hs₁.isBoundedOneBody = fockOp modeValue := by
    have h1 := onModes_oscillator hħ
    have h2 : ∀ (b : Module.End ℂ (OneParticle modeValue)) (hb : IsBoundedOneBody b),
        b = diagonalOp modeValue → dGamma b hb = fockOp modeValue := fun b hb h => by
      subst h
      exact dGamma_diagonalOp hb
    exact h2 _ _ h1
  have h3 := hS.expectation_conj hρ hρ' hmap hs₁.isObservable hs₂.isObservable
    fun ψ φ hφ => dGamma_gammaEquiv hs₁.isBoundedOneBody hs₂.isBoundedOneBody hu (fun f => by
      obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
      rw [hB, onModes_apply, onModes_apply, hB]
      exact congrArg _ (oscillator_phaseSpace hx hp g)) hφ
  have h4 := hS.expectation_smul_add_smul hρ
    (isSymmetricOnS_momentumSq hħ p₀).isObservable (isSymmetricOnS_positionSq x₀).isObservable
    hs₂.isObservable (s := ((s ^ 2 * ħ⁻¹ ^ 2 : ℝ) : ℂ)) (t := ((s⁻¹ ^ 2 : ℝ) : ℂ)) (by
      rw [dGamma_smul_add_smul (isSymmetricOnS_momentumSq hħ p₀).isBoundedOneBody
        (isSymmetricOnS_positionSq x₀).isBoundedOneBody hs₂.isBoundedOneBody
        (s := ((s ^ 2 * ħ⁻¹ ^ 2 : ℝ) : ℂ)) (t := ((s⁻¹ ^ 2 : ℝ) : ℂ)) (by
          rw [hb₂]
          refine LinearMap.ext fun f => ?_
          obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
          rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, onModes_apply,
            onModes_apply, onModes_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, map_add, map_smul, map_smul])]
      rw [LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul])
  rw [hD] at h3
  rw [moment, pow_one, h3, h4, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

/-! ### The bound of the entropy -/

/-- If `t a + b / t ≥ 0` and `S ≤ C (t a + b / t)^r` for all `t > 0`, then `S ≤ C (2 √(a b))^r`. -/
lemma le_mul_two_sqrt_rpow {S C a b r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (h0 : ∀ t > 0, 0 ≤ t * a + b / t) (h : ∀ t > 0, S ≤ C * (t * a + b / t) ^ r) :
    0 ≤ a ∧ 0 ≤ b ∧ S ≤ C * (2 * √(a * b)) ^ r := by
  have ha : 0 ≤ a := by
    by_contra ha
    push Not at ha
    have h1 := h0 ((|b| + 1) / -a + 1) (by have : 0 < -a := by linarith
                                           positivity)
    set t := (|b| + 1) / -a + 1
    have ha' : 0 < -a := by linarith
    have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
    have h2 : b / t ≤ |b| := (div_le_div_of_nonneg_right (le_abs_self b) (by linarith)).trans
      (div_le_self (abs_nonneg b) ht)
    have h3 : t * -a = |b| + 1 + -a := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ ha'.ne']
    linarith
  have hb : 0 ≤ b := by
    by_contra hb
    push Not at hb
    have h1 := h0 (-b / (a + 1 - b)) (div_pos (by linarith) (by linarith))
    have hb' : b ≠ 0 := hb.ne
    have h2 : b / (-b / (a + 1 - b)) = -(a + 1 - b) := by
      have : a + 1 - b ≠ 0 := by linarith
      field_simp
    have h3 : -b / (a + 1 - b) * a ≤ a := by
      refine mul_le_of_le_one_left ha ((div_le_one (by linarith)).2 (by linarith))
    rw [h2] at h1
    linarith
  refine ⟨ha, hb, ?_⟩
  -- `a + ε`, `b + ε` in place of `a`, `b`
  have h1 : ∀ ε > 0, S ≤ C * (2 * √((a + ε) * (b + ε))) ^ r := fun ε hε => by
    have ha' : 0 < a + ε := by linarith
    have hb' : 0 < b + ε := by linarith
    set t := √((b + ε) / (a + ε))
    have ht : 0 < t := Real.sqrt_pos.2 (div_pos hb' ha')
    refine (h t ht).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 t ht) ?_ hr.le) hC)
    have ht2 : t ^ 2 = (b + ε) / (a + ε) := Real.sq_sqrt (by positivity)
    have h2 : √((a + ε) * (b + ε)) = t * (a + ε) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : t * (a + ε) * (t * (a + ε)) = t ^ 2 * (a + ε) ^ 2 := by ring
      rw [this, ht2]
      field_simp
    have h3 : (b + ε) / t = t * (a + ε) := by
      rw [div_eq_iff ht.ne']
      have : t * (a + ε) * t = t ^ 2 * (a + ε) := by ring
      rw [this, ht2]
      field_simp
    rw [h2, two_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) ht.le) ?_
    rw [← h3]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have h2 : Filter.Tendsto (fun ε : ℝ => C * (2 * √((a + ε) * (b + ε))) ^ r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * (2 * √((a + 0) * (b + 0))) ^ r)) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => .inr hr.le)
  rw [add_zero, add_zero] at h2
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall h1)

/-- **Theorem 9 (4), Eq. (13).** For every ensemble `ρ` over `V`,
`S(ρ) ≤ (4/3) (π⁴/240)^{1/4} 2^{3/4} (√(X P)/ħ)^{3/4}`, where `P = E[dΓ((p - p₀)²)|ρ] ≥ 0` and
`X = E[dΓ((x - x₀)²)|ρ] ≥ 0`, for any fixed `p₀` and `x₀`. -/
theorem entropy_le_sqrt_mul_rpow (hħ : 0 < ħ) (x₀ p₀ : 𝓔)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) {X P : ℝ}
    (hX : X = (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re)
    (hP : P = (expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' p₀) ρ).re) :
    0 ≤ X ∧ 0 ≤ P ∧ (vonNeumannEntropy ρ).toReal ≤
      4 / 3 * (Real.pi ^ 4 / 240) ^ (1 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ) *
        (√(X * P) / ħ) ^ (3 / 4 : ℝ) := by
  have key : ∀ t > 0, 0 ≤ t * (ħ⁻¹ ^ 2 * P) + X / t ∧ (vonNeumannEntropy ρ).toReal ≤
      4 / 3 * (Real.pi ^ 4 / 240) ^ (1 / 4 : ℝ) * (t * (ħ⁻¹ ^ 2 * P) + X / t) ^ (3 / 4 : ℝ) :=
    fun t ht => by
      obtain ⟨ρ', hρ', hS, hm⟩ := exists_ensemble_moment_eq hħ.ne' (Real.sqrt_pos.2 ht) x₀ p₀ hρ
      have h1 := entropy_le_rpow hρ'
      have h2 := (energy_one_eq_moment hρ').1
      rw [inv_pow (√t), Real.sq_sqrt ht.le, ← hX, ← hP] at hm
      have h3 : t * (ħ⁻¹ ^ 2 * P) + X / t = t * ħ⁻¹ ^ 2 * P + t⁻¹ * X := by ring
      rw [h3, ← hm]
      exact ⟨h2, hS ▸ h1⟩
  obtain ⟨h1, h2, h3⟩ := le_mul_two_sqrt_rpow (by positivity) (by norm_num)
    (fun t ht => (key t ht).1) fun t ht => (key t ht).2
  refine ⟨h2, nonneg_of_mul_nonneg_right h1 (by positivity), h3.trans (le_of_eq ?_)⟩
  have h4 : √(ħ⁻¹ ^ 2 * P * X) = √(X * P) / ħ := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hħ).le, mul_comm P X,
      inv_mul_eq_div]
  rw [h4, Real.mul_rpow zero_le_two (by positivity), ← mul_assoc]

/-- The constant in Eq. (13) is at most `1.7899`. -/
lemma entropy_const_le :
    4 / 3 * (Real.pi ^ 4 / 240) ^ (1 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ) ≤ 1.7899 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  have h1 : ((Real.pi ^ 4 / 240) ^ (1 / 4 : ℝ)) ^ 4 = Real.pi ^ 4 / 240 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, mul_pow, h1, h2]
  have h3 : Real.pi ^ 4 ≤ 3.1416 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 4
  norm_num at h3 ⊢
  linarith

/-- **Theorem 9 (4), Eq. (13)**, with the number `1.7899` for the constant. -/
theorem entropy_le_sqrt_mul_rpow' (hħ : 0 < ħ) (x₀ p₀ : 𝓔)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) {X P : ℝ}
    (hX : X = (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re)
    (hP : P = (expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' p₀) ρ).re) :
    (vonNeumannEntropy ρ).toReal ≤ 1.7899 * (√(X * P) / ħ) ^ (3 / 4 : ℝ) :=
  (entropy_le_sqrt_mul_rpow hħ x₀ p₀ hρ hX hP).2.2.trans
    (mul_le_mul_of_nonneg_right entropy_const_le (by positivity))

end QuantumEnsembles.FreeField
