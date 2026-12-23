/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.EnergyBounds
public import SchwartzEnsembles.FreeField.PhaseSpaceEntropy
import ForMathlib.Analysis.MeanInequalities
import SchwartzEnsembles.FreeField.BoostedParticle
import SchwartzEnsembles.FreeField.EvolutionGrowth

/-!
# Positions, momenta and `D` in a moving frame

Proposition 9 of the note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`). For an ensemble `ρ` over `V` let `X = E[dΓ(x²)|ρ]` and
`P = E[dΓ(p²)|ρ]` be the sums over the particles of the mean square position and momentum, and `N̄`
the average number of particles. Let `X'`, `P'`, `N̄'` be the same for the ensemble
`ρ' = U(0, Λ) ρ U(0, Λ)†` after a Lorentz transformation with the rapidity `η ≥ 0`, that is
`Λ⁰₀ = cosh η`. Then `N̄' = N̄`,

`√X' ≤ e^η √X + sinh η (ħ/2μ) √N̄`, `√P' ≤ e^η √P + sinh η μ √N̄`, with `μ = m c`,

and for the observable `D_ℓ = dΓ(ℓ² p²/ħ² + x²/ℓ²)` with any length `ℓ > 0`

`√E[D_ℓ|ρ'] ≤ e^η √E[D_ℓ|ρ] + sinh η (μℓ/ħ + ħ/(2μℓ)) √N̄`.

The note has boosts in any direction. Here `Λ` is any Lorentz transformation that does not reverse
the time.

**From one particle to the field.** The bound for one particle is an inequality between quadratic
forms for every `δ > 0`, see `BoostedParticle`. Since `dΓ(b) ≥ 0` for `b ≥ 0`, it holds for the sums
over all particles, and then for the averages. The best `δ` gives the bound for the square roots.
The note uses the triangle inequality for all particles together instead.

## Main definitions

* `sumOscillator hħ ℓ`: the observable `D_ℓ`, with the length `ℓ`. For `ℓ = 1` it is `D`.

## Main results

* `sqrt_expectation_dGamma_gammaEquiv_le`: from one particle to the ensembles, for any `dΓ(b)`;
* `expectation_numberOp_fieldPoincare`: `N̄' = N̄`;
* `sqrt_sumPositionSq_fieldPoincare_le`, `sqrt_sumMomentumSq_fieldPoincare_le`: **Proposition 9, the
  bounds for `X` and `P`**;
* `sqrt_sumOscillator_fieldPoincare_le`, `sqrt_fockOp_fieldPoincare_le`: **Proposition 9, the bound
  for `D`**, with any length and with the length in `h`.
-/

open Complex MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

universe u

/-! ### From one particle to the ensembles -/

section General

variable {ι : Type u} [Countable ι] {h : ι → ℝ} [IsBoundedBelow h] [IsPowerSummable h] {ħ : ℝ}
  {b : Module.End ℂ (OneParticle h)} {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}

lemma IsSymmetricOneBody.isObservable (hb : IsSymmetricOneBody b) (hb' : IsBoundedOneBody b) :
    IsObservable (incl h) (incl h ∘ₗ dGamma b hb') :=
  fun ψ φ => (inner_dGamma hb' hb' hb ψ φ).symm

/-- **The average of `dΓ(b)` is not negative, if `b ≥ 0`.** -/
theorem expectation_dGamma_nonneg (hb : IsSymmetricOneBody b) (hb' : IsBoundedOneBody b)
    (hpos : ∀ f, 0 ≤ (⟪diagonalInclusion h f, diagonalInclusion h (b f)⟫_ℂ).re)
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    0 ≤ (expectation (incl h) (incl h ∘ₗ dGamma b hb') ρ).re := by
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  obtain ⟨A, hA, hBA⟩ := (hb.isObservable hb').exists_norm_le hS
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := hS.exists_decomposition hρ
  refine (Complex.hasSum_re (hS.hasSum_expectation hρ hA hBA (fun i => (hp i).le) hdec)).nonneg
    fun i => ?_
  rw [re_ofReal_mul]
  exact mul_nonneg (hp i).le (inner_dGamma_nonneg hb' hpos (v i))

/-- The average of `dΓ(s b + t b')` is `s E[dΓ(b)] + t E[dΓ(b')]`. -/
lemma expectation_dGamma_smul_add_smul {b₁ b₂ : Module.End ℂ (OneParticle h)}
    (hb₁ : IsSymmetricOneBody b₁) (hb₂ : IsSymmetricOneBody b₂) (hb : IsSymmetricOneBody b)
    (hb₁' : IsBoundedOneBody b₁) (hb₂' : IsBoundedOneBody b₂) (hb' : IsBoundedOneBody b)
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) {s t : ℝ} (hsum : b = (s : ℂ) • b₁ + (t : ℂ) • b₂) :
    (expectation (incl h) (incl h ∘ₗ dGamma b hb') ρ).re =
      s * (expectation (incl h) (incl h ∘ₗ dGamma b₁ hb₁') ρ).re +
        t * (expectation (incl h) (incl h ∘ₗ dGamma b₂ hb₂') ρ).re := by
  rw [(isStateSpace_fock (h := h) (ħ := ħ)).expectation_smul_add_smul hρ (hb₁.isObservable hb₁')
    (hb₂.isObservable hb₂') (hb.isObservable hb') (s := (s : ℂ)) (t := (t : ℂ)) (by
      rw [dGamma_smul_add_smul hb₁' hb₂' hb' hsum, LinearMap.comp_add, LinearMap.comp_smul,
        LinearMap.comp_smul]), add_re, re_ofReal_mul, re_ofReal_mul]

omit [Countable ι] [IsBoundedBelow h] [IsPowerSummable h] in
lemma IsSymmetricOneBody.smul_add_smul {b₁ b₂ : Module.End ℂ (OneParticle h)}
    (hb₁ : IsSymmetricOneBody b₁) (hb₂ : IsSymmetricOneBody b₂) (s t : ℝ) :
    IsSymmetricOneBody ((s : ℂ) • b₁ + (t : ℂ) • b₂) := fun f g => by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, hb₁ f g, hb₂ f g]

variable {u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)} {A : OneParticle h ≃ₗ[ℂ] OneParticle h}

omit [IsPowerSummable h] in
/-- `Γ(u) ρ Γ(u)†` is an ensemble over `V`, if `u` maps `𝒮` to `𝒮`. -/
lemma isEnsemble_gammaEquiv (hA : ∀ f, diagonalInclusion h (A f) = u (diagonalInclusion h f))
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    IsEnsemble (incl h) (fieldObs h ħ) ((gammaEquiv u).conjStarAlgEquiv ρ) :=
  (isControlledAction_const isStateSpace_fock (G := Unit)
    (MapsOneParticle.exists_fock fun f => ⟨A f, hA f⟩)
      diagonalInclusion_injective).isEnsemble_conj isStateSpace_fock () hρ

/-- The average of `dΓ(b)` in `Γ(u) ρ Γ(u)†` is that of `dΓ(b')` in `ρ`, if `b u = u b'`. -/
lemma expectation_dGamma_gammaEquiv {b' : Module.End ℂ (OneParticle h)}
    (hA : ∀ f, diagonalInclusion h (A f) = u (diagonalInclusion h f))
    (hb : IsSymmetricOneBody b) (hb' : IsSymmetricOneBody b') (hbb : IsBoundedOneBody b)
    (hbb' : IsBoundedOneBody b') (hbA : ∀ f, b (A f) = A (b' f))
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    expectation (incl h) (incl h ∘ₗ dGamma b hbb) ((gammaEquiv u).conjStarAlgEquiv ρ) =
      expectation (incl h) (incl h ∘ₗ dGamma b' hbb') ρ :=
  isStateSpace_fock.expectation_conj hρ (isEnsemble_gammaEquiv hA hρ)
    (MapsOneParticle.exists_fock fun f => ⟨A f, hA f⟩) (hb.isObservable hbb)
      (hb'.isObservable hbb') fun _ _ hφ => dGamma_gammaEquiv hbb hbb' hA hbA hφ

/-- **From one particle to the ensembles of the field.** Let `b ≥ 0` be an observable of one
particle, and `u` a unitary operator that maps `𝒮` onto `𝒮` with `⟨b⟩^{1/2} ≤ K ⟨b⟩^{1/2} + a ‖f‖`
for the states `u f` and `f`, in the form of an inequality for all `δ > 0`. Then
`E[dΓ(b)|Γ(u) ρ Γ(u)†]^{1/2} ≤ K E[dΓ(b)|ρ]^{1/2} + a N̄^{1/2}` for every ensemble `ρ` over `V`. -/
theorem sqrt_expectation_dGamma_gammaEquiv_le
    (hA : ∀ f, diagonalInclusion h (A f) = u (diagonalInclusion h f))
    (hb : IsSymmetricOneBody b) (hb' : IsBoundedOneBody b)
    (hpos : ∀ f, 0 ≤ (⟪diagonalInclusion h f, diagonalInclusion h (b f)⟫_ℂ).re) {K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hle : ∀ δ : ℝ, 0 < δ → ∀ f,
      (⟪diagonalInclusion h (A f), diagonalInclusion h (b (A f))⟫_ℂ).re ≤
        (1 + δ) * K ^ 2 * (⟪diagonalInclusion h f, diagonalInclusion h (b f)⟫_ℂ).re +
          (1 + δ⁻¹) * a ^ 2 * ‖diagonalInclusion h f‖ ^ 2)
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    √(expectation (incl h) (incl h ∘ₗ dGamma b hb') ((gammaEquiv u).conjStarAlgEquiv ρ)).re ≤
      K * √(expectation (incl h) (incl h ∘ₗ dGamma b hb') ρ).re +
        a * √(expectation (incl h) (incl h ∘ₗ numberOp h) ρ).re := by
  have hinner : ∀ f g, ⟪diagonalInclusion h (A f), diagonalInclusion h (A g)⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ := fun f g => by
    rw [hA, hA, u.inner_map_map]
  -- `b₁ = u† b u`
  let b₁ : Module.End ℂ (OneParticle h) := A.symm.toLinearMap ∘ₗ b ∘ₗ A.toLinearMap
  have hb₁A : ∀ f, b (A f) = A (b₁ f) := fun f => (A.apply_symm_apply _).symm
  have hb₁ : IsSymmetricOneBody b₁ := fun f g => by
    rw [← hinner, ← hinner f, ← hb₁A, ← hb₁A, hb]
  have hb₁' := isBoundedOneBody_of_inner hb₁
  have hN : 0 ≤ (expectation (incl h) (incl h ∘ₗ numberOp h) ρ).re :=
    expectation_dGamma_nonneg isSymmetricOneBody_one isBoundedOneBody_one (fun f => by
      rw [one_apply_eq_self]
      exact inner_self_nonneg (𝕜 := ℂ)) hρ
  have hE := expectation_dGamma_nonneg hb hb' hpos hρ
  rw [expectation_dGamma_gammaEquiv hA hb hb₁ hb' hb₁' hb₁A hρ]
  set E := (expectation (incl h) (incl h ∘ₗ dGamma b hb') ρ).re
  set N := (expectation (incl h) (incl h ∘ₗ numberOp h) ρ).re with hNdef
  refine Real.sqrt_le_iff.2 ⟨by positivity, Real.le_add_sq_of_forall (by positivity)
    (by positivity) fun δ hδ => ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hN, ← mul_assoc, ← mul_assoc]
  -- `d = s b + t - b₁ ≥ 0`
  set s := (1 + δ) * K ^ 2
  set t := (1 + δ⁻¹) * a ^ 2
  set b₂ := (s : ℂ) • b + (t : ℂ) • (1 : Module.End ℂ (OneParticle h)) with hb₂def
  have hb₂ : IsSymmetricOneBody b₂ := hb.smul_add_smul isSymmetricOneBody_one s t
  have hb₂' := isBoundedOneBody_of_inner hb₂
  have hd : IsSymmetricOneBody (((1 : ℝ) : ℂ) • b₂ + ((-1 : ℝ) : ℂ) • b₁) :=
    hb₂.smul_add_smul hb₁ 1 (-1)
  have h1 := expectation_dGamma_nonneg hd (isBoundedOneBody_of_inner hd) (fun f => by
    have h2 := hle δ hδ f
    rw [hb₁A, hinner] at h2
    have h3 : (⟪diagonalInclusion h f, diagonalInclusion h f⟫_ℂ).re =
        ‖diagonalInclusion h f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [hb₂def, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
      map_smul, inner_add_right, inner_smul_right, add_re, re_ofReal_mul, h3]
    linarith) hρ
  rw [expectation_dGamma_smul_add_smul hb₂ hb₁ hd hb₂' hb₁' _ hρ rfl,
    expectation_dGamma_smul_add_smul hb isSymmetricOneBody_one hb₂ hb' isBoundedOneBody_one hb₂'
      hρ hb₂def] at h1
  change 0 ≤ 1 * (s * E + t * N) + _ at h1
  linarith

/-- **The average number of particles does not change** under `Γ(u)`. -/
theorem expectation_numberOp_gammaEquiv
    (hA : ∀ f, diagonalInclusion h (A f) = u (diagonalInclusion h f))
    (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    expectation (incl h) (incl h ∘ₗ numberOp h) ((gammaEquiv u).conjStarAlgEquiv ρ) =
      expectation (incl h) (incl h ∘ₗ numberOp h) ρ :=
  expectation_dGamma_gammaEquiv hA isSymmetricOneBody_one isSymmetricOneBody_one _ _
    (fun _ => rfl) hρ

end General

/-! ### The mean square position and momentum of one particle -/

variable {μ ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- `⟨x²⟩ = ∑ᵢ ‖xᵢ f‖²`, with `xᵢ = iħ ∂/∂pᵢ` on the functions of the momentum. -/
lemma inner_onModes_positionSq (hħ : 0 < ħ) (f : OneParticle modeValue) :
    (⟪diagonalInclusion modeValue f,
        diagonalInclusion modeValue (onModes (positionSq 0) f)⟫_ℂ).re =
      ∑ i, ‖schwartzInclusion 3 (positionOp 3 ħ i (fromModes hħ f))‖ ^ 2 := by
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  have h1 : ∀ g : 𝓢₃, ∀ i, posOpN 3 i g = coordMulCLM i g := fun g i => by
    ext x
    rw [coordMulCLM_apply, posOpN_apply]
  rw [onModes_apply, oneParticleEquiv_apply, oneParticleEquiv_apply, inner_toOneParticle,
    fromModes_toOneParticle, positionSq, LinearMap.sum_apply, map_sum, inner_sum, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (isStateSpace_schwartz 3 (one_ne_zero (α := ℝ))).inner_obs (.pos i) g (posOpN 3 i g)
  simp only [PiLp.zero_apply, ofReal_zero, zero_smul, sub_zero, mul_apply_eq_comp]
  rw [positionOp_toMomentum, ← h1]
  refine (congrArg Complex.re h2.symm).trans ?_
  change (⟪schwartzInclusion 3 (posOpN 3 i g), schwartzInclusion 3 (posOpN 3 i g)⟫_ℂ).re = _
  rw [← inner_toMomentum hħ]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- `⟨p²⟩ = ∑ᵢ ‖pᵢ f‖²`, on the functions of the momentum. -/
lemma inner_onModes_momentumSq (hħ : 0 < ħ) (f : OneParticle modeValue) :
    (⟪diagonalInclusion modeValue f,
        diagonalInclusion modeValue (onModes (momentumSq ħ 0) f)⟫_ℂ).re =
      ∑ i, ‖schwartzInclusion 3 (posOpN 3 i (fromModes hħ f))‖ ^ 2 := by
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have h1 : ∀ i, posOpN 3 i (toMomentum hħ g) = toMomentum hħ (momOpN 3 ħ i g) := fun i => by
    have h3 : momOpN 3 ħ i g = (-I * ħ) • coordDerivCLM i g := rfl
    have h4 := congrArg ((ħ : ℂ) • ·) (momentum_toMomentum hħ i g)
    simp only [smul_smul, mul_inv_cancel₀ hħ', one_smul] at h4
    rw [h4, h3, map_smul, mul_comm]
  rw [onModes_apply, oneParticleEquiv_apply, oneParticleEquiv_apply, inner_toOneParticle,
    fromModes_toOneParticle, momentumSq, LinearMap.sum_apply, map_sum, inner_sum, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (isStateSpace_schwartz 3 hħ.ne').inner_obs (.mom i) g (momOpN 3 ħ i g)
  simp only [PiLp.zero_apply, ofReal_zero, zero_smul, sub_zero, mul_apply_eq_comp]
  rw [h1]
  refine (congrArg Complex.re h2.symm).trans ?_
  change (⟪schwartzInclusion 3 (momOpN 3 ħ i g), schwartzInclusion 3 (momOpN 3 ħ i g)⟫_ℂ).re = _
  rw [← inner_toMomentum hħ]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The Lorentz transformation of one particle, as a linear bijection of the states in `𝒮`. -/
def oneLorentz (hμ : μ ≠ 0) (hħ : 0 < ħ) (Λ : orthochronous 3) :
    OneParticle modeValue ≃ₗ[ℂ] OneParticle modeValue :=
  ((fromModes hħ).trans (lorentzCLE hμ Λ).toLinearEquiv).trans (fromModes hħ).symm

lemma fromModes_oneLorentz (hμ : μ ≠ 0) (hħ : 0 < ħ) (Λ : orthochronous 3)
    (f : OneParticle modeValue) :
    fromModes hħ (oneLorentz hμ hħ Λ f) = lorentzCLE hμ Λ (fromModes hħ f) :=
  LinearEquiv.apply_symm_apply _ _

lemma diagonalInclusion_oneLorentz (hμ : μ ≠ 0) (hħ : 0 < ħ) (Λ : orthochronous 3)
    (f : OneParticle modeValue) : diagonalInclusion modeValue (oneLorentz hμ hħ Λ f) =
      onePoincare hμ hħ (0, Λ) (diagonalInclusion modeValue f) := by
  refine (modesIsometry hħ).injective ?_
  change _ = modesIsometry hħ ((modesIsometry hħ).symm (poincare _ ħ (0, Λ) (modesIsometry hħ _)))
  rw [LinearIsometryEquiv.apply_symm_apply, ← schwartzInclusion_fromModes,
    ← schwartzInclusion_fromModes, poincare_schwartz, fromModes_oneLorentz]
  congr 1
  ext p
  rw [poincareCLM_apply, lorentzCLE_apply]
  simp [translationPhase]

/-! ### The ensembles of the field -/

variable {η : ℝ} {Λ : orthochronous 3}
  {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}

/-- **The average number of particles is the same in all frames.** -/
theorem expectation_numberOp_fieldPoincare (hμ : μ ≠ 0) (hħ : 0 < ħ) (Λ : orthochronous 3)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue)
        ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ) =
      expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ :=
  expectation_numberOp_gammaEquiv (diagonalInclusion_oneLorentz hμ hħ Λ) hρ

/-- **Proposition 9, Eq. (13), the positions**: `√X' ≤ e^η √X + sinh η (ħ/2μ) √N̄` for the sums
`X`, `X'` of the mean square positions of the particles, before and after a Lorentz transformation
with the rapidity `η`. -/
theorem sqrt_sumPositionSq_fieldPoincare_le (hμ : μ ≠ 0) (hħ : 0 < ħ) (hη : 0 ≤ η)
    (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq 0)
        ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ)).re ≤
      Real.exp η * √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq 0) ρ).re +
        Real.sinh η * (ħ / (2 * |μ|)) *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  refine sqrt_expectation_dGamma_gammaEquiv_le (diagonalInclusion_oneLorentz hμ hħ Λ)
    (isSymmetricOnS_positionSq 0).inner_onModes _ (fun f => ?_) (Real.exp_pos η).le (by positivity)
      (fun δ hδ f => ?_) hρ
  · rw [inner_onModes_positionSq hħ]
    positivity
  · rw [inner_onModes_positionSq hħ, inner_onModes_positionSq hħ, fromModes_oneLorentz,
      ← norm_fromModes hħ]
    exact sum_norm_sq_positionOp_lorentzCLE_le hμ hη hΛ hδ _

/-- **Proposition 9, Eq. (13), the momenta**: `√P' ≤ e^η √P + sinh η μ √N̄` for the sums `P`, `P'` of
the mean square momenta of the particles, before and after a Lorentz transformation with the
rapidity `η`. -/
theorem sqrt_sumMomentumSq_fieldPoincare_le (hμ : μ ≠ 0) (hħ : 0 < ħ) (hη : 0 ≤ η)
    (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' 0)
        ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ)).re ≤
      Real.exp η *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' 0) ρ).re +
        Real.sinh η * |μ| *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  refine sqrt_expectation_dGamma_gammaEquiv_le (diagonalInclusion_oneLorentz hμ hħ Λ)
    (isSymmetricOnS_momentumSq hħ.ne' 0).inner_onModes _ (fun f => ?_) (Real.exp_pos η).le
      (by positivity) (fun δ hδ f => ?_) hρ
  · rw [inner_onModes_momentumSq hħ]
    positivity
  · rw [inner_onModes_momentumSq hħ, inner_onModes_momentumSq hħ, fromModes_oneLorentz,
      ← norm_fromModes hħ]
    exact sum_norm_sq_posOpN_lorentzCLE_le hμ hη hΛ hδ _

/-! ### The observable `D` with a length `ℓ` -/

/-- `ℓ² p²/ħ² + x²/ℓ²` for one particle, on the amplitudes in the modes. -/
def oneOscillator (ħ ℓ : ℝ) : Module.End ℂ (OneParticle modeValue) :=
  (((ℓ / ħ) ^ 2 : ℝ) : ℂ) • onModes (momentumSq ħ 0) + ((ℓ⁻¹ ^ 2 : ℝ) : ℂ) • onModes (positionSq 0)

lemma isSymmetricOneBody_oneOscillator (hħ : ħ ≠ 0) (ℓ : ℝ) :
    IsSymmetricOneBody (oneOscillator ħ ℓ) :=
  IsSymmetricOneBody.smul_add_smul (isSymmetricOnS_momentumSq hħ 0).inner_onModes
    (isSymmetricOnS_positionSq 0).inner_onModes _ _

/-- **The observable `D = dΓ(ℓ² p²/ħ² + x²/ℓ²)` with the length `ℓ`.** The modes have the length
`1`. -/
def sumOscillator (hħ : ħ ≠ 0) (ℓ : ℝ) : Module.End ℂ (FockSpace modeValue) :=
  dGamma (oneOscillator ħ ℓ) (isBoundedOneBody_of_inner (isSymmetricOneBody_oneOscillator hħ ℓ))

/-- With the length of the modes it is `D`. -/
theorem sumOscillator_one (hħ : ħ ≠ 0) : sumOscillator hħ 1 = fockOp modeValue := by
  have h1 : oneOscillator ħ 1 = diagonalOp modeValue := by
    rw [← onModes_oscillator hħ, oneOscillator]
    refine LinearMap.ext fun f => ?_
    obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
    simp only [LinearMap.add_apply, LinearMap.smul_apply, onModes_apply, map_add, map_smul,
      one_div, inv_one, one_pow, ofReal_one]
  have h2 : ∀ (b : Module.End ℂ (OneParticle modeValue)) (hb : IsBoundedOneBody b),
      b = diagonalOp modeValue → dGamma b hb = fockOp modeValue := fun b hb h => by
    subst h
    exact dGamma_diagonalOp hb
  exact h2 _ _ h1

/-- `E[D|ρ] = ℓ² P/ħ² + X/ℓ²`. -/
theorem expectation_sumOscillator (hħ : ħ ≠ 0) (ℓ : ℝ)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    (expectation (incl modeValue) (incl modeValue ∘ₗ sumOscillator hħ ℓ) ρ).re =
      (ℓ / ħ) ^ 2 * (expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ 0) ρ).re +
        ℓ⁻¹ ^ 2 * (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq 0) ρ).re :=
  expectation_dGamma_smul_add_smul (isSymmetricOnS_momentumSq hħ 0).inner_onModes
    (isSymmetricOnS_positionSq 0).inner_onModes (isSymmetricOneBody_oneOscillator hħ ℓ) _ _ _ hρ rfl

/-- The triangle inequality for pairs. -/
private lemma sqrt_pair_le {x y x' y' K a b : ℝ} (hx : 0 ≤ x') (hy : 0 ≤ y') (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x' ≤ K * x + a) (h2 : y' ≤ K * y + b) :
    √(x' ^ 2 + y' ^ 2) ≤ K * √(x ^ 2 + y ^ 2) + (a + b) := by
  have h3 := norm_add_le (WithLp.toLp 2 ![K * x, K * y] : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![a, b])
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.add_apply, Real.norm_eq_abs,
    sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  have h4 : √((K * x) ^ 2 + (K * y) ^ 2) = K * √(x ^ 2 + y ^ 2) := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  have h5 : √(a ^ 2 + b ^ 2) ≤ a + b :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg ha hb]⟩
  rw [h4] at h3
  refine (Real.sqrt_le_sqrt ?_).trans (h3.trans (add_le_add_right h5 _))
  gcongr

/-- **Proposition 9, Eq. (14), the bound for `D`**, for the observable `D` with any length `ℓ > 0`:
`√E[D|ρ'] ≤ e^η √E[D|ρ] + sinh η (μℓ/ħ + ħ/(2μℓ)) √N̄`, where `ρ'` is the ensemble after a Lorentz
transformation with the rapidity `η`, and `μ = m c`. -/
theorem sqrt_sumOscillator_fieldPoincare_le (hμ : μ ≠ 0) (hħ : 0 < ħ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hη : 0 ≤ η) (hΛ : Λ.1.1 (.inl 0) (.inl 0) = Real.cosh η)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(expectation (incl modeValue) (incl modeValue ∘ₗ sumOscillator hħ.ne' ℓ)
        ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ)).re ≤
      Real.exp η *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ sumOscillator hħ.ne' ℓ) ρ).re +
        Real.sinh η * (|μ| * ℓ / ħ + ħ / (2 * |μ| * ℓ)) *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  have hμ' : 0 < |μ| := abs_pos.2 hμ
  have hρ' : IsEnsemble (incl modeValue) (fieldObs modeValue ħ)
      ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ) :=
    isEnsemble_gammaEquiv (diagonalInclusion_oneLorentz hμ hħ Λ) hρ
  have hX : ∀ {σ}, IsEnsemble (incl modeValue) (fieldObs modeValue ħ) σ →
      0 ≤ (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq 0) σ).re := fun hσ =>
    expectation_dGamma_nonneg (isSymmetricOnS_positionSq 0).inner_onModes _ (fun f => by
      rw [inner_onModes_positionSq hħ]
      positivity) hσ
  have hP : ∀ {σ}, IsEnsemble (incl modeValue) (fieldObs modeValue ħ) σ →
      0 ≤ (expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' 0) σ).re :=
    fun hσ => expectation_dGamma_nonneg (isSymmetricOnS_momentumSq hħ.ne' 0).inner_onModes _
      (fun f => by
        rw [inner_onModes_momentumSq hħ]
        positivity) hσ
  have h1 := sqrt_sumPositionSq_fieldPoincare_le hμ hħ hη hΛ hρ
  have h2 := sqrt_sumMomentumSq_fieldPoincare_le hμ hħ hη hΛ hρ
  rw [expectation_sumOscillator hħ.ne' ℓ hρ, expectation_sumOscillator hħ.ne' ℓ hρ',
    ← Real.sq_sqrt (hX hρ), ← Real.sq_sqrt (hX hρ'), ← Real.sq_sqrt (hP hρ),
    ← Real.sq_sqrt (hP hρ'), ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  set n := √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have h3 := sqrt_pair_le (K := Real.exp η)
    (x := ℓ / ħ *
      √(expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' 0) ρ).re)
    (y := ℓ⁻¹ * √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq 0) ρ).re)
    (a := ℓ / ħ * (Real.sinh η * |μ| * n)) (b := ℓ⁻¹ * (Real.sinh η * (ħ / (2 * |μ|)) * n))
    (mul_nonneg (by positivity : 0 ≤ ℓ / ħ) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity : 0 ≤ ℓ⁻¹) (Real.sqrt_nonneg _)) (Real.exp_pos η).le
    (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ℓ / ħ)).trans (le_of_eq (by ring)))
    ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ℓ⁻¹)).trans (le_of_eq (by ring)))
  refine h3.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- **Proposition 9, the bound for `D`**, in units of the length `ℓ` in `h`, and with the rapidity
of `Λ`. -/
theorem sqrt_fockOp_fieldPoincare_le (hμ : μ ≠ 0) (hħ : 0 < ħ) (Λ : orthochronous 3)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(expectation (incl modeValue) (incl modeValue ∘ₗ fockOp modeValue)
        ((fieldPoincare hμ hħ (0, Λ)).conjStarAlgEquiv ρ)).re ≤
      Real.exp (rapidity Λ) *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ fockOp modeValue) ρ).re +
        Real.sinh (rapidity Λ) * (|μ| / ħ + ħ / (2 * |μ|)) *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  have h0 : 1 ≤ Λ.1.1 (.inl 0) (.inl 0) := by
    have h1 := row_sq Λ
    have h2 : 0 ≤ ∑ k, Λ.1.1 (.inl 0) (.inr k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ Λ.1.1 (.inl 0) (.inl 0) := Λ.2
    nlinarith
  have h1 := sqrt_sumOscillator_fieldPoincare_le hμ hħ one_pos (Real.arcosh_nonneg h0)
    (Real.cosh_arcosh h0).symm hρ
  rw [sumOscillator_one, mul_one, mul_one] at h1
  exact h1

end QuantumEnsembles.FreeField
