/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.CompDiffeo
public import ForPhyslib.Relativity.MassShell
public import FreeField.OneParticle

/-!
# One relativistic particle: the Poincaré group

The states of one particle of the free scalar field of the note "The free massive scalar field as a
quantum vector space" (`book-problems/QF1/QF1.tex`) are the Schwartz functions of the momentum. This
file shows that the changes of the inertial frame act on them, for a mass `m > 0`. So all inertial
observers have the same space of states and the same ensembles of one particle.

A Poincaré transformation `x ↦ Λ x + a` is given by a Lorentz transformation `Λ` that does not
reverse the time, and a translation `a` in space and time. In a spacetime with `d` space dimensions
it acts by

`(U(a, Λ) f)(p) = e^{i a·P(p)/ħ} (E(p')/E(p))^{1/2} f(p')`,

where `P(p) = (E(p)/c, p)`, `a·P = a⁰ E(p)/c - a⃗·p`, and `p'` is the momentum with
`P(p') = Λ⁻¹ P(p)`. The square root makes the operator unitary, because `d³p/E` is invariant.
Rotations and the reflection of space are included.

**Theorem.** `U(a, Λ)` maps `𝓢(ℝᵈ)` to `𝓢(ℝᵈ)`, `U` is a representation of the group, and
`((a, Λ), ρ) ↦ U ρ U†` is a continuous action on the ensembles, which respects mixing and leaves the
entropy unchanged. The time evolution is the special case `a = (-c t, 0)`, `Λ = 1`.

**The proof.** `p'` and `E(p')/E(p)` have temperate growth as functions of `Λ` and `p` together, and
`|p|` is polynomially bounded by `|p'|`, locally uniformly in `Λ`. So the seminorms of `U(a, Λ) f`
are bounded by those of `f`, locally uniformly in `a` and `Λ`, and the criterion of
`SchwartzActions` applies.

## Main definitions

* `lorentz hμ Λ`, `translation hμ ħ a`, `poincare hμ ħ (a, Λ)`: the unitary operators on `L²(ℝᵈ)`;
  the parameter is `μ = m c`.

## Main results

* `isControlledAction_lorentz`, `isControlledAction_translation`, `isControlledAction_poincare`:
  the action on the states;
* `continuous_poincare_act`, `poincare_act_act`, `entropy_poincare_act`: **the action on the
  ensembles**. It respects mixing by `IsControlledAction.act_mix`;
* `poincare_schwartz`: the formula for `U(a, Λ) f`;
* `poincare_mul`, `poincare_one`: `U(a, Λ) U(a', Λ') = U(a + Λ a', Λ Λ')`;
* `poincare_time`: the time evolution as a special case;
* `fourMomentumOp_poincare`: the energy and the momentum transform as a vector;
* `positionOp_translation`: a translation in space by `a` moves the particle by `a`.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

variable {d : ℕ} {μ ħ : ℝ}

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝᵈ)` of complex functions of the momentum. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin d), ℂ)

/-! ### Lorentz transformations -/

lemma hasTemperateGrowth_boostMomentum_left (hμ : μ ≠ 0)
    (M : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    (boostMomentum μ M : 𝓔 → 𝓔).HasTemperateGrowth :=
  ((hasTemperateGrowth_boostMomentum (d := d) hμ).hasUniformTemperateGrowth_slice (T := Unit)
    (p := fun _ => M) fun _ => le_rfl).hasTemperateGrowth ()

/-- The change of variable `p ↦ p'` with `P(p') = Λ⁻¹ P(p)`. -/
def lorentzEquiv (μ : ℝ) (Λ : orthochronous d) :
    EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) where
  toFun := boostMomentum μ (Λ⁻¹).1.1
  invFun := boostMomentum μ Λ.1.1
  left_inv p := by
    rw [← boostMomentum_mul Λ.1 (Λ⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel]
    exact boostMomentum_one p
  right_inv p := by
    rw [← boostMomentum_mul (Λ⁻¹).1 Λ.2, ← Subgroup.coe_mul, inv_mul_cancel]
    exact boostMomentum_one p

/-- The Lorentz transformation on `𝓢(ℝᵈ)`. -/
def lorentzCLE (hμ : μ ≠ 0) (Λ : orthochronous d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  compDiffeoCLE ℂ ℂ (lorentzEquiv μ Λ) (hasTemperateGrowth_boostMomentum_left hμ _)
    (hasTemperateGrowth_boostMomentum_left hμ _)

/-- `(U(Λ) f)(p) = (E(p')/E(p))^{1/2} f(p')`. -/
lemma lorentzCLE_apply (hμ : μ ≠ 0) (Λ : orthochronous d) (f : 𝓢ₙ) (p : 𝓔) :
    lorentzCLE hμ Λ f p =
      (√(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p) / energyMomentum μ p) : ℝ) *
        f (boostMomentum μ (Λ⁻¹).1.1 p) := by
  have h1 : jacobianWeight (lorentzEquiv μ Λ) p =
      √(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p) / energyMomentum μ p) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (div_nonneg (energyMomentum_nonneg _)
      (energyMomentum_nonneg _)) (jacobianWeight_nonneg _ _), jacobianWeight_sq,
      ← abs_det_fderiv_boostMomentum hμ (Λ⁻¹).2]
    rfl
  exact (compDiffeoCLE_apply _ _ f p).trans (by rw [h1]; rfl)

lemma norm_lorentzCLE (hμ : μ ≠ 0) (Λ : orthochronous d) (f : 𝓢ₙ) :
    ‖schwartzInclusion d (lorentzCLE hμ Λ f)‖ = ‖schwartzInclusion d f‖ := by
  have h1 : ⟪(lorentzCLE hμ Λ f).toLp 2 volume, (lorentzCLE hμ Λ f).toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, f.toLp 2 volume⟫_ℂ :=
    (inner_toL2_toL2_eq (lorentzCLE hμ Λ f) (lorentzCLE hμ Λ f) volume).trans
      ((integral_inner_compDiffeoCLE volume _ _ f f).trans (inner_toL2_toL2_eq f f volume).symm)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖(lorentzCLE hμ Λ f).toLp 2 volume‖ ^ 2 = ‖f.toLp 2 volume‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The Lorentz transformation** `U(Λ)` on `L²(ℝᵈ)`. -/
def lorentz (hμ : μ ≠ 0) (Λ : orthochronous d) : L2 (Fin d) ≃ₗᵢ[ℂ] L2 (Fin d) :=
  (lorentzCLE hμ Λ).toLinearEquiv.extendOfIsometry (schwartzInclusion d) (schwartzInclusion d)
    (isStateSpace_schwartz d one_ne_zero).denseRange
    (isStateSpace_schwartz d one_ne_zero).denseRange (norm_lorentzCLE hμ Λ)

lemma lorentz_schwartz (hμ : μ ≠ 0) (Λ : orthochronous d) (f : 𝓢ₙ) :
    lorentz hμ Λ (schwartzInclusion d f) = schwartzInclusion d (lorentzCLE hμ Λ f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The entries of `Λ` and `Λ⁻¹` are bounded near any `Λ₀`. -/
lemma exists_nhds_norm_le (Λ₀ : orthochronous d) : ∃ S ∈ 𝓝 Λ₀, ∃ R : ℝ, ∀ Λ ∈ S,
    ‖(fun a b => Λ.1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)‖ ≤ R ∧
      ‖(fun a b => (Λ⁻¹).1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)‖ ≤ R := by
  have h1 : Continuous fun Λ : orthochronous d =>
      (fun a b => Λ.1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :=
    LorentzGroup.isClosedEmbedding_val.continuous.comp continuous_subtypeVal
  have h2 := h1.norm
  have h3 := (h1.comp continuous_inv).norm
  set R₁ := ‖(fun a b => Λ₀.1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)‖ + 1
  set R₂ := ‖(fun a b => (Λ₀⁻¹).1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)‖ + 1
  refine ⟨_, ((h2.tendsto Λ₀).eventually (gt_mem_nhds (lt_add_one _))).and
    ((h3.tendsto Λ₀).eventually (gt_mem_nhds (lt_add_one _))), max R₁ R₂, fun Λ hΛ => ?_⟩
  exact ⟨hΛ.1.le.trans (le_max_left _ _), hΛ.2.le.trans (le_max_right _ _)⟩

/-- The weight `(E(p')/E(p))^{1/2}` has temperate growth in `Λ` and `p` together. -/
lemma hasTemperateGrowth_weight (hμ : μ ≠ 0) :
    (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      ((energyMomentum μ (boostMomentum μ (Matrix.of x.1) x.2) ^ (1 / 2 : ℝ) *
        energyMomentum μ x.2 ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (((hasTemperateGrowth_energyMomentum_rpow hμ _).comp (hasTemperateGrowth_boostMomentum hμ)).mul
      ((hasTemperateGrowth_energyMomentum_rpow hμ _).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
          (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth))

lemma sqrt_div_eq_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a / b) = a ^ (1 / 2 : ℝ) * b ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.div_rpow ha hb, Real.rpow_neg hb, div_eq_mul_inv]

/-- **The Lorentz transformations act on the states and on the ensembles of one particle**, for a
mass `m > 0`. -/
theorem isControlledAction_lorentz (hμ : μ ≠ 0) (hħ : ħ ≠ 0) :
    IsControlledAction (schwartzInclusion d) (obsN d ħ) (lorentz (d := d) hμ) := by
  have : FirstCountableTopology (Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ))
  have : FirstCountableTopology (LorentzGroup d) :=
    LorentzGroup.isClosedEmbedding_val.isInducing.firstCountableTopology
  have : FirstCountableTopology (orthochronous d) :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  refine isControlledAction_schwartz (L := fun Λ f => lorentzCLE hμ Λ f) hħ
    (fun Λ f => (lorentz_schwartz hμ Λ f).symm) (fun Λ₀ => ?_) fun f p => ?_
  · obtain ⟨S, hS, R, hR⟩ := exists_nhds_norm_le Λ₀
    refine ⟨S, hS, ?_⟩
    have hφ := (hasTemperateGrowth_boostMomentum (d := d) hμ).hasUniformTemperateGrowth_slice
      (p := fun Λ : S => fun a b => (Λ.1⁻¹).1.1 a b) fun Λ => (hR Λ.1 Λ.2).2
    have hφ' := (hasTemperateGrowth_boostMomentum (d := d) hμ).hasUniformTemperateGrowth_slice
      (p := fun Λ : S => fun a b => Λ.1.1.1 a b) fun Λ => (hR Λ.1 Λ.2).1
    have hw := (hasTemperateGrowth_weight (d := d) hμ).hasUniformTemperateGrowth_slice
      (p := fun Λ : S => fun a b => (Λ.1⁻¹).1.1 a b) fun Λ => (hR Λ.1 Λ.2).2
    obtain ⟨k, C, hC⟩ := hφ'.2 0
    have h1 : ∀ (Λ : S) (p : 𝓔), ‖p‖ ≤ C * (1 + ‖boostMomentum μ (Λ.1⁻¹).1.1 p‖) ^ k :=
      fun Λ p => by
        have h2 := hC Λ (boostMomentum μ (Λ.1⁻¹).1.1 p)
        rw [norm_iteratedFDeriv_zero] at h2
        have h3 : boostMomentum μ Λ.1.1.1 (boostMomentum μ (Λ.1⁻¹).1.1 p) = p :=
          (lorentzEquiv μ Λ.1).left_inv p
        exact (congrArg norm h3).symm.le.trans h2
    have hcomp := isUniformlyBounded_comp (F := ℂ) hφ h1
      (L := fun Λ f => compCLM ℂ (hφ.hasTemperateGrowth Λ) ⟨k, C, h1 Λ⟩ f) fun _ _ _ => rfl
    have hmul := isUniformlyBounded_smul (F := ℂ) hw
      (L := fun Λ f => smulLeftCLM ℂ _ f) fun Λ f p =>
        smulLeftCLM_apply_apply (hw.hasTemperateGrowth Λ) f p
    refine (hmul.comp hcomp).congr fun Λ f => ?_
    ext p
    refine (smulLeftCLM_apply_apply (hw.hasTemperateGrowth Λ) _ p).trans ?_
    rw [lorentzCLE_apply, sqrt_div_eq_rpow (energyMomentum_nonneg _) (energyMomentum_nonneg _)]
    rfl
  · have h1 : Continuous fun Λ : orthochronous d =>
        (fun a b => (Λ⁻¹).1.1 a b : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :=
      LorentzGroup.isClosedEmbedding_val.continuous.comp
        (continuous_subtypeVal.comp continuous_inv)
    have h2 := (hasTemperateGrowth_boostMomentum (d := d) hμ).1.continuous.comp
      (h1.prodMk (continuous_const (y := p)))
    have h3 := (hasTemperateGrowth_weight (d := d) hμ).1.continuous.comp
      (h1.prodMk (continuous_const (y := p)))
    refine (h3.mul (f.continuous.comp h2)).congr fun Λ => ?_
    rw [lorentzCLE_apply, sqrt_div_eq_rpow (energyMomentum_nonneg _) (energyMomentum_nonneg _)]
    rfl

/-! ### Translations -/

/-- The phase `a·P(p)/ħ = (a⁰ E(p)/c - a⃗·p)/ħ`. -/
def translationPhase (μ ħ : ℝ) (q : (Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (q.1 (.inl 0) * energyMomentum μ q.2 - ∑ i, q.1 (.inr i) * q.2 i) / ħ

lemma hasTemperateGrowth_translationPhase (hμ : μ ≠ 0) :
    (translationPhase (d := d) μ ħ).HasTemperateGrowth := by
  have h1 : ∀ k, (fun q : (Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      q.1 k).HasTemperateGrowth := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin d => ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 ⊕ Fin d → ℝ)
        (EuclideanSpace ℝ (Fin d)))).hasTemperateGrowth
  have h2 : ∀ i, (fun q : (Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      q.2 i).HasTemperateGrowth := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ (Fin 1 ⊕ Fin d → ℝ)
      (EuclideanSpace ℝ (Fin d)))).hasTemperateGrowth
  have h3 : (fun q : (Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      energyMomentum μ q.2).HasTemperateGrowth :=
    (hasTemperateGrowth_energyMomentum hμ).comp (ContinuousLinearMap.snd ℝ (Fin 1 ⊕ Fin d → ℝ)
      (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  have h4 : translationPhase (d := d) μ ħ = fun q =>
      (q.1 (.inl 0) * energyMomentum μ q.2 - ∑ i, q.1 (.inr i) * q.2 i) * ħ⁻¹ :=
    funext fun q => div_eq_mul_inv _ _
  rw [h4]
  exact (((h1 _).mul h3).sub (.sum fun i _ => (h1 _).mul (h2 i))).mul (.const _)

lemma measurable_translationPhase (hμ : μ ≠ 0) (a : Fin 1 ⊕ Fin d → ℝ) :
    Measurable fun p : 𝓔 => translationPhase μ ħ (a, p) :=
  ((hasTemperateGrowth_translationPhase hμ).1.continuous.comp
    (continuous_const.prodMk continuous_id)).measurable

/-- **The translation** `U(a) = e^{i a·P/ħ}` in space and time, on `L²(ℝᵈ)`. -/
def translation (hμ : μ ≠ 0) (ħ : ℝ) (a : Fin 1 ⊕ Fin d → ℝ) : L2 (Fin d) ≃ₗᵢ[ℂ] L2 (Fin d) :=
  L2.mulEvolution (measurable_translationPhase (ħ := ħ) hμ a) (-1)

lemma coeFn_translation (hμ : μ ≠ 0) (a : Fin 1 ⊕ Fin d → ℝ) (f : L2 (Fin d)) :
    translation hμ ħ a f =ᵐ[volume] fun p => cexp (translationPhase μ ħ (a, p) * I) * f p := by
  filter_upwards [L2.coeFn_mulEvolution (measurable_translationPhase (ħ := ħ) hμ a) (-1) f] with p h
  refine h.trans ?_
  rw [lp.phase, mul_neg_one, neg_neg]

/-- **The translations in space and time act on the states and on the ensembles of one
particle.** -/
theorem isControlledAction_translation (hμ : μ ≠ 0) (hħ : ħ ≠ 0) :
    IsControlledAction (schwartzInclusion d) (obsN d ħ) (translation (d := d) hμ ħ) :=
  isControlledAction_phase hħ (hasTemperateGrowth_translationPhase hμ) (coeFn_translation hμ)

/-! ### The Poincaré group -/

/-- **The Poincaré transformation** `U(a, Λ) = U(a) U(Λ)`, on `L²(ℝᵈ)`. -/
def poincare (hμ : μ ≠ 0) (ħ : ℝ) (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d) :
    L2 (Fin d) ≃ₗᵢ[ℂ] L2 (Fin d) := (lorentz hμ g.2).trans (translation hμ ħ g.1)

/-- **The Poincaré group acts on the states and on the ensembles of one particle** with a mass
`m > 0`: the assumptions of `ControlledAction` hold. -/
theorem isControlledAction_poincare (hμ : μ ≠ 0) (hħ : ħ ≠ 0) :
    IsControlledAction (schwartzInclusion d) (obsN d ħ) (poincare (d := d) hμ ħ) :=
  ((isControlledAction_translation hμ hħ).comp continuous_fst).mul
    (isStateSpace_schwartz d hħ).denseRange
    ((isControlledAction_lorentz hμ hħ).comp continuous_snd)

/-- The Poincaré transformation on `𝓢(ℝᵈ)`. -/
def poincareCLM (hμ : μ ≠ 0) (ħ : ℝ) (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (phaseCLM (translationPhase μ ħ) g.1).comp (lorentzCLE hμ g.2).toContinuousLinearMap

/-- `(U(a, Λ) f)(p) = e^{i a·P(p)/ħ} (E(p')/E(p))^{1/2} f(p')`, where `P(p') = Λ⁻¹ P(p)`. -/
theorem poincareCLM_apply (hμ : μ ≠ 0) (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d) (f : 𝓢ₙ)
    (p : 𝓔) : poincareCLM hμ ħ g f p = cexp (translationPhase μ ħ (g.1, p) * I) *
      ((√(energyMomentum μ (boostMomentum μ (g.2⁻¹).1.1 p) / energyMomentum μ p) : ℝ) *
        f (boostMomentum μ (g.2⁻¹).1.1 p)) := by
  rw [← lorentzCLE_apply hμ]
  exact phaseCLM_apply (hasTemperateGrowth_translationPhase hμ) g.1 (lorentzCLE hμ g.2 f) p

/-- **`U(a, Λ)` maps `𝓢(ℝᵈ)` to `𝓢(ℝᵈ)`.** -/
theorem poincare_schwartz (hμ : μ ≠ 0) (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d) (f : 𝓢ₙ) :
    poincare hμ ħ g (schwartzInclusion d f) = schwartzInclusion d (poincareCLM hμ ħ g f) := by
  change translation hμ ħ g.1 (lorentz hμ g.2 (schwartzInclusion d f)) = _
  rw [lorentz_schwartz]
  refine Lp.ext ?_
  filter_upwards [coeFn_translation hμ (ħ := ħ) g.1 ((lorentzCLE hμ g.2 f).toLp 2),
    (poincareCLM hμ ħ g f).coeFn_toLp two_ne_zero volume,
        (lorentzCLE hμ g.2 f).coeFn_toLp two_ne_zero volume]
    with p h1 h2 h3
  exact h1.trans ((congrArg _ h3).trans ((phaseCLM_apply (hasTemperateGrowth_translationPhase hμ)
    g.1 (lorentzCLE hμ g.2 f) p).symm.trans h2.symm))

/-- `a·P` is invariant: `(Λ a)·P(p) = a·P(p')` for `P(p') = Λ⁻¹ P(p)`. -/
lemma translationPhase_boost (Λ : orthochronous d) (a : Fin 1 ⊕ Fin d → ℝ) (p : 𝓔) :
    translationPhase μ ħ (Λ.1.1.mulVec a, p) =
      translationPhase μ ħ (a, boostMomentum μ (Λ⁻¹).1.1 p) := by
  have h1 := mulVec_mul_sub Λ.1 a (fourMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p))
  have h2 : boostMomentum μ Λ.1.1 (boostMomentum μ (Λ⁻¹).1.1 p) = p :=
    (lorentzEquiv μ Λ).left_inv p
  rw [mulVec_fourMomentum Λ.2, h2] at h1
  exact congrArg (· / ħ) h1

/-- **The group law** on `𝓢(ℝᵈ)`. -/
theorem poincareCLM_mul (hμ : μ ≠ 0) (a a' : Fin 1 ⊕ Fin d → ℝ) (Λ Λ' : orthochronous d) (f : 𝓢ₙ) :
    poincareCLM hμ ħ (a, Λ) (poincareCLM hμ ħ (a', Λ') f) =
      poincareCLM hμ ħ (a + Λ.1.1.mulVec a', Λ * Λ') f := by
  ext p
  simp only [poincareCLM_apply]
  have h1 : boostMomentum μ ((Λ * Λ')⁻¹).1.1 p =
      boostMomentum μ (Λ'⁻¹).1.1 (boostMomentum μ (Λ⁻¹).1.1 p) := by
    rw [mul_inv_rev, Subgroup.coe_mul, boostMomentum_mul _ (Λ⁻¹).2]
  rw [h1]
  set p₁ := boostMomentum μ (Λ⁻¹).1.1 p with hp₁
  set p₂ := boostMomentum μ (Λ'⁻¹).1.1 p₁
  have h2 : translationPhase μ ħ (a + Λ.1.1.mulVec a', p) =
      translationPhase μ ħ (a, p) + translationPhase μ ħ (a', p₁) := by
    rw [hp₁, ← translationPhase_boost]
    simp only [translationPhase, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have h3 : √(energyMomentum μ p₂ / energyMomentum μ p) =
      √(energyMomentum μ p₁ / energyMomentum μ p) *
        √(energyMomentum μ p₂ / energyMomentum μ p₁) := by
    have h4 := (energyMomentum_pos hμ p₁).ne'
    rw [← Real.sqrt_mul (div_nonneg (energyMomentum_nonneg _) (energyMomentum_nonneg _))]
    congr 1
    field_simp
  rw [h2, h3, ofReal_add, add_mul, Complex.exp_add, ofReal_mul]
  ring

/-- **The group law** `U(a, Λ) U(a', Λ') = U(a + Λ a', Λ Λ')`. -/
theorem poincare_mul (hμ : μ ≠ 0) (a a' : Fin 1 ⊕ Fin d → ℝ) (Λ Λ' : orthochronous d)
    (x : L2 (Fin d)) : poincare hμ ħ (a, Λ) (poincare hμ ħ (a', Λ') x) =
      poincare hμ ħ (a + Λ.1.1.mulVec a', Λ * Λ') x := by
  refine congrFun ((isStateSpace_schwartz d one_ne_zero).denseRange.equalizer
    ((poincare hμ ħ (a, Λ)).continuous.comp (poincare hμ ħ (a', Λ')).continuous)
    (poincare hμ ħ (a + Λ.1.1.mulVec a', Λ * Λ')).continuous (funext fun f => ?_)) x
  change poincare hμ ħ (a, Λ) (poincare hμ ħ (a', Λ') (schwartzInclusion d f)) =
    poincare hμ ħ (a + Λ.1.1.mulVec a', Λ * Λ') (schwartzInclusion d f)
  rw [poincare_schwartz, poincare_schwartz, poincare_schwartz, poincareCLM_mul]

/-- `U(0, 1) = 1`. -/
theorem poincare_one (hμ : μ ≠ 0) (x : L2 (Fin d)) : poincare hμ ħ (0, 1) x = x := by
  have h1 := poincare_mul (ħ := ħ) hμ (0 : Fin 1 ⊕ Fin d → ℝ) 0 1 1 x
  rw [Matrix.mulVec_zero, add_zero, mul_one] at h1
  exact (poincare hμ ħ (0, 1)).injective h1

/-- **The time evolution is a translation in time**: `e^{-iωt} = U((-c t, 0), 1)`. -/
theorem poincare_time {c m : ℝ} (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (x : L2 (Fin d)) :
    poincare (mul_ne_zero hm hc.ne') ħ (Pi.single (.inl 0) (-(c * t)), 1) x =
      evolution d hc hm ħ t x := by
  have h1 : lorentz (mul_ne_zero hm hc.ne') 1 x = x := by
    refine congrFun ((isStateSpace_schwartz d one_ne_zero).denseRange.equalizer
      (lorentz (mul_ne_zero hm hc.ne') 1).continuous continuous_id (funext fun f => ?_)) x
    change lorentz (mul_ne_zero hm hc.ne') 1 (schwartzInclusion d f) = schwartzInclusion d f
    rw [lorentz_schwartz]
    congr 1
    ext p
    have h2 : boostMomentum (m * c) ((1 : orthochronous d)⁻¹).1.1 p = p := by
      rw [inv_one]
      exact boostMomentum_one p
    rw [lorentzCLE_apply, h2, div_self (energyMomentum_pos (mul_ne_zero hm hc.ne') p).ne',
      Real.sqrt_one, ofReal_one, one_mul]
  change translation (mul_ne_zero hm hc.ne') ħ _ (lorentz (mul_ne_zero hm hc.ne') 1 x) = _
  rw [h1]
  refine Lp.ext ?_
  filter_upwards [coeFn_translation (ħ := ħ) (mul_ne_zero hm hc.ne')
    (Pi.single (.inl 0) (-(c * t)) : Fin 1 ⊕ Fin d → ℝ) x, coeFn_evolution (ħ := ħ) hc hm t x]
    with p h3 h4
  rw [h3, h4]
  congr 4
  simp only [translationPhase, Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true,
    Pi.single_eq_of_ne, zero_mul, Finset.sum_const_zero, sub_zero, frequency, energy_eq hc.le]
  ring

/-- The components of the energy-momentum vector of the particle, as operators: `P⁰ = E/c` and the
momentum. -/
def fourMomentumOp (μ : ℝ) (α : Fin 1 ⊕ Fin d) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (smulLeftCLM ℂ fun p : EuclideanSpace ℝ (Fin d) => ((fourMomentum μ p α : ℝ) : ℂ)).toLinearMap

lemma fourMomentumOp_apply (hμ : μ ≠ 0) (α : Fin 1 ⊕ Fin d) (f : 𝓢ₙ) (p : 𝓔) :
    fourMomentumOp μ α f p = (fourMomentum μ p α : ℝ) * f p := by
  have h1 : (fun p : 𝓔 => fourMomentum μ p α).HasTemperateGrowth := by
    cases α with
    | inl i => exact hasTemperateGrowth_energyMomentum hμ
    | inr i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  exact smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp h1) f p

/-- **The energy and the momentum transform as a vector**:
`P^α U(a, Λ) = U(a, Λ) ∑_β Λ^α_β P^β`. -/
theorem fourMomentumOp_poincare (hμ : μ ≠ 0) (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d)
    (α : Fin 1 ⊕ Fin d) (f : 𝓢ₙ) : fourMomentumOp μ α (poincareCLM hμ ħ g f) =
      poincareCLM hμ ħ g (∑ β, (g.2.1.1 α β : ℂ) • fourMomentumOp μ β f) := by
  ext p
  have h1 : boostMomentum μ g.2.1.1 (boostMomentum μ (g.2⁻¹).1.1 p) = p :=
    (lorentzEquiv μ g.2).left_inv p
  have h2 : fourMomentum μ p α =
      ∑ β, g.2.1.1 α β * fourMomentum μ (boostMomentum μ (g.2⁻¹).1.1 p) β := by
    conv_lhs => rw [← h1, ← mulVec_fourMomentum g.2.2]
    rfl
  have h3 : ∀ q : 𝓔, (∑ β, (g.2.1.1 α β : ℂ) • fourMomentumOp μ β f : 𝓢ₙ) q =
      ((∑ β, g.2.1.1 α β * fourMomentum μ q β : ℝ) : ℂ) * f q := fun q => by
    rw [_root_.sum_apply, ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [_root_.smul_apply, fourMomentumOp_apply hμ, smul_eq_mul, ofReal_mul, mul_assoc]
  rw [fourMomentumOp_apply hμ, poincareCLM_apply, poincareCLM_apply, h3, h2]
  ring
/-- **A translation in space by `a` moves the particle by `a`**: `xᵢ U(a) f = U(a) (xᵢ + aᵢ) f`. -/
theorem positionOp_translation (hμ : μ ≠ 0) (hħ : ħ ≠ 0) (a : Fin 1 ⊕ Fin d → ℝ)
    (ha : a (.inl 0) = 0) (i : Fin d) (f : 𝓢ₙ) :
    positionOp d ħ i (phaseCLM (translationPhase μ ħ) a f) =
      phaseCLM (translationPhase μ ħ) a (positionOp d ħ i f + (a (.inr i) : ℂ) • f) := by
  ext p
  let L : 𝓔 →L[ℝ] ℝ := (-ħ⁻¹) • ∑ k, a (.inr k) • EuclideanSpace.proj (𝕜 := ℝ) k
  have h1 : (fun p : 𝓔 => translationPhase μ ħ (a, p)) = L := funext fun p => by
    change (a (.inl 0) * energyMomentum μ p - ∑ k, a (.inr k) * p k) / ħ =
      -ħ⁻¹ * (∑ k, a (.inr k) • (EuclideanSpace.proj (𝕜 := ℝ) k : 𝓔 →L[ℝ] ℝ)) p
    rw [ha, _root_.sum_apply]
    simp only [_root_.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    ring
  have hL : HasFDerivAt (fun p : 𝓔 => translationPhase μ ħ (a, p)) L p := by
    rw [h1]
    exact L.hasFDerivAt
  have h2 : L (unitVec d i) = -ħ⁻¹ * a (.inr i) := by
    change -ħ⁻¹ * (∑ k, a (.inr k) • (EuclideanSpace.proj (𝕜 := ℝ) k : 𝓔 →L[ℝ] ℝ)) _ = _
    rw [_root_.sum_apply]
    congr 1
    simp [unitVec, PiLp.single_apply]
  refine (positionOp_phaseCLM (hasTemperateGrowth_translationPhase hμ) i a f hL).trans ?_
  rw [phaseCLM_apply (hasTemperateGrowth_translationPhase hμ), h2]
  congr 1
  change _ = positionOp d ħ i f p + (a (.inr i) : ℂ) * f p
  have h3 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  push_cast
  field_simp
  ring

/-! ### The action on the ensembles -/

/-- **All inertial observers have the same ensembles.** The map `((a, Λ), ρ) ↦ U ρ U†` is continuous
for `τ_V`. -/
theorem continuous_poincare_act (hμ : μ ≠ 0) (hħ : ħ ≠ 0) :
    Continuous fun q : ((Fin 1 ⊕ Fin d → ℝ) × orthochronous d) ×
      Ensembles (schwartzInclusion d) (obsN d ħ) =>
        (isControlledAction_poincare hμ hħ).act (isStateSpace_schwartz d hħ) q.1 q.2 :=
  (isControlledAction_poincare hμ hħ).continuous_act (isStateSpace_schwartz d hħ)

/-- The action of the Poincaré group on the ensembles: `(a, Λ)` after `(a', Λ')` is
`(a + Λ a', Λ Λ')`. -/
theorem poincare_act_act (hμ : μ ≠ 0) (hħ : ħ ≠ 0) (a a' : Fin 1 ⊕ Fin d → ℝ)
    (Λ Λ' : orthochronous d) (ρ : Ensembles (schwartzInclusion d) (obsN d ħ)) :
    (isControlledAction_poincare hμ hħ).act (isStateSpace_schwartz d hħ) (a, Λ)
      ((isControlledAction_poincare hμ hħ).act (isStateSpace_schwartz d hħ) (a', Λ') ρ) =
        (isControlledAction_poincare hμ hħ).act (isStateSpace_schwartz d hħ)
          (a + Λ.1.1.mulVec a', Λ * Λ') ρ :=
  (isControlledAction_poincare hμ hħ).act_act _ (poincare_mul hμ a a' Λ Λ') ρ

/-- The entropy is the same for all inertial observers. -/
theorem entropy_poincare_act (hμ : μ ≠ 0) (hħ : ħ ≠ 0)
    (g : (Fin 1 ⊕ Fin d → ℝ) × orthochronous d)
    (ρ : Ensembles (schwartzInclusion d) (obsN d ħ)) :
    vonNeumannEntropy ((isControlledAction_poincare hμ hħ).act (isStateSpace_schwartz d hħ) g ρ).1 =
      vonNeumannEntropy ρ.1 :=
  (isControlledAction_poincare hμ hħ).entropy_act (isStateSpace_schwartz d hħ) g ρ

end QuantumEnsembles.FreeField
