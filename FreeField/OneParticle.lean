/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Function.L2Multiplication
public import ForPhyslib.Relativity.Energy
public import QuantumEnsembles.SchwartzActions

/-!
# One relativistic particle: the energy and the time evolution

The free scalar field of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`) describes identical particles with the mass `m > 0` and the energy
`ħω(p) = √(c² p² + m² c⁴)`. This file has the facts about one particle.

**The states** are the Schwartz functions `f` of the momentum `p ∈ ℝⁿ`; `|f(p)|²` is the probability
density of the momentum. The position is `x = iħ ∇ₚ`. In the notation of the file `Schwartz` the
defining observables are `posOpN n i`, the multiplication by `pᵢ`, and `momOpN n ħ i = -iħ ∂/∂pᵢ`,
which is `-xᵢ`.

**The energy.** For `m > 0` the powers `ωʳ`, `r ∈ ℝ`, and `e^{-iωt}` map `𝓢(ℝⁿ)` to `𝓢(ℝⁿ)`. This
is the fact on one particle in the proof of Proposition 14 of the note, where `ω^{±1/2}` relates the
field at a fixed time to the modes. `ωʳ` maps real functions of the position to real ones.

**The time evolution** `U(t) = e^{-iωt}` maps `𝓢(ℝⁿ)` to itself, and it acts continuously on the
ensembles. The assumptions of Proposition 16 of `QM3-op3` do not cover it: the position at the time
`t` is `x + t v` with the velocity `v = c² p / (ħω)`, and `v` is not a polynomial of the momentum.
The Schrödinger equation holds in the topology of `𝓢(ℝⁿ)`.

**The speed limit.** Since `|v| < c`, the spread of the state grows at most with the speed of light:
`⟨h⟩ₜ^{1/2} ≤ ⟨h⟩₀^{1/2} + c |t| / ℓ` for a normalized state, where `h = ℓ² p²/ħ² + x²/ℓ²`.

## Main definitions

* `frequency c m ħ p = ω(p)`: the energy divided by `ħ`;
* `omegaPow c m ħ r`: the operator `ωʳ` on `𝓢(ℝⁿ)`; `particleEnergy c m`: the operator `ħω`;
* `evolution c m ħ t`: the unitary operator `e^{-iωt}` on `L²(ℝⁿ)`; `evolutionGroup`: the group;
* `positionOp ħ i = iħ ∂/∂pᵢ`, `velocityOp c m i`: the position and the velocity;
* `oscillatorMean ℓ ħ f = ⟨f, h f⟩`.

## Main results

* `omegaPow_omegaPow`, `inner_omegaPow`, `omegaPow_conj_neg`: `ωʳ ωˢ = ω^{r+s}`, `ωʳ` is symmetric
  and real;
* `isControlledAction_evolution`: **the time evolution acts continuously on the ensembles**;
* `isGeneratedOn_evolution`, `isSelfAdjoint_particleEnergy`: the energy generates it, and is a
  generator;
* `hasDerivAt_evolution`: the Schrödinger equation in the topology of `𝓢(ℝⁿ)`;
* `positionOp_phaseCLM`: `x e^{iθ} = e^{iθ} (x - ħ ∇θ)`;
  `positionOp_evolution`: `x U(t) = U(t) (x + t v)`;
* `sqrt_oscillatorMean_evolution_le`: **the speed limit**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap LineDeriv ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

variable {n : ℕ} {c m ħ : ℝ}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions of the momentum. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-! ### The powers of the energy -/

/-- The frequency `ω(p) = √(c² p² + m² c⁴) / ħ`. -/
def frequency (c m ħ : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ := energy c m p / ħ

lemma frequency_pos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (p : EuclideanSpace ℝ (Fin n)) :
    0 < frequency c m ħ p := div_pos (energy_pos hc hm p) hħ

@[simp] lemma frequency_neg (p : EuclideanSpace ℝ (Fin n)) :
    frequency c m ħ (-p) = frequency c m ħ p := by
  rw [frequency, energy_neg, frequency]

lemma hasTemperateGrowth_frequency_rpow (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin n) => frequency c m ħ p ^ r).HasTemperateGrowth := by
  have h1 : (fun p : EuclideanSpace ℝ (Fin n) => frequency c m ħ p ^ r) =
      fun p => energy c m p ^ r * (ħ ^ r)⁻¹ :=
    funext fun p => by rw [frequency, Real.div_rpow (energy_pos hc hm p).le hħ.le, div_eq_mul_inv]
  rw [h1]
  exact (hasTemperateGrowth_energy_rpow hc hm r).mul (.const _)

lemma hasTemperateGrowth_frequency (hc : 0 < c) (hm : m ≠ 0) :
    (frequency c m ħ : EuclideanSpace ℝ (Fin n) → ℝ).HasTemperateGrowth := by
  have h1 : (frequency c m ħ : EuclideanSpace ℝ (Fin n) → ℝ) = fun p => energy c m p * ħ⁻¹ :=
    funext fun p => div_eq_mul_inv _ _
  rw [h1]
  exact (hasTemperateGrowth_energy hc hm).mul (.const _)

/-- The operator `ωʳ` on `𝓢(ℝⁿ)`. -/
def omegaPow (n : ℕ) (c m ħ r : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  smulLeftCLM ℂ fun p => ((frequency c m ħ p ^ r : ℝ) : ℂ)

/-- **`ωʳ` maps `𝓢(ℝⁿ)` to `𝓢(ℝⁿ)`**, for a particle with a mass. -/
lemma omegaPow_apply (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (f : 𝓢ₙ)
    (p : EuclideanSpace ℝ (Fin n)) :
    omegaPow n c m ħ r f p = ((frequency c m ħ p ^ r : ℝ) : ℂ) * f p :=
  smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_frequency_rpow hc hm hħ r)) f p

lemma omegaPow_zero (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (f : 𝓢ₙ) :
    omegaPow n c m ħ 0 f = f := by
  ext p
  rw [omegaPow_apply hc hm hħ, Real.rpow_zero, ofReal_one, one_mul]

/-- `ωʳ ωˢ = ω^{r+s}`. In particular `ω^{-1/2}` and `ω^{1/2}` are inverse to each other. -/
theorem omegaPow_omegaPow (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r s : ℝ) (f : 𝓢ₙ) :
    omegaPow n c m ħ r (omegaPow n c m ħ s f) = omegaPow n c m ħ (r + s) f := by
  ext p
  rw [omegaPow_apply hc hm hħ, omegaPow_apply hc hm hħ, omegaPow_apply hc hm hħ,
    Real.rpow_add (frequency_pos hc hm hħ p), ofReal_mul, mul_assoc]

/-- `ωʳ` is symmetric. -/
theorem inner_omegaPow (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (f g : 𝓢ₙ) :
    ⟪schwartzInclusion n (omegaPow n c m ħ r f), schwartzInclusion n g⟫_ℂ =
      ⟪schwartzInclusion n f, schwartzInclusion n (omegaPow n c m ħ r g)⟫_ℂ := by
  change ⟪(omegaPow n c m ħ r f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (omegaPow n c m ħ r g).toLp 2⟫_ℂ
  refine (inner_toL2_toL2_eq (omegaPow n c m ħ r f) g volume).trans
    (Eq.trans ?_ (inner_toL2_toL2_eq f (omegaPow n c m ħ r g) volume).symm)
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [omegaPow_apply hc hm hħ, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

/-- **`ωʳ` maps real functions of the position to real ones.** In terms of the momentum, a function
of the position is real if `f(-p)` is the complex conjugate of `f(p)`. -/
theorem omegaPow_conj_neg (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) {f : 𝓢ₙ}
    (hf : ∀ p, f (-p) = conj (f p)) (p : EuclideanSpace ℝ (Fin n)) :
    omegaPow n c m ħ r f (-p) = conj (omegaPow n c m ħ r f p) := by
  rw [omegaPow_apply hc hm hħ, omegaPow_apply hc hm hħ, frequency_neg, hf, map_mul, conj_ofReal]

/-- The energy `ħω = √(c² p² + m² c⁴)` of the particle, as an operator on `𝓢(ℝⁿ)`. -/
def particleEnergy (n : ℕ) (c m : ℝ) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (smulLeftCLM ℂ fun p => (energy c m p : ℂ)).toLinearMap

lemma particleEnergy_apply (hc : 0 < c) (hm : m ≠ 0) (f : 𝓢ₙ) (p : EuclideanSpace ℝ (Fin n)) :
    particleEnergy n c m f p = energy c m p * f p :=
  smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_energy hc hm)) f p

/-! ### The time evolution -/

lemma measurable_frequency (hc : 0 < c) (hm : m ≠ 0) :
    Measurable (frequency c m ħ : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (hasTemperateGrowth_frequency hc hm).1.continuous.measurable

/-- **The time evolution** `U(t) = e^{-iωt}` of one particle, on `L²(ℝⁿ)`. -/
def evolution (n : ℕ) (hc : 0 < c) (hm : m ≠ 0) (ħ t : ℝ) : L2 (Fin n) ≃ₗᵢ[ℂ] L2 (Fin n) :=
  L2.mulEvolution (measurable_frequency (ħ := ħ) hc hm) t

lemma coeFn_evolution (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (f : L2 (Fin n)) :
    evolution n hc hm ħ t f =ᵐ[volume]
      fun p => cexp ((-(frequency c m ħ p * t) : ℝ) * I) * f p :=
  L2.coeFn_mulEvolution _ t f

lemma hasTemperateGrowth_neg_frequency_mul (hc : 0 < c) (hm : m ≠ 0) :
    (fun q : ℝ × EuclideanSpace ℝ (Fin n) => -(frequency c m ħ q.2 * q.1)).HasTemperateGrowth := by
  have h1 : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => frequency c m ħ q.2).HasTemperateGrowth :=
    (hasTemperateGrowth_frequency hc hm).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasTemperateGrowth
  exact (h1.mul (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasTemperateGrowth).neg

/-- **The time evolution of a relativistic particle acts continuously on the ensembles**, for
`m > 0`: it satisfies the assumptions of `ControlledAction`. So `(t, ρ) ↦ U(t) ρ U(t)†` is
continuous for `τ_V`, respects mixing and leaves the entropy unchanged. -/
theorem isControlledAction_evolution (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    IsControlledAction (schwartzInclusion n) (obsN n ħ) (evolution n hc hm ħ) :=
  isControlledAction_phase hħ (hasTemperateGrowth_neg_frequency_mul hc hm)
    fun t f => coeFn_evolution hc hm t f

/-- The time evolution as a strongly continuous unitary group. -/
def evolutionGroup (n : ℕ) (hc : 0 < c) (hm : m ≠ 0) (ħ : ℝ) :
    StronglyContinuousUnitaryGroup (L2 (Fin n)) where
  toFun t := (evolution n hc hm ħ t).toContinuousLinearEquiv
  mem_unitary t := (Unitary.linearIsometryEquiv.symm (evolution n hc hm ħ t)).2
  map_zero := ContinuousLinearMap.ext fun f =>
    congrArg (fun e : L2 (Fin n) ≃ₗᵢ[ℂ] L2 (Fin n) => e f) (L2.mulEvolution_zero _)
  map_add s t := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    change evolution n hc hm ħ (s + t) f =ᵐ[volume] evolution n hc hm ħ s (evolution n hc hm ħ t f)
    filter_upwards [coeFn_evolution hc hm (ħ := ħ) (s + t) f, coeFn_evolution hc hm (ħ := ħ) t f,
      coeFn_evolution hc hm (ħ := ħ) s (evolution n hc hm ħ t f)] with p h1 h2 h3
    rw [h1, h3, h2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  continuous_apply f := by
    rcases eq_or_ne ħ 0 with rfl | hħ
    · have h1 : ∀ t, evolution n hc hm 0 t f = f := fun t => Lp.ext <| by
        filter_upwards [coeFn_evolution hc hm (ħ := 0) t f] with p h
        simpa [frequency] using h
      exact continuous_const.congr fun t => (h1 t).symm
    · exact (isControlledAction_evolution hc hm hħ).continuous_apply_all
        (isStateSpace_schwartz n hħ).denseRange f

lemma evolutionGroup_apply (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (f : L2 (Fin n)) :
    evolutionGroup n hc hm ħ t f = evolution n hc hm ħ t f := rfl

lemma groupEquiv_evolutionGroup (hc : 0 < c) (hm : m ≠ 0) :
    groupEquiv (evolutionGroup n hc hm ħ) = evolution n hc hm ħ :=
  funext fun _ => LinearIsometryEquiv.ext fun _ => rfl

/-- **The energy generates the time evolution** on `𝓢(ℝⁿ)`. -/
theorem isGeneratedOn_evolution (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    IsGeneratedOn ħ (schwartzInclusion n) (particleEnergy n c m) (evolutionGroup n hc hm ħ) where
  exists_eq t f := (isControlledAction_evolution hc hm hħ).exists_eq t f
  hasDerivAt_zero f := by
    have hE : ∀ᵐ p, ((particleEnergy n c m f).toLp 2 volume : L2 (Fin n)) p =
        energy c m p * f p := by
      filter_upwards [(particleEnergy n c m f).coeFn_toLp two_ne_zero volume] with p hp
      rw [hp, particleEnergy_apply hc hm]
    have hf : (f.toLp 2 volume : L2 (Fin n)) ∈
        L2.mulDomain (μ := volume) (frequency c m ħ) := by
      refine (((Lp.memLp ((particleEnergy n c m f).toLp 2 volume)).const_mul (ħ : ℂ)⁻¹)).ae_eq ?_
      filter_upwards [hE, f.coeFn_toLp two_ne_zero volume] with p h1 h2
      rw [h1, h2, frequency]
      push_cast
      ring
    refine (L2.hasDerivAt_mulEvolution (measurable_frequency hc hm) hf 0).congr_deriv ?_
    refine Lp.ext ?_
    have h0 := (L2.mulEvolution_mem_mulDomain_iff (measurable_frequency (ħ := ħ) hc hm) 0).2 hf
    filter_upwards [hE, f.coeFn_toLp two_ne_zero volume,
      Lp.coeFn_neg (I • L2.mulOp (frequency c m ħ) ⟨_, h0⟩),
      Lp.coeFn_smul I (L2.mulOp (frequency c m ħ) ⟨_, h0⟩),
      L2.coeFn_mulOp (frequency c m ħ) ⟨_, h0⟩,
      Lp.coeFn_smul (I * ħ : ℂ)⁻¹ ((particleEnergy n c m f).toLp 2 volume)]
      with p h1 h2 h3 h4 h5 h6
    refine h3.trans (Eq.trans ?_ h6.symm)
    rw [Pi.neg_apply, h4, Pi.smul_apply, h5, Pi.smul_apply, h1]
    simp only [L2.mulEvolution_zero, LinearIsometryEquiv.coe_refl, id_eq]
    rw [h2, frequency, smul_eq_mul, smul_eq_mul, mul_inv, inv_I]
    push_cast
    ring

/-- **The energy is a generator** on `𝓢(ℝⁿ)`: its closure is self-adjoint. -/
theorem isSelfAdjoint_particleEnergy (hc : 0 < c) (hm : m ≠ 0) :
    IsSelfAdjoint (closureOp (schwartzInclusion n) (schwartzInclusion n ∘ₗ particleEnergy n c m)) :=
  (isGeneratedOn_evolution hc hm one_ne_zero).isSelfAdjoint one_ne_zero
    (isStateSpace_schwartz n one_ne_zero).denseRange

/-- The operator `e^{-iωt}` on `𝓢(ℝⁿ)`. -/
def evolutionCLM (n : ℕ) (c m ħ t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  phaseCLM (fun q => -(frequency c m ħ q.2 * q.1)) t

lemma evolutionCLM_apply (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (f : 𝓢ₙ)
    (p : EuclideanSpace ℝ (Fin n)) :
    evolutionCLM n c m ħ t f p = cexp ((-(frequency c m ħ p * t) : ℝ) * I) * f p :=
  phaseCLM_apply (hasTemperateGrowth_neg_frequency_mul hc hm) t f p

/-- **`e^{-iωt}` maps `𝓢(ℝⁿ)` to `𝓢(ℝⁿ)`.** -/
lemma toLp_evolutionCLM (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (f : 𝓢ₙ) :
    schwartzInclusion n (evolutionCLM n c m ħ t f) =
      evolution n hc hm ħ t (schwartzInclusion n f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_evolution hc hm (ħ := ħ) t (f.toLp 2),
    (evolutionCLM n c m ħ t f).coeFn_toLp two_ne_zero volume,
        f.coeFn_toLp two_ne_zero volume] with p h1 h2 h3
  exact (h2.trans (evolutionCLM_apply hc hm t f p)).trans ((congrArg _ h3.symm).trans h1.symm)

/-- **The Schrödinger equation holds in the topology of `𝓢(ℝⁿ)`**: for every polynomial `D` of the
defining observables, `d/dt D U(t) f = D H U(t) f / (iħ)`. -/
theorem hasDerivAt_evolution (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0) (f : 𝓢ₙ) (t : ℝ)
    {D : Module.End ℂ 𝓢ₙ} (hD : D ∈ algebra (obsN n ħ)) :
    HasDerivAt (fun s => schwartzInclusion n (D (evolutionCLM n c m ħ s f)))
      ((I * ħ)⁻¹ • schwartzInclusion n (D (particleEnergy n c m (evolutionCLM n c m ħ t f)))) t :=
  (isGeneratedOn_evolution hc hm hħ).hasDerivAt_orbit hħ
    (groupEquiv_evolutionGroup hc hm ▸ isControlledAction_evolution hc hm hħ)
    (isStateSpace_schwartz n hħ)
    (fun s => toLp_evolutionCLM hc hm s f) t hD

/-! ### Position and velocity -/

/-- The position `xᵢ = iħ ∂/∂pᵢ` of the particle. -/
def positionOp (n : ℕ) (ħ : ℝ) (i : Fin n) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  -momOpN n ħ i

/-- The velocity `vᵢ = c² pᵢ / (ħω)` of the particle. -/
def velocityOp (n : ℕ) (c m : ℝ) (i : Fin n) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (smulLeftCLM ℂ fun p : EuclideanSpace ℝ (Fin n) => ((velocity c m p i : ℝ) : ℂ)).toLinearMap

lemma positionOp_apply (i : Fin n) (f : 𝓢ₙ) (p : EuclideanSpace ℝ (Fin n)) :
    positionOp n ħ i f p = I * ħ * fderiv ℝ f p (unitVec n i) := by
  change -((-I * ħ) • ∂_{unitVec n i} f p) = _
  rw [lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  ring

lemma velocityOp_apply (hc : 0 < c) (hm : m ≠ 0) (i : Fin n) (f : 𝓢ₙ)
    (p : EuclideanSpace ℝ (Fin n)) : velocityOp n c m i f p = (velocity c m p i : ℝ) * f p := by
  have h1 : (fun p : EuclideanSpace ℝ (Fin n) => velocity c m p i) =
      fun p => c ^ 2 * energy c m p ^ (-1 : ℝ) * p i := funext fun p => by
    rw [velocity, PiLp.smul_apply, smul_eq_mul, Real.rpow_neg_one, div_eq_mul_inv]
  have h2 : (fun p : EuclideanSpace ℝ (Fin n) => velocity c m p i).HasTemperateGrowth := by
    rw [h1]
    exact ((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_energy_rpow hc hm _)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  exact smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp h2) f p

/-- **The position after a multiplication by a phase**: `xᵢ e^{iθ} f = e^{iθ} (xᵢ - ħ ∂θ/∂pᵢ) f`. -/
lemma positionOp_phaseCLM {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ : P × EuclideanSpace ℝ (Fin n) → ℝ} (hθ : θ.HasTemperateGrowth) (i : Fin n) (t : P) (f : 𝓢ₙ)
    {p : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun p => θ (t, p)) L p) :
    positionOp n ħ i (phaseCLM θ t f) p = cexp (θ (t, p) * I) *
      (positionOp n ħ i f p - (ħ * L (unitVec n i) : ℝ) * f p) := by
  have h1 : (phaseCLM θ t f : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun p => cexp (θ (t, p) * I) * f p := funext (phaseCLM_apply hθ t f)
  have h3 := (((Complex.ofRealCLM.hasFDerivAt.comp p hL).mul_const I).cexp).mul
    (f.hasFDerivAt (x := p))
  rw [positionOp_apply, h1]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ => I * ħ * L (unitVec n i))
    h3.fderiv).trans ?_
  rw [positionOp_apply]
  change I * ħ * (cexp (θ (t, p) * I) * fderiv ℝ f p (unitVec n i) +
    f p * (cexp (θ (t, p) * I) * (I * ((L (unitVec n i) : ℝ) : ℂ)))) = _
  push_cast
  linear_combination (cexp (θ (t, p) * I) * ħ * L (unitVec n i) * f p) * I_sq

/-- **The position at the time `t` is `x + t v`**: `xᵢ U(t) f = U(t) (xᵢ + t vᵢ) f`. -/
theorem positionOp_evolution (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0) (i : Fin n) (t : ℝ) (f : 𝓢ₙ) :
    positionOp n ħ i (evolutionCLM n c m ħ t f) =
      evolutionCLM n c m ħ t (positionOp n ħ i f + (t : ℂ) • velocityOp n c m i f) := by
  ext p
  have hω : HasFDerivAt (fun p => (-(frequency c m ħ p * t) : ℝ))
      ((-(t / ħ)) • innerSL ℝ (velocity c m p)) p := by
    have h2 := (hasFDerivAt_energy hc hm p).const_mul (-(t / ħ))
    refine h2.congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp only [frequency]
    ring
  have h4 : (positionOp n ħ i f + (t : ℂ) • velocityOp n c m i f) p =
      positionOp n ħ i f p + t * ((velocity c m p i : ℝ) * f p) := by
    rw [← velocityOp_apply hc hm]
    rfl
  have h5 : ((-(t / ħ)) • innerSL ℝ (velocity c m p)) (unitVec n i) =
      -(t / ħ) * velocity c m p i := by
    simp [unitVec, EuclideanSpace.inner_single_right]
  refine (positionOp_phaseCLM (hasTemperateGrowth_neg_frequency_mul hc hm) i t f hω).trans ?_
  rw [evolutionCLM_apply hc hm, h4, h5]
  have h6 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  push_cast
  field_simp
  ring

/-- The momentum does not change: `pᵢ U(t) f = U(t) pᵢ f`. -/
theorem posOpN_evolution (hc : 0 < c) (hm : m ≠ 0) (i : Fin n) (t : ℝ) (f : 𝓢ₙ) :
    posOpN n i (evolutionCLM n c m ħ t f) = evolutionCLM n c m ħ t (posOpN n i f) := by
  ext p
  rw [posOpN_apply, evolutionCLM_apply hc hm, evolutionCLM_apply hc hm, posOpN_apply]
  ring

lemma norm_evolutionCLM (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (f : 𝓢ₙ) :
    ‖schwartzInclusion n (evolutionCLM n c m ħ t f)‖ = ‖schwartzInclusion n f‖ := by
  rw [toLp_evolutionCLM hc hm, LinearIsometryEquiv.norm_map]

/-! ### The speed limit -/

/-- **The speed is less than `c`**: `∑ᵢ ‖vᵢ f‖² ≤ c² ‖f‖²`. -/
theorem sum_norm_velocityOp_le (hc : 0 < c) (hm : m ≠ 0) (f : 𝓢ₙ) :
    ∑ i, ‖schwartzInclusion n (velocityOp n c m i f)‖ ^ 2 ≤
      c ^ 2 * ‖schwartzInclusion n f‖ ^ 2 := by
  have hint : ∀ g : 𝓢ₙ, Integrable (fun p => ‖g p‖ ^ 2) (volume : Measure _) := fun g =>
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1 (g.memLp 2 two_ne_zero
        volume)
  have hnorm : ∀ g : 𝓢ₙ, ‖schwartzInclusion n g‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 := fun g => by
    rw [L2.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp two_ne_zero volume] with p hp
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp
  simp only [hnorm]
  rw [← integral_finsetSum _ fun i _ => hint _, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => hint _) ((hint f).const_mul _)
    fun p => ?_
  simp only [velocityOp_apply hc hm, norm_mul, mul_pow, Complex.norm_real, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← EuclideanSpace.norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_velocity_lt hc hm p).le 2

/-- The observable `h = ℓ² p²/ħ² + x²/ℓ²`, for a length `ℓ`. -/
def oscillator (n : ℕ) (ℓ ħ : ℝ) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ i, ((((ℓ / ħ) ^ 2 : ℝ) : ℂ) • (posOpN n i * posOpN n i) +
    (((ℓ⁻¹) ^ 2 : ℝ) : ℂ) • (positionOp n ħ i * positionOp n ħ i))

/-- The mean `⟨f, h f⟩ = ∑ᵢ (ℓ²/ħ² ‖pᵢ f‖² + ‖xᵢ f‖²/ℓ²)`. -/
theorem inner_oscillator (hħ : ħ ≠ 0) (ℓ : ℝ) (f : 𝓢ₙ) :
    ⟪schwartzInclusion n f, schwartzInclusion n (oscillator n ℓ ħ f)⟫_ℂ =
      ((∑ i, ((ℓ / ħ) ^ 2 * ‖schwartzInclusion n (posOpN n i f)‖ ^ 2 +
        (ℓ⁻¹) ^ 2 * ‖schwartzInclusion n (positionOp n ħ i f)‖ ^ 2) : ℝ) : ℂ) := by
  have hx : ∀ i (g g' : 𝓢ₙ), ⟪schwartzInclusion n g, schwartzInclusion n (posOpN n i g')⟫_ℂ =
      ⟪schwartzInclusion n (posOpN n i g), schwartzInclusion n g'⟫_ℂ := fun i g g' =>
    ((isStateSpace_schwartz n one_ne_zero).inner_obs (.pos i) g g').symm
  have hp : ∀ i (g g' : 𝓢ₙ), ⟪schwartzInclusion n g, schwartzInclusion n (positionOp n ħ i g')⟫_ℂ =
      ⟪schwartzInclusion n (positionOp n ħ i g), schwartzInclusion n g'⟫_ℂ := fun i g g' => by
    have h1 : ⟪schwartzInclusion n (momOpN n ħ i g), schwartzInclusion n g'⟫_ℂ =
        ⟪schwartzInclusion n g, schwartzInclusion n (momOpN n ħ i g')⟫_ℂ :=
      (isStateSpace_schwartz n hħ).inner_obs (.mom i) g g'
    rw [positionOp, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg, inner_neg_right,
      inner_neg_left, h1]
  rw [oscillator, LinearMap.sum_apply, map_sum, inner_sum, ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
    inner_smul_right, hx, hp, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Minkowski's inequality for finite families of vectors. -/
lemma sqrt_sum_norm_add_sq_le {κ H : Type*} [Fintype κ] [NormedAddCommGroup H] (a b : κ → H) :
    √(∑ k, ‖a k + b k‖ ^ 2) ≤ √(∑ k, ‖a k‖ ^ 2) + √(∑ k, ‖b k‖ ^ 2) := by
  have h1 := norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  simpa only [PiLp.norm_eq_of_L2, PiLp.add_apply] using h1

/-- **The speed limit.** `⟨h⟩ₜ^{1/2} ≤ ⟨h⟩₀^{1/2} + (c |t| / ℓ) ‖f‖`: the spread of the state grows
at most with the speed of light. -/
theorem sqrt_oscillatorMean_evolution_le (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (t : ℝ) (f : 𝓢ₙ) :
    √(⟪schwartzInclusion n (evolutionCLM n c m ħ t f),
        schwartzInclusion n (oscillator n ℓ ħ (evolutionCLM n c m ħ t f))⟫_ℂ).re ≤
      √(⟪schwartzInclusion n f, schwartzInclusion n (oscillator n ℓ ħ f)⟫_ℂ).re +
        c * |t| / ℓ * ‖schwartzInclusion n f‖ := by
  rw [inner_oscillator hħ, inner_oscillator hħ, ofReal_re, ofReal_re]
  let a : Fin n ⊕ Fin n → L2 (Fin n) := Sum.elim
    (fun i => ((ℓ / ħ : ℝ) : ℂ) • schwartzInclusion n (posOpN n i f))
    fun i => ((ℓ⁻¹ : ℝ) : ℂ) • schwartzInclusion n (positionOp n ħ i f)
  let b : Fin n ⊕ Fin n → L2 (Fin n) := Sum.elim (fun _ => 0)
    fun i => ((ℓ⁻¹ * t : ℝ) : ℂ) • schwartzInclusion n (velocityOp n c m i f)
  have h1 : ∑ i, ((ℓ / ħ) ^ 2 * ‖schwartzInclusion n (posOpN n i f)‖ ^ 2 +
      (ℓ⁻¹) ^ 2 * ‖schwartzInclusion n (positionOp n ħ i f)‖ ^ 2) = ∑ k, ‖a k‖ ^ 2 := by
    simp only [a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]
  have h2 : ∑ i, ((ℓ / ħ) ^ 2 * ‖schwartzInclusion n (posOpN n i (evolutionCLM n c m ħ t f))‖ ^ 2 +
      (ℓ⁻¹) ^ 2 * ‖schwartzInclusion n (positionOp n ħ i (evolutionCLM n c m ħ t f))‖ ^ 2) =
        ∑ k, ‖a k + b k‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp only [a, b, Sum.elim_inl, add_zero, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      rw [posOpN_evolution hc hm, norm_evolutionCLM hc hm]
    · have h3 : a (.inr i) + b (.inr i) = ((ℓ⁻¹ : ℝ) : ℂ) •
          schwartzInclusion n (positionOp n ħ i f + (t : ℂ) • velocityOp n c m i f) := by
        simp only [a, b, Sum.elim_inr, map_add, map_smul, smul_add, smul_smul]
        push_cast
        rfl
      rw [h3, positionOp_evolution hc hm hħ, norm_evolutionCLM hc hm, norm_smul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h4 : √(∑ k, ‖b k‖ ^ 2) ≤ c * |t| / ℓ * ‖schwartzInclusion n f‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, norm_zero, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (sum_norm_velocityOp_le hc hm f)
      (by positivity : 0 ≤ (ℓ⁻¹) ^ 2 * t ^ 2)
    refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
    · simp
    · rw [div_pow, mul_pow, sq_abs]
      field_simp
  rw [h1, h2]
  exact (sqrt_sum_norm_add_sq_le a b).trans (add_le_add_right h4 _)

end QuantumEnsembles.FreeField
