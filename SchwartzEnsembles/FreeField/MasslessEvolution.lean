/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SchwartzEnsembles.FreeField.MomentCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The time evolution of a massless particle leaves the Schwartz space

Proposition 11 (1) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`), and its consequence for the field, a part of Proposition 11 (3).

For the mass `0` the frequency is `ω(p) = c |p| / ħ`, and the evolution `e^{-iωt}` of one particle
is a unitary operator. Let `f ∈ 𝒮` be a state with `f̂(0) ≠ 0`, and `h = p²/ħ² + x²` (in units of the
length `ℓ`). At every time `t ≠ 0` the mean of `h²` is finite and the mean of `h³` is infinite. So
the state is not in `𝒮`, and the time evolution of the field maps neither `V` to `V` nor `V_G` to
`V_G`.

**The proof.** The massless particle is the limit of particles with a mass `m → 0`. For these,
`xᵢ² e^{-iωt} f` is a sum of terms that are bounded uniformly in `m`, except for one that is at most
`2 c ħ |t| |f̂(p)| / |p|`. In three dimensions `1/|p|` is square integrable near `p = 0`. This gives
the finite mean of `h²`. If the mean of `h³` were finite, `e^{-iωt} f̂` would be differentiable in
the direction of `p₁` (`exists_hasDerivAt_of_modeMean_three`). But `e^{-ic|p|t/ħ}` has a kink at
`p = 0`.

## Main definitions

* `masslessEvolution c ħ t`: the evolution `e^{-ic|p|t/ħ}` on `L²(ℝ³)`;
* `oneMasslessEvolution`: the same for the amplitudes in the modes.

## Main results

* `modeMean_two_oneMasslessEvolution_ne_top`: the mean of `h²` is finite;
* `modeMean_three_oneMasslessEvolution_eq_top`: **the mean of `h³` is infinite**;
* `not_mapsTo_fock_masslessEvolution`, `not_mapsTo_whiteNoise_masslessEvolution`: **the time
  evolution of the massless field does not map `V` to `V`, nor `V_G` to `V_G`.**
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The massless particle -/

/-- For the mass `0` the frequency is `c |p| / ħ`. -/
lemma frequency_zero (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    frequency c 0 ħ p = c * ‖p‖ / ħ := by
  rw [frequency, Relativity.energy, zero_pow two_ne_zero, zero_mul, add_zero, ← mul_pow,
    Real.sqrt_sq (by positivity)]

lemma continuous_frequency (c m ħ : ℝ) :
    Continuous (frequency c m ħ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  unfold frequency Relativity.energy
  fun_prop

/-- **The time evolution `e^{-iωt}` of a massless particle**, with `ω = c |p| / ħ`. -/
def masslessEvolution (c ħ t : ℝ) : L2 (Fin 3) ≃ₗᵢ[ℂ] L2 (Fin 3) :=
  L2.mulEvolution (continuous_frequency c 0 ħ).measurable t

lemma masslessEvolution_schwartz (t : ℝ) (f : 𝓢₃) :
    masslessEvolution c ħ t (schwartzInclusion 3 f) =ᵐ[volume]
      fun p => cexp ((-(frequency c 0 ħ p * t) : ℝ) * I) * f p := by
  filter_upwards [L2.coeFn_mulEvolution (continuous_frequency c 0 ħ).measurable t
    (schwartzInclusion 3 f), f.coeFn_toLp 2 volume] with p h1 h2
  exact h1.trans (congrArg _ h2)

/-- The time evolution of a massless particle, for the amplitudes in the modes. -/
def oneMasslessEvolution (c : ℝ) (hħ : 0 < ħ) (t : ℝ) :
    ℓ²(Fin 3 → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ) :=
  ((modesIsometry hħ).trans (masslessEvolution c ħ t)).trans (modesIsometry hħ).symm

lemma oneMasslessEvolution_apply (hħ : 0 < ħ) (t : ℝ) (f : OneParticle modeValue) :
    oneMasslessEvolution c hħ t (diagonalInclusion modeValue f) =
      (modesIsometry hħ).symm (masslessEvolution c ħ t (schwartzInclusion 3 (fromModes hħ f))) := by
  rw [schwartzInclusion_fromModes]
  rfl

/-! ### The mean of `h²` is finite -/

/-- The masses `1/(n+1)`. -/
def smallMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma smallMass_pos (n : ℕ) : 0 < smallMass n := Nat.one_div_pos_of_nat

lemma tendsto_smallMass : Tendsto smallMass atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma norm_evolutionCLM_apply (hc : 0 < c) (hm : m ≠ 0) (t : ℝ) (g : 𝓢₃)
    (p : EuclideanSpace ℝ (Fin 3)) : ‖evolutionCLM 3 c m ħ t g p‖ = ‖g p‖ := by
  rw [evolutionCLM_apply hc hm, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- **The massless particle is the limit of particles with a small mass.** -/
lemma tendsto_evolutionCLM_smallMass (hc : 0 < c) (t : ℝ) (g : 𝓢₃) :
    ∀ᵐ p, Tendsto (fun n => evolutionCLM 3 c (smallMass n) ħ t g p) atTop
      (𝓝 (masslessEvolution c ħ t (schwartzInclusion 3 g) p)) := by
  filter_upwards [masslessEvolution_schwartz (c := c) (ħ := ħ) t g] with p hp
  rw [hp]
  simp only [evolutionCLM_apply hc (smallMass_pos _).ne']
  have h4 : Continuous fun m : ℝ => cexp ((-(frequency c m ħ p * t) : ℝ) * I) * g p := by
    unfold frequency Relativity.energy
    fun_prop
  exact (h4.tendsto 0).comp tendsto_smallMass

/-- Uniform bounds, for a mass `m > 0`: `|vᵢ| ≤ c` and `ħ c/E(p) ≤ ħ/|p|`. -/
lemma norm_speedOp_apply_le (hc : 0 < c) (hm : m ≠ 0) (i : Fin 3) (f : 𝓢₃)
    (p : EuclideanSpace ℝ (Fin 3)) : ‖speedOp 3 c m i f p‖ ≤ ‖f p‖ := by
  have h1 := (norm_velocity_lt hc hm p).le
  have h2 : |velocity c m p i| ≤ c := (PiLp.norm_apply_le (velocity c m p) i).trans h1
  have h3 : c * p i * (energy c m p)⁻¹ = c⁻¹ * velocity c m p i := by
    rw [velocity, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [speedOp_apply hc hm, h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 hc)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rwa [inv_mul_le_iff₀ hc, mul_one]

lemma norm_waveOp_apply_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (f : 𝓢₃)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ‖waveOp 3 c m ħ f p‖ ≤ ħ * ‖p‖⁻¹ * ‖f p‖ := by
  have h0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h1 : c * ‖p‖ ≤ energy c m p := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact le_add_of_nonneg_right (by positivity)
  have h2 := energy_pos hc hm p
  rw [waveOp_apply hc hm hħ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ h2 h0]
  calc ħ * c * ‖p‖ = ħ * (c * ‖p‖) := by ring
    _ ≤ ħ * energy c m p := mul_le_mul_of_nonneg_left h1 hħ.le

/-- `|xᵢ² e^{-iωt} f|` is bounded uniformly in the mass, up to `1/|p|` near `p = 0`. -/
lemma norm_positionOp_sq_evolution_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) (i : Fin 3)
    (f : 𝓢₃) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ‖positionOp 3 ħ i (positionOp 3 ħ i (evolutionCLM 3 c m ħ t f)) p‖ ≤
      ‖positionOp 3 ħ i (positionOp 3 ħ i f) p‖ + 2 * (|t| * c) * ‖positionOp 3 ħ i f p‖ +
        (|t| * c) * (2 * (ħ * ‖p‖⁻¹ * ‖f p‖)) + (|t| * c) ^ 2 * ‖f p‖ := by
  have hv : ∀ g : 𝓢₃, (t : ℂ) • velocityOp 3 c m i g = ((t * c : ℝ) : ℂ) • speedOp 3 c m i g :=
    fun g => by
      have h1 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      rw [speedOp, LinearMap.smul_apply, smul_smul, ofReal_mul, mul_assoc, mul_inv_cancel₀ h1,
        mul_one]
  rw [positionOp_evolution hc hm hħ.ne', positionOp_evolution hc hm hħ.ne', hv, hv,
    evolutionCLM_apply hc hm, norm_mul, norm_exp_ofReal_mul_I, one_mul, map_add, map_smul,
    positionOp_speedOp hc hm hħ, ite_eq_left rfl, map_add, map_smul]
  set u := speedOp 3 c m i
  set w := waveOp 3 c m ħ f
  set s : ℂ := ((t * c : ℝ) : ℂ) with hs
  have hs' : ‖s‖ = |t| * c := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  have hu := norm_speedOp_apply_le (c := c) (m := m) hc hm i
  have hw := norm_waveOp_apply_le hc hm hħ f hp
  change ‖positionOp 3 ħ i (positionOp 3 ħ i f) p +
    s * (u (positionOp 3 ħ i f) p + I * (w p - u (u w) p)) +
      s * (u (positionOp 3 ħ i f) p + s * u (u f) p)‖ ≤ _
  have h1 : ‖I * (w p - u (u w) p)‖ ≤ 2 * (ħ * ‖p‖⁻¹ * ‖f p‖) := by
    rw [norm_mul, norm_I, one_mul]
    have := norm_sub_le (w p) (u (u w) p)
    have := (hu (u w) p).trans (hu w p)
    linarith
  have h2 : ‖s * (u (positionOp 3 ħ i f) p + I * (w p - u (u w) p))‖ ≤
      |t| * c * (‖positionOp 3 ħ i f p‖ + 2 * (ħ * ‖p‖⁻¹ * ‖f p‖)) := by
    rw [norm_mul, hs']
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hu _ p) h1))
      (by positivity)
  have h3 : ‖s * (u (positionOp 3 ħ i f) p + s * u (u f) p)‖ ≤
      |t| * c * (‖positionOp 3 ħ i f p‖ + |t| * c * ‖f p‖) := by
    rw [norm_mul, hs']
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hu _ p) ?_))
      (by positivity)
    rw [norm_mul, hs']
    exact mul_le_mul_of_nonneg_left ((hu _ p).trans (hu f p)) (by positivity)
  have h4 := norm_add₃_le (a := positionOp 3 ħ i (positionOp 3 ħ i f) p)
    (b := s * (u (positionOp 3 ħ i f) p + I * (w p - u (u w) p)))
    (c := s * (u (positionOp 3 ħ i f) p + s * u (u f) p))
  nlinarith [h4, h2, h3]

/-- **Proposition 11 (1), first part: the mean of `h²` stays finite** for a massless particle. -/
theorem modeMean_two_oneMasslessEvolution_ne_top (hc : 0 < c) (hħ : 0 < ħ) (t : ℝ)
    (f : OneParticle modeValue) :
    modeMean 2 (oneMasslessEvolution c hħ t (diagonalInclusion modeValue f)) ≠ ⊤ := by
  rw [oneMasslessEvolution_apply]
  set g := fromModes hħ f
  obtain ⟨A₀, hA₀, h0⟩ := exists_norm_le_inv_pow g 3
  choose A₁ hA₁ h1 using fun i : Fin 3 => exists_norm_le_inv_pow (positionOp 3 ħ i g) 3
  choose A₂ hA₂ h2 using fun i : Fin 3 =>
    exists_norm_le_inv_pow (positionOp 3 ħ i (positionOp 3 ħ i g)) 3
  choose A₃ hA₃ h3 using fun i : Fin 3 =>
    exists_norm_le_inv_pow (posOpN 3 i (posOpN 3 i g)) 3
  set τ := |t| * c
  have hτ : 0 ≤ τ := by positivity
  let a : Fin 3 → ℝ := fun i => A₂ i + 2 * τ * A₁ i + τ * (2 * (ħ * A₀)) + τ ^ 2 * A₀ + A₃ i
  have ha : ∀ i, 0 ≤ a i := fun i => by
    have := hA₁ i
    have := hA₂ i
    have := hA₃ i
    positivity
  have hsum : ∀ i, a i ≤ ∑ j, a j := fun i =>
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  refine modeMean_two_ne_top_of_le hħ (G := fun n => evolutionCLM 3 c (smallMass n) ħ t g)
    (A := ∑ i, a i) (B := A₀) (fun n p => ?_) (tendsto_evolutionCLM_smallMass hc t g)
    (fun n i p hp => ?_) (fun n i p hp => ?_)
  · rw [norm_evolutionCLM_apply hc (smallMass_pos n).ne']
    refine (h0 p).trans (mul_le_of_le_one_right hA₀ (inv_le_one_of_one_le₀ ?_))
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg p))
  · rw [posOpN_evolution hc (smallMass_pos n).ne', posOpN_evolution hc (smallMass_pos n).ne',
      norm_evolutionCLM_apply hc (smallMass_pos n).ne']
    refine (h3 i p).trans (mul_le_mul ?_ (inv_pow_le_decayWeight p) (by positivity)
      (Finset.sum_nonneg fun j _ => ha j))
    refine le_trans (le_add_of_nonneg_left ?_) (hsum i)
    have := hA₁ i
    have := hA₂ i
    positivity
  · refine (norm_positionOp_sq_evolution_le hc (smallMass_pos n).ne' hħ t i g hp).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hsum i) (decayWeight_nonneg p))
    have hw := inv_pow_le_decayWeight p
    have hw' := inv_mul_inv_pow_le_decayWeight p
    have h5 : ‖positionOp 3 ħ i (positionOp 3 ħ i g) p‖ ≤ A₂ i * decayWeight p :=
      (h2 i p).trans (mul_le_mul_of_nonneg_left hw (hA₂ i))
    have h6 : ‖positionOp 3 ħ i g p‖ ≤ A₁ i * decayWeight p :=
      (h1 i p).trans (mul_le_mul_of_nonneg_left hw (hA₁ i))
    have h7 : ‖g p‖ ≤ A₀ * decayWeight p := (h0 p).trans (mul_le_mul_of_nonneg_left hw hA₀)
    have h8 : ‖p‖⁻¹ * ‖g p‖ ≤ A₀ * decayWeight p := by
      refine (mul_le_mul_of_nonneg_left (h0 p) (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hw' hA₀
    calc _ ≤ A₂ i * decayWeight p + 2 * τ * (A₁ i * decayWeight p) +
          τ * (2 * (ħ * (A₀ * decayWeight p))) + τ ^ 2 * (A₀ * decayWeight p) := by
          rw [mul_assoc ħ]
          gcongr
      _ = (a i - A₃ i) * decayWeight p := by simp only [a]; ring
      _ ≤ a i * decayWeight p := mul_le_mul_of_nonneg_right (by linarith [hA₃ i])
          (decayWeight_nonneg p)

/-! ### The mean of `h³` is infinite -/

/-- The function `e^{-is|r|}` of one variable has a kink at `0`. -/
lemma not_differentiableAt_exp_abs {s : ℝ} (hs : s ≠ 0) :
    ¬ DifferentiableAt ℝ (fun r : ℝ => cexp ((-(s * |r|) : ℝ) * I)) 0 := fun h => by
  have h1 : DifferentiableAt ℝ (fun r : ℝ => (cexp ((-(s * |r|) : ℝ) * I)).im) 0 :=
    (Complex.imCLM.differentiableAt).comp 0 h
  simp only [Complex.exp_ofReal_mul_I_im] at h1
  have h2 : DifferentiableAt ℝ (fun r : ℝ => Real.arcsin (Real.sin (-(s * |r|)))) 0 := by
    refine DifferentiableAt.comp (0 : ℝ) (g := Real.arcsin) ?_ h1
    rw [abs_zero, mul_zero, neg_zero, Real.sin_zero]
    exact Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩
  have h3 : (fun r : ℝ => Real.arcsin (Real.sin (-(s * |r|)))) =ᶠ[𝓝 0] fun r => -(s * |r|) := by
    have h4 : Continuous fun r : ℝ => -(s * |r|) := by fun_prop
    have h5 : Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (-(s * |(0 : ℝ)|)) := by
      rw [abs_zero, mul_zero, neg_zero]
      exact Icc_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [h4.continuousAt.preimage_mem_nhds h5] with r hr
    exact Real.arcsin_sin hr.1 hr.2
  have h6 := (h3.differentiableAt_iff.1 h2).const_mul (-s⁻¹)
  refine not_differentiableAt_abs_zero (h6.congr_of_eventuallyEq (.of_forall fun r => ?_))
  field_simp

/-- **Proposition 11 (1), second part: the mean of `h³` is infinite** at every time `t ≠ 0`, for a
massless particle in a state `f ∈ 𝒮` with `f̂(0) ≠ 0`. -/
theorem modeMean_three_oneMasslessEvolution_eq_top (hc : 0 < c) (hħ : 0 < ħ) {t : ℝ} (ht : t ≠ 0)
    {f : OneParticle modeValue} (hf : fromModes hħ f 0 ≠ 0) :
    modeMean 3 (oneMasslessEvolution c hħ t (diagonalInclusion modeValue f)) = ⊤ := by
  by_contra hfin
  obtain ⟨G, G', hG, -, hae, hd⟩ := exists_hasDerivAt_of_modeMean_three hħ hfin 0
  rw [oneMasslessEvolution_apply, LinearIsometryEquiv.apply_symm_apply] at hae
  set g := fromModes hħ f
  have h1 : G = fun p => cexp ((-(frequency c 0 ħ p * t) : ℝ) * I) * g p := by
    refine (hG.ae_eq_iff_eq volume ?_).1 (hae.symm.trans (masslessEvolution_schwartz t g))
    have := continuous_frequency c 0 ħ
    have := g.continuous
    fun_prop
  -- along the first axis
  have h2 : HasDerivAt (fun r : ℝ => r • unitVec 3 0) (unitVec 3 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (unitVec 3 0)
  have h3 : DifferentiableAt ℝ (fun r : ℝ => g (r • unitVec 3 0)) 0 :=
    ((g.hasFDerivAt (x := (0 : ℝ) • unitVec 3 0)).comp_hasDerivAt 0 h2).differentiableAt
  have h4 : DifferentiableAt ℝ (fun r : ℝ => G (r • unitVec 3 0)) 0 := by
    have h5 := (hd 0 0).differentiableAt
    simpa only [zero_add] using h5
  have h5 : g ((0 : ℝ) • unitVec 3 0) ≠ 0 := by rwa [zero_smul]
  have h6 : (fun r : ℝ => cexp ((-(c * t / ħ * |r|) : ℝ) * I)) =ᶠ[𝓝 0]
      fun r => G (r • unitVec 3 0) * (g (r • unitVec 3 0))⁻¹ := by
    filter_upwards [h3.continuousAt.eventually_ne h5] with r hr
    have h7 : ‖r • unitVec 3 0‖ = |r| := by
      rw [norm_smul, Real.norm_eq_abs, unitVec, EuclideanSpace.single, PiLp.norm_single, norm_one,
        mul_one]
    rw [h1]
    simp only
    rw [mul_assoc, mul_inv_cancel₀ hr, mul_one, frequency_zero hc, h7]
    congr 3
    ring
  exact not_differentiableAt_exp_abs (s := c * t / ħ)
    (div_ne_zero (mul_ne_zero hc.ne' ht) hħ.ne')
    (h6.differentiableAt_iff.2 (h4.mul (h3.inv h5)))

/-! ### The field -/

/-- There is a state in `𝒮` with `f̂(0) ≠ 0`. -/
lemma exists_fromModes_zero_ne_zero (hħ : 0 < ħ) :
    ∃ f : OneParticle modeValue, fromModes hħ f 0 ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓢₃ := (b.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap
    (ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨(fromModes hħ).symm u, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  change ((b 0 : ℝ) : ℂ) ≠ 0
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), ofReal_one]
  exact one_ne_zero

/-- **The time evolution of a massless particle does not map `𝒮` to `𝒮`.** -/
theorem not_mapsOneParticle_masslessEvolution (hc : 0 < c) (hħ : 0 < ħ) {t : ℝ} (ht : t ≠ 0) :
    ¬ MapsOneParticle modeValue modeValue (oneMasslessEvolution c hħ t).toLinearIsometry :=
  fun h => by
    obtain ⟨f, hf⟩ := exists_fromModes_zero_ne_zero hħ
    obtain ⟨f', hf'⟩ := h f
    refine modeMean_ne_top 3 f' ?_
    change modeMean 3 (diagonalInclusion modeValue f') = ⊤
    rw [hf']
    exact modeMean_three_oneMasslessEvolution_eq_top hc hħ ht hf

/-- **Proposition 11 (3): the time evolution `Γ(e^{-iωt})` of the massless field does not map `V` to
`V`**, for `t ≠ 0`. -/
theorem not_mapsTo_fock_masslessEvolution (hc : 0 < c) (hħ : 0 < ħ) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∀ ψ : FockSpace modeValue, ∃ φ : FockSpace modeValue,
      incl modeValue φ = gammaEquiv (oneMasslessEvolution c hħ t) (incl modeValue ψ) :=
  fun h => not_mapsOneParticle_masslessEvolution hc hħ ht (gamma_mapsTo_fock_iff.1 h)

/-- **Proposition 11 (3): the time evolution of the massless field does not map `V_G` to `V_G`**,
for `t ≠ 0`. -/
theorem not_mapsTo_whiteNoise_masslessEvolution (hc : 0 < c) (hħ : 0 < ħ) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∀ ψ : WhiteNoiseSpace modeValue, ∃ φ : WhiteNoiseSpace modeValue,
      inclG modeValue φ = gammaEquiv (oneMasslessEvolution c hħ t) (inclG modeValue ψ) :=
  fun h => not_mapsOneParticle_masslessEvolution hc hħ ht (gamma_mapsTo_whiteNoise_iff.1 h)

end QuantumEnsembles.FreeField
