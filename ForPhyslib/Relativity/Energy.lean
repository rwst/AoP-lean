/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# The energy of a relativistic particle as a function of its momentum

A free particle with the mass `m` and the momentum `p` has the energy `E(p) = √(c² p² + m² c⁴)` and
the velocity `v = c² p / E(p)`. The time component of its energy-momentum vector is
`E(p)/c = √(p² + μ²)`, with `μ = m c`. This file has the facts about these functions that are needed
for the operators which they define on the Schwartz functions of the momentum. For `m > 0` all real
powers of `E` have temperate growth: they are smooth, and their derivatives are polynomially
bounded. This fails for `m = 0`, because `|p|` is not smooth at `0`.

The momenta are in any real inner product space.

## Main definitions

* `energyMomentum μ p = √(p² + μ²)`: the energy divided by `c`, for `μ = m c`;
* `energy c m p = √(c² p² + m² c⁴)`: the energy;
* `velocity c m p = c² p / E(p)`: the velocity.

## Main results

* `hasTemperateGrowth_energyMomentum_rpow`, `hasTemperateGrowth_energy_rpow`: temperate growth of
  the powers;
* `hasFDerivAt_energyMomentum`, `hasFDerivAt_energy`: the velocity is the gradient of the energy;
* `norm_velocity_lt`: a particle with a mass is slower than light.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ContDiff

namespace Relativity

variable {W : Type*} [NormedAddCommGroup W] {μ c m : ℝ}

/-- The time component `E/c = √(p² + μ²)` of the energy-momentum vector of a particle with the
momentum `p` and the mass `m`, for `μ = m c`. -/
def energyMomentum (μ : ℝ) (p : W) : ℝ := √(‖p‖ ^ 2 + μ ^ 2)

/-- The energy `E = √(c² p² + m² c⁴)` of a particle with the momentum `p` and the mass `m`. -/
def energy (c m : ℝ) (p : W) : ℝ := √(c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4)

lemma energyMomentum_nonneg (p : W) : 0 ≤ energyMomentum μ p := Real.sqrt_nonneg _

lemma energyMomentum_sq (p : W) : energyMomentum μ p ^ 2 = ‖p‖ ^ 2 + μ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma energyMomentum_pos (hμ : μ ≠ 0) (p : W) : 0 < energyMomentum μ p :=
  Real.sqrt_pos.2 (by positivity)

lemma norm_le_energyMomentum (p : W) : ‖p‖ ≤ energyMomentum μ p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma norm_lt_energyMomentum (hμ : μ ≠ 0) (p : W) : ‖p‖ < energyMomentum μ p :=
  Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))

lemma energyMomentum_le (p : W) : energyMomentum μ p ≤ ‖p‖ + |μ| :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg p, abs_nonneg μ, sq_abs μ]⟩

@[simp] lemma energyMomentum_neg (p : W) : energyMomentum μ (-p) = energyMomentum μ p := by
  rw [energyMomentum, norm_neg, energyMomentum]

@[simp] lemma energy_neg (p : W) : energy c m (-p) = energy c m p := by
  rw [energy, norm_neg, energy]

/-- `E = c √(p² + (m c)²)`. -/
lemma energy_eq (hc : 0 ≤ c) (p : W) : energy c m p = c * energyMomentum (m * c) p := by
  rw [energy, energyMomentum, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  congr 1
  ring

lemma energy_sq (p : W) : energy c m p ^ 2 = c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4 :=
  Real.sq_sqrt (by positivity)

lemma energy_pos (hc : 0 < c) (hm : m ≠ 0) (p : W) : 0 < energy c m p :=
  Real.sqrt_pos.2 (by positivity)

variable [InnerProductSpace ℝ W]

/-! ### Temperate growth -/

/-- **The powers of the energy have temperate growth**, for a particle with a mass. -/
theorem hasTemperateGrowth_energyMomentum_rpow (hμ : μ ≠ 0) (r : ℝ) :
    (fun p : W => energyMomentum μ p ^ r).HasTemperateGrowth := by
  have h1 := TauCeti.hasTemperateGrowth_mul_norm_sq_add_rpow (H := W) zero_le_one
    (sq_pos_of_ne_zero hμ) (r / 2)
  convert h1 using 2 with p
  rw [one_mul, energyMomentum, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem hasTemperateGrowth_energyMomentum (hμ : μ ≠ 0) :
    (energyMomentum μ : W → ℝ).HasTemperateGrowth := by
  simpa only [Real.rpow_one] using hasTemperateGrowth_energyMomentum_rpow (W := W) hμ 1

/-- **The powers of the energy have temperate growth**, for a particle with a mass. -/
theorem hasTemperateGrowth_energy_rpow (hc : 0 < c) (hm : m ≠ 0) (r : ℝ) :
    (fun p : W => energy c m p ^ r).HasTemperateGrowth := by
  have h1 : (fun p : W => energy c m p ^ r) = fun p => c ^ r * energyMomentum (m * c) p ^ r :=
    funext fun p => by rw [energy_eq hc.le, Real.mul_rpow hc.le (energyMomentum_nonneg p)]
  rw [h1]
  exact (Function.HasTemperateGrowth.const _).mul
    (hasTemperateGrowth_energyMomentum_rpow (mul_ne_zero hm hc.ne') r)

theorem hasTemperateGrowth_energy (hc : 0 < c) (hm : m ≠ 0) :
    (energy c m : W → ℝ).HasTemperateGrowth := by
  simpa only [Real.rpow_one] using hasTemperateGrowth_energy_rpow (W := W) hc hm 1

/-! ### The velocity -/

/-- The velocity `v = c² p / E` of a particle with the momentum `p` and the mass `m`. -/
def velocity (c m : ℝ) (p : W) : W := (c ^ 2 / energy c m p) • p

/-- The derivative of `√(p² + μ²)` in the direction `q` is `⟨p, q⟩ / √(p² + μ²)`. -/
theorem hasFDerivAt_energyMomentum (hμ : μ ≠ 0) (p : W) :
    HasFDerivAt (energyMomentum μ) ((energyMomentum μ p)⁻¹ • innerSL ℝ p) p := by
  have h1 : HasFDerivAt (fun q : W => ‖q‖ ^ 2 + μ ^ 2) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt.add_const _
  refine (h1.sqrt (by positivity)).congr_fderiv ?_
  ext q
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, energyMomentum]
  field_simp
  simp

/-- **The velocity is the gradient of the energy**: the derivative of `E` in the direction `q` is
`⟨v, q⟩`. -/
theorem hasFDerivAt_energy (hc : 0 < c) (hm : m ≠ 0) (p : W) :
    HasFDerivAt (energy c m) (innerSL ℝ (velocity c m p)) p := by
  have h1 : (energy c m : W → ℝ) = fun p => c * energyMomentum (m * c) p :=
    funext (energy_eq hc.le)
  rw [h1]
  refine ((hasFDerivAt_energyMomentum (mul_ne_zero hm hc.ne') p).const_mul c).congr_fderiv ?_
  ext q
  have h2 := (energyMomentum_pos (mul_ne_zero hm hc.ne') p).ne'
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, velocity, inner_smul_left,
    energy_eq hc.le, conj_trivial]
  field_simp

/-- **A particle with a mass is slower than light.** -/
theorem norm_velocity_lt (hc : 0 < c) (hm : m ≠ 0) (p : W) : ‖velocity c m p‖ < c := by
  have h1 := energyMomentum_pos (mul_ne_zero hm hc.ne') p
  rw [velocity, norm_smul, Real.norm_of_nonneg (by rw [energy_eq hc.le]; positivity),
    energy_eq hc.le, sq, mul_div_mul_left _ _ hc.ne', div_mul_eq_mul_div, div_lt_iff₀ h1]
  exact mul_lt_mul_of_pos_left (norm_lt_energyMomentum (mul_ne_zero hm hc.ne') p) hc

end Relativity
