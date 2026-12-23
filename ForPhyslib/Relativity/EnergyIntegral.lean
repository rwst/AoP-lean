/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# An integral over the momenta of a relativistic particle

For a particle with the energy `E(p) = √(c² p² + m² c⁴)` in three dimensions

`∫ d³p / E(p)⁴ = π² / (m c⁵)`.

## Main results

* `Relativity.integral_sq_div_sq`: the integral over `|p|`;
* `Relativity.integral_energy_pow_four_inv`: the integral over the momenta;
* `Relativity.integrable_energy_pow_four_inv`: it converges.
-/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace Relativity

/-- `∫₀^∞ r² / (c² r² + a²)² dr = π / (4 a c³)`. -/
theorem integral_sq_div_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 / (c ^ 2 * r ^ 2 + a ^ 2) ^ 2 = Real.pi / (4 * a * c ^ 3) := by
  have h0 : ∀ r : ℝ, 0 < c ^ 2 * r ^ 2 + a ^ 2 := fun r => by positivity
  set G : ℝ → ℝ := fun r => Real.arctan (c / a * r) / (2 * a * c ^ 3) -
    r / (2 * c ^ 2 * (c ^ 2 * r ^ 2 + a ^ 2)) with hG
  have hd : ∀ r, HasDerivAt G (r ^ 2 / (c ^ 2 * r ^ 2 + a ^ 2) ^ 2) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => Real.arctan (c / a * r))
        (1 / (1 + (c / a * r) ^ 2) * (c / a * 1)) r := ((hasDerivAt_id r).const_mul (c / a)).arctan
    have h2 : HasDerivAt (fun r : ℝ => 2 * c ^ 2 * (c ^ 2 * r ^ 2 + a ^ 2))
        (2 * c ^ 2 * (c ^ 2 * (2 * r))) r := by
      have h3 := (((hasDerivAt_pow 2 r).const_mul (c ^ 2)).add_const (a ^ 2)).const_mul (2 * c ^ 2)
      simpa using h3
    have h4 := (h1.div_const (2 * a * c ^ 3)).sub
      ((hasDerivAt_id r).div h2 (by have := h0 r; positivity))
    refine h4.congr_deriv ?_
    have h5 := (h0 r).ne'
    have h6 : 1 + (c / a * r) ^ 2 = (c ^ 2 * r ^ 2 + a ^ 2) / a ^ 2 := by
      field_simp
      ring
    rw [h6]
    simp only [id]
    field_simp
    ring
  have hlim : Tendsto G atTop (𝓝 (Real.pi / 2 / (2 * a * c ^ 3) - 0)) := by
    refine Tendsto.sub (Tendsto.div_const ?_ _) ?_
    · exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.const_mul_atTop (by positivity))
    · have h1 : Tendsto (fun r : ℝ => (2 * c ^ 4)⁻¹ * r⁻¹) atTop (𝓝 0) := by
        have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((2 * c ^ 4)⁻¹)
        rwa [mul_zero] at h2
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_gt_atTop 0] with r hr
        have := h0 r
        positivity
      · filter_upwards [eventually_gt_atTop 0] with r hr
        have := h0 r
        rw [← mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_pos (pow_pos hc 2) (pow_pos ha 2)]
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (hd 0).continuousAt.continuousWithinAt
    (fun r _ => hd r) (fun r _ => by positivity) hlim
  rw [h1, hG]
  simp only [mul_zero, Real.arctan_zero, zero_div, sub_zero]
  field_simp
  ring

variable {c m : ℝ}

/-- **`∫ d³p / E(p)⁴ = π² / (m c⁵)`** for a particle with the mass `m > 0`. -/
theorem integral_energy_pow_four_inv (hc : 0 < c) (hm : 0 < m) :
    ∫ p : EuclideanSpace ℝ (Fin 3), (energy c m p ^ 4)⁻¹ = Real.pi ^ 2 / (m * c ^ 5) := by
  have h1 : ∀ p : EuclideanSpace ℝ (Fin 3), (energy c m p ^ 4)⁻¹ =
      (fun r : ℝ => ((c ^ 2 * r ^ 2 + (m * c ^ 2) ^ 2) ^ 2)⁻¹) ‖p‖ := fun p => by
    simp only
    rw [show energy c m p ^ 4 = (energy c m p ^ 2) ^ 2 by ring, energy_sq]
    congr 3
    ring
  simp only [h1]
  rw [integral_fun_norm_addHaar volume
    (fun r : ℝ => ((c ^ 2 * r ^ 2 + (m * c ^ 2) ^ 2) ^ 2)⁻¹), finrank_euclideanSpace_fin,
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  have h2 := integral_sq_div_sq (a := m * c ^ 2) (by positivity) hc
  simp only [Nat.add_one_sub_one, smul_eq_mul, ← div_eq_mul_inv, h2]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul]
  push_cast
  field_simp

/-- The integral `∫ d³p / E(p)⁴` converges. -/
theorem integrable_energy_pow_four_inv (hc : 0 < c) (hm : 0 < m) :
    Integrable fun p : EuclideanSpace ℝ (Fin 3) => (energy c m p ^ 4)⁻¹ := by
  by_contra h
  have h1 := integral_energy_pow_four_inv hc hm
  rw [integral_undef h] at h1
  have h2 : 0 < Real.pi ^ 2 / (m * c ^ 5) := by positivity
  exact h2.ne h1

end Relativity
