/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import ForMathlib.Analysis.Distribution.TemperateGrowth
import ForMathlib.MeasureTheory.Integral.Fatou
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hardy's inequality and the Coulomb form bound for Schwartz functions

Let `V` be a real inner product space of dimension `d` and `f` a Schwartz function on `V`. For a
real vector field `u`, integration by parts turns `∑ᵢ ∫ ‖∂ᵢ f + uᵢ f‖² ≥ 0` into
`∫ (div u - ‖u‖²) ‖f‖² ≤ ∫ ‖∇ f‖²`. We take `u(x) = c x (1 + t²‖x‖²)ʳ`, which is smooth, and let
`t → ∞`. The exponent `r = -1` gives Hardy's inequality, `r = -1/2` the bound for `1/‖x‖`. No
spherical coordinates are used, and `f` need not vanish at the origin.

The integral `∫ ‖∇ f‖²` is written `-∫ ⟪f, Δ f⟫`, see `sum_integral_norm_lineDeriv_sq`.

## Main results

* `SchwartzMap.hardy_inequality`: `((d - 2)/2)² ∫ ‖f‖²/‖x‖² ≤ ∫ ‖∇ f‖²` for `d ≥ 3`.
* `SchwartzMap.integral_inv_norm_mul_norm_sq_le`:
  `a (d - 1) ∫ ‖f‖²/‖x‖ ≤ ∫ ‖∇ f‖² + a² ∫ ‖f‖²` for `d ≥ 2` and `a ≥ 0`.
-/

open MeasureTheory Filter Topology
open scoped LineDeriv Laplacian InnerProductSpace

public section

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `u ‖f‖²` is integrable for `f` Schwartz and `u` of temperate growth. -/
lemma integrable_mul_norm_sq (f : 𝓢(V, ℂ)) {u : V → ℝ} (hu : u.HasTemperateGrowth) :
    Integrable fun x => u x * ‖f x‖ ^ 2 := by
  have h := (bilinLeftCLM (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) f.hasTemperateGrowth
    (smulLeftCLM ℂ u f)).integrable (μ := volume)
  refine h.congr (.of_forall fun x => ?_)
  have e : (bilinLeftCLM (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) f.hasTemperateGrowth (smulLeftCLM ℂ u f)) x
      = ⟪u x • f x, f x⟫_ℝ := by
    rw [bilinLeftCLM_apply _ f.hasTemperateGrowth]
    change ⟪smulLeftCLM ℂ u f x, f x⟫_ℝ = _
    rw [smulLeftCLM_apply_apply hu]
  rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `∫ (∂ᵥ u - u²) ‖f‖² ≤ ∫ ‖∂ᵥ f‖²`, from `∫ ‖∂ᵥ f + u f‖² ≥ 0`. -/
theorem integral_sub_sq_mul_norm_sq_le (f : 𝓢(V, ℂ)) (v : V) {u u' : V → ℝ}
    (hu : u.HasTemperateGrowth) (hu' : u'.HasTemperateGrowth)
    (hd : ∀ x, HasLineDerivAt ℝ u (u' x) x v) :
    ∫ x, (u' x - u x ^ 2) * ‖f x‖ ^ 2 ≤ ∫ x, ‖∂_{v} f x‖ ^ 2 := by
  set g : 𝓢(V, ℂ) := smulLeftCLM ℂ u f
  have hg (x : V) : g x = u x • f x := smulLeftCLM_apply_apply hu f x
  have hg' (x : V) : ∂_{v} g x = u' x • f x + u x • ∂_{v} f x := by
    have h1 : HasLineDerivAt ℝ (fun y => u y • f y) (u' x • f x + u x • ∂_{v} f x) x v := by
      have h := HasDerivAt.fun_smul (hd x) ((hasFDerivAt f x).hasLineDerivAt v)
      simp only [zero_smul, add_zero] at h
      rw [add_comm]
      exact h
    have h2 : HasLineDerivAt ℝ g (∂_{v} g x) x v := (hasFDerivAt g x).hasLineDerivAt v
    have : (g : V → ℂ) = fun y => u y • f y := funext hg
    rw [this] at h2
    exact h2.unique h1
  have ibp := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) g f
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v
  have i1 := (bilinLeftCLM (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (∂_{v} f).hasTemperateGrowth
    g).integrable (μ := volume)
  have i2 := (bilinLeftCLM (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) f.hasTemperateGrowth
    (∂_{v} g)).integrable (μ := volume)
  simp only [bilinLeftCLM_apply _ (SchwartzMap.hasTemperateGrowth _)] at i1 i2
  have i3 := integrable_mul_norm_sq f (hu.pow 2)
  have i4 : Integrable fun x => ‖∂_{v} f x‖ ^ 2 := by
    simpa using integrable_mul_norm_sq (∂_{v} f) (.const 1)
  have i5 := integrable_mul_norm_sq f hu'
  have key : 0 ≤ ∫ x, ‖∂_{v} f x + u x • f x‖ ^ 2 := integral_nonneg fun x => by positivity
  have e : ∀ x, ‖∂_{v} f x + u x • f x‖ ^ 2 =
      (‖∂_{v} f x‖ ^ 2 - (u' x - u x ^ 2) * ‖f x‖ ^ 2) +
        (innerSL ℝ (g x) (∂_{v} f x) + innerSL ℝ (∂_{v} g x) (f x)) := fun x => by
    rw [hg, hg', norm_add_sq_real, innerSL_apply_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm (f x)]
    ring
  have i6 : Integrable fun x => (u' x - u x ^ 2) * ‖f x‖ ^ 2 := by
    refine (i5.sub i3).congr (.of_forall fun x => ?_)
    simp [sub_mul]
  have j1 := integral_add (i4.sub i6) (i1.add i2)
  have j2 := integral_sub i4 i6
  have j3 := integral_add i1 i2
  simp only [Pi.add_apply, Pi.sub_apply] at j1 j2 j3
  rw [integral_congr_ae (.of_forall e), j1, j2, j3, ibp] at key
  linarith

/-- The kinetic form `∫ ‖∇ f‖² = -⟪Δ f, f⟫`. -/
theorem sum_integral_norm_lineDeriv_sq (f : 𝓢(V, ℂ)) :
    ∑ i, ∫ x, ‖∂_{stdOrthonormalBasis ℝ V i} f x‖ ^ 2 = -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  have h (v : V) : ∫ x, ‖∂_{v} f x‖ ^ 2 = -∫ x, ⟪f x, ∂_{v} (∂_{v} f) x⟫_ℝ := by
    have : ∫ x, ⟪f x, ∂_{v} (∂_{v} f) x⟫_ℝ = -∫ x, ⟪∂_{v} f x, ∂_{v} f x⟫_ℝ :=
      integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f (∂_{v} f)
        (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v
    rw [this, neg_neg]
    exact integral_congr_ae (.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)
  have e (x : V) : ⟪f x, Δ f x⟫_ℝ = ∑ i, ⟪f x, ∂_{stdOrthonormalBasis ℝ V i}
      (∂_{stdOrthonormalBasis ℝ V i} f) x⟫_ℝ := by
    rw [laplacian_eq_sum (stdOrthonormalBasis ℝ V), _root_.sum_apply, inner_sum]
  simp_rw [h, Finset.sum_neg_distrib, e]
  rw [integral_finsetSum]
  intro i _
  have := (bilinLeftCLM (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (∂_{stdOrthonormalBasis ℝ V i} (∂_{stdOrthonormalBasis ℝ V i} f)).hasTemperateGrowth
    f).integrable (μ := volume)
  rw [bilinLeftCLM_apply] at this
  exact this

private lemma integrable_weight (f : 𝓢(V, ℂ)) (c t r : ℝ) : Integrable fun x : V =>
    (c * (Module.finrank ℝ V) * (1 + t ^ 2 * ‖x‖ ^ 2) ^ r
      + 2 * c * r * t ^ 2 * ‖x‖ ^ 2 * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (r - 1)
      - c ^ 2 * ‖x‖ ^ 2 * ((1 + t ^ 2 * ‖x‖ ^ 2) ^ r) ^ 2) * ‖f x‖ ^ 2 := by
  have h1 := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V) t r
  have h2 := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V) t (r - 1)
  exact integrable_mul_norm_sq f (by fun_prop)

/-- The inequality with the weight `u(x) = c x (1 + t²‖x‖²)ʳ`. -/
theorem integral_weight_mul_norm_sq_le (f : 𝓢(V, ℂ)) (c t r : ℝ) :
    ∫ x : V, (c * (Module.finrank ℝ V) * (1 + t ^ 2 * ‖x‖ ^ 2) ^ r
      + 2 * c * r * t ^ 2 * ‖x‖ ^ 2 * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (r - 1)
      - c ^ 2 * ‖x‖ ^ 2 * ((1 + t ^ 2 * ‖x‖ ^ 2) ^ r) ^ 2) * ‖f x‖ ^ 2
      ≤ -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ V
  have h1 := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V) t r
  have h2 := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V) t (r - 1)
  set u : Fin (Module.finrank ℝ V) → V → ℝ := fun i x => c * ⟪x, b i⟫_ℝ * (1 + t ^ 2 * ‖x‖ ^ 2) ^ r
  set u' : Fin (Module.finrank ℝ V) → V → ℝ := fun i x => c * (1 + t ^ 2 * ‖x‖ ^ 2) ^ r +
    2 * c * r * t ^ 2 * ⟪x, b i⟫_ℝ ^ 2 * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (r - 1)
  have hu (i) : (u i).HasTemperateGrowth := by fun_prop
  have hu' (i) : (u' i).HasTemperateGrowth := by fun_prop
  have hd (i) (x : V) : HasLineDerivAt ℝ (u i) (u' i x) x (b i) := by
    have a1 : HasFDerivAt (fun y : V => ⟪y, b i⟫_ℝ) ((innerSL ℝ).flip (b i)) x :=
      ((innerSL ℝ).flip (b i)).hasFDerivAt
    have a2 := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (t ^ 2)).const_add
      1).rpow_const (p := r) (Or.inl (by positivity)))
    have a3 := ((a1.const_mul c).mul a2).hasLineDerivAt (b i)
    convert a3 using 1
    simp [u', show (innerSL ℝ) (b i) (b i) = 1 from b.inner_eq_one i]
    ring
  rw [← sum_integral_norm_lineDeriv_sq]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
    integral_sub_sq_mul_norm_sq_le f (b i) (hu i) (hu' i) (hd i))
  have hi (i) (_ : i ∈ Finset.univ) := integrable_mul_norm_sq f ((hu' i).sub ((hu i).pow 2))
  simp only [Pi.sub_apply, Pi.pow_apply] at hi
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← Finset.sum_mul]
  congr 1
  have hs : ∑ i, ⟪x, b i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by simpa using b.sum_sq_inner_left x
  simp only [u, u', mul_pow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs]
  simp
  ring


/-- The kinetic form is nonnegative. -/
lemma neg_integral_inner_laplacian_nonneg (f : 𝓢(V, ℂ)) : 0 ≤ -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  rw [← sum_integral_norm_lineDeriv_sq]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity

/-- **Hardy's inequality** for Schwartz functions, `d ≥ 3`:
`((d - 2)/2)² ∫ ‖f‖²/‖x‖² ≤ ∫ ‖∇ f‖²`. -/
theorem hardy_inequality (hd : 3 ≤ Module.finrank ℝ V) (f : 𝓢(V, ℂ)) :
    Integrable (fun x : V => (((Module.finrank ℝ V : ℝ) - 2) / 2) ^ 2 * (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2) ∧
    ∫ x : V, (((Module.finrank ℝ V : ℝ) - 2) / 2) ^ 2 * (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2
      ≤ -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  have hd' : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hd
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set a : ℝ := ((Module.finrank ℝ V : ℝ) - 2) / 2
  have ha : (Module.finrank ℝ V : ℝ) = 2 * a + 2 := by simp only [a]; ring
  have ha0 : 0 < a := by linarith
  have gr (t : ℝ) : (fun x : V => (1 + t ^ 2 * ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow t _
  refine integrable_and_integral_le_of_tendsto_ae (f := fun n x => a ^ 2 * (n : ℝ) ^ 2 *
    (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-1 : ℝ) * ‖f x‖ ^ 2) (fun n => ?_)
    (fun n => .of_forall fun x => by positivity) (fun n => ?_) ?_
  · have := gr n
    exact integrable_mul_norm_sq f (by fun_prop)
  · refine le_trans (integral_mono ?_ (integrable_weight f (a * (n : ℝ) ^ 2) n (-1)) fun x => ?_)
      (integral_weight_mul_norm_sq_le f (a * (n : ℝ) ^ 2) n (-1))
    · have := gr n
      exact integrable_mul_norm_sq f (by fun_prop)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [ha]
      have hq : 0 < 1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2 := by positivity
      rw [show (-1 : ℝ) - 1 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_neg_one,
        zpow_neg, zpow_ofNat]
      set w := (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2)⁻¹
      have hw : (n : ℝ) ^ 2 * ‖x‖ ^ 2 * w = 1 - w := by
        have : (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) * w = 1 := mul_inv_cancel₀ hq.ne'
        linarith
      rw [show ((1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ 2)⁻¹ = w ^ 2 from (inv_pow _ _).symm]
      have e : a * n ^ 2 * (2 * a + 2) * w + 2 * (a * n ^ 2) * -1 * n ^ 2 * ‖x‖ ^ 2 * w ^ 2
          - (a * n ^ 2) ^ 2 * ‖x‖ ^ 2 * w ^ 2 - a ^ 2 * n ^ 2 * w =
          a * (a + 2) * n ^ 2 * w ^ 2 := by
        linear_combination (-(2 * a * n ^ 2 * w) - a ^ 2 * n ^ 2 * w) * hw
      have : 0 ≤ a * (a + 2) * n ^ 2 * w ^ 2 := by positivity
      linarith
  · filter_upwards [Measure.ae_ne volume (0 : V)] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine Tendsto.mul_const _ ?_
    have h1 : Tendsto (fun n : ℕ => a ^ 2 * (((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2)⁻¹) atTop
        (𝓝 (a ^ 2 * (0 + ‖x‖ ^ 2)⁻¹)) := by
      refine Tendsto.const_mul _ (Tendsto.inv₀ (Tendsto.add_const _ ?_) (by positivity))
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg_one]
    field_simp

/-- **The Coulomb form bound** for Schwartz functions, `d ≥ 2`: for every `a ≥ 0`,
`a (d - 1) ∫ ‖f‖²/‖x‖ ≤ ∫ ‖∇ f‖² + a² ∫ ‖f‖²`. -/
theorem integral_inv_norm_mul_norm_sq_le (hd : 2 ≤ Module.finrank ℝ V) (f : 𝓢(V, ℂ))
    {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : V => a * ((Module.finrank ℝ V : ℝ) - 1) * ‖x‖⁻¹ * ‖f x‖ ^ 2) ∧
    ∫ x : V, a * ((Module.finrank ℝ V : ℝ) - 1) * ‖x‖⁻¹ * ‖f x‖ ^ 2
      ≤ (-∫ x, ⟪f x, Δ f x⟫_ℝ) + a ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  have hd' : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hd
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd0 : 0 ≤ d - 1 := by linarith
  have gr (t : ℝ) : (fun x : V => (1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow t _
  have i0 : Integrable fun x => ‖f x‖ ^ 2 := by simpa using integrable_mul_norm_sq f (.const 1)
  refine integrable_and_integral_le_of_tendsto_ae (f := fun n x => a * (d - 1) * n *
    (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) * ‖f x‖ ^ 2) (fun n => ?_)
    (fun n => .of_forall fun x => by positivity) (fun n => ?_) ?_
  · have := gr n
    exact integrable_mul_norm_sq f (by fun_prop)
  · have hw := integral_weight_mul_norm_sq_le f (a * n) n (-(1 / 2))
    have i1 := integrable_weight f (a * n) n (-(1 / 2))
    have h2 : ∫ x : V, a * (d - 1) * n * (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) * ‖f x‖ ^ 2 ≤
        ∫ x, _ := integral_mono (g := fun x => _ + a ^ 2 * ‖f x‖ ^ 2) (by
          have := gr n
          exact integrable_mul_norm_sq f (by fun_prop)) (i1.add (i0.const_mul (a ^ 2))) fun x => ?_
    · rw [integral_add i1 (i0.const_mul _), integral_const_mul] at h2
      linarith
    · have hq : 0 < 1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2 := by positivity
      change _ ≤ _ * ‖f x‖ ^ 2 + a ^ 2 * ‖f x‖ ^ 2
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      set w := (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)
      have hw0 : 0 < w := Real.rpow_pos_of_pos hq _
      have hw2 : w ^ 2 = (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_neg_one]
        norm_num
      have hw3 : (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) - 1 : ℝ) = w * w ^ 2 := by
        rw [hw2, sub_eq_add_neg, Real.rpow_add hq, Real.rpow_neg_one]
      have hs : (n : ℝ) ^ 2 * ‖x‖ ^ 2 * w ^ 2 = 1 - w ^ 2 := by
        have : (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) * w ^ 2 = 1 := by rw [hw2]; exact mul_inv_cancel₀ hq.ne'
        linarith
      rw [hw3]
      have e : a * n * d * w + 2 * (a * n) * -(1 / 2) * n ^ 2 * ‖x‖ ^ 2 * (w * w ^ 2)
          - (a * n) ^ 2 * ‖x‖ ^ 2 * w ^ 2 + a ^ 2 - a * (d - 1) * n * w
          = a * n * (w * w ^ 2) + a ^ 2 * w ^ 2 := by
        linear_combination (-(a * n * w) - a ^ 2) * hs
      have : 0 ≤ a * n * (w * w ^ 2) + a ^ 2 * w ^ 2 := by positivity
      linarith
  · filter_upwards [Measure.ae_ne volume (0 : V)] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine Tendsto.mul_const _ ?_
    have h1 : Tendsto (fun n : ℕ => a * (d - 1) * ((((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)))
        atTop (𝓝 (a * (d - 1) * ((0 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)))) := by
      refine Tendsto.const_mul _ (Tendsto.rpow_const (Tendsto.add_const _ ?_)
        (Or.inl (by positivity)))
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have hr (y : ℝ) (hy : 0 ≤ y) : (y ^ 2) ^ (-(1 / 2) : ℝ) = y⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_neg_one]
      norm_num
    rw [zero_add, hr _ hx'.le] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) := by
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity), hr _ (by positivity), inv_inv]
    ring

end SchwartzMap
