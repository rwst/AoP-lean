/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.Hydrogen.Coulomb
import ForMathlib.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The ground state of the hydrogen atom

In three dimensions `exp (-k‖x‖/(2c))` is in the domain of the Coulomb Hamiltonian `-c Δ - k/‖x‖`
and is an eigenvector with the eigenvalue `-k²/(4c)`. For `c = ħ²/2m` it is `exp (-‖x‖/a)` with the
Bohr radius `a = ħ²/(m k)`, and the eigenvalue is `-m k²/(2ħ²)`. By
`QuantumMechanics.Coulomb.le_re_inner_hamiltonian` this is the lowest energy.

The function is not smooth at the origin. We test the eigenvalue equation on Schwartz functions, by
integration by parts for the smooth functions `exp (-b √(‖x‖² + t⁻²))` and the limit `t → ∞`. The
Schwartz functions are a core and the Hamiltonian is self-adjoint, so the equation holds for the
operator.

## Main results

* `QuantumMechanics.Coulomb.integral_exp_neg_mul_norm_smul_laplacian`: the weak equation
  `Δ exp (-b‖x‖) = (b² - 2b/‖x‖) exp (-b‖x‖)`.
* `QuantumMechanics.Coulomb.hamiltonian_groundState`: the ground state and its energy.
* `QuantumMechanics.Coulomb.toLp_exp_neg_mul_norm_ne_zero`: it is not the zero vector.
-/

open MeasureTheory SchwartzMap Filter Topology MeasureTheory.L2
open scoped LineDeriv Laplacian InnerProductSpace LinearPMap ContDiff

@[expose] public noncomputable section

namespace QuantumMechanics.Coulomb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_smul {u : V → ℝ} (hu : u.HasTemperateGrowth) (h : 𝓢(V, ℂ)) :
    Integrable fun x => u x • h x :=
  (smulLeftCLM ℂ u h).integrable.congr (.of_forall fun x => smulLeftCLM_apply_apply hu h x)

private lemma ibp {u u' : V → ℝ} (hu : u.HasTemperateGrowth) (hu' : u'.HasTemperateGrowth) {v : V}
    (hd : ∀ x, HasLineDerivAt ℝ u (u' x) x v) (h : 𝓢(V, ℂ)) :
    ∫ x, u x • ∂_{v} h x = -∫ x, u' x • h x :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ))
    (integrable_smul hu' h) (integrable_smul hu _)
    (integrable_smul hu h) (fun x _ => hd x)
    (fun x _ => (hasFDerivAt h x).hasLineDerivAt v)

/-- The smoothed ground state, `exp (-b √(‖x‖² + t⁻²))`. -/
private def regGroundState (b t : ℝ) (x : V) : ℝ :=
  Real.exp (-b * (t⁻¹ * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (1 / 2 : ℝ)))

/-- `Δ` of the smoothed ground state, divided by it, for `d = 3`. -/
private def laplacianFactor (b t : ℝ) (x : V) : ℝ :=
  -(2 * b * t * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ))
    - b * t * ((1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) ^ 3
    + b ^ 2 * (1 - ((1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) ^ 2)

private theorem integral_regGroundState_smul_laplacian (hd : Module.finrank ℝ V = 3) {b t : ℝ}
    (hb : 0 ≤ b) (ht : 0 < t) (f : 𝓢(V, ℂ)) :
    ∫ x, regGroundState b t x • Δ f x =
      ∫ x, (laplacianFactor b t x * regGroundState b t x) • f x := by
  set e := stdOrthonormalBasis ℝ V
  set w : V → ℝ := fun x => (1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)
  have hw : w.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow t _
  have h12 := Function.hasTemperateGrowth_one_add_sq_mul_norm_sq_rpow (V := V) t (1 / 2)
  have hq (x : V) : 0 < 1 + t ^ 2 * ‖x‖ ^ 2 := by positivity
  have hψ : (regGroundState b t : V → ℝ).HasTemperateGrowth :=
    Function.HasTemperateGrowth.exp_neg_mul
      (g := fun x : V => t⁻¹ * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) (by fun_prop)
      (fun x => by positivity) hb
  -- first and second derivative along `e i`
  set u1 : Fin (Module.finrank ℝ V) → V → ℝ := fun i x =>
    -(b * t) * ⟪x, e i⟫_ℝ * w x * regGroundState b t x
  set u2 : Fin (Module.finrank ℝ V) → V → ℝ := fun i x =>
    (-(b * t) * w x + b * t ^ 3 * ⟪x, e i⟫_ℝ ^ 2 * w x ^ 3 +
      b ^ 2 * t ^ 2 * ⟪x, e i⟫_ℝ ^ 2 * w x ^ 2) * regGroundState b t x
  have g1 (i) : (u1 i).HasTemperateGrowth := by fun_prop
  have g2 (i) : (u2 i).HasTemperateGrowth := by fun_prop
  have hb1 (i) (x : V) : HasFDerivAt (fun y : V => ⟪y, e i⟫_ℝ) ((innerSL ℝ).flip (e i)) x :=
    ((innerSL ℝ).flip (e i)).hasFDerivAt
  have hrp (r : ℝ) (x : V) :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (t ^ 2)).const_add 1).rpow_const (p := r)
      (Or.inl (hq x).ne')
  have hee (i) : (innerSL ℝ) (e i) (e i) = 1 := e.inner_eq_one i
  have hw3 (x : V) : (1 + t ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) - 1 : ℝ) = w x ^ 3 := by
    refine Eq.trans ?_ (Real.rpow_natCast _ 3)
    rw [← Real.rpow_mul (hq x).le]; norm_num
  have d1 (i) (x : V) : HasLineDerivAt ℝ (regGroundState b t) (u1 i x) x (e i) := by
    have a := ((((hrp (1 / 2) x).const_mul t⁻¹).const_mul (-b)).exp).hasLineDerivAt (e i)
    refine HasDerivAt.congr_deriv a ?_
    have : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
    simp only [this, u1, w, regGroundState]
    simp
    field_simp
  have d2 (i) (x : V) : HasLineDerivAt ℝ (u1 i) (u2 i x) x (e i) := by
    have a := ((((hrp (1 / 2) x).const_mul t⁻¹).const_mul (-b)).exp)
    have a2 := ((((hb1 i x).const_mul (-(b * t))).mul (hrp (-(1 / 2)) x)).mul
      a).hasLineDerivAt (e i)
    refine HasDerivAt.congr_deriv a2 ?_
    have : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
    simp only [this, u2, hw3]
    simp [hee, regGroundState, w]
    field_simp
    ring
  have i1 (i) : Integrable fun x => regGroundState b t x • ∂_{e i} (∂_{e i} f) x :=
    integrable_smul hψ _
  have i2 (i) : Integrable fun x => u2 i x • f x := integrable_smul (g2 i) _
  have hL (x : V) : regGroundState b t x • Δ f x =
      ∑ i, regGroundState b t x • ∂_{e i} (∂_{e i} f) x := by
    rw [laplacian_eq_sum e, _root_.sum_apply, Finset.smul_sum]
  have hR (x : V) : (laplacianFactor b t x * regGroundState b t x) • f x = ∑ i, u2 i x • f x := by
    rw [← Finset.sum_smul]
    congr 1
    have hs : ∑ i, ⟪x, e i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by simpa using e.sum_sq_inner_left x
    simp only [u2, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, nsmul_eq_mul]
    congr 1
    have hw2 : t ^ 2 * ‖x‖ ^ 2 * w x ^ 2 = 1 - w x ^ 2 := by
      have h : w x ^ 2 = (1 + t ^ 2 * ‖x‖ ^ 2)⁻¹ := by
        refine (Real.rpow_natCast _ 2).symm.trans ?_
        rw [← Real.rpow_mul (hq x).le, ← Real.rpow_neg_one]; norm_num
      have := mul_inv_cancel₀ (hq x).ne'
      rw [← h] at this
      linarith
    change -(2 * b * t * w x) - b * t * w x ^ 3 + b ^ 2 * (1 - w x ^ 2) = _
    push_cast
    linear_combination (-(b * t * w x) - b ^ 2) * hw2
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibp hψ (g1 i) (d1 i), ibp (g1 i) (g2 i) (d2 i), neg_neg]

/-- `exp (-b ‖x‖)` is square integrable. -/
lemma memLp_exp_neg_mul_norm {b : ℝ} (hb : 0 < b) :
    MemLp (fun x : V => (Real.exp (-b * ‖x‖) : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  have := TauCeti.integrable_exp_neg_mul_norm (volume : Measure V) (by positivity : 0 < 2 * b)
  refine this.congr (.of_forall fun x => ?_)
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

/-- The weak eigenvalue equation: `∫ ψ₀ Δ f = ∫ (b² - 2 b/‖x‖) ψ₀ f`. -/
theorem integral_exp_neg_mul_norm_smul_laplacian (hd : Module.finrank ℝ V = 3) {b : ℝ}
    (hb : 0 < b) (f : 𝓢(V, ℂ)) :
    ∫ x : V, Real.exp (-b * ‖x‖) • Δ f x =
      ∫ x : V, ((b ^ 2 - 2 * b * ‖x‖⁻¹) * Real.exp (-b * ‖x‖)) • f x := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hroot (y : ℝ) (hy : 0 ≤ y) : (y ^ 2) ^ (1 / 2 : ℝ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hroot' (y : ℝ) (hy : 0 ≤ y) : (y ^ 2) ^ (-(1 / 2) : ℝ) = y⁻¹ := by
    rw [Real.rpow_neg (by positivity), hroot y hy]
  -- `t⁻¹ √(1 + t² r²) ≥ r` and `t / √(1 + t² r²) ≤ 1/r`
  have hge {t : ℝ} (ht : 0 < t) (x : V) : ‖x‖ ≤ t⁻¹ * (1 + t ^ 2 * ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have h : t * ‖x‖ ≤ (1 + t ^ 2 * ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← hroot (t * ‖x‖) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by rw [mul_pow]; linarith) (by norm_num)
    calc ‖x‖ = t⁻¹ * (t * ‖x‖) := by field_simp
      _ ≤ _ := by gcongr
  have hψle {t : ℝ} (ht : 0 < t) (x : V) : regGroundState b t x ≤ Real.exp (-b * ‖x‖) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [hge ht x]
  have hS : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hfac (n : ℕ) (hn : 0 < n) (x : V) : 1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2 =
      (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hψt (x : V) : Tendsto (fun n : ℕ => regGroundState b n x) atTop
      (𝓝 (Real.exp (-b * ‖x‖))) := by
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) atTop
        (𝓝 ((0 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))) :=
      (hS.add_const _).rpow_const (Or.inr (by norm_num))
    rw [zero_add, hroot _ (norm_nonneg x)] at h1
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul (-b) (h1.congr' ?_))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hfac n hn, Real.mul_rpow (by positivity) (by positivity), hroot _ hn'.le,
      inv_mul_cancel_left₀ hn'.ne']
  -- `t w → 1/r`, `w → 0`
  have hnw (x : V) (hx : x ≠ 0) : Tendsto (fun n : ℕ =>
      (n : ℝ) * (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) atTop (𝓝 ‖x‖⁻¹) := by
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) ^ 2)⁻¹ + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) atTop
        (𝓝 ((0 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ))) :=
      (hS.add_const _).rpow_const (Or.inl (by positivity))
    rw [zero_add, hroot' _ hx'.le] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hfac n hn, Real.mul_rpow (by positivity) (by positivity), hroot' _ hn'.le,
      mul_inv_cancel_left₀ hn'.ne']
  have hw0 (x : V) (hx : x ≠ 0) : Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0)).mul (hnw x hx)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact inv_mul_cancel_left₀ hn'.ne' _
  have hwle (n : ℕ) (hn : 0 < n) (x : V) (hx : x ≠ 0) :
      (n : ℝ) * (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) ≤ ‖x‖⁻¹ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) hx']
    have := hge hn' x
    calc (n : ℝ) * ‖x‖ ≤ n * ((n : ℝ)⁻¹ * (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by field_simp
  have hE : Integrable fun x : V => Real.exp (-b * ‖x‖) := by
    simpa only [neg_mul] using TauCeti.integrable_exp_neg_mul_norm (volume : Measure V) hb
  have hψ0 (t : ℝ) (x : V) : 0 ≤ regGroundState b t x := (Real.exp_pos _).le
  -- both sides are limits
  have hψm (n : ℕ) : Measurable (regGroundState b n : V → ℝ) := by unfold regGroundState; fun_prop
  have L : Tendsto (fun n : ℕ => ∫ x : V, regGroundState b n x • Δ f x) atTop
      (𝓝 (∫ x : V, Real.exp (-b * ‖x‖) • Δ f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Δ f x‖)
      (.of_forall fun n => (hψm n).aestronglyMeasurable.smul (by fun_prop)) ?_
      (Δ f).integrable.norm (.of_forall fun x => (hψt x).smul_const _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine .of_forall fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (hψ0 n x)]
    refine mul_le_of_le_one_left (norm_nonneg _) ((hψle (by exact_mod_cast hn) x).trans ?_)
    rw [Real.exp_le_one_iff]
    nlinarith [norm_nonneg x]
  -- the dominating function `(3b/‖x‖ + b²) ‖f‖ ψ₀`
  have hdom : Integrable fun x : V => (3 * b * ‖x‖⁻¹ + b ^ 2) * Real.exp (-b * ‖x‖) * ‖f x‖ := by
    obtain ⟨h1, -⟩ := potential_toLp hd.ge 1 f
    have h2 : MemLp (fun x : V => ‖x‖⁻¹ * ‖f x‖) 2 volume := by
      have h3 : MemLp (fun x : V => ‖((-1 * ‖x‖⁻¹ : ℝ) : ℂ) *
        (f.toLp 2 volume : Lp ℂ 2 (volume : Measure V)) x‖) 2 volume := MemLp.norm h1
      refine h3.ae_eq ?_
      filter_upwards [coeFn_toLp f two_ne_zero volume] with x hx
      rw [hx, norm_mul, Complex.norm_real]
      simp
    have h4 : MemLp (fun x : V => Real.exp (-b * ‖x‖)) 2 volume := by
      refine (memLp_exp_neg_mul_norm hb).norm.ae_eq (.of_forall fun x => ?_)
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5 := h2.integrable_mul h4
    have h6 := (f.memLp 2 two_ne_zero (volume : Measure V)).norm.integrable_mul h4
    refine ((h5.const_mul (3 * b)).add (h6.const_mul (b ^ 2))).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have R : Tendsto (fun n : ℕ => ∫ x : V, (laplacianFactor b n x * regGroundState b n x) • f x)
      atTop
      (𝓝 (∫ x : V, ((b ^ 2 - 2 * b * ‖x‖⁻¹) * Real.exp (-b * ‖x‖)) • f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun n => ?_) ?_ hdom ?_
    · have : Measurable (laplacianFactor b n : V → ℝ) := by unfold laplacianFactor; fun_prop
      exact (this.mul (hψm n)).aestronglyMeasurable.smul (by fun_prop)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [Measure.ae_ne volume (0 : V)] with x hx
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (hψ0 n x)]
      gcongr
      · exact hψ0 n x
      · have hq : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) * ‖x‖)]
        have h1 := hwle n hn x hx
        set w := (1 + (n : ℝ) ^ 2 * ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) with hwdef
        have hwp : 0 < w := Real.rpow_pos_of_pos (by linarith) _
        have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)
        have e : laplacianFactor b n x =
            -(2 * b * (n * w)) - b * (n * w) * w ^ 2 + b ^ 2 * (1 - w ^ 2) := by
          rw [laplacianFactor, ← hwdef]; ring
        have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hwp.le hw1
        have h2 : 0 ≤ b * (n * w) := by positivity
        have h3 : b * (n * w) ≤ b * ‖x‖⁻¹ := by gcongr
        have h4 : b * (n * w) * w ^ 2 ≤ b * (n * w) := mul_le_of_le_one_right h2 hw2
        have h5 : 0 ≤ b * (n * w) * w ^ 2 := by positivity
        have h6 : b ^ 2 * (1 - w ^ 2) ≤ b ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg w]
        have h7 : 0 ≤ b ^ 2 * (1 - w ^ 2) := mul_nonneg (sq_nonneg b) (by linarith)
        rw [e, Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith
      · exact hψle hn' x
    · filter_upwards [Measure.ae_ne volume (0 : V)] with x hx
      refine Tendsto.smul_const (Tendsto.mul ?_ (hψt x)) _
      have h1 := hnw x hx
      have h2 := hw0 x hx
      have := (((h1.const_mul (2 * b)).neg.sub ((h1.const_mul b).mul (h2.pow 2))).add
        (((h2.pow 2).const_sub 1).const_mul (b ^ 2)))
      refine (this.congr fun n => ?_).trans (le_of_eq ?_)
      · rw [laplacianFactor]; ring
      · congr 1; ring
  refine tendsto_nhds_unique L (R.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (integral_regGroundState_smul_laplacian hd hb.le (by exact_mod_cast hn) f).symm

/-- The ground state is not zero. -/
theorem toLp_exp_neg_mul_norm_ne_zero {b : ℝ} (hb : 0 < b) :
    (memLp_exp_neg_mul_norm (V := V) hb).toLp ≠ 0 := fun h => by
  have h1 := (memLp_exp_neg_mul_norm (V := V) hb).coeFn_toLp
  rw [h] at h1
  obtain ⟨x, h2, h3⟩ := (h1.and (Lp.coeFn_zero ℂ 2 (volume : Measure V))).exists
  rw [h3] at h2
  exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' h2.symm

/-- **The ground state**: `exp (-b ‖x‖)` with `b = k/(2c)` lies in the domain of `-c Δ - k/‖x‖` and
is an eigenvector with eigenvalue `-k²/(4c)`. -/
theorem hamiltonian_groundState (hd : Module.finrank ℝ V = 3) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ h : (memLp_exp_neg_mul_norm (V := V) (by positivity : 0 < k / (2 * c))).toLp ∈
        (hamiltonian V c k).domain,
      hamiltonian V c k ⟨_, h⟩ = ((-(k ^ 2 / (4 * c)) : ℝ) : ℂ) •
        (memLp_exp_neg_mul_norm (V := V) (by positivity : 0 < k / (2 * c))).toLp := by
  set b := k / (2 * c) with hbdef
  have hb : 0 < b := by positivity
  set ψ : Lp ℂ 2 (volume : Measure V) := (memLp_exp_neg_mul_norm hb).toLp
  have hψ : ψ =ᵐ[volume] fun x : V => (Real.exp (-b * ‖x‖) : ℂ) :=
    (memLp_exp_neg_mul_norm hb).coeFn_toLp
  have hT := isSelfAdjoint_hamiltonian (V := V) hd.ge hc k
  set E : ℂ := ((-(k ^ 2 / (4 * c)) : ℝ) : ℂ)
  -- on Schwartz functions
  have hS (f : 𝓢(V, ℂ)) (h : f.toLp 2 volume ∈ (hamiltonian V c k).domain) :
      ⟪ψ, hamiltonian V c k ⟨_, h⟩⟫_ℂ = ⟪E • ψ, f.toLp 2 volume⟫_ℂ := by
    have e : hamiltonian V c k ⟨_, h⟩ = (-c • Δ f).toLp 2 volume + potential V k ⟨_, h.2⟩ := by
      rw [← (negLaplacian_toLp c f).2]; rfl
    have e1 : ⟪ψ, (-c • Δ f).toLp 2 volume⟫_ℂ = -c • ∫ x : V, Real.exp (-b * ‖x‖) • Δ f x := by
      rw [inner_def, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [hψ, coeFn_toLp (-c • Δ f) two_ne_zero volume] with x h1 h2
      rw [h1, h2, smul_apply, RCLike.inner_apply, Complex.conj_ofReal]
      simp only [Complex.real_smul]; ring
    have hi1 := integrable_inner (𝕜 := ℂ) ψ (potential V k ⟨_, h.2⟩)
    have hi2 := integrable_inner (𝕜 := ℂ) (E • ψ) (f.toLp 2 volume)
    have e2 : -c • ∫ x : V, ((b ^ 2 - 2 * b * ‖x‖⁻¹) * Real.exp (-b * ‖x‖)) • f x =
        ⟪E • ψ, f.toLp 2 volume⟫_ℂ - ⟪ψ, potential V k ⟨_, h.2⟩⟫_ℂ := by
      rw [inner_def, inner_def, ← integral_sub hi2 hi1, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [hψ, coeFn_toLp f two_ne_zero volume, Lp.coeFn_smul E ψ,
        coeFn_mulOp (fun x : V => -k * ‖x‖⁻¹) ⟨_, h.2⟩] with x h1 h2 h3 h4
      have h4' : potential V k ⟨_, h.2⟩ x = ((-k * ‖x‖⁻¹ : ℝ) : ℂ) * f x := by rw [← h2]; exact h4
      rw [h3, Pi.smul_apply, h1, h2, h4', RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have hck : k = 2 * c * b := by rw [hbdef]; field_simp
      have hE : k ^ 2 / (4 * c) = c * b ^ 2 := by rw [hck]; field_simp; ring
      rw [hE, hck]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [e, inner_add_right, e1, integral_exp_neg_mul_norm_smul_laplacian hd hb, e2, sub_add_cancel]
  have hall (x : (hamiltonian V c k).domain) : ⟪E • ψ, (x : Lp ℂ 2 (volume : Measure V))⟫_ℂ =
      ⟪ψ, hamiltonian V c k x⟫_ℂ := by
    obtain ⟨s, hs, t1, -, t3⟩ := exists_schwartz_tendsto_hamiltonian hd.ge hc k x
    refine tendsto_nhds_unique (tendsto_const_nhds.inner t1) ?_
    exact (tendsto_const_nhds.inner t3).congr fun n => hS (s n) (hs n)
  have hmem : ψ ∈ (hamiltonian V c k).domain := by
    rw [← LinearPMap.isSelfAdjoint_def.mp hT]
    exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨E • ψ, hall⟩
  refine ⟨hmem, ?_⟩
  refine hT.dense_domain.eq_of_inner_left (𝕜 := ℂ) fun x hx => ?_
  rw [hall ⟨x, hx⟩]
  exact hT.isFormalAdjoint ⟨ψ, hmem⟩ ⟨x, hx⟩

end QuantumMechanics.Coulomb
