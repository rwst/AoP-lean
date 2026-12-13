/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Schwartz functions that vanish at a point with all their derivatives

`SchwartzMap.flatAt a` is the space of the Schwartz functions that vanish at `a` with all their
derivatives. It is closed, and multiplications and derivatives map it to itself. Nevertheless it is
large: if `φ` is a smooth cut-off with `φ = 1` near `0`, then `f - φ(c x) f` is flat at `0` for
every Schwartz function `f` and every `c`, and for large `c` it differs little from `f`: with
`d = dim E`, `‖cᵐ ψ(c x) g‖_{L²}` is of the order `c^{m - d/2}`. So `c = n → ∞` gives approximations
of `f` by functions flat at `0` that respect all differential operators of order `m < d/2`.

## Main results

* `SchwartzMap.isClosed_flatAt`, `SchwartzMap.smulLeftCLM_mem_flatAt`,
  `SchwartzMap.lineDerivOp_mem_flatAt`;
* `SchwartzMap.sub_smulLeftCLM_mem_flatAt`: the cut-off functions are flat at `0`;
* `SchwartzMap.lineDerivOp_smulLeftCLM`: the product rule;
* `SchwartzMap.tendsto_pow_smul_toLp_dilation`: `cᵐ ψ(c x) g → 0` in `L²` for `2 m < dim E`.
-/

open Filter MeasureTheory Module Topology
open scoped ContDiff LineDeriv SchwartzMap

@[expose] public noncomputable section

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Flat functions -/

/-- The Schwartz functions that vanish at `a` with all their derivatives. -/
def flatAt (a : E) : Submodule ℂ 𝓢(E, ℂ) where
  carrier := {f | ∀ m, iteratedFDeriv ℝ m f a = 0}
  zero_mem' m := by
    change iteratedFDeriv ℝ m (fun _ : E => (0 : ℂ)) a = 0
    simp
  add_mem' {f g} hf hg m := by
    change iteratedFDeriv ℝ m (⇑f + ⇑g) a = 0
    rw [iteratedFDeriv_add_apply (f.smooth m).contDiffAt (g.smooth m).contDiffAt, hf, hg, add_zero]
  smul_mem' c f hf m := by
    change iteratedFDeriv ℝ m (c • ⇑f) a = 0
    rw [iteratedFDeriv_const_smul_apply (f.smooth m).contDiffAt, hf, smul_zero]

variable {a : E} {f : 𝓢(E, ℂ)}

lemma mem_flatAt : f ∈ flatAt a ↔ ∀ m, iteratedFDeriv ℝ m f a = 0 := Iff.rfl

lemma apply_eq_zero_of_mem_flatAt (hf : f ∈ flatAt a) : f a = 0 := by
  have h := norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := a)
  rwa [hf 0, norm_zero, eq_comm, norm_eq_zero] at h

/-- A function that vanishes near `a` is flat at `a`. -/
lemma mem_flatAt_of_eventuallyEq (hf : f =ᶠ[𝓝 a] 0) : f ∈ flatAt a := fun m => by
  rw [(hf.iteratedFDeriv ℝ m).eq_of_nhds]
  change iteratedFDeriv ℝ m (fun _ : E => (0 : ℂ)) a = 0
  simp

/-- The flat functions are a closed subspace of the Schwartz space. -/
theorem isClosed_flatAt (a : E) : IsClosed ((flatAt a : Submodule ℂ 𝓢(E, ℂ)) : Set 𝓢(E, ℂ)) := by
  have h : ((flatAt a : Submodule ℂ 𝓢(E, ℂ)) : Set 𝓢(E, ℂ)) =
      ⋂ m, {f : 𝓢(E, ℂ) | ‖iteratedFDeriv ℝ m f a‖ ≤ 0} := by
    ext f
    simp [mem_flatAt]
  rw [h]
  refine isClosed_iInter fun m => ?_
  let q : Seminorm ℂ 𝓢(E, ℂ) := .of (fun f => ‖iteratedFDeriv ℝ m f a‖)
    (fun f g => by
      change ‖iteratedFDeriv ℝ m (⇑f + ⇑g) a‖ ≤ _
      rw [iteratedFDeriv_add_apply (f.smooth m).contDiffAt (g.smooth m).contDiffAt]
      exact norm_add_le _ _)
    (fun c f => by
      change ‖iteratedFDeriv ℝ m (c • ⇑f) a‖ = _
      rw [iteratedFDeriv_const_smul_apply (f.smooth m).contDiffAt, norm_smul])
  have hq : Continuous q := Seminorm.continuous_of_le
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, m)) fun f => by
      have := f.le_seminorm ℂ 0 m a
      rwa [pow_zero, one_mul] at this
  exact isClosed_le hq continuous_const

/-- Multiplication by a function of temperate growth maps flat functions to flat functions. -/
theorem smulLeftCLM_mem_flatAt {g : E → ℂ} (hg : g.HasTemperateGrowth) (hf : f ∈ flatAt a) :
    smulLeftCLM ℂ g f ∈ flatAt a := fun m => by
  rw [smulLeftCLM_apply hg, ← norm_le_zero_iff]
  refine (norm_iteratedFDeriv_smul_le hg.1 (f.smooth ⊤) a (mod_cast le_top)).trans_eq ?_
  exact Finset.sum_eq_zero fun i _ => by rw [hf, norm_zero, mul_zero]

/-- Derivatives map flat functions to flat functions. -/
theorem lineDerivOp_mem_flatAt (v : E) (hf : f ∈ flatAt a) : ∂_{v} f ∈ flatAt a := fun m => by
  have h : ⇑(∂_{v} f : 𝓢(E, ℂ)) = fun x => fderiv ℝ f x v :=
    funext (lineDerivOp_apply_eq_fderiv v f)
  have h1 : ContDiffAt ℝ m (fderiv ℝ f) a :=
    ((f.smooth ⊤).fderiv_right (m := m) (mod_cast le_top)).contDiffAt
  rw [h, ← norm_le_zero_iff]
  refine (norm_iteratedFDeriv_clm_apply_const h1 le_rfl).trans_eq ?_
  rw [norm_iteratedFDeriv_fderiv, hf, norm_zero, mul_zero]

/-! ### Dilations and cut-offs -/

lemma lineDerivOp_dilate (ψ : 𝓢(E, ℂ)) {c : ℝ} (hc : c ≠ 0) (v : E) :
    ∂_{v} (ψ.dilate hc) = (c : ℂ) • (∂_{v} ψ : 𝓢(E, ℂ)).dilate hc := by
  ext x
  rw [smul_apply, dilate_apply, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
    coe_dilate, fderiv_comp_smul, smul_apply, Complex.coe_smul]

/-- The product rule `∂ᵥ (ψ g) = (∂ᵥ ψ) g + ψ ∂ᵥ g`. -/
theorem lineDerivOp_smulLeftCLM (ψ g : 𝓢(E, ℂ)) (v : E) :
    ∂_{v} (smulLeftCLM ℂ ψ g) =
      smulLeftCLM ℂ (∂_{v} ψ : 𝓢(E, ℂ)) g + smulLeftCLM ℂ ψ (∂_{v} g) := by
  ext x
  rw [add_apply, smulLeftCLM_apply_apply (by fun_prop), smulLeftCLM_apply_apply (by fun_prop),
    lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
    smulLeftCLM_apply (by fun_prop)]
  have h := (ψ.differentiableAt (x := x)).hasFDerivAt.smul (g.differentiableAt (x := x)).hasFDerivAt
  change fderiv ℝ (⇑ψ • ⇑g) x v = _
  rw [h.fderiv]
  simp
  ring

/-- **The cut-off.** If `φ = 1` near `0`, then `f - φ(c x) f` is flat at `0`. -/
theorem sub_smulLeftCLM_mem_flatAt {φ : 𝓢(E, ℂ)} (hφ : φ =ᶠ[𝓝 0] 1) {c : ℝ} (hc : c ≠ 0)
    (f : 𝓢(E, ℂ)) : f - smulLeftCLM ℂ (φ.dilate hc) f ∈ flatAt 0 := by
  refine mem_flatAt_of_eventuallyEq ?_
  have h : Tendsto (fun x : E => c • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul c).tendsto (0 : E)
  filter_upwards [h.eventually hφ] with x hx
  rw [sub_apply, smulLeftCLM_apply_apply (by fun_prop), dilate_apply, hx]
  simp

section Measure

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- `‖ψ(c x)‖²_{L²} = c^{-d} ‖ψ‖²_{L²}` for `c > 0`. -/
lemma norm_toLp_dilate_sq (ψ : 𝓢(E, ℂ)) {c : ℝ} (hc : 0 < c) :
    ‖(ψ.dilate hc.ne').toLp 2 μ‖ ^ 2 = (c ^ finrank ℝ E)⁻¹ * ‖ψ.toLp 2 μ‖ ^ 2 := by
  have h := Measure.eLpNorm_comp_smul_restrict_preimage μ ψ hc.ne' 2 Set.univ
  rw [Set.preimage_univ, Measure.restrict_univ, ← coe_dilate ψ hc.ne'] at h
  rw [norm_toLp, norm_toLp, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow,
    inv_pow, abs_of_pos hc, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]
  norm_num

/-- `‖ψ(c x) g‖_{L²} ≤ C ‖ψ(c x)‖_{L²}` if `|g| ≤ C`. -/
lemma norm_toLp_smulLeftCLM_le (ψ g : 𝓢(E, ℂ)) :
    ‖(smulLeftCLM ℂ ψ g).toLp 2 μ‖ ≤ SchwartzMap.seminorm ℂ 0 0 g * ‖ψ.toLp 2 μ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(smulLeftCLM ℂ ψ g).coeFn_toLp 2 μ, ψ.coeFn_toLp 2 μ] with x h1 h2
  rw [h1, h2, smulLeftCLM_apply_apply (by fun_prop), norm_smul, mul_comm]
  gcongr
  exact norm_le_seminorm ℂ g x

/-- **The cut-off terms are small.** For `2 m < dim E`, `cᵐ ψ(c x) g → 0` in `L²` along
`c = 1, 2, 3, …`. -/
theorem tendsto_pow_smul_toLp_dilate {m : ℕ} (hm : 2 * m < finrank ℝ E) (ψ g : 𝓢(E, ℂ)) :
    Tendsto (fun n : ℕ => ((((n + 1 : ℝ) : ℂ) ^ m) •
      smulLeftCLM ℂ (ψ.dilate (Nat.cast_add_one_ne_zero n)) g).toLp 2 μ) atTop (𝓝 0) := by
  set S := SchwartzMap.seminorm ℂ 0 0 g
  have hS : 0 ≤ S := apply_nonneg _ _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  -- `‖c^m ψ(c x) g‖² ≤ S² ‖ψ‖² / c`
  have hle : ∀ n : ℕ, ‖((((n + 1 : ℝ) : ℂ) ^ m) •
      smulLeftCLM ℂ (ψ.dilate (Nat.cast_add_one_ne_zero n)) g).toLp 2 μ‖ ^ 2 ≤
        S ^ 2 * ‖ψ.toLp 2 μ‖ ^ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    generalize hψ : ψ.dilate (Nat.cast_add_one_ne_zero n) = ψ'
    have h1 : ‖ψ'.toLp 2 μ‖ ^ 2 = (((n : ℝ) + 1) ^ finrank ℝ E)⁻¹ * ‖ψ.toLp 2 μ‖ ^ 2 :=
      hψ ▸ norm_toLp_dilate_sq μ ψ (c := (n : ℝ) + 1) (by positivity)
    have hc1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    clear hψ
    generalize (n : ℝ) + 1 = c at *
    have hc0 : 0 < c := by linarith
    have h2 : ((c : ℂ) ^ m • smulLeftCLM ℂ ψ' g).toLp 2 μ =
        (c : ℂ) ^ m • (smulLeftCLM ℂ ψ' g).toLp 2 μ := (toLpCLM ℂ ℂ 2 μ).map_smul _ _
    rw [h2, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_pow, ← pow_mul]
    calc c ^ (m * 2) * ‖(smulLeftCLM ℂ ψ' g).toLp 2 μ‖ ^ 2
        ≤ c ^ (m * 2) * (S * ‖ψ'.toLp 2 μ‖) ^ 2 := by
          gcongr
          exact norm_toLp_smulLeftCLM_le μ _ g
      _ = S ^ 2 * ‖ψ.toLp 2 μ‖ ^ 2 * (c ^ (m * 2) * (c ^ finrank ℝ E)⁻¹) := by
          rw [mul_pow, h1]; ring
      _ ≤ S ^ 2 * ‖ψ.toLp 2 μ‖ ^ 2 * (1 / c) := by
          gcongr
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hc0, one_mul, ← pow_succ]
          exact pow_le_pow_right₀ hc1 (by omega)
  have h0 : Tendsto (fun n : ℕ => S ^ 2 * ‖ψ.toLp 2 μ‖ ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (S ^ 2 * ‖ψ.toLp 2 μ‖ ^ 2)
  have h1 := (squeeze_zero (fun _ => sq_nonneg _) hle h0).sqrt
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun n => Real.sqrt_sq (norm_nonneg _)

end Measure

end SchwartzMap
