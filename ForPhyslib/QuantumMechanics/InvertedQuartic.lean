/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.ForwardHamiltonian
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The operator `p² - c x⁴` on Schwartz functions is not essentially self-adjoint

Let `p = -i d/dx` and `c > 0`. A classical particle in the potential `-c x⁴` reaches infinity in
finite time. Correspondingly `T = p² - c x⁴` on `𝓢(ℝ)` is not essentially self-adjoint. This file
gives an explicit witness.

Put `c = 9a²` and let `χ` be smooth with `χ = 0` on `(-∞, 1]` and `χ = 1` on `[2, ∞)`. The function
`φ(x) = χ(x) x⁻¹ e^{iax³}` is in `L²(ℝ)`, and so is `Tφ = -φ'' - c x⁴ φ`, which is
`-2x⁻³ e^{iax³}` for `x > 2`. Integration by parts against a Schwartz function has no boundary
terms, so `φ` lies in the domain of the adjoint. But the Wronskian `φ̄ φ' - φ̄' φ` equals `6ia` for
`x > 2`, so `⟨Tφ, φ⟩ ≠ ⟨φ, Tφ⟩`: the adjoint is not symmetric.

## Main results

* `QuantumMechanics.not_isEssentiallySelfAdjoint_of_inner_ne`: two vectors `φ`, `ψ = A† φ` with
  `⟨ψ, φ⟩ ≠ ⟨φ, ψ⟩` exclude essential self-adjointness.
* `QuantumMechanics.invertedQuartic`: `f ↦ -f'' - c x⁴ f` on `𝓢(ℝ)`.
* `QuantumMechanics.exists_invertedQuartic_witness`: `φ`, `ψ ∈ L²(ℝ)` with `⟨ψ, f⟩ = ⟨φ, T f⟩` for
  all Schwartz `f`, and `⟨ψ, φ⟩ ≠ ⟨φ, ψ⟩`.
-/

open MeasureTheory Filter Topology Set Complex SchwartzMap
open scoped InnerProductSpace ComplexConjugate LinearPMap ContDiff

@[expose] public noncomputable section

namespace QuantumMechanics

/-! ### A criterion -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If `⟨ψ, x⟩ = ⟨φ, A x⟩` on the domain of a symmetric `A`, so that `ψ = A† φ`, and
`⟨ψ, φ⟩ ≠ ⟨φ, ψ⟩`, then `A` is not essentially self-adjoint: the adjoint is not symmetric. -/
theorem not_isEssentiallySelfAdjoint_of_inner_ne {A : E →ₗ.[ℂ] E} (hdense : A.HasDenseDomain)
    (hsym : A.IsSymmetric) {φ ψ : E} (h : ∀ x : A.domain, ⟪ψ, (x : E)⟫_ℂ = ⟪φ, A x⟫_ℂ)
    (hne : ⟪ψ, φ⟫_ℂ ≠ ⟪φ, ψ⟫_ℂ) : ¬ A.IsEssentiallySelfAdjoint := by
  intro hess
  have hd : Dense (A.domain : Set E) := LinearPMap.hasDenseDomain_def.mp hdense
  have hadj : A.closure† = A† :=
    (hsym.isUnbounded_iff_hasDenseDomain.mpr hdense).adjoint_closure_eq_adjoint
  have hsa : IsSelfAdjoint A† := by
    rw [← hadj]
    exact LinearPMap.IsSelfAdjoint.adjoint hess
  have hφ : φ ∈ A†.domain := by
    rw [LinearPMap.mem_adjoint_domain_iff]
    have hc : Continuous fun x : A.domain => ⟪ψ, (x : E)⟫_ℂ :=
      continuous_const.inner continuous_subtypeVal
    exact hc.congr h
  have hA : A† ⟨φ, hφ⟩ = ψ := LinearPMap.adjoint_apply_eq hd ⟨φ, hφ⟩ h
  have := LinearPMap.IsSelfAdjoint.isSymmetric hsa ⟨φ, hφ⟩ ⟨φ, hφ⟩
  rw [hA] at this
  exact hne this

end Criterion

/-! ### The witness -/

/-- `φ(x) = χ(x) x⁻¹ e^{iax³}`, with a smooth step `χ` from `0` at `1` to `1` at `2`. -/
def quarticWitness (a x : ℝ) : ℂ :=
  ((Real.smoothTransition (x - 1) * x⁻¹ : ℝ) : ℂ) * cexp ((a * x ^ 3 : ℝ) * I)

variable (a : ℝ)

lemma quarticWitness_of_le {x : ℝ} (hx : x ≤ 1) : quarticWitness a x = 0 := by
  simp [quarticWitness, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

lemma quarticWitness_of_ge {x : ℝ} (hx : 2 ≤ x) :
    quarticWitness a x = (x : ℂ)⁻¹ * cexp ((a * x ^ 3 : ℝ) * I) := by
  simp [quarticWitness, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1)]

lemma contDiff_quarticWitness : ContDiff ℝ ∞ (quarticWitness a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge x 1 with hx | hx
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using quarticWitness_of_le a (le_of_lt hy)
  · have hx0 : x ≠ 0 := by linarith
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => Real.smoothTransition (x - 1) * x⁻¹) x :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.mul
        (contDiffAt_inv ℝ hx0)
    have h2 : ContDiff ℝ ∞ (fun x : ℝ => cexp ((a * x ^ 3 : ℝ) * I)) :=
      ((ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 3))).mul
        contDiff_const).cexp
    exact (ofRealCLM.contDiff.contDiffAt.comp x h1).mul h2.contDiffAt

/-- The first derivative of the witness. -/
def quarticWitness' (x : ℝ) : ℂ := deriv (quarticWitness a) x

/-- The second derivative of the witness. -/
def quarticWitness'' (x : ℝ) : ℂ := deriv (quarticWitness' a) x

lemma contDiff_quarticWitness' : ContDiff ℝ ∞ (quarticWitness' a) :=
  (contDiff_infty_iff_deriv.mp (contDiff_quarticWitness a)).2

lemma hasDerivAt_quarticWitness (x : ℝ) :
    HasDerivAt (quarticWitness a) (quarticWitness' a x) x :=
  ((contDiff_quarticWitness a).differentiable (by simp) x).hasDerivAt

lemma hasDerivAt_quarticWitness' (x : ℝ) :
    HasDerivAt (quarticWitness' a) (quarticWitness'' a x) x :=
  ((contDiff_quarticWitness' a).differentiable (by simp) x).hasDerivAt

lemma continuous_quarticWitness'' : Continuous (quarticWitness'' a) :=
  (contDiff_infty_iff_deriv.mp (contDiff_quarticWitness' a)).2.continuous

lemma quarticWitness'_of_lt {x : ℝ} (hx : x < 1) : quarticWitness' a x = 0 := by
  have : quarticWitness a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using quarticWitness_of_le a (le_of_lt hy)
  rw [quarticWitness', this.deriv_eq, deriv_const]

lemma quarticWitness''_of_lt {x : ℝ} (hx : x < 1) : quarticWitness'' a x = 0 := by
  have : quarticWitness' a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using quarticWitness'_of_lt a hy
  rw [quarticWitness'', this.deriv_eq, deriv_const]

private lemma hasDerivAt_cexp_cube (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp ((a * x ^ 3 : ℝ) * I))
      (3 * a * x ^ 2 * I * cexp ((a * x ^ 3 : ℝ) * I)) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul a).ofReal_comp.mul_const I).cexp
  convert h using 1
  push_cast
  ring

private lemma hasDerivAt_ofReal_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-((x : ℂ) ^ 2)⁻¹) x := by
  have h := (hasDerivAt_inv hx).ofReal_comp
  convert h using 1
  · ext y; push_cast; rfl
  · push_cast; rfl

lemma quarticWitness'_of_gt {x : ℝ} (hx : 2 < x) :
    quarticWitness' a x =
      (-((x : ℂ) ^ 2)⁻¹ + 3 * a * x * I) * cexp ((a * x ^ 3 : ℝ) * I) := by
  have hx0 : x ≠ 0 := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have he : quarticWitness a =ᶠ[𝓝 x] fun x => (x : ℂ)⁻¹ * cexp ((a * x ^ 3 : ℝ) * I) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using quarticWitness_of_ge a (le_of_lt hy)
  rw [quarticWitness', he.deriv_eq,
    ((hasDerivAt_ofReal_inv hx0).fun_mul (hasDerivAt_cexp_cube a x)).deriv]
  field_simp

lemma quarticWitness''_of_gt {x : ℝ} (hx : 2 < x) :
    quarticWitness'' a x =
      (2 * ((x : ℂ) ^ 3)⁻¹ - 9 * a ^ 2 * x ^ 3) * cexp ((a * x ^ 3 : ℝ) * I) := by
  have hx0 : x ≠ 0 := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have he : quarticWitness' a =ᶠ[𝓝 x] fun x =>
      (-((x : ℂ) ^ 2)⁻¹ + 3 * a * x * I) * cexp ((a * x ^ 3 : ℝ) * I) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using quarticWitness'_of_gt a hy
  have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) (-(2 * ((x : ℂ) ^ 3)⁻¹)) x := by
    have h := ((hasDerivAt_ofReal_inv hx0).pow 2)
    convert h using 1
    · ext y; simp
    · push_cast; field_simp
  have h2 : HasDerivAt (fun x : ℝ => 3 * (a : ℂ) * x * I) (3 * a * I) x := by
    have h := ((hasDerivAt_id x).ofReal_comp.const_mul (3 * (a : ℂ))).mul_const I
    simpa using h
  rw [quarticWitness'', he.deriv_eq,
    ((h1.fun_neg.fun_add h2).fun_mul (hasDerivAt_cexp_cube a x)).deriv]
  field_simp
  linear_combination (9 * (a : ℂ) ^ 2 * x ^ 6) * I_sq

/-- `ψ = -φ'' - 9a² x⁴ φ`. -/
def quarticImage (x : ℝ) : ℂ := -quarticWitness'' a x - 9 * a ^ 2 * x ^ 4 * quarticWitness a x

lemma quarticImage_of_gt {x : ℝ} (hx : 2 < x) :
    quarticImage a x = -(2 * ((x : ℂ) ^ 3)⁻¹) * cexp ((a * x ^ 3 : ℝ) * I) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
  rw [quarticImage, quarticWitness''_of_gt a hx, quarticWitness_of_ge a hx.le]
  field_simp
  ring

lemma continuous_quarticImage : Continuous (quarticImage a) := by
  have h1 := continuous_quarticWitness'' a
  have h2 := (contDiff_quarticWitness a).continuous
  unfold quarticImage
  fun_prop

/-- A continuous function that vanishes for `x < 1` and is at most `2/x` for `x > 2` is in `L²`. -/
private lemma memLp_two_of_tail {g : ℝ → ℂ} (hc : Continuous g) (h0 : ∀ x < 1, g x = 0)
    (ht : ∀ x, 2 < x → ‖g x‖ ≤ 2 * x⁻¹) : MemLp g 2 volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ((integrable_inv_one_add_sq).const_mul (5 * C ^ 2 + 8)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases lt_or_ge x 1 with h | h
  · rw [h0 x h]
    rw [norm_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  rcases le_or_gt x 2 with h' | h'
  · have h1 : ‖g x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC x ⟨h, h'⟩) 2
    have h2 : 1 + x ^ 2 ≤ 5 := by nlinarith
    nlinarith [sq_nonneg C, sq_nonneg ‖g x‖]
  · have hx : 0 < x := by linarith
    have h1 : ‖g x‖ ^ 2 ≤ (2 * x⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ht x h') 2
    have h2 : (2 * x⁻¹) ^ 2 * (1 + x ^ 2) ≤ 8 := by
      rw [mul_pow, inv_pow, mul_assoc, inv_mul_eq_div, ← le_div_iff₀' (by norm_num),
        div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖g x‖ ^ 2 * (1 + x ^ 2) ≤ (2 * x⁻¹) ^ 2 * (1 + x ^ 2) := by gcongr
      _ ≤ 5 * C ^ 2 + 8 := by nlinarith [sq_nonneg C]

lemma memLp_quarticWitness : MemLp (quarticWitness a) 2 volume := by
  refine memLp_two_of_tail (contDiff_quarticWitness a).continuous
    (fun x hx => quarticWitness_of_le a hx.le) fun x hx => ?_
  have hx0 : 0 < x := by linarith
  rw [quarticWitness_of_ge a hx.le, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_inv,
    norm_real, Real.norm_of_nonneg hx0.le]
  linarith [inv_pos.mpr hx0]

lemma memLp_quarticImage : MemLp (quarticImage a) 2 volume := by
  refine memLp_two_of_tail (continuous_quarticImage a)
    (fun x hx => by simp [quarticImage, quarticWitness_of_le a hx.le, quarticWitness''_of_lt a hx])
    fun x hx => ?_
  have hx0 : 0 < x := by linarith
  rw [quarticImage_of_gt a hx, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_neg, norm_mul,
    norm_inv, norm_pow, norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_ofNat]
  gcongr
  exact le_self_pow₀ (by linarith) (by norm_num)

/-! ### The operator and the two pairings -/

/-- `T f = -f'' - c x⁴ f` on Schwartz functions: `p² - c x⁴` with `p = -i d/dx`. -/
def invertedQuartic (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  -(derivCLM ℂ ℂ ∘L derivCLM ℂ ℂ) - smulLeftCLM ℂ (fun x : ℝ => ((c * x ^ 4 : ℝ) : ℂ))

lemma invertedQuartic_apply (c : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    invertedQuartic c f x = -deriv (deriv f) x - c * x ^ 4 * f x := by
  have h : (derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := funext fun x => derivCLM_apply ℂ f x
  have hg : (fun x : ℝ => ((c * x ^ 4 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  change -(derivCLM ℂ ℂ (derivCLM ℂ ℂ f) x) - smulLeftCLM ℂ _ f x = _
  rw [derivCLM_apply, h, smulLeftCLM_apply_apply hg, smul_eq_mul]
  push_cast
  ring

/-- `∫ (φ̄ u) = ⟨φ, u⟩` for representatives. -/
private lemma inner_toLp_toLp {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ⟪hu.toLp u, hv.toLp v⟫_ℂ = ∫ x, conj (u x) * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

private lemma integrable_conj_mul {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable fun x => conj (u x) * v x := by
  have h := L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)
  refine h.congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

private lemma hasDerivAt_conj {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (h : HasDerivAt u u' x) :
    HasDerivAt (fun x => conj (u x)) (conj u') x :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

/-- The derivative of the Wronskian `ū v' - ū' v` is `ū v'' - ū'' v`. -/
private lemma hasDerivAt_wronskian {u u' u'' v v' v'' : ℝ → ℂ} {x : ℝ} (h1 : HasDerivAt u (u' x) x)
    (h2 : HasDerivAt u' (u'' x) x) (h3 : HasDerivAt v (v' x) x) (h4 : HasDerivAt v' (v'' x) x) :
    HasDerivAt (fun x => conj (u x) * v' x - conj (u' x) * v x)
      (conj (u x) * v'' x - conj (u'' x) * v x) x := by
  convert ((hasDerivAt_conj h1).mul h4).sub ((hasDerivAt_conj h2).mul h3) using 1
  ring

/-- **Integration by parts without boundary terms**: `⟨ψ, f⟩ = ⟨φ, T f⟩` for Schwartz `f`. -/
lemma integral_quarticImage (f : 𝓢(ℝ, ℂ)) :
    ∫ x, conj (quarticImage a x) * f x =
      ∫ x, conj (quarticWitness a x) * invertedQuartic (9 * a ^ 2) f x := by
  have i1 := integrable_conj_mul (memLp_quarticImage a) (f.memLp 2 two_ne_zero volume)
  have i2 := integrable_conj_mul (memLp_quarticWitness a)
    ((invertedQuartic (9 * a ^ 2) f).memLp 2 two_ne_zero volume)
  have hf (x : ℝ) : HasDerivAt f (deriv f x) x := f.hasDerivAt x
  have hf' (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    have h : (derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := funext fun x => derivCLM_apply ℂ f x
    have := (derivCLM ℂ ℂ f).hasDerivAt x
    rwa [h] at this
  have hW (x : ℝ) := hasDerivAt_wronskian (hasDerivAt_quarticWitness a x)
    (hasDerivAt_quarticWitness' a x) (hf x) (hf' x)
  have key (x : ℝ) : conj (quarticWitness a x) * deriv (deriv f) x -
      conj (quarticWitness'' a x) * f x =
      conj (quarticImage a x) * f x -
        conj (quarticWitness a x) * invertedQuartic (9 * a ^ 2) f x := by
    rw [invertedQuartic_apply, quarticImage]
    simp only [map_sub, map_neg, map_mul, map_pow, conj_ofReal, map_ofNat]
    push_cast
    ring
  simp_rw [key] at hW
  have hbot : Tendsto (fun x => conj (quarticWitness a x) * deriv f x -
      conj (quarticWitness' a x) * f x) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot (1 : ℝ)] with x hx
    simp [quarticWitness_of_le a (le_of_lt hx), quarticWitness'_of_lt a hx]
  have htop : Tendsto (fun x => conj (quarticWitness a x) * deriv f x -
      conj (quarticWitness' a x) * f x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 2 0
    obtain ⟨C', hC'⟩ := (derivCLM ℂ ℂ f).decay' 0 0
    have hlim : Tendsto (fun x : ℝ => (C' + (1 + 3 * |a|) * C) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C' + (1 + 3 * |a|) * C)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioi_mem_atTop (2 : ℝ)] with x hx
    have hx2 : (2 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    have h1 : ‖deriv f x‖ ≤ C' := by
      have h := hC' x
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact (congrArg norm (derivCLM_apply ℂ f x)).symm.trans_le h
    have h2 : x ^ 2 * ‖f x‖ ≤ C := by
      have h := hC x
      rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hx0.le] at h
    have hC0 : 0 ≤ C := (by positivity : 0 ≤ x ^ 2 * ‖f x‖).trans h2
    have e1 : ‖conj (quarticWitness a x)‖ = x⁻¹ := by
      rw [RCLike.norm_conj, quarticWitness_of_ge a hx2.le, norm_mul, norm_exp_ofReal_mul_I,
        mul_one, norm_inv, norm_real, Real.norm_of_nonneg hx0.le]
    have e2 : ‖conj (quarticWitness' a x)‖ ≤ (1 + 3 * |a|) * x := by
      rw [RCLike.norm_conj, quarticWitness'_of_gt a hx2, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (norm_add_le _ _).trans ?_
      have : ‖-((x : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
        rw [norm_neg, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg hx0.le]
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have h3 : ‖3 * (a : ℂ) * x * I‖ = 3 * |a| * x := by
        simp [abs_of_pos hx0]
      rw [h3]
      nlinarith
    have h4 : ‖f x‖ ≤ C * (x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    calc ‖conj (quarticWitness a x) * deriv f x - conj (quarticWitness' a x) * f x‖
        ≤ x⁻¹ * C' + (1 + 3 * |a|) * x * (C * (x ^ 2)⁻¹) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, e1]
          gcongr
      _ = (C' + (1 + 3 * |a|) * C) * x⁻¹ := by field_simp
  have h := integral_of_hasDerivAt_of_tendsto hW (i1.sub i2) hbot htop
  rw [integral_sub i1 i2, sub_zero] at h
  exact sub_eq_zero.mp h

/-- **The Wronskian of the witness**: `⟨ψ, φ⟩ - ⟨φ, ψ⟩ = 6ia`. -/
lemma integral_quarticImage_witness :
    (∫ x, conj (quarticImage a x) * quarticWitness a x) -
      ∫ x, conj (quarticWitness a x) * quarticImage a x = 6 * a * I := by
  have i1 := integrable_conj_mul (memLp_quarticImage a) (memLp_quarticWitness a)
  have i2 := integrable_conj_mul (memLp_quarticWitness a) (memLp_quarticImage a)
  have hW (x : ℝ) := hasDerivAt_wronskian (hasDerivAt_quarticWitness a x)
    (hasDerivAt_quarticWitness' a x) (hasDerivAt_quarticWitness a x)
    (hasDerivAt_quarticWitness' a x)
  have key (x : ℝ) : conj (quarticWitness a x) * quarticWitness'' a x -
      conj (quarticWitness'' a x) * quarticWitness a x =
      conj (quarticImage a x) * quarticWitness a x -
        conj (quarticWitness a x) * quarticImage a x := by
    simp only [quarticImage, map_sub, map_neg, map_mul, map_pow, conj_ofReal, map_ofNat]
    ring
  simp_rw [key] at hW
  rw [← integral_sub i1 i2]
  refine (integral_of_hasDerivAt_of_tendsto hW (i1.sub i2) (m := 0) (n := 6 * a * I)
    (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)).trans (sub_zero _)
  · filter_upwards [Iio_mem_atBot (1 : ℝ)] with x hx
    simp [quarticWitness_of_le a (le_of_lt hx), quarticWitness'_of_lt a hx]
  · filter_upwards [Ioi_mem_atTop (2 : ℝ)] with x hx
    have hx2 : (2 : ℝ) < x := hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    rw [quarticWitness_of_ge a hx2.le, quarticWitness'_of_gt a hx2]
    have he : conj (cexp ((a * x ^ 3 : ℝ) * I)) * cexp ((a * x ^ 3 : ℝ) * I) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
      simp
    simp only [map_mul, map_add, map_neg, map_inv₀, map_pow, conj_ofReal, map_ofNat, conj_I]
    set e := cexp ((a * x ^ 3 : ℝ) * I)
    calc (6 * a * I : ℂ) = (6 * a * I) * (conj e * e) := by rw [he, mul_one]
      _ = _ := by field_simp; ring

/-- **The witness.** For `c > 0` there are `φ`, `ψ ∈ L²(ℝ)` with `⟨ψ, f⟩ = ⟨φ, (p² - c x⁴) f⟩` for
every Schwartz `f`, and `⟨ψ, φ⟩ ≠ ⟨φ, ψ⟩`. -/
theorem exists_invertedQuartic_witness {c : ℝ} (hc : 0 < c) :
    ∃ φ ψ : Lp ℂ 2 (volume : Measure ℝ),
      (∀ f : 𝓢(ℝ, ℂ), ⟪ψ, f.toLp 2⟫_ℂ = ⟪φ, (invertedQuartic c f).toLp 2⟫_ℂ) ∧
        ⟪ψ, φ⟫_ℂ ≠ ⟪φ, ψ⟫_ℂ := by
  set a : ℝ := √c / 3 with ha
  have hac : 9 * a ^ 2 = c := by rw [ha, div_pow, Real.sq_sqrt hc.le]; ring
  have ha0 : a ≠ 0 := by positivity
  refine ⟨(memLp_quarticWitness a).toLp _, (memLp_quarticImage a).toLp _, fun f => ?_, fun h => ?_⟩
  · have := integral_quarticImage a f
    rw [hac] at this
    rw [f.toLp_of_ne_zero two_ne_zero, (invertedQuartic c f).toLp_of_ne_zero two_ne_zero]
    exact (inner_toLp_toLp _ (f.memLp 2 two_ne_zero volume)).trans
      (this.trans (inner_toLp_toLp _ ((invertedQuartic c f).memLp 2 two_ne_zero volume)).symm)
  · rw [inner_toLp_toLp, inner_toLp_toLp] at h
    have h6 := integral_quarticImage_witness a
    rw [h, sub_self] at h6
    have : (6 * a * I : ℂ) ≠ 0 := by simp [ha0]
    exact this h6.symm

end QuantumMechanics
