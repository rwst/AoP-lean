/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.SchrodingerRep
public import ForMathlib.Analysis.Distribution.SchwartzSpace.SliceIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod

/-!
# Closed subspaces of the Schwartz space that are invariant under phase-space translations

The Schrödinger representation acts on the Schwartz space `𝓢(ℝ^ι)` by the translations
`f ↦ f(· + a)` and the modulations `f ↦ e^{i⟨·, b⟩} f`. We show that this action is topologically
irreducible: a closed subspace `W ≠ 0` that is invariant under it is all of `𝓢(ℝ^ι)`.

The proof uses two integrals over slices (`SchwartzMap.mem_of_forall_sliceRightCLM_mem`). Let
`v ∈ W`.
* For a Schwartz function `ψ`, Fourier inversion gives `ψ v = ∫ (𝓕ψ)(ξ) e^{2πi⟨ξ, ·⟩} v dξ`. The
  integrand is in `W`, so `ψ v ∈ W`.
* So `u = v̄ v` is in `W`, its translates are, and `f u(· + a)` is in `W` for every Schwartz
  function `f`. The integral over `a` is `‖v‖² f`. So `f ∈ W` if `v ≠ 0`.

## Main results

* `SchwartzMap.smulLeftCLM_mem_of_modulation_mem`: a closed subspace that is invariant under the
  modulations is invariant under multiplication by Schwartz functions;
* `SchwartzMap.eq_top_of_forall_schrodinger_mem`: **the irreducibility**;
* `SchwartzMap.eq_bot_or_eq_top_of_forall_schrodinger_mem`: the same for invariance in `L²`.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace FourierTransform ComplexConjugate Real

@[expose] public noncomputable section

namespace SchwartzMap

section Tensor

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The function `(y, x) ↦ c(y) v(x)`, for complex Schwartz functions `c` and `v`. -/
def prodMul (c : 𝓢(D, ℂ)) (v : 𝓢(E, ℂ)) : 𝓢(D × E, ℂ) :=
  prodSMul (postcompCLM reCLM c) v + I • prodSMul (postcompCLM imCLM c) v

@[simp]
lemma prodMul_apply (c : 𝓢(D, ℂ)) (v : 𝓢(E, ℂ)) (z : D × E) : prodMul c v z = c z.1 * v z.2 := by
  have h : prodMul c v z = ((c z.1).re : ℂ) * v z.2 + I * (((c z.1).im : ℂ) * v z.2) := by
    rw [prodMul, add_apply, smul_apply, prodSMul_apply, prodSMul_apply, real_smul, real_smul,
      smul_eq_mul]
    rfl
  rw [h]
  conv_rhs => rw [← re_add_im (c z.1)]
  ring

end Tensor

variable {ι : Type*} [Fintype ι]

set_option hygiene false in
local notation "Eι" => EuclideanSpace ℝ ι

lemma hasTemperateGrowth_exp_inner :
    (fun z : Eι × Eι => cexp (((2 * π * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ) * I)).HasTemperateGrowth := by
  have h : (fun z : Eι × Eι => 2 * π * ⟪z.1, z.2⟫_ℝ).HasTemperateGrowth := by
    have h1 := (innerSL ℝ (E := Eι)).bilinear_hasTemperateGrowth
      (f := fun z : Eι × Eι => z.1) (g := fun z : Eι × Eι => z.2)
      (ContinuousLinearMap.fst ℝ Eι Eι).hasTemperateGrowth
      (ContinuousLinearMap.snd ℝ Eι Eι).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const (2 * π)).mul h1
  exact hasTemperateGrowth_exp_mul_I.comp h

variable [DecidableEq ι] [Nonempty ι] {W : Submodule ℂ 𝓢(Eι, ℂ)}

/-- **Multiplication by Schwartz functions.** Let the closed subspace `W` of `𝓢(ℝ^ι)` be invariant
under the modulations `v ↦ e^{i⟨·, b⟩} v`. Then `ψ v ∈ W` for `v ∈ W` and every Schwartz function
`ψ`. -/
theorem smulLeftCLM_mem_of_modulation_mem (hW : IsClosed (W : Set 𝓢(Eι, ℂ)))
    (hmod : ∀ v ∈ W, ∀ b : Eι, ∃ w ∈ W, ∀ x, w x = cexp ((⟪x, b⟫_ℝ : ℂ) * I) * v x)
    {v : 𝓢(Eι, ℂ)} (hv : v ∈ W) (ψ : 𝓢(Eι, ℂ)) : smulLeftCLM ℂ ψ v ∈ W := by
  set Φ : 𝓢(Eι × Eι, ℂ) := smulLeftCLM ℂ
    (fun z : Eι × Eι => cexp (((2 * π * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ) * I)) (prodMul (𝓕 ψ) v)
  have hΦ : ∀ ξ x, Φ (ξ, x) = cexp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) * ((𝓕 ψ) ξ * v x) :=
    fun ξ x => by
      rw [smulLeftCLM_apply_apply hasTemperateGrowth_exp_inner, prodMul_apply, smul_eq_mul]
  refine mem_of_forall_sliceRightCLM_mem hW Φ (fun ξ => ?_) fun x => ?_
  · obtain ⟨w, hw, hwv⟩ := hmod v hv ((2 * π) • ξ)
    have h : sliceRightCLM ℂ ξ Φ = (𝓕 ψ) ξ • w := by
      ext x
      rw [sliceRightCLM_apply, hΦ, smul_apply, hwv, smul_eq_mul, inner_smul_right,
        real_inner_comm]
      ring
    rw [h]
    exact W.smul_mem _ hw
  · have h1 : ψ x = ∫ ξ, cexp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) * (𝓕 ψ) ξ := by
      have h2 : 𝓕⁻ (𝓕 ψ) = ψ := FourierTransform.fourierInv_fourier_eq ψ
      conv_lhs => rw [← h2, fourierInv_coe, Real.fourierInv_eq']
      simp only [smul_eq_mul]
    rw [smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul, h1, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hΦ]
      ring)

/-- **Irreducibility on the Schwartz space.** Let `W` be a closed subspace of `𝓢(ℝ^ι)` that is
invariant under all translations and modulations: with `v` it contains
`x ↦ e^{i⟨x, b⟩} v(x + a)`. If `W ≠ 0`, then `W` is the whole Schwartz space. -/
theorem eq_top_of_forall_phase_mem (hW : IsClosed (W : Set 𝓢(Eι, ℂ)))
    (hU : ∀ v ∈ W, ∀ a b : Eι, ∃ w ∈ W, ∀ x, w x = cexp ((⟪x, b⟫_ℝ : ℂ) * I) * v (x + a))
    (h0 : W ≠ ⊥) : W = ⊤ := by
  have hmod : ∀ v ∈ W, ∀ b : Eι, ∃ w ∈ W, ∀ x, w x = cexp ((⟪x, b⟫_ℝ : ℂ) * I) * v x :=
    fun v hv b => by simpa using hU v hv 0 b
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 h0
  set u : 𝓢(Eι, ℂ) := smulLeftCLM ℂ (conjCLM v : 𝓢(Eι, ℂ)) v
  have hu : u ∈ W := smulLeftCLM_mem_of_modulation_mem hW hmod hv _
  have hux : ∀ x, u x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [smulLeftCLM_apply_apply (conjCLM v : 𝓢(Eι, ℂ)).hasTemperateGrowth, conjCLM_apply,
      smul_eq_mul, conj_mul']
    norm_cast
  have hI : ∫ x, u x ≠ 0 := by
    simp only [hux]
    rw [integral_complex_ofReal]
    exact ofReal_ne_zero.2 fun h => hv0 (integral_norm_sq_eq_zero_iff.1 h)
  refine eq_top_iff.2 fun f _ => ?_
  let e : (Eι × Eι) ≃L[ℝ] Eι × Eι :=
    { toFun := fun z => (z.2 + z.1, z.2)
      invFun := fun z => (z.1 - z.2, z.2)
      map_add' := fun x y => by ext <;> simp; ring
      map_smul' := fun c x => by ext <;> simp
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set Φ : 𝓢(Eι × Eι, ℂ) := compCLMOfContinuousLinearEquiv ℂ e (prodMul u f)
  have hΦ : ∀ a x, Φ (a, x) = u (x + a) * f x := fun a x =>
    prodMul_apply u f (x + a, x)
  have h1 : (∫ x, u x) • f ∈ W := by
    refine mem_of_forall_sliceRightCLM_mem hW Φ (fun a => ?_) fun x => ?_
    · obtain ⟨w, hw, hwu⟩ := hU u hu a 0
      have h : sliceRightCLM ℂ a Φ = smulLeftCLM ℂ f w := by
        ext x
        rw [sliceRightCLM_apply, hΦ, smulLeftCLM_apply_apply f.hasTemperateGrowth, hwu]
        simp [mul_comm]
      rw [h]
      exact smulLeftCLM_mem_of_modulation_mem hW hmod hw f
    · simp only [hΦ]
      rw [integral_mul_const, integral_add_left_eq_self (fun y => u y) x]
      rfl
  have h2 := W.smul_mem (∫ x, u x)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hI, one_smul] at h2

/-- **Irreducibility, with the unitary operators.** A closed subspace `W` of `𝓢(ℝ^ι)` whose image in
`L²(ℝ^ι)` is invariant under the Schrödinger representation is `0` or the whole Schwartz space. -/
theorem eq_bot_or_eq_top_of_forall_schrodinger_mem (hW : IsClosed (W : Set 𝓢(Eι, ℂ)))
    (hU : ∀ v ∈ W, ∀ p, ∃ w ∈ W, w.toLp 2 = Heisenberg.schrodinger p (v.toLp 2)) :
    W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun h0 => eq_top_of_forall_phase_mem hW (fun v hv a b => ?_) h0
  obtain ⟨w, hw, hwv⟩ := hU v hv (a, b, 0)
  refine ⟨w, hw, fun x => ?_⟩
  have h1 : (w : Eι → ℂ) =ᵐ[volume] Heisenberg.orbitFun v (a, b, 0) := by
    refine (w.coeFn_toLp two_ne_zero).symm.trans ?_
    rw [hwv]
    exact Heisenberg.coeFn_schrodinger_toLp v (a, b, 0)
  have h2 : Continuous (Heisenberg.orbitFun v (a, b, 0)) :=
    (Heisenberg.continuous_phase _).mul (v.continuous.comp (continuous_id.add continuous_const))
  rw [congrFun ((w.continuous.ae_eq_iff_eq volume h2).1 h1) x, Heisenberg.orbitFun,
    Heisenberg.phase, Heisenberg.phaseForm_apply]
  simp

end SchwartzMap
