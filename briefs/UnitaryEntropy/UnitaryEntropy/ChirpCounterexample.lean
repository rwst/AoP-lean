/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Function.L2Multiplication
public import ForPhyslib.QuantumMechanics.InvertedQuartic
public import ForPhyslib.QuantumMechanics.TwoSidedHamiltonian
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# An evolution that preserves the Schwartz space, with a Hamiltonian that is not a generator

On `L²(ℝ)` let `p = -i d/dx` and let `M(t)` be multiplication by `e^{it²x⁴}`. The *chirped free
evolution* `U(t, s) = M(t) e^{-i(t-s)p²} M(s)⁻¹` is a two-sided unitary propagator. It maps `𝓢(ℝ)`
to itself, and on `𝓢(ℝ)` it solves the Schrödinger equation `i ∂ₜ U(t, s) f = H(t) U(t, s) f` with

`H(t) = M(t) (p² - 2t x⁴) M(t)⁻¹ = (p - 4t²x³)² - 2t x⁴`,

a symmetric polynomial in `x` and `p` whose coefficients are continuous in `t`. For `t₀ > 0` the
operator `H(t₀)` on `𝓢(ℝ)` is not essentially self-adjoint, because `p² - c x⁴` is not
(`QuantumMechanics.exists_invertedQuartic_witness`).

So the bounded differences in `QuantumMechanics.isEssentiallySelfAdjoint_forwardHamiltonian` cannot
be dropped for Schrödinger operators on the Schwartz space either; compare
`UnitaryEntropy.jacobi_counterexample`. They cannot be replaced by continuity of `t ↦ H(t) f` in the
Schwartz topology: that holds here.

## Main results

* `chirpPropagator`: `U(t, s)`, with `chirpPropagator_mem_unitary`, `chirpPropagator_self`,
  `chirpPropagator_mul` and `continuous_chirpPropagator` (joint strong continuity).
* `chirpPropagator_toLp`: `U(t, s)` maps Schwartz functions to Schwartz functions.
* `hasDerivAt_chirpPropagator`: the Schrödinger equation on `𝓢(ℝ)`.
* `chirpHamiltonian_eq`: `H(t) = (p - 4t²x³)² - 2t x⁴`; `continuous_chirpHamiltonian`: `t ↦ H(t) f`
  is continuous in `𝓢(ℝ)`.
* `twoSidedHamiltonian_chirp`: on `𝓢(ℝ)` the two-sided Hamiltonian at `t₀` is `ħ H(t₀)`.
* `not_isEssentiallySelfAdjoint_chirp`: for `t₀ > 0` its restriction to `𝓢(ℝ)` is not essentially
  self-adjoint.
* `chirp_counterexample`: the statements together.
* `not_boundedDifference_chirp`: the bounded-difference condition fails.
-/

@[expose] public noncomputable section

namespace UnitaryEntropy

open MeasureTheory Filter Topology Set QuantumMechanics SchwartzMap FourierTransform Complex
open lp (phase norm_phase phase_add phase_neg_mul_phase phase_zero)
open scoped InnerProductSpace ComplexConjugate LinearPMap ContDiff LineDeriv

/-- `L²(ℝ)`. -/
local notation "L²ℝ" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Strongly continuous families of unitaries -/

section StronglyContinuous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A strongly continuous family of isometries is jointly continuous. -/
lemma continuous_isometry_apply {X : Type*} [TopologicalSpace X] {A : X → E ≃ₗᵢ[ℂ] E}
    (hA : ∀ v, Continuous fun s => A s v) {y : X → E} (hy : Continuous y) :
    Continuous fun s => A s (y s) := by
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  have h1 : Tendsto (fun s => A s (y s - y s₀)) (𝓝 s₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hy.continuousAt
  have h := h1.add (hA (y s₀)).continuousAt
  rw [zero_add] at h
  refine h.congr fun s => ?_
  rw [map_sub, sub_add_cancel]

/-- If the orbits of a family of isometries are continuous on a dense set, all are. -/
lemma continuous_isometry_of_dense {A : ℝ → E ≃ₗᵢ[ℂ] E} {D : Set E} (hD : Dense D)
    (h : ∀ v ∈ D, Continuous fun s => A s v) (v : E) : Continuous fun s => A s v := by
  refine continuous_iff_continuousAt.mpr fun s₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w, hw, hvw⟩ := hD.exists_dist_lt v (by positivity : 0 < ε / 3)
  filter_upwards [Metric.tendsto_nhds.mp (h w hw).continuousAt (ε / 3) (by positivity)] with s hs
  have h1 : dist (A s v) (A s w) = dist v w := (A s).isometry.dist_eq v w
  have h2 : dist (A s₀ w) (A s₀ v) = dist v w := by
    rw [(A s₀).isometry.dist_eq, dist_comm]
  have := dist_triangle4 (A s v) (A s w) (A s₀ w) (A s₀ v)
  linarith

/-- **Product rule** for a strongly continuous family of isometries applied to a path. -/
lemma hasDerivAt_isometry_apply {A : ℝ → E ≃ₗᵢ[ℂ] E} (hA : ∀ v, Continuous fun s => A s v)
    {y : ℝ → E} {y' w : E} {t : ℝ} (hy : HasDerivAt y y' t)
    (hw : HasDerivAt (fun s => A s (y t)) w t) :
    HasDerivAt (fun s => A s (y s)) (w + A t y') t := by
  have h : HasDerivAt (fun s => A s (y s - y t)) (A t y') t := by
    have hc : Continuous fun q : ℝ × E => A q.1 q.2 :=
      continuous_isometry_apply (A := fun q : ℝ × E => A q.1)
        (fun v => (hA v).comp continuous_fst) continuous_snd
    rw [hasDerivAt_iff_tendsto_slope] at hy ⊢
    have h1 : Tendsto (fun s => (s, slope y t s)) (𝓝[≠] t) (𝓝 (t, y')) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hy
    refine ((hc.tendsto (t, y')).comp h1).congr fun s => ?_
    simp only [Function.comp_apply, slope, vsub_eq_sub, sub_self, map_zero, sub_zero]
    exact (A s).map_smul_of_tower (s - t)⁻¹ _
  refine (hw.fun_add h).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [map_sub, add_sub_cancel]

end StronglyContinuous

/-! ### Multiplication by a phase on `L²(ℝ)` and on Schwartz functions -/

section Phase

variable {a : ℝ → ℝ} (ha : Measurable a)

lemma mulEvolution_add (s t : ℝ) (v : L²ℝ) :
    L2.mulEvolution ha (s + t) v = L2.mulEvolution ha s (L2.mulEvolution ha t v) := by
  refine Lp.ext ?_
  filter_upwards [L2.coeFn_mulEvolution ha (s + t) v,
    L2.coeFn_mulEvolution ha s (L2.mulEvolution ha t v), L2.coeFn_mulEvolution ha t v]
    with x h1 h2 h3
  rw [h1, h2, h3, phase_add, mul_assoc]

lemma continuous_mulEvolution (v : L²ℝ) : Continuous fun t => L2.mulEvolution ha t v :=
  continuous_isometry_of_dense (L2.dense_mulDomain ha) (fun _ hw =>
    continuous_iff_continuousAt.mpr fun t => (L2.hasDerivAt_mulEvolution ha hw t).continuousAt) v

lemma hasTemperateGrowth_phase (hg : a.HasTemperateGrowth) (t : ℝ) :
    (fun x => phase (a x) t).HasTemperateGrowth := by
  have h : (fun x => -(a x * t)).HasTemperateGrowth := by fun_prop
  exact hasTemperateGrowth_exp_mul_I.comp h

/-- Multiplication by `e^{-ia(x)t}` on Schwartz functions. -/
def phaseCLM (a : ℝ → ℝ) (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ fun x => phase (a x) t

lemma phaseCLM_apply (hg : a.HasTemperateGrowth) (t : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    phaseCLM a t f x = phase (a x) t * f x :=
  smulLeftCLM_apply_apply (hasTemperateGrowth_phase hg t) f x

lemma phaseCLM_add (hg : a.HasTemperateGrowth) (s t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    phaseCLM a s (phaseCLM a t f) = phaseCLM a (s + t) f := by
  ext x
  rw [phaseCLM_apply hg, phaseCLM_apply hg, phaseCLM_apply hg, phase_add, mul_assoc]

lemma phaseCLM_zero (hg : a.HasTemperateGrowth) (f : 𝓢(ℝ, ℂ)) : phaseCLM a 0 f = f := by
  ext x
  rw [phaseCLM_apply hg, phase_zero, one_mul]

lemma mulEvolution_toLp (hg : a.HasTemperateGrowth) (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    L2.mulEvolution ha t (f.toLp 2) = (phaseCLM a t f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [L2.coeFn_mulEvolution ha t (f.toLp 2), f.coeFn_toLp two_ne_zero volume,
    (phaseCLM a t f).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
  rw [h1, h2, h3, phaseCLM_apply hg]

lemma toLp_mem_mulDomain (hg : a.HasTemperateGrowth) (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 volume ∈ L2.mulDomain a := by
  have hgc : (fun x => (a x : ℂ)).HasTemperateGrowth := by fun_prop
  rw [L2.mem_mulDomain]
  refine ((smulLeftCLM ℂ (fun x => (a x : ℂ)) f).memLp 2 two_ne_zero volume).ae_eq ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume] with x hx
  rw [smulLeftCLM_apply_apply hgc, hx, smul_eq_mul]

lemma mulOp_of_eq_toLp (hg : a.HasTemperateGrowth) {v : L²ℝ} (hv : v ∈ L2.mulDomain a)
    {f : 𝓢(ℝ, ℂ)} (h : v = f.toLp 2 volume) :
    L2.mulOp a ⟨v, hv⟩ = (smulLeftCLM ℂ (fun x => (a x : ℂ)) f).toLp 2 volume := by
  have hgc : (fun x => (a x : ℂ)).HasTemperateGrowth := by fun_prop
  subst h
  refine Lp.ext ?_
  filter_upwards [L2.coeFn_mulOp a ⟨f.toLp 2 volume, hv⟩, f.coeFn_toLp two_ne_zero volume,
    (smulLeftCLM ℂ (fun x => (a x : ℂ)) f).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
  rw [h1, h3, h2, smulLeftCLM_apply_apply hgc, smul_eq_mul]

/-- The derivative of the phase evolution on Schwartz functions:
`∂ₜ e^{-iat} f = -i a e^{-iat} f`. -/
lemma hasDerivAt_mulEvolution_toLp (hg : a.HasTemperateGrowth) (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s => L2.mulEvolution ha s (f.toLp 2))
      (-(I • (smulLeftCLM ℂ (fun x => (a x : ℂ)) (phaseCLM a t f)).toLp 2 volume)) t := by
  rw [← mulOp_of_eq_toLp hg ((L2.mulEvolution_mem_mulDomain_iff ha t).2 (toLp_mem_mulDomain hg f))
    (mulEvolution_toLp ha hg t f)]
  exact L2.hasDerivAt_mulEvolution ha (toLp_mem_mulDomain hg f) t

end Phase

/-! ### The free evolution `e^{-iτp²}` -/

/-- `p²` on the Fourier side: `(2πξ)²`. -/
def kinSymbol (ξ : ℝ) : ℝ := (2 * Real.pi * ξ) ^ 2

lemma measurable_kinSymbol : Measurable kinSymbol := by unfold kinSymbol; fun_prop

lemma temperate_kinSymbol : kinSymbol.HasTemperateGrowth := by unfold kinSymbol; fun_prop

/-- `e^{-iτp²}` on `L²(ℝ)`. -/
def freeL (τ : ℝ) : L²ℝ ≃ₗᵢ[ℂ] L²ℝ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans
    ((L2.mulEvolution measurable_kinSymbol τ).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm)

/-- `e^{-iτp²}` on Schwartz functions. -/
def freeS (τ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := 𝓕⁻ (phaseCLM kinSymbol τ (𝓕 f))

lemma freeL_apply (τ : ℝ) (v : L²ℝ) :
    freeL τ v = (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (L2.mulEvolution measurable_kinSymbol τ (Lp.fourierTransformₗᵢ ℝ ℂ v)) := rfl

lemma freeL_zero (v : L²ℝ) : freeL 0 v = v := by
  simp [freeL_apply]

lemma freeL_add (s t : ℝ) (v : L²ℝ) : freeL (s + t) v = freeL s (freeL t v) := by
  simp only [freeL_apply, LinearIsometryEquiv.apply_symm_apply, mulEvolution_add]

lemma continuous_freeL (v : L²ℝ) : Continuous fun τ => freeL τ v :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.comp (continuous_mulEvolution _ _)

lemma freeL_toLp (τ : ℝ) (f : 𝓢(ℝ, ℂ)) : freeL τ (f.toLp 2) = (freeS τ f).toLp 2 := by
  have h1 : Lp.fourierTransformₗᵢ ℝ ℂ (f.toLp 2) = (𝓕 f).toLp 2 := toLp_fourier_eq f
  rw [freeL_apply, h1, mulEvolution_toLp measurable_kinSymbol temperate_kinSymbol]
  exact toLp_fourierInv_eq _

/-- `p² f = -f''` on Schwartz functions. -/
def kinetic : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := -(derivCLM ℂ ℂ ∘L derivCLM ℂ ℂ)

lemma fourier_derivCLM (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (derivCLM ℂ ℂ f) ξ = 2 * Real.pi * I * ξ * 𝓕 f ξ := by
  have h1 : derivCLM ℂ ℂ f = ∂_{(1 : ℝ)} f := by
    ext x
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  rw [h1, fourier_lineDerivOp_eq]
  change (2 * Real.pi * I) • (smulLeftCLM ℂ (fun x : ℝ => inner ℝ x (1 : ℝ)) (𝓕 f)) ξ = _
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  simp [mul_assoc]

lemma fourier_kinetic (f : 𝓢(ℝ, ℂ)) :
    𝓕 (kinetic f) = smulLeftCLM ℂ (fun ξ => (kinSymbol ξ : ℂ)) (𝓕 f) := by
  have hg : (fun ξ => (kinSymbol ξ : ℂ)).HasTemperateGrowth := by
    have := temperate_kinSymbol
    fun_prop
  ext ξ
  have h : 𝓕 (kinetic f) = -𝓕 (derivCLM ℂ ℂ (derivCLM ℂ ℂ f)) := by
    change 𝓕 (-(derivCLM ℂ ℂ (derivCLM ℂ ℂ f))) = _
    exact FourierTransform.fourier_neg _
  rw [h, smulLeftCLM_apply_apply hg, neg_apply, fourier_derivCLM, fourier_derivCLM, kinSymbol,
    smul_eq_mul]
  push_cast
  linear_combination (-(2 * Real.pi * ξ) ^ 2 * 𝓕 f ξ : ℂ) * I_sq

/-- The free Schrödinger equation on `𝓢(ℝ)`. -/
lemma hasDerivAt_freeL (τ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s => freeL s (f.toLp 2)) (-(I • (kinetic (freeS τ f)).toLp 2 volume)) τ := by
  have h1 : Lp.fourierTransformₗᵢ ℝ ℂ (f.toLp 2) = (𝓕 f).toLp 2 := toLp_fourier_eq f
  have h2 := hasDerivAt_mulEvolution_toLp measurable_kinSymbol temperate_kinSymbol τ (𝓕 f)
  have h3 : HasDerivAt (fun s => (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (L2.mulEvolution measurable_kinSymbol s ((𝓕 f).toLp 2))) _ τ :=
    (((Lp.fourierTransformₗᵢ ℝ ℂ).symm : L²ℝ →L[ℂ] L²ℝ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt τ h2
  simp only [freeL_apply, h1]
  refine h3.congr_deriv ?_
  change (Lp.fourierTransformₗᵢ ℝ ℂ).symm (-(I • _)) = _
  rw [map_neg, map_smul]
  congr 2
  have h4 : phaseCLM kinSymbol τ (𝓕 f) = 𝓕 (freeS τ f) := by
    rw [freeS, FourierTransform.fourier_fourierInv_eq]
  rw [h4, ← fourier_kinetic]
  refine (toLp_fourierInv_eq _).trans ?_
  rw [FourierTransform.fourierInv_fourier_eq]

/-! ### The chirped evolution -/

/-- `x⁴`. -/
def quart (x : ℝ) : ℝ := x ^ 4

lemma measurable_quart : Measurable quart := by unfold quart; fun_prop

lemma temperate_quart : quart.HasTemperateGrowth := by unfold quart; fun_prop

/-- `M(t)`: multiplication by `e^{it²x⁴}` on `L²(ℝ)`. -/
def chirpL (t : ℝ) : L²ℝ ≃ₗᵢ[ℂ] L²ℝ := L2.mulEvolution measurable_quart (-t ^ 2)

/-- `M(t)⁻¹`: multiplication by `e^{-it²x⁴}` on `L²(ℝ)`. -/
def chirpInvL (t : ℝ) : L²ℝ ≃ₗᵢ[ℂ] L²ℝ := L2.mulEvolution measurable_quart (t ^ 2)

/-- `M(t)` on Schwartz functions. -/
def chirpS (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := phaseCLM quart (-t ^ 2)

/-- `M(t)⁻¹` on Schwartz functions. -/
def chirpInvS (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := phaseCLM quart (t ^ 2)

/-- `M(t)` is multiplication by `e^{it²x⁴}`. -/
lemma chirpS_apply (t : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    chirpS t f x = cexp ((t ^ 2 * x ^ 4 : ℝ) * I) * f x := by
  rw [chirpS, phaseCLM_apply temperate_quart, phase, quart]
  congr 4
  ring

lemma chirpL_toLp (t : ℝ) (f : 𝓢(ℝ, ℂ)) : chirpL t (f.toLp 2) = (chirpS t f).toLp 2 :=
  mulEvolution_toLp measurable_quart temperate_quart _ f

lemma chirpInvL_toLp (t : ℝ) (f : 𝓢(ℝ, ℂ)) : chirpInvL t (f.toLp 2) = (chirpInvS t f).toLp 2 :=
  mulEvolution_toLp measurable_quart temperate_quart _ f

lemma chirpL_chirpInvL (t : ℝ) (v : L²ℝ) : chirpL t (chirpInvL t v) = v := by
  rw [chirpL, chirpInvL, ← mulEvolution_add, neg_add_cancel, L2.mulEvolution_zero]
  rfl

lemma chirpInvL_chirpL (t : ℝ) (v : L²ℝ) : chirpInvL t (chirpL t v) = v := by
  rw [chirpL, chirpInvL, ← mulEvolution_add, add_neg_cancel, L2.mulEvolution_zero]
  rfl

lemma chirpS_chirpInvS (t : ℝ) (f : 𝓢(ℝ, ℂ)) : chirpS t (chirpInvS t f) = f := by
  rw [chirpS, chirpInvS, phaseCLM_add temperate_quart, neg_add_cancel,
    phaseCLM_zero temperate_quart]

lemma chirpInvS_chirpS (t : ℝ) (f : 𝓢(ℝ, ℂ)) : chirpInvS t (chirpS t f) = f := by
  rw [chirpS, chirpInvS, phaseCLM_add temperate_quart, add_neg_cancel,
    phaseCLM_zero temperate_quart]

lemma continuous_chirpL (v : L²ℝ) : Continuous fun t => chirpL t v :=
  (continuous_mulEvolution measurable_quart v).comp (by fun_prop : Continuous fun t : ℝ => -t ^ 2)

lemma continuous_chirpInvL (v : L²ℝ) : Continuous fun t => chirpInvL t v :=
  (continuous_mulEvolution measurable_quart v).comp (by fun_prop : Continuous fun t : ℝ => t ^ 2)

/-- `U(t, s) = M(t) e^{-i(t-s)p²} M(s)⁻¹` as an isometry of `L²(ℝ)`. -/
def chirpIso (t s : ℝ) : L²ℝ ≃ₗᵢ[ℂ] L²ℝ := (chirpInvL s).trans ((freeL (t - s)).trans (chirpL t))

lemma chirpIso_apply (t s : ℝ) (v : L²ℝ) :
    chirpIso t s v = chirpL t (freeL (t - s) (chirpInvL s v)) := rfl

/-- **The propagator** `U(t, s) = M(t) e^{-i(t-s)p²} M(s)⁻¹`. -/
def chirpPropagator (t s : ℝ) : L²ℝ →L[ℂ] L²ℝ := ((chirpIso t s : L²ℝ ≃L[ℂ] L²ℝ) : L²ℝ →L[ℂ] L²ℝ)

lemma chirpPropagator_apply (t s : ℝ) (v : L²ℝ) :
    chirpPropagator t s v = chirpL t (freeL (t - s) (chirpInvL s v)) := rfl

lemma chirpPropagator_mem_unitary (t s : ℝ) : chirpPropagator t s ∈ unitary (L²ℝ →L[ℂ] L²ℝ) :=
  (Unitary.linearIsometryEquiv.symm (chirpIso t s)).property

lemma chirpPropagator_self (t : ℝ) : chirpPropagator t t = 1 := by
  ext1 v
  rw [chirpPropagator_apply, sub_self, freeL_zero, chirpL_chirpInvL]
  rfl

lemma chirpPropagator_mul (t r s : ℝ) :
    chirpPropagator t r * chirpPropagator r s = chirpPropagator t s := by
  ext1 v
  change chirpPropagator t r (chirpPropagator r s v) = _
  rw [chirpPropagator_apply, chirpPropagator_apply, chirpPropagator_apply, chirpInvL_chirpL,
    ← freeL_add, sub_add_sub_cancel]

/-- `U` is jointly strongly continuous. -/
lemma continuous_chirpPropagator (v : L²ℝ) :
    Continuous fun q : ℝ × ℝ => chirpPropagator q.1 q.2 v :=
  continuous_isometry_apply (A := fun q : ℝ × ℝ => chirpL q.1)
    (fun w => (continuous_chirpL w).comp continuous_fst)
    (continuous_isometry_apply (A := fun q : ℝ × ℝ => freeL (q.1 - q.2))
      (fun w => (continuous_freeL w).comp (continuous_fst.sub continuous_snd))
      ((continuous_chirpInvL v).comp continuous_snd))

/-- `U(t, s)` on Schwartz functions. -/
def chirpPropagatorS (t s : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := chirpS t (freeS (t - s) (chirpInvS s f))

/-- **`U(t, s)` maps Schwartz functions to Schwartz functions.** -/
lemma chirpPropagator_toLp (t s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    chirpPropagator t s (f.toLp 2) = (chirpPropagatorS t s f).toLp 2 := by
  rw [chirpPropagator_apply, chirpInvL_toLp, freeL_toLp, chirpL_toLp]
  rfl

/-! ### The Hamiltonian on Schwartz functions -/

/-- `H(t) = M(t) (p² - 2t x⁴) M(t)⁻¹` on Schwartz functions. -/
def chirpHamiltonian (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  chirpS t ∘L invertedQuartic (2 * t) ∘L chirpInvS t

lemma chirpHamiltonian_apply (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    chirpHamiltonian t f = chirpS t (invertedQuartic (2 * t) (chirpInvS t f)) := rfl

lemma toLp_add (f g : 𝓢(ℝ, ℂ)) :
    (f + g).toLp 2 (volume : Measure ℝ) = f.toLp 2 volume + g.toLp 2 volume :=
  (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_add f g

lemma toLp_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) :
    (c • f).toLp 2 (volume : Measure ℝ) = c • f.toLp 2 volume :=
  (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_smul c f

/-- `H(t) M(t) u = M(t) p² u - 2t x⁴ M(t) u`. -/
lemma chirpHamiltonian_chirpS (t : ℝ) (u : 𝓢(ℝ, ℂ)) :
    chirpHamiltonian t (chirpS t u) =
      ((-(2 * t) : ℝ) : ℂ) • smulLeftCLM ℂ (fun x => (quart x : ℂ)) (chirpS t u) +
        chirpS t (kinetic u) := by
  have hq : (fun x => (quart x : ℂ)).HasTemperateGrowth := by
    have := temperate_quart
    fun_prop
  have hc : (fun x : ℝ => ((2 * t * x ^ 4 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [chirpHamiltonian_apply, chirpInvS_chirpS]
  ext x
  rw [add_apply, smul_apply, smulLeftCLM_apply_apply hq, chirpS,
    phaseCLM_apply temperate_quart, phaseCLM_apply temperate_quart,
    phaseCLM_apply temperate_quart]
  change phase (quart x) (-t ^ 2) * (kinetic u x -
    smulLeftCLM ℂ (fun x : ℝ => ((2 * t * x ^ 4 : ℝ) : ℂ)) u x) = _
  rw [smulLeftCLM_apply_apply hc, quart]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- `∂ₜ M(t) u = 2it x⁴ M(t) u`. -/
lemma hasDerivAt_chirpL (t : ℝ) (u : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun r => chirpL r (u.toLp 2 volume))
      (-(I • (((-(2 * t) : ℝ) : ℂ) •
        smulLeftCLM ℂ (fun x => (quart x : ℂ)) (chirpS t u)).toLp 2 volume)) t := by
  have h := (hasDerivAt_mulEvolution_toLp measurable_quart temperate_quart (-t ^ 2) u).scomp t
    (hasDerivAt_pow 2 t).fun_neg
  refine h.congr_deriv ?_
  have key (r : ℝ) (v : L²ℝ) : r • v = (r : ℂ) • v := (Complex.coe_smul r v).symm
  refine (key _ _).trans ?_
  rw [toLp_smul, smul_neg, smul_smul, smul_smul, chirpS]
  congr 2
  push_cast
  ring

/-- **The Schrödinger equation** `i ∂ₜ U(t, s) f = H(t) U(t, s) f` for Schwartz `f`. -/
theorem hasDerivAt_chirpPropagator (t s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun r => chirpPropagator r s (f.toLp 2))
      (-(I • (chirpHamiltonian t (chirpPropagatorS t s f)).toLp 2 volume)) t := by
  have hy : HasDerivAt (fun r => freeL (r - s) ((chirpInvS s f).toLp 2 volume))
      (-(I • (kinetic (freeS (t - s) (chirpInvS s f))).toLp 2 volume)) t :=
    (hasDerivAt_freeL (t - s) (chirpInvS s f)).comp_sub_const t s
  have hw := hasDerivAt_chirpL t (freeS (t - s) (chirpInvS s f))
  rw [← freeL_toLp] at hw
  have h := hasDerivAt_isometry_apply continuous_chirpL hy hw
  have hfun : (fun r => chirpPropagator r s (f.toLp 2 volume)) =
      fun r => chirpL r (freeL (r - s) ((chirpInvS s f).toLp 2 volume)) := by
    funext r
    rw [chirpPropagator_apply, chirpInvL_toLp]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [chirpPropagatorS, chirpHamiltonian_chirpS, toLp_add, smul_add, neg_add, map_neg, map_smul,
    chirpL_toLp]

/-- `p f = -i f'` on Schwartz functions. -/
def momS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := -I • derivCLM ℂ ℂ

/-- Multiplication by `4x³` on Schwartz functions. -/
def cubeS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ fun x : ℝ => ((4 * x ^ 3 : ℝ) : ℂ)

/-- Multiplication by `x⁴` on Schwartz functions. -/
def quartS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ fun x : ℝ => ((x ^ 4 : ℝ) : ℂ)

lemma momS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : momS f x = -I * deriv f x := by
  change -I • derivCLM ℂ ℂ f x = _
  rw [derivCLM_apply, smul_eq_mul]

lemma cubeS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : cubeS f x = 4 * x ^ 3 * f x := by
  rw [cubeS, smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]
  push_cast
  ring

lemma quartS_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : quartS f x = x ^ 4 * f x := by
  rw [quartS, smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]
  push_cast
  ring

/-- `p M(t)⁻¹ = M(t)⁻¹ (p - 4t²x³)`. -/
lemma momS_chirpInvS (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    momS (chirpInvS t f) = chirpInvS t ((momS - ((t ^ 2 : ℝ) : ℂ) • cubeS) f) := by
  ext x
  have hfun : (chirpInvS t f : ℝ → ℂ) = fun x => cexp ((-(x ^ 4 * t ^ 2) : ℝ) * I) * f x := by
    ext y
    rw [chirpInvS, phaseCLM_apply temperate_quart]
    rfl
  have hd : HasDerivAt (fun x : ℝ => cexp ((-(x ^ 4 * t ^ 2) : ℝ) * I))
      (cexp ((-(x ^ 4 * t ^ 2) : ℝ) * I) * (-(4 * x ^ 3 * t ^ 2) * I)) x := by
    have h := (((hasDerivAt_pow 4 x).mul_const (t ^ 2)).fun_neg.ofReal_comp.mul_const I).cexp
    convert h using 1
    push_cast
    ring
  rw [momS_apply, hfun, (hd.fun_mul (f.hasDerivAt x)).deriv, chirpInvS,
    phaseCLM_apply temperate_quart]
  change _ = cexp ((-(x ^ 4 * t ^ 2) : ℝ) * I) * (momS f x - ((t ^ 2 : ℝ) : ℂ) • cubeS f x)
  rw [momS_apply, cubeS_apply, smul_eq_mul]
  push_cast
  linear_combination (4 * x ^ 3 * t ^ 2 * f x * cexp (-(x ^ 4 * t ^ 2) * I) : ℂ) * I_sq

/-- **`H(t) = (p - 4t²x³)² - 2t x⁴`**, a polynomial in position and momentum. -/
theorem chirpHamiltonian_eq (t : ℝ) :
    chirpHamiltonian t =
      (momS - ((t ^ 2 : ℝ) : ℂ) • cubeS) ∘L (momS - ((t ^ 2 : ℝ) : ℂ) • cubeS) -
        ((2 * t : ℝ) : ℂ) • quartS := by
  refine ContinuousLinearMap.ext fun f => ?_
  set A := momS - ((t ^ 2 : ℝ) : ℂ) • cubeS
  have h1 : invertedQuartic (2 * t) (chirpInvS t f) =
      momS (momS (chirpInvS t f)) - ((2 * t : ℝ) : ℂ) • quartS (chirpInvS t f) := by
    ext x
    have h : (momS (chirpInvS t f) : ℝ → ℂ) = fun x => -I * deriv (chirpInvS t f) x :=
      funext fun y => momS_apply _ y
    have h' : (derivCLM ℂ ℂ (chirpInvS t f) : ℝ → ℂ) = deriv (chirpInvS t f) :=
      funext fun y => derivCLM_apply ℂ _ y
    have hd : DifferentiableAt ℝ (deriv (chirpInvS t f)) x := by
      rw [← h']
      exact (derivCLM ℂ ℂ (chirpInvS t f)).differentiableAt
    rw [invertedQuartic_apply, sub_apply, smul_apply, momS_apply, h, deriv_const_mul _ hd,
      quartS_apply, smul_eq_mul]
    push_cast
    linear_combination (-deriv (deriv (chirpInvS t f)) x) * I_sq
  have h2 : quartS (chirpInvS t f) = chirpInvS t (quartS f) := by
    ext x
    rw [quartS_apply, chirpInvS, phaseCLM_apply temperate_quart, phaseCLM_apply temperate_quart,
      quartS_apply]
    ring
  rw [chirpHamiltonian_apply, h1, momS_chirpInvS, momS_chirpInvS, h2, ← map_smul, ← map_sub,
    chirpS_chirpInvS]
  rfl

/-- `t ↦ H(t) f` is continuous in the topology of `𝓢(ℝ)`. -/
theorem continuous_chirpHamiltonian (f : 𝓢(ℝ, ℂ)) : Continuous fun t => chirpHamiltonian t f := by
  have h (t : ℝ) : chirpHamiltonian t f = momS (momS f) - ((t ^ 2 : ℝ) : ℂ) • momS (cubeS f) -
      ((t ^ 2 : ℝ) : ℂ) • (cubeS (momS f) - ((t ^ 2 : ℝ) : ℂ) • cubeS (cubeS f)) -
        ((2 * t : ℝ) : ℂ) • quartS f := by
    rw [chirpHamiltonian_eq]
    change momS (momS f - ((t ^ 2 : ℝ) : ℂ) • cubeS f) -
      ((t ^ 2 : ℝ) : ℂ) • cubeS (momS f - ((t ^ 2 : ℝ) : ℂ) • cubeS f) - _ = _
    simp only [map_sub, map_smul]
    rfl
  simp_rw [h]
  fun_prop

/-! ### The Schwartz functions as a subspace of `L²(ℝ)` -/

/-- The Schwartz functions as a subspace of `L²(ℝ)`. -/
def schwartzSubspace : Submodule ℂ L²ℝ :=
  LinearMap.range (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap

lemma mem_schwartzSubspace {v : L²ℝ} : v ∈ schwartzSubspace ↔ ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 = v :=
  Iff.rfl

lemma dense_schwartzSubspace : Dense (schwartzSubspace : Set L²ℝ) :=
  denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) (E := ℝ) (F := ℂ) ENNReal.ofNat_ne_top

/-! ### The Hamiltonian at `t₀` -/

/-- `F τ = U(t₀ + τ, t₀)`. -/
def chirpEvolution (t₀ τ : ℝ) : L²ℝ →L[ℂ] L²ℝ := chirpPropagator (t₀ + τ) t₀

variable (t₀ : ℝ)

lemma chirpEvolution_zero : chirpEvolution t₀ 0 = 1 := by
  rw [chirpEvolution, add_zero, chirpPropagator_self]

lemma chirpEvolution_mem_unitary (τ : ℝ) : chirpEvolution t₀ τ ∈ unitary (L²ℝ →L[ℂ] L²ℝ) :=
  chirpPropagator_mem_unitary _ _

lemma chirpEvolution_mem_schwartzSubspace (τ : ℝ) {v : L²ℝ} (hv : v ∈ schwartzSubspace) :
    chirpEvolution t₀ τ v ∈ schwartzSubspace := by
  obtain ⟨f, rfl⟩ := hv
  exact ⟨_, (chirpPropagator_toLp _ _ f).symm⟩

lemma hasDerivAt_chirpEvolution (τ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun r => chirpEvolution t₀ r (f.toLp 2))
      (-(I • (chirpHamiltonian (t₀ + τ) (chirpPropagatorS (t₀ + τ) t₀ f)).toLp 2 volume)) τ :=
  (hasDerivAt_chirpPropagator (t₀ + τ) t₀ f).comp_const_add t₀ τ

lemma differentiable_chirpEvolution {v : L²ℝ} (hv : v ∈ schwartzSubspace) :
    Differentiable ℝ fun τ => chirpEvolution t₀ τ v := by
  obtain ⟨f, rfl⟩ := hv
  exact fun τ => (hasDerivAt_chirpEvolution t₀ τ f).differentiableAt

lemma hasDerivAt_chirpEvolution_zero (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun r => chirpEvolution t₀ r (f.toLp 2))
      (-(I • (chirpHamiltonian t₀ f).toLp 2 volume)) 0 := by
  have h := hasDerivAt_chirpEvolution t₀ 0 f
  have h1 : (chirpPropagatorS (t₀ + 0) t₀ f).toLp 2 (volume : Measure ℝ) = f.toLp 2 := by
    rw [← chirpPropagator_toLp, add_zero, chirpPropagator_self]
    rfl
  have h2 : chirpPropagatorS (t₀ + 0) t₀ f = f :=
    injective_toLp two_ne_zero (volume : Measure ℝ) h1
  rwa [h2, add_zero] at h

/-- **On `𝓢(ℝ)` the two-sided Hamiltonian at `t₀` is `ħ H(t₀)`.** -/
theorem twoSidedHamiltonian_chirp (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∃ hd : f.toLp 2 volume ∈ (twoSidedHamiltonian (chirpEvolution t₀) ħ).domain,
      twoSidedHamiltonian (chirpEvolution t₀) ħ ⟨f.toLp 2 volume, hd⟩ =
        (ħ : ℂ) • (chirpHamiltonian t₀ f).toLp 2 volume := by
  have h := hasDerivAt_chirpEvolution_zero t₀ f
  refine ⟨h.differentiableAt, ?_⟩
  change (I * ħ) • deriv (fun τ => chirpEvolution t₀ τ (f.toLp 2 volume)) 0 = _
  rw [h.deriv, ← neg_smul, smul_smul]
  congr 1
  linear_combination (-(ħ : ℂ)) * I_sq

lemma schwartzSubspace_le_twoSidedDomain :
    schwartzSubspace ≤ twoSidedDomain (chirpEvolution t₀) := fun _ hv =>
  (differentiable_chirpEvolution t₀ hv) 0

/-- `H(t₀)` is conjugate to `p² - 2t₀x⁴` by `M(t₀)`, so `M(t₀) φ` is in the domain of its adjoint
when `φ` is in that of `p² - 2t₀x⁴`. -/
lemma inner_chirpHamiltonian {φ ψ : L²ℝ} (h : ∀ f : 𝓢(ℝ, ℂ),
      ⟪ψ, f.toLp 2⟫_ℂ = ⟪φ, (invertedQuartic (2 * t₀) f).toLp 2⟫_ℂ) (f : 𝓢(ℝ, ℂ)) :
    ⟪chirpL t₀ ψ, f.toLp 2⟫_ℂ = ⟪chirpL t₀ φ, (chirpHamiltonian t₀ f).toLp 2⟫_ℂ := by
  have h1 : chirpL t₀ ((chirpInvS t₀ f).toLp 2) = f.toLp 2 volume := by
    rw [← chirpInvL_toLp, chirpL_chirpInvL]
  rw [chirpHamiltonian_apply, ← chirpL_toLp, LinearIsometryEquiv.inner_map_map, ← h, ← h1,
    LinearIsometryEquiv.inner_map_map]

/-- **For `t₀ > 0` the Hamiltonian at `t₀`, restricted to `𝓢(ℝ)`, is not essentially
self-adjoint.** -/
theorem not_isEssentiallySelfAdjoint_chirp {t₀ : ℝ} (ht₀ : 0 < t₀) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ((twoSidedHamiltonian (chirpEvolution t₀) ħ).domRestrict
      schwartzSubspace).IsEssentiallySelfAdjoint := by
  obtain ⟨φ, ψ, h, hne⟩ := exists_invertedQuartic_witness (c := 2 * t₀) (by positivity)
  have hsym : ((twoSidedHamiltonian (chirpEvolution t₀) ħ).domRestrict
      schwartzSubspace).IsSymmetric :=
    (twoSidedHamiltonian_isSymmetric ħ (chirpEvolution_zero t₀) fun τ _ =>
      ContinuousLinearMap.inner_map_map_of_mem_unitary (chirpEvolution_mem_unitary t₀ τ)).of_le
      LinearPMap.domRestrict_le
  have hdense : ((twoSidedHamiltonian (chirpEvolution t₀) ħ).domRestrict
      schwartzSubspace).HasDenseDomain := by
    rw [LinearPMap.hasDenseDomain_def]
    refine dense_schwartzSubspace.mono fun x hx => ?_
    rw [LinearPMap.domRestrict_domain]
    exact ⟨hx, schwartzSubspace_le_twoSidedDomain t₀ hx⟩
  refine not_isEssentiallySelfAdjoint_of_inner_ne hdense hsym (φ := chirpL t₀ φ)
    (ψ := (ħ : ℂ) • chirpL t₀ ψ) (fun x => ?_) ?_
  · obtain ⟨f, hf⟩ := mem_schwartzSubspace.mp x.2.1
    obtain ⟨hd, hH⟩ := twoSidedHamiltonian_chirp t₀ ħ f
    have hr : (twoSidedHamiltonian (chirpEvolution t₀) ħ).domRestrict schwartzSubspace x =
        twoSidedHamiltonian (chirpEvolution t₀) ħ ⟨f.toLp 2 volume, hd⟩ :=
      LinearPMap.domRestrict_apply hf.symm
    rw [hr, hH, ← hf, inner_smul_left, inner_smul_right, conj_ofReal,
      inner_chirpHamiltonian t₀ h]
  · rw [inner_smul_left, inner_smul_right, conj_ofReal, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map]
    exact fun he => hne (mul_left_cancel₀ (by exact_mod_cast hħ) he)

/-- **The counterexample.** For `t₀ > 0` the chirped free evolution
`U(t, s) = M(t) e^{-i(t-s)p²} M(s)⁻¹` is a two-sided unitary propagator, `𝓢(ℝ)` is dense in `L²(ℝ)`
and invariant under `F τ = U(t₀ + τ, t₀)`, and the orbits on `𝓢(ℝ)` are differentiable. On `𝓢(ℝ)`
the two-sided Hamiltonian is `ħ M(t₀) (p² - 2t₀x⁴) M(t₀)⁻¹`, which is not essentially self-adjoint.
-/
theorem chirp_counterexample {t₀ : ℝ} (ht₀ : 0 < t₀) {ħ : ℝ} (hħ : ħ ≠ 0) :
    (∀ t s, chirpPropagator t s ∈ unitary (L²ℝ →L[ℂ] L²ℝ)) ∧
      (∀ t, chirpPropagator t t = 1) ∧
      (∀ t r s, chirpPropagator t r * chirpPropagator r s = chirpPropagator t s) ∧
      (∀ v, Continuous fun q : ℝ × ℝ => chirpPropagator q.1 q.2 v) ∧
      Dense (schwartzSubspace : Set L²ℝ) ∧
      (∀ τ, ∀ v ∈ schwartzSubspace, chirpPropagator (t₀ + τ) t₀ v ∈ schwartzSubspace) ∧
      (∀ v ∈ schwartzSubspace, Differentiable ℝ fun τ => chirpPropagator (t₀ + τ) t₀ v) ∧
      (∀ f : 𝓢(ℝ, ℂ), ∃ hd : f.toLp 2 volume ∈
          (twoSidedHamiltonian (fun τ => chirpPropagator (t₀ + τ) t₀) ħ).domain,
        twoSidedHamiltonian (fun τ => chirpPropagator (t₀ + τ) t₀) ħ ⟨f.toLp 2 volume, hd⟩ =
          (ħ : ℂ) • (chirpS t₀ (invertedQuartic (2 * t₀) (chirpInvS t₀ f))).toLp 2 volume) ∧
      ¬ ((twoSidedHamiltonian (fun τ => chirpPropagator (t₀ + τ) t₀) ħ).domRestrict
        schwartzSubspace).IsEssentiallySelfAdjoint :=
  ⟨chirpPropagator_mem_unitary, chirpPropagator_self, chirpPropagator_mul,
    continuous_chirpPropagator, dense_schwartzSubspace,
    fun τ _ hv => chirpEvolution_mem_schwartzSubspace t₀ τ hv,
    fun _ hv => differentiable_chirpEvolution t₀ hv, twoSidedHamiltonian_chirp t₀ ħ,
    not_isEssentiallySelfAdjoint_chirp ht₀ hħ⟩

/-- **The bounded-difference condition fails**, as it must: otherwise
`QuantumMechanics.isEssentiallySelfAdjoint_twoSidedHamiltonian` would apply. -/
theorem not_boundedDifference_chirp {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ ∃ C T : ℝ, 0 < T ∧ ∀ t ∈ Icc (-T) T, ∀ x ∈ schwartzSubspace,
      ‖deriv (fun s => chirpEvolution t₀ s x) t -
        deriv (fun s => chirpEvolution t₀ s (chirpEvolution t₀ t x)) 0‖ ≤ C * ‖x‖ := by
  rintro ⟨C, T, hT, hC⟩
  have h := (isEssentiallySelfAdjoint_forwardHamiltonian one_ne_zero (chirpEvolution_zero t₀)
    (chirpEvolution_mem_unitary t₀) dense_schwartzSubspace
    (fun t _ hx => chirpEvolution_mem_schwartzSubspace t₀ t hx)
    (fun _ hx => differentiable_chirpEvolution t₀ hx) hT hC).1
  refine not_isEssentiallySelfAdjoint_chirp ht₀ one_ne_zero ?_
  convert h using 1
  refine LinearPMap.ext ?_ fun x hx hy => ?_
  · rw [LinearPMap.domRestrict_domain, LinearPMap.domRestrict_domain]
    exact le_antisymm (inf_le_inf_left _ (twoSidedHamiltonian_le_forwardHamiltonian 1).1)
      fun x hx => ⟨hx.1, schwartzSubspace_le_twoSidedDomain t₀ hx.1⟩
  · have h1 := (twoSidedHamiltonian_le_forwardHamiltonian (F := chirpEvolution t₀) 1).2
      (x := ⟨x, hx.2⟩) (y := ⟨x, hy.2⟩) rfl
    exact h1

end UnitaryEntropy
