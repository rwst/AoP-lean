/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.PointBound
public import SchwartzEnsembles.QuantumVectorSpace.CubicDeficiency
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz
public import SchwartzEnsembles.QuantumVectorSpace.Spread

/-!
# An observable without a self-adjoint extension

Example 13 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`). On `V = 𝓢(ℝ)` let `T = X³P + PX³`.

* `T` is an observable on `V`, and by Theorem 8 there is a random variable with the mean
  `tr (T ρ)` and the mean square `M_T(ρ)`;
* `T` has no self-adjoint extension in `L²(ℝ)`: the deficiency space `ker (T† + iħ)` contains
  `h(x) = x^{-3/2} e^{-1/(4x²)}` (for `x > 0`, and `0` for `x ≤ 0`), but `ker (T† - iħ) = 0`.
  If a self-adjoint `B` extended `T`, then `B - iħ` would be onto, and solving
  `B x - iħ x = -2iħ h` gives `h - x ∈ ker (T† - iħ)`, so `B h = -iħ h`: impossible for a
  symmetric `B`. (TauCeti's general deficiency-index lemma lives in a module that cannot be
  imported next to `ForMathlib.Analysis.InnerProductSpace.LinearPMap`, so the argument is given
  here directly.)

The analysis on the line is in `SchwartzEnsembles.QuantumVectorSpace.CubicDeficiency`; here it is
carried to `𝓢(ℝ) ⊂ L²(ℝ)` along `t ↦ t e₀` (`lineEquiv 0`), with `T ψ = -iħ (2x³ψ' + 3x²ψ)`.

## Main results

* `QuantumEnsembles.isObservable_cubicOp`, `QuantumEnsembles.exists_isRandomVariable_cubicOp`;
* `QuantumEnsembles.cubicOp_apply`: `T ψ = -iħ (2x³ψ' + 3x²ψ)`;
* `QuantumEnsembles.cubicVec_ne_zero`, `QuantumEnsembles.inner_cubicOp_cubicVec`: `T† h = -iħ h`;
* `QuantumEnsembles.eq_zero_of_inner_cubicOp`: `ker (T† - iħ) = 0`;
* `QuantumEnsembles.not_exists_isSelfAdjoint_extension_cubicOp`: **Example 13**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory Set
open SchwartzMap SchwartzEnsembles CubicDeficiency
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap LineDeriv ContDiff LinearPMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {ħ : ℝ}

/-- `T = X³P + PX³` on `𝓢(ℝ)`. -/
def cubicOp (ħ : ℝ) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  posOpN 1 0 ^ 3 * momOpN 1 ħ 0 + momOpN 1 ħ 0 * posOpN 1 0 ^ 3

lemma cubicOp_mem_algebra : cubicOp ħ ∈ algebra (obsN 1 ħ) := by
  have hX : posOpN 1 0 ∈ algebra (obsN 1 ħ) := Algebra.subset_adjoin ⟨.pos 0, rfl⟩
  have hP : momOpN 1 ħ 0 ∈ algebra (obsN 1 ħ) := Algebra.subset_adjoin ⟨.mom 0, rfl⟩
  exact add_mem (mul_mem (pow_mem hX 3) hP) (mul_mem hP (pow_mem hX 3))

/-- Symmetric operators on `𝓢(ℝ)`. -/
def IsSymmOp (A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) : Prop :=
  ∀ v w, ⟪schwartzInclusion 1 (A v), schwartzInclusion 1 w⟫_ℂ =
    ⟪schwartzInclusion 1 v, schwartzInclusion 1 (A w)⟫_ℂ

lemma IsSymmOp.mul {A B : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)} (hA : IsSymmOp A)
    (hB : IsSymmOp B) (v w : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ⟪schwartzInclusion 1 ((A * B) v), schwartzInclusion 1 w⟫_ℂ =
      ⟪schwartzInclusion 1 v, schwartzInclusion 1 ((B * A) w)⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hA, hB]

lemma IsSymmOp.pow {A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)} (hA : IsSymmOp A) :
    ∀ n : ℕ, IsSymmOp (A ^ n)
  | 0 => fun v w => by simp
  | n + 1 => fun v w => by
    rw [pow_succ, (hA.pow n).mul hA, ← pow_succ', pow_succ]

lemma IsSymmOp.mul_add {A B : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)} (hA : IsSymmOp A)
    (hB : IsSymmOp B) : IsSymmOp (A * B + B * A) := fun v w => by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
    hA.mul hB, hB.mul hA, add_comm]

lemma isSymmOp_cubicOp (hħ : ħ ≠ 0) : IsSymmOp (cubicOp ħ) := by
  have h := isStateSpace_schwartz 1 hħ
  have hX : IsSymmOp (posOpN 1 0) := fun v w => h.inner_obs (.pos 0) v w
  have hP : IsSymmOp (momOpN 1 ħ 0) := fun v w => h.inner_obs (.mom 0) v w
  exact (hX.pow 3).mul_add hP

/-- **`T = X³P + PX³` is an observable on `𝓢(ℝ)`.** -/
theorem isObservable_cubicOp (hħ : ħ ≠ 0) :
    IsObservable (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ cubicOp ħ) :=
  fun v w => (isSymmOp_cubicOp hħ v w).symm

/-- **Example 13, Theorem 8 for `T`**: a random variable with the mean `tr (T ρ)` and the mean
square `M_T(ρ)`. -/
theorem exists_isRandomVariable_cubicOp (hħ : ħ ≠ 0) :
    ∃ μ : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → Measure ℝ, IsRandomVariable μ ∧
      ∀ e, Integrable (fun x => x ^ 2) (μ e) ∧
        ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ e =
          meanSq (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ cubicOp ħ) e.1 ∧
        ∫ x, x ∂μ e =
          (expectation (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ cubicOp ħ) e.1).re :=
  (isObservable_cubicOp hħ).exists_isRandomVariable (isStateSpace_schwartz 1 hħ)

/-- `T ψ = -iħ (2x³ψ' + 3x²ψ)`. -/
lemma cubicOp_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (y : EuclideanSpace ℝ (Fin 1)) :
    cubicOp ħ ψ y = -(Complex.I * ħ) *
      (2 * (y 0 : ℂ) ^ 3 * (∂_{unitLine} ψ) y + 3 * (y 0 : ℂ) ^ 2 * ψ y) := by
  have hd : ∀ (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : EuclideanSpace ℝ (Fin 1)),
      ∂_{unitLine} (posOpN 1 0 f) x = f x + (x 0 : ℂ) * ∂_{unitLine} f x := fun f x => by
    rw [lineDerivOp_posOpN]; simp [unitLine]
  simp only [cubicOp, LinearMap.add_apply, mul_apply_eq_comp, pow_succ, pow_zero, one_mul,
    momOpN_eq, LinearMap.smul_apply, derivN_apply, _root_.add_apply, _root_.smul_apply,
    posOpN_apply, smul_eq_mul]
  rw [show unitVec 1 0 = unitLine from rfl, hd, hd, hd]
  simp only [posOpN_apply]
  ring

/-! ### Carrying the analysis on the line to `L²(ℝ)` -/

lemma lineEquiv_zero_apply_zero (t : ℝ) : lineEquiv 0 t 0 = t := by
  simp [lineEquiv_apply]

lemma posOpN_pow_apply (n : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (y : EuclideanSpace ℝ (Fin 1)) : (posOpN 1 0 ^ n) ψ y = (y 0 : ℂ) ^ n * ψ y := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, posOpN_apply]; ring

/-- `⟪ψ, u⟫ = ∫ conj ψ(t e₀) u(t e₀) dt`. -/
lemma inner_schwartzInclusion_line (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (u : L2 (Fin 1)) :
    ⟪schwartzInclusion 1 ψ, u⟫_ℂ = ∫ t, conj (ψ (lineEquiv 0 t)) * u (lineEquiv 0 t) := by
  have h := (measurePreserving_lineEquiv 0).integral_comp' fun y => conj (ψ y) * u y
  beta_reduce at h
  rw [h, schwartzInclusion, ContinuousLinearMap.coe_coe, toLpCLM_apply,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
  rw [hx, RCLike.inner_apply]
  ring

/-- `h(t) = t^{-3/2} e^{-1/(4t²)}` for `t > 0`, and `0` for `t ≤ 0`. -/
def cubicFn (t : ℝ) : ℂ := (Ioi (0 : ℝ)).indicator (fun t => (cubicRoot t : ℂ)) t

lemma memLp_cubicFn : MemLp cubicFn 2 := by
  have hm : AEStronglyMeasurable cubicFn :=
    (Complex.continuous_ofReal.comp continuous_cubicRoot).aestronglyMeasurable.indicator
      measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine (integrableOn_cubicRoot_sq.integrable_indicator measurableSet_Ioi).congr
    (Eventually.of_forall fun t => ?_)
  simp only [cubicFn, indicator_apply]
  split_ifs <;> simp

/-- The deficiency vector `h ∈ L²(ℝ)`. -/
def cubicVec : L2 (Fin 1) :=
  (memLp_cubicFn.comp_measurePreserving
    (MeasurePreserving.symm _ (measurePreserving_lineEquiv 0))).toLp _

lemma cubicVec_comp : (fun t => cubicVec (lineEquiv 0 t)) =ᵐ[volume] cubicFn := by
  have h := (measurePreserving_lineEquiv 0).quasiMeasurePreserving.ae_eq_comp
    (MemLp.coeFn_toLp (memLp_cubicFn.comp_measurePreserving
      (MeasurePreserving.symm _ (measurePreserving_lineEquiv 0))))
  filter_upwards [h] with t ht
  exact ht.trans (by simp)

lemma cubicVec_ne_zero : cubicVec ≠ 0 := by
  intro h0
  have h1 : (cubicVec : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] 0 := by
    rw [h0]; exact Lp.coeFn_zero _ _ _
  have h2 := (measurePreserving_lineEquiv 0).quasiMeasurePreserving.ae_eq_comp h1
  have h3 : volume (Ioi (0 : ℝ)) = 0 := by
    refine measure_mono_null (fun t (ht : 0 < t) => ?_) (ae_iff.1 (cubicVec_comp.symm.trans h2))
    show ¬cubicFn t = 0
    simp only [cubicFn, indicator_of_mem (show t ∈ Ioi 0 from ht)]
    exact_mod_cast (cubicRoot_pos ht.ne').ne'
  simp at h3

lemma inner_cubicVec (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ⟪schwartzInclusion 1 ψ, cubicVec⟫_ℂ =
      ∫ t in Ioi 0, conj (ψ (lineEquiv 0 t)) * (cubicRoot t : ℂ) := by
  rw [inner_schwartzInclusion_line, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [cubicVec_comp] with t ht
  rw [ht]
  simp only [cubicFn, indicator_apply]
  split_ifs <;> simp

/-- **`h` is in `ker (T† + iħ)`**: `⟪T ψ, h⟫ = -iħ ⟪ψ, h⟫` for every `ψ ∈ 𝓢(ℝ)`. -/
theorem inner_cubicOp_cubicVec (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ⟪schwartzInclusion 1 (cubicOp ħ ψ), cubicVec⟫_ℂ =
      -(Complex.I * ħ) * ⟪schwartzInclusion 1 ψ, cubicVec⟫_ℂ := by
  set χ : ℝ → ℂ := fun t => ψ (lineEquiv 0 t)
  set χ' : ℝ → ℂ := fun t => (∂_{unitLine} ψ) (lineEquiv 0 t)
  set S := cubicOp 1 ψ - Complex.I • ψ
  have hS : ∀ t : ℝ, 2 * (t : ℂ) ^ 3 * χ' t + 3 * (t : ℂ) ^ 2 * χ t + χ t =
      Complex.I * S (lineEquiv 0 t) := fun t => by
    simp only [S, χ, χ', _root_.sub_apply, _root_.smul_apply, cubicOp_apply,
      lineEquiv_zero_apply_zero, smul_eq_mul, Complex.ofReal_one]
    ring_nf; rw [Complex.I_sq]; ring
  have hint : Integrable fun t : ℝ => 2 * (t : ℂ) ^ 3 * χ' t + 3 * (t : ℂ) ^ 2 * χ t + χ t := by
    simp_rw [hS]
    exact ((measurePreserving_lineEquiv 0).integrable_comp_of_integrable
      (SchwartzMap.integrable S)).const_mul _
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) ^ 3 * χ t) atTop (𝓝 0) := by
    refine ((tendsto_comp_lineEquiv ((posOpN 1 0 ^ 3) ψ) 0).mono_left atTop_le_cocompact).congr
      fun t => ?_
    rw [posOpN_pow_apply, lineEquiv_zero_apply_zero]
  have h0 := integral_Ioi_mul_cubicRoot (fun t => hasDerivAt_comp_lineEquiv ψ 0 t) hint hlim
  have key : ⟪schwartzInclusion 1 (cubicOp ħ ψ - (Complex.I * ħ) • ψ), cubicVec⟫_ℂ = 0 := by
    rw [inner_cubicVec]
    have hφ : ∀ t : ℝ, (cubicOp ħ ψ - (Complex.I * ħ) • ψ) (lineEquiv 0 t) =
        -(Complex.I * ħ) * (2 * (t : ℂ) ^ 3 * χ' t + 3 * (t : ℂ) ^ 2 * χ t + χ t) := fun t => by
      simp only [χ, χ', _root_.sub_apply, _root_.smul_apply, cubicOp_apply,
        lineEquiv_zero_apply_zero, smul_eq_mul]
      ring
    have he : ∀ t : ℝ, conj ((cubicOp ħ ψ - (Complex.I * ħ) • ψ) (lineEquiv 0 t)) *
        (cubicRoot t : ℂ) = conj (-(Complex.I * ħ) *
          ((2 * (t : ℂ) ^ 3 * χ' t + 3 * (t : ℂ) ^ 2 * χ t + χ t) * (cubicRoot t : ℂ))) :=
      fun t => by
        rw [hφ]
        simp only [map_mul, Complex.conj_ofReal]
        ring
    simp_rw [he]
    rw [integral_conj, integral_const_mul, h0, mul_zero, map_zero]
  rw [map_sub, map_smul, inner_sub_left, inner_smul_left] at key
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at key
  linear_combination key

/-- **`ker (T† - iħ) = 0`**: if `⟪T ψ, u⟫ = iħ ⟪ψ, u⟫` for every `ψ ∈ 𝓢(ℝ)`, then `u = 0`. -/
theorem eq_zero_of_inner_cubicOp (hħ : ħ ≠ 0) {u : L2 (Fin 1)}
    (hu : ∀ ψ, ⟪schwartzInclusion 1 (cubicOp ħ ψ), u⟫_ℂ =
      Complex.I * ħ * ⟪schwartzInclusion 1 ψ, u⟫_ℂ) : u = 0 := by
  have hU : MemLp (fun t => u (lineEquiv 0 t)) 2 :=
    (Lp.memLp u).comp_measurePreserving (measurePreserving_lineEquiv 0)
  have hU0 : (fun t => u (lineEquiv 0 t)) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_cubic hU fun f hf hfc hf0 hpos hneg => ?_
    obtain ⟨g, g', hg, hgc, hgd, hgf⟩ := exists_cubic_solution hf hfc hf0 hpos hneg
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    have he : ∀ y, e y = y 0 := fun y => rfl
    let Ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
      ((hgc.comp_left Complex.ofReal_zero).comp_homeomorph e.toHomeomorph).toSchwartzMap
        ((Complex.ofRealCLM.contDiff.comp hg).comp e.contDiff)
    have hΨ : ∀ t, Ψ (lineEquiv 0 t) = g t := fun t => by
      change (g (e (lineEquiv 0 t)) : ℂ) = g t
      rw [he, lineEquiv_zero_apply_zero]
    have hΨd : ∀ t, (∂_{unitLine} Ψ) (lineEquiv 0 t) = (g' t : ℂ) := fun t => by
      have h2 : HasDerivAt (fun t => Ψ (lineEquiv 0 t)) (g' t : ℂ) t := by
        simp_rw [hΨ]
        exact (hgd t).ofReal_comp
      exact (hasDerivAt_comp_lineEquiv Ψ 0 t).unique h2
    have h1 : ⟪schwartzInclusion 1 (cubicOp ħ Ψ + (Complex.I * ħ) • Ψ), u⟫_ℂ = 0 := by
      rw [map_add, map_smul, inner_add_left, inner_smul_left, hu]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have h2 : ∀ t, conj ((cubicOp ħ Ψ + (Complex.I * ħ) • Ψ) (lineEquiv 0 t)) *
        u (lineEquiv 0 t) = Complex.I * ħ * ((f t : ℂ) * u (lineEquiv 0 t)) := fun t => by
      rw [← hgf t]
      simp only [_root_.add_apply, _root_.smul_apply, cubicOp_apply, hΨ, hΨd,
        lineEquiv_zero_apply_zero, smul_eq_mul]
      simp only [map_add, map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      push_cast
      ring
    rw [inner_schwartzInclusion_line] at h1
    simp_rw [h2, integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simp [hħ])
  have h := (MeasurePreserving.symm _ (measurePreserving_lineEquiv 0)).quasiMeasurePreserving
    |>.ae_eq_comp hU0
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h] with y hy
  simpa using hy

/-- **Example 13**: `T = X³P + PX³` has no self-adjoint extension in `L²(ℝ)`.

If `B` were one, `B - iħ` would be onto, so `B x - iħ x = (-2iħ) h` for some `x ∈ D(B)`. Then
`h - x ∈ ker (T† - iħ) = 0`, so `B h = -iħ h`, which is impossible for a symmetric `B` and
`h ≠ 0`. -/
theorem not_exists_isSelfAdjoint_extension_cubicOp (hħ : ħ ≠ 0) :
    ¬∃ B : L2 (Fin 1) →ₗ.[ℂ] L2 (Fin 1), IsSelfAdjoint B ∧
      ∀ ψ, ∃ h : schwartzInclusion 1 ψ ∈ B.domain,
        B ⟨_, h⟩ = schwartzInclusion 1 (cubicOp ħ ψ) := by
  rintro ⟨B, hB, hext⟩
  set c : ℂ := Complex.I * ħ with hc_def
  have hc : c.im ≠ 0 := by simp [c, hħ]
  have hsym := hB.isFormalAdjoint
  obtain ⟨x, hx⟩ := LinearPMap.IsSelfAdjoint.sub_smul_surjective hB hc ((conj c - c) • cubicVec)
  have hxB : (x : L2 (Fin 1)) ∈ B.domain := by
    simpa [LinearPMap.sub_domain, LinearPMap.smul_domain] using x.2
  set xB : B.domain := ⟨x, hxB⟩
  have hBx : B xB = c • (x : L2 (Fin 1)) + (conj c - c) • cubicVec := by
    rw [LinearPMap.toFun_eq_coe, LinearPMap.sub_apply] at hx
    rw [← hx]
    simp [xB]
  have hy : ∀ ψ, ⟪schwartzInclusion 1 (cubicOp ħ ψ), cubicVec - x⟫_ℂ =
      c * ⟪schwartzInclusion 1 ψ, cubicVec - x⟫_ℂ := fun ψ => by
    obtain ⟨hψ, hBψ⟩ := hext ψ
    have h1 : ⟪schwartzInclusion 1 (cubicOp ħ ψ), (x : L2 (Fin 1))⟫_ℂ =
        ⟪schwartzInclusion 1 ψ, B xB⟫_ℂ := by
      rw [← hBψ]; exact hsym ⟨_, hψ⟩ xB
    rw [inner_sub_right, inner_sub_right, h1, hBx, inner_add_right, inner_smul_right,
      inner_smul_right, inner_cubicOp_cubicVec]
    simp only [c, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hx' : (x : L2 (Fin 1)) = cubicVec :=
    (sub_eq_zero.1 (eq_zero_of_inner_cubicOp hħ hy)).symm
  have hBx' : B xB = conj c • cubicVec := by
    rw [hBx, hx', ← add_smul, add_sub_cancel]
  have h3 := hsym xB xB
  rw [hBx', show (xB : L2 (Fin 1)) = cubicVec from hx', inner_smul_left, inner_smul_right,
    Complex.conj_conj] at h3
  have hne : c - conj c ≠ 0 := by
    rw [Complex.sub_conj]; simp [c, hħ]
  have h4 : (c - conj c) * ⟪cubicVec, cubicVec⟫_ℂ = 0 := by rw [sub_mul, h3, sub_self]
  exact cubicVec_ne_zero (inner_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hne))

end QuantumEnsembles
