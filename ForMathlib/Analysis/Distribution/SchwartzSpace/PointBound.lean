/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The value of a function at a point, bounded by `L²` norms

For a function `g` on `ℝ` that vanishes at `±∞`,

`‖g a‖² ≤ ∫ ‖g‖ ‖g'‖`,

since `‖g a‖² = ∫_{-∞}^a (‖g‖²)' = -∫_a^∞ (‖g‖²)'` and `|(‖g‖²)'| ≤ 2 ‖g‖ ‖g'‖`. With the
Cauchy–Schwarz inequality, a Schwartz function `ψ` on the line satisfies

`|ψ(x₀)|² ≤ ‖ψ‖₂ ‖ψ'‖₂`.

The line is `EuclideanSpace ℝ (Fin 1)` here, as in the quantum mechanics of a particle in `n`
dimensions with `n = 1`.

## Main results

* `norm_sq_le_integral_norm_mul_norm`: `‖g a‖² ≤ ∫ ‖g‖ ‖g'‖`;
* `SchwartzMap.integral_norm_mul_norm_le`: `∫ ‖ψ‖ ‖φ‖ ≤ ‖ψ‖₂ ‖φ‖₂` (Cauchy–Schwarz);
* `SchwartzMap.norm_sq_le_norm_toLp_mul`: `|ψ(x₀)|² ≤ ‖ψ‖₂ ‖∂ψ‖₂` on the line.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap LineDeriv

/-- **The value at a point**: `‖g a‖² ≤ ∫ ‖g‖ ‖g'‖` for a `C¹` function `g` on `ℝ` that tends to
`0` at `±∞`. -/
theorem norm_sq_le_integral_norm_mul_norm {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hi : Integrable fun t => ‖g t‖ * ‖g' t‖)
    (hbot : Tendsto g atBot (𝓝 0)) (htop : Tendsto g atTop (𝓝 0)) (a : ℝ) :
    ‖g a‖ ^ 2 ≤ ∫ t, ‖g t‖ * ‖g' t‖ := by
  set h' : ℝ → ℝ := fun t => 2 * ⟪g t, g' t⟫_ℝ
  have hd : ∀ t, HasDerivAt (fun t => ‖g t‖ ^ 2) (h' t) t := fun t => (hg t).norm_sq
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hb : ∀ t, |h' t| ≤ 2 * (‖g t‖ * ‖g' t‖) := fun t => by
    simp only [h', abs_mul, abs_two]
    gcongr
    exact abs_real_inner_le_norm _ _
  have hint : Integrable h' :=
    (hi.const_mul 2).mono' (continuous_const.mul (hcont.inner hg')).aestronglyMeasurable
      (.of_forall fun t => by rw [Real.norm_eq_abs]; exact hb t)
  have h0 : ∀ l, Tendsto g l (𝓝 0) → Tendsto (fun t => ‖g t‖ ^ 2) l (𝓝 0) := fun l hl => by
    simpa using (hl.norm.pow 2)
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) hint.integrableOn (h0 _ hbot)
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) hint.integrableOn (h0 _ htop)
  have hle1 : ∫ t in Set.Iic a, h' t ≤ ∫ t in Set.Iic a, 2 * (‖g t‖ * ‖g' t‖) :=
    setIntegral_mono hint.integrableOn (hi.const_mul 2).integrableOn fun t =>
      (le_abs_self _).trans (hb t)
  have hle2 : ∫ t in Set.Ioi a, -h' t ≤ ∫ t in Set.Ioi a, 2 * (‖g t‖ * ‖g' t‖) :=
    setIntegral_mono hint.neg.integrableOn (hi.const_mul 2).integrableOn fun t =>
      (neg_le_abs _).trans (hb t)
  have hsplit := integral_add_compl (measurableSet_Iic (a := a)) (hi.const_mul 2)
  rw [Set.compl_Iic] at hsplit
  rw [integral_neg] at hle2
  simp only [integral_const_mul] at hsplit hle1 hle2
  linarith

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.HasTemperateGrowth]

/-- **Cauchy–Schwarz**: `∫ ‖ψ‖ ‖φ‖ ≤ ‖ψ‖₂ ‖φ‖₂`. -/
lemma integral_norm_mul_norm_le (ψ φ : 𝓢(E, ℂ)) :
    ∫ x, ‖ψ x‖ * ‖φ x‖ ∂μ ≤ ‖ψ.toLp 2 μ‖ * ‖φ.toLp 2 μ‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := ψ) (g := φ) Real.HolderConjugate.two_two
    (by rw [ENNReal.ofReal_ofNat]; exact ψ.memLp 2 two_ne_zero μ)
    (by rw [ENNReal.ofReal_ofNat]; exact φ.memLp 2 two_ne_zero μ)
  have e : ∀ f : 𝓢(E, ℂ), (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖f.toLp 2 μ‖ := fun f => by
    simp_rw [Real.rpow_two]
    rw [← norm_toLp_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rwa [e, e] at h

section Line

/-- The unit vector of the line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
abbrev unitLine : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The line `t ↦ x₀ + t e₀` through `x₀`, as a measurable equivalence `ℝ ≃ ℝ¹`. -/
def lineEquiv (x₀ : EuclideanSpace ℝ (Fin 1)) : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))).trans
    (MeasurableEquiv.addLeft x₀)

lemma lineEquiv_apply (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    lineEquiv x₀ t = x₀ + t • unitLine := by
  ext i
  fin_cases i
  simp [lineEquiv]

lemma measurePreserving_lineEquiv (x₀ : EuclideanSpace ℝ (Fin 1)) :
    MeasurePreserving (lineEquiv x₀) :=
  (measurePreserving_add_left volume x₀).comp ((PiLp.volume_preserving_toLp (Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm)

lemma isometry_lineEquiv (x₀ : EuclideanSpace ℝ (Fin 1)) : Isometry (lineEquiv x₀) :=
  Isometry.of_dist_eq fun t s => by
    rw [lineEquiv_apply, lineEquiv_apply, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul, unitLine, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.dist_eq, Real.norm_eq_abs]

/-- The derivative of `t ↦ ψ(x₀ + t e₀)` is `t ↦ ∂ψ(x₀ + t e₀)`. -/
lemma hasDerivAt_comp_lineEquiv (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun t => ψ (lineEquiv x₀ t)) ((∂_{unitLine} ψ) (lineEquiv x₀ t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => lineEquiv x₀ t) unitLine t := by
    simp_rw [lineEquiv_apply]
    simpa using ((hasDerivAt_id t).smul_const unitLine).const_add x₀
  have := (ψ.hasFDerivAt (lineEquiv x₀ t)).comp_hasDerivAt t h1
  rwa [← lineDerivOp_apply_eq_fderiv] at this

lemma tendsto_lineEquiv_cocompact (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (lineEquiv x₀) (Filter.cocompact ℝ) (Filter.cocompact _) :=
  (isometry_lineEquiv x₀).isClosedEmbedding.tendsto_cocompact

/-- `ψ(x₀ + t e₀) → 0` as `|t| → ∞`. -/
lemma tendsto_comp_lineEquiv (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun t => ψ (lineEquiv x₀ t)) (Filter.cocompact ℝ) (𝓝 0) :=
  ψ.tendsto_cocompact.comp (tendsto_lineEquiv_cocompact x₀)

/-- **The value of a Schwartz function on the line**: `|ψ(x₀)|² ≤ ‖ψ‖₂ ‖∂ψ‖₂`. -/
theorem norm_sq_le_norm_toLp_mul (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ‖ψ x₀‖ ^ 2 ≤ ‖ψ.toLp 2‖ * ‖(∂_{unitLine} ψ).toLp 2‖ := by
  set φ := ∂_{unitLine} ψ
  have hL := measurePreserving_lineEquiv x₀
  have hd : ∀ t, HasDerivAt (fun t => ψ (lineEquiv x₀ t)) (φ (lineEquiv x₀ t)) t :=
    hasDerivAt_comp_lineEquiv ψ x₀
  have hbd : ∀ y, ‖ψ y‖ ≤ ‖ψ.toBoundedContinuousFunction‖ := fun y =>
    ψ.toBoundedContinuousFunction.norm_coe_le_norm y
  have hi : Integrable fun y => ‖ψ y‖ * ‖φ y‖ :=
    φ.integrable.norm.bdd_mul ψ.continuous.norm.aestronglyMeasurable (.of_forall fun y => by
      rw [norm_norm]; exact hbd y)
  have h := norm_sq_le_integral_norm_mul_norm (g := fun t => ψ (lineEquiv x₀ t))
    (g' := fun t => φ (lineEquiv x₀ t)) hd (φ.continuous.comp (isometry_lineEquiv x₀).continuous)
    ((hL.integrable_comp_emb (lineEquiv x₀).measurableEmbedding).2 hi)
    ((tendsto_comp_lineEquiv ψ x₀).mono_left atBot_le_cocompact)
    ((tendsto_comp_lineEquiv ψ x₀).mono_left atTop_le_cocompact) 0
  rw [hL.integral_comp' (g := fun y => ‖ψ y‖ * ‖φ y‖), lineEquiv_apply, zero_smul,
    add_zero] at h
  exact h.trans (integral_norm_mul_norm_le ψ φ)

end Line

end SchwartzMap
