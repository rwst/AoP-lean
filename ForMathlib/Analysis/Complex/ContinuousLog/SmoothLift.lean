/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Smooth logarithms of nowhere-vanishing maps of the plane

A nowhere-vanishing `C^n` map `f : ℂ → ℂ` has a `C^n` logarithm `L`, `exp ∘ L = f`, since `ℂ` is
simply connected and `Complex.exp` is a covering map of `{0}ᶜ`. A continuous logarithm is
automatically `C^n`: near each point it is a constant plus the principal logarithm of `f` divided by
a constant. When `f = 1` outside a closed disc, the logarithm can be chosen to vanish there, since
the outside of a disc in the plane is connected.

The local and uniqueness lemmas are taken from the closed Tau Ceti pull request #47362 (by the
author of this repository).

## Main results

* `TauCeti.eventuallyEq_add_log_div_exp`: a continuous logarithm is locally a translate of the
  principal logarithm.
* `ContinuousOn.eqOn_of_eqOn_exp_comp`: two continuous logarithms on a preconnected set agreeing at
  one point agree.
* `ContDiff.of_continuous_of_exp_eq'`: a continuous logarithm of a `C^n` map of a normed space is
  `C^n`.
* `TauCeti.exists_contDiff_exp_eq_of_eq_one`: a nowhere-vanishing `C^n` map of the plane equal to
  `1` outside a closed disc has a `C^n` logarithm equal to `0` outside that disc.
-/

public section

open Filter Complex Metric Set
open scoped ContDiff Topology

namespace TauCeti

/-- **A continuous logarithm is locally a translate of the principal logarithm.** If `L` tends to
`c` along `l` and `exp ∘ L` is eventually `g` there, then `L` is eventually `c` plus the principal
logarithm of `g / exp c`. -/
theorem eventuallyEq_add_log_div_exp {X : Type*} {l : Filter X} {L g : X → ℂ} {c : ℂ}
    (hL : Tendsto L l (𝓝 c)) (hEq : ∀ᶠ x in l, Complex.exp (L x) = g x) :
    L =ᶠ[l] fun x => c + Complex.log (g x / Complex.exp c) := by
  have hstrip : ∀ᶠ x in l, |(L x - c).im| < Real.pi :=
    (((continuous_abs.comp Complex.continuous_im).comp (continuous_sub_right c)).tendsto c).comp hL
      |>.eventually (Iio_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [hstrip, hEq] with x hx hgx
  rw [← hgx, ← Complex.exp_sub,
    Complex.log_exp (by linarith [(abs_lt.mp hx).1]) (abs_lt.mp hx).2.le]
  ring

/-- **Uniqueness of continuous branches of the logarithm.** On a preconnected set `s`, two
continuous maps whose compositions with `Complex.exp` agree on `s` and that agree at one point of
`s` agree throughout `s`. -/
theorem _root_.ContinuousOn.eqOn_of_eqOn_exp_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {L₁ L₂ : X → ℂ} (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) (hs : IsPreconnected s)
    (heq : EqOn (Complex.exp ∘ L₁) (Complex.exp ∘ L₂) s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hx₀_eq : L₁ x₀ = L₂ x₀) : EqOn L₁ L₂ s :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hL₁ hL₂ (fun _ hx ↦ Subtype.ext (heq hx))
    hx₀ hx₀_eq

end TauCeti

/-- **A continuous logarithm of a `C^n` map is `C^n`.** Near each point `x`, `w` is the constant
`w x` plus the principal logarithm of `f / exp (w x)`, and that quotient is near `1`. -/
theorem ContDiff.of_continuous_of_exp_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f w : E → ℂ} (hf : ContDiff ℝ n f) (hw : Continuous w)
    (hexp : ∀ x, Complex.exp (w x) = f x) : ContDiff ℝ n w := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  have hx1 : f x / Complex.exp (w x) = 1 := by rw [← hexp, div_self (Complex.exp_ne_zero _)]
  have hlog : ContDiffAt ℝ n (fun z ↦ w x + Complex.log z) (f x / Complex.exp (w x)) := by
    rw [hx1]
    exact contDiffAt_const.add (ContDiffAt.restrict_scalars ℝ (contDiffAt_log one_mem_slitPlane))
  have hdiv : ContDiffAt ℝ n (fun y ↦ f y / Complex.exp (w x)) x :=
    (hf.div_const _).contDiffAt
  exact (hlog.comp (f := fun y ↦ f y / Complex.exp (w x)) x hdiv).congr_of_eventuallyEq
    (TauCeti.eventuallyEq_add_log_div_exp (hw.tendsto x) (Eventually.of_forall hexp))

namespace TauCeti

/-- **Smooth logarithms of maps of the plane equal to `1` outside a disc.** A nowhere-vanishing
`C^n` map `f : ℂ → ℂ` with `f z = 1` for `r < ‖z‖` has a `C^n` logarithm `L`, `exp ∘ L = f`, with
`L z = 0` for `r < ‖z‖`. -/
theorem exists_contDiff_exp_eq_of_eq_one {n : WithTop ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ n f)
    (h0 : ∀ z, f z ≠ 0) {r : ℝ} (h1 : ∀ z, r < ‖z‖ → f z = 1) :
    ∃ L : ℂ → ℂ, ContDiff ℝ n L ∧ (∀ z, Complex.exp (L z) = f z) ∧ ∀ z, r < ‖z‖ → L z = 0 := by
  -- A point outside the disc, where `f = 1`.
  set x₀ : ℂ := ((|r| + 1 : ℝ) : ℂ)
  have hx₀ : r < ‖x₀‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self r]
  obtain ⟨w, ⟨hw0, hwexp⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩
      (Complex.exp_log (h0 x₀)) fun x ↦ h0 x
  have hexp (z : ℂ) : Complex.exp (w z) = f z := congrFun hwexp z
  refine ⟨w, hf.of_continuous_of_exp_eq' w.continuous hexp, hexp, fun z hz ↦ ?_⟩
  -- Outside the disc `w` and `0` are continuous logarithms of `1` agreeing at `x₀`.
  have hconn : IsPreconnected (closedBall (0 : ℂ) r)ᶜ :=
    isPreconnected_compl_closedBall (by rw [Complex.rank_real_complex]; norm_num) 0 r
  have hmem {y : ℂ} (hy : r < ‖y‖) : y ∈ (closedBall (0 : ℂ) r)ᶜ := by
    simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using hy
  refine ContinuousOn.eqOn_of_eqOn_exp_comp (L₂ := fun _ ↦ 0) w.continuous.continuousOn
    continuousOn_const hconn (fun y hy ↦ ?_) (hmem hx₀) ?_ (hmem hz)
  · have hy' : r < ‖y‖ := by simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using hy
    simp [hexp, h1 y hy']
  · simp [hw0, h1 x₀ hx₀]

end TauCeti
