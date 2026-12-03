/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Dynamics.Flow.Planar.Isotopy
public import ForMathlib.Analysis.Complex.ContinuousLog.SmoothLift

/-!
# Smale's theorem for compactly supported diffeomorphisms of the plane

A smooth diffeomorphism `φ` of `ℂ` which is the identity outside a disc is smoothly isotopic to
the identity through diffeomorphisms which are the identity outside a fixed disc
(`TauCeti.exists_smooth_isotopy_of_compactSupport`).

Push the constant field `1` forward by `φ`: `Y = φ_* ∂_x`, `Y w = Dφ (φ⁻¹ w) 1`. It is smooth,
nowhere zero, equal to `1` outside the disc, and `φ` carries the horizontal lines, the orbits of
`1`, to the orbits of `Y`. Take a smooth logarithm `L` of `Y` vanishing outside the disc
(`TauCeti.exists_contDiff_exp_eq_of_eq_one`) and interpolate, `X p = exp (κ p * L)` with `κ p = p`
on `[0, 1]` and `κ` compactly supported. This is a planar field family
(`TauCeti.IsPlaneField`) with `X 0 = 1` and `X 1 = Y`, so its straightening map at `p = 0` is the
identity and the one at `p = 1` is `φ`. `TauCeti.IsPlaneField.exists_isotopy` turns the family of
straightening maps into a compactly supported isotopy.

## Main results

* `TauCeti.exists_smooth_isotopy_of_compactSupport`: **Smale's theorem** for the plane, with
  jointly smooth inverses, collared ends and a fixed compact support.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

open Set Function Filter Metric Complex
open scoped NNReal ContDiff Topology

namespace TauCeti

/-- **Smale's theorem for the plane.** Let `φ` be a smooth map of `ℂ` with a smooth left inverse
`ψ`, which is the identity outside the disc of radius `R₀` (so `φ` is a diffeomorphism). Then
there is a jointly smooth family `Φ σ`, `σ ∈ ℝ`, of diffeomorphisms with jointly smooth inverses
`Φ' σ`, equal to the identity for `σ ≤ 0`, to `φ` for `σ ≥ 1`, and to the identity outside a
fixed disc. -/
theorem exists_smooth_isotopy_of_compactSupport {φ ψ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψφ : ∀ z, ψ (φ z) = z) {R₀ : ℝ}
    (hsupp : ∀ z, R₀ < ‖z‖ → φ z = z) :
    ∃ Φ Φ' : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry Φ) ∧ ContDiff ℝ ∞ (uncurry Φ') ∧
      (∀ σ w, Φ σ (Φ' σ w) = w) ∧ (∀ σ w, Φ' σ (Φ σ w) = w) ∧
      (∀ σ ≤ 0, ∀ w, Φ σ w = w) ∧ (∀ σ, 1 ≤ σ → ∀ w, Φ σ w = φ w) ∧
      ∃ R', ∀ σ w, R' < ‖w‖ → Φ σ w = w := by
  -- The pushed-forward field `Y = φ_* ∂_x`.
  set Y : ℂ → ℂ := fun w ↦ fderiv ℝ φ (ψ w) 1 with hYdef
  have hφd (z : ℂ) : HasFDerivAt φ (fderiv ℝ φ z) z :=
    ((hφ.differentiable (by simp)) z).hasFDerivAt
  have hψd (z : ℂ) : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    ((hψ.differentiable (by simp)) z).hasFDerivAt
  have hYs : ContDiff ℝ ∞ Y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).comp hψ).clm_apply contDiff_const
  have hY0 (w : ℂ) : Y w ≠ 0 := by
    intro h0
    have hc := (hψd (φ (ψ w))).comp (ψ w) (hφd (ψ w))
    have hid : ψ ∘ φ = id := funext hψφ
    rw [hid] at hc
    have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) (hc.unique (hasFDerivAt_id (ψ w)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [show fderiv ℝ φ (ψ w) 1 = 0 from h0, map_zero] at this
    exact zero_ne_one this
  have hψout (z : ℂ) (hz : R₀ < ‖z‖) : ψ z = z := by
    conv_lhs => rw [← hsupp z hz]
    exact hψφ z
  have hY1 (w : ℂ) (hw : R₀ < ‖w‖) : Y w = 1 := by
    have hev : φ =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
        fun z (hz : R₀ < ‖z‖) ↦ hsupp z hz
    simp only [Y, hψout w hw, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  -- `φ` carries the horizontal lines to the orbits of `Y`.
  have hφY (z : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ φ (z + t)) (Y (φ (z + t))) t := by
    have hl : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_add z
    have := (hφd (z + t)).comp_hasDerivAt t hl
    rw [show Y (φ (z + t)) = fderiv ℝ φ (z + t) 1 by simp [Y, hψφ]]
    exact this
  -- A smooth logarithm of `Y` and the interpolating family `X p = exp (κ p * L)`.
  obtain ⟨L, hLs, hLexp, hL0⟩ := exists_contDiff_exp_eq_of_eq_one hYs hY0 hY1
  set κ : ℝ → ℝ := fun p ↦ p * Real.smoothTransition (p + 1) * Real.smoothTransition (2 - p)
    with hκdef
  have hκs : ContDiff ℝ ∞ κ :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hκ (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : κ p = p := by
    simp only [κ, Real.smoothTransition.one_of_one_le (by linarith [hp.1] : (1 : ℝ) ≤ p + 1),
      Real.smoothTransition.one_of_one_le (by linarith [hp.2] : (1 : ℝ) ≤ 2 - p), mul_one]
  have hκ0 (p : ℝ) (hp : p ∉ Icc (-1 : ℝ) 2) : κ p = 0 := by
    rcases lt_or_ge p (-1) with hp' | hp'
    · simp [κ, Real.smoothTransition.zero_of_nonpos (by linarith : p + 1 ≤ 0)]
    · have : 2 < p := lt_of_not_ge fun h' ↦ hp ⟨hp', h'⟩
      simp [κ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - p ≤ 0)]
  set X : ℝ → ℂ → ℂ := fun p z ↦ exp ((κ p : ℂ) * L z) with hXdef
  have hX : IsPlaneField X R₀ := by
    refine ⟨?_, fun p z ↦ exp_ne_zero _, fun p z hz ↦ by simp [X, hL0 z hz], ?_⟩
    · exact ((ofRealCLM.contDiff.comp (hκs.comp contDiff_fst)).mul (hLs.comp contDiff_snd)).cexp
    · refine HasCompactSupport.intro
        ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod (isCompact_closedBall (0 : ℂ) R₀))
        fun q hq ↦ ?_
      rw [mem_prod, not_and_or] at hq
      rcases hq with hq | hq
      · simp [X, hκ0 q.1 hq]
      · have : R₀ < ‖q.2‖ := by simpa using hq
        simp [X, hL0 q.2 this]
  have hX0 (z : ℂ) : X 0 z = 1 := by simp [X, hκ 0 ⟨le_rfl, zero_le_one⟩]
  have hX1 (z : ℂ) : X 1 z = Y z := by simp [X, hκ 1 ⟨zero_le_one, le_rfl⟩, hLexp]
  -- The straightening map at `p = 0` is the identity and the one at `p = 1` is `φ`.
  set R := R₀ + 1
  have hR : R₀ < R := by linarith
  have h0 (w : ℂ) : hX.strt R 0 w = w := by
    rw [hX.strt_apply, hX.fl_apply, flowOfLipschitz_apply_eq_add_smul _ (c := 1)
      fun τ _ ↦ hX0 _]
    apply Complex.ext <;> simp
  have hfl1 (z : ℂ) (t : ℝ) : hX.fl 1 t (φ z) = φ (z + t) := by
    have := eq_flowOfLipschitz (hX.lipschitzWith 1) (γ := fun t : ℝ ↦ φ (z + t))
      (fun t ↦ by rw [hX1]; exact hφY z t) t
    simpa [hX.fl_apply] using this.symm
  have h1 (w : ℂ) : hX.strt R 1 w = φ w := by
    set a : ℂ := ((-R : ℝ) : ℂ) + w.im * I
    have ha : φ a = a := by
      refine hsupp a (lt_of_lt_of_le (lt_of_lt_of_le hR (le_abs_self R)) ?_)
      have := Complex.abs_re_le_norm a
      simpa [a] using this
    rw [hX.strt_apply, show ((-R : ℝ) : ℂ) + (w.im : ℂ) * I = φ a from ha.symm, hfl1]
    congr 1
    apply Complex.ext <;> simp [a]
  obtain ⟨Φ, Φ', hΦ, hΦ', hΦΦ', hΦ'Φ, hΦ0, hΦ1, R', hR'⟩ :=
    hX.exists_isotopy hR h0 (R₁ := R₀) fun w hw ↦ by rw [h1, hsupp w hw]
  exact ⟨Φ, Φ', hΦ, hΦ', hΦΦ', hΦ'Φ, hΦ0, fun σ hσ w ↦ by rw [hΦ1 σ hσ, h1], R', hR'⟩

end TauCeti
