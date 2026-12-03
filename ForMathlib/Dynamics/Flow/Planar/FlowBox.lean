/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Flow boxes

A *flow box* of a flow `ϕ` on `X` of size `ε × δ` is a continuous map `F : ℝ × ℝ → X` which
intertwines the flow with translation in the first coordinate, `F (t, v) = ϕ t (F (0, v))`, and is
injective and open on the box `(-ε, ε) × (-δ, δ)`. The segment `F ({0} × (-δ, δ))` is then a local
transversal of the flow, and an orbit meets it at most once in any time interval of length `ε`.

Near a point `q` where a globally Lipschitz `C¹` vector field `v` on `ℂ` does not vanish,
`F (t, s) = ϕ t (q + s • (I * v q))` is a flow box of the flow of `v`: its derivative at the
origin sends the standard basis to `v q` and `I * v q`, so the inverse function theorem applies.

## Main results

* `TauCeti.IsFlowBox`: the flow-box property.
* `TauCeti.IsFlowBox.reverse`: reversing time reflects a flow box in its first coordinate.
* `TauCeti.isFlowBox_flowOfLipschitz`: flow boxes of nonvanishing `C¹` Lipschitz fields on `ℂ`.
-/

public section

open Set Function Filter Metric Complex
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- `F` is a flow box of `ϕ` on the box `(-ε, ε) × (-δ, δ)`: it intertwines the flow with
translation in the first coordinate, and it is injective and open on the box. -/
structure IsFlowBox (ϕ : Flow ℝ X) (F : ℝ × ℝ → X) (ε δ : ℝ) : Prop where
  continuous : Continuous F
  apply_eq : ∀ t v, F (t, v) = ϕ t (F (0, v))
  injOn : InjOn F (Ioo (-ε) ε ×ˢ Ioo (-δ) δ)
  isOpen_image : ∀ U ⊆ Ioo (-ε) ε ×ˢ Ioo (-δ) δ, IsOpen U → IsOpen (F '' U)

namespace IsFlowBox

variable {ϕ : Flow ℝ X} {F : ℝ × ℝ → X} {ε δ : ℝ}

/-- Flowing for time `s` translates the first coordinate of a flow box by `s`. -/
theorem flow_apply (h : IsFlowBox ϕ F ε δ) (s t v : ℝ) : ϕ s (F (t, v)) = F (s + t, v) := by
  rw [h.apply_eq t, h.apply_eq (s + t), Flow.map_add]

/-- A point of the transversal is the image of the box point `(t, v)` under the flow at time
`-t`. -/
theorem apply_zero_eq (h : IsFlowBox ϕ F ε δ) (t v : ℝ) : F (0, v) = ϕ (-t) (F (t, v)) := by
  rw [h.flow_apply, neg_add_cancel]

/-- Reversing time reflects a flow box in its first coordinate. -/
theorem reverse (h : IsFlowBox ϕ F ε δ) : IsFlowBox ϕ.reverse (fun p ↦ F (-p.1, p.2)) ε δ := by
  set ρ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
  have hρ : MapsTo ρ (Ioo (-ε) ε ×ˢ Ioo (-δ) δ) (Ioo (-ε) ε ×ˢ Ioo (-δ) δ) := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact ⟨⟨by simp [ρ]; linarith [ht.2], by simp [ρ]; linarith [ht.1]⟩, hv⟩
  have hF : (fun p : ℝ × ℝ ↦ F (-p.1, p.2)) = F ∘ ρ := rfl
  refine ⟨h.continuous.comp (continuous_fst.neg.prodMk continuous_snd), fun t v ↦ ?_, ?_, ?_⟩
  · simpa [Flow.reverse_apply] using h.apply_eq (-t) v
  · rw [hF]
    exact h.injOn.comp ρ.injective.injOn hρ
  · intro U hU hUo
    rw [hF, image_comp]
    exact h.isOpen_image _ (image_subset_iff.2 fun p hp ↦ hρ (hU hp)) (ρ.isOpenMap U hUo)

end IsFlowBox

/-- **Flow boxes of planar flows.** Near a point `q` where a globally Lipschitz `C¹` vector field
`v` on `ℂ` does not vanish, `(t, s) ↦ ϕ t (q + s • (I * v q))` is a flow box of the flow `ϕ` of
`v` on a small square. -/
theorem isFlowBox_flowOfLipschitz {v : ℂ → ℂ} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv1 : ContDiff ℝ 1 v) {q : ℂ} (hq : v q ≠ 0) :
    ∃ r > 0, IsFlowBox (flowOfLipschitz v hv)
      (fun p ↦ flowOfLipschitz v hv p.1 (q + p.2 • (I * v q))) r r := by
  set ϕ := flowOfLipschitz v hv
  set w := v q
  set F : ℝ × ℝ → ℂ := fun p ↦ ϕ p.1 (q + p.2 • (I * w))
  have hF : ContDiff ℝ 1 F :=
    (contDiff_flowOfLipschitz 0 v hv (by simpa using hv1)).comp
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hF0 (s : ℝ) : F (0, s) = q + s • (I * w) := by simp [F]
  -- The derivative at the origin sends `(a, b)` to `(a + b I) w`.
  set L : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 w hq)).restrictScalars ℝ)
  have hD : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) :=
    (hF.differentiable one_ne_zero _).hasFDerivAt
  have h10 : fderiv ℝ F (0, 0) (1, 0) = w := by
    have h1 : HasDerivAt (fun t : ℝ ↦ F (t, 0)) (fderiv ℝ F (0, 0) (1, 0)) 0 :=
      hD.comp_hasDerivAt_of_eq (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
        rfl
    have h2 : HasDerivAt (fun t : ℝ ↦ F (t, 0)) w 0 := by
      simpa [F, ϕ, w] using hasDerivAt_flowOfLipschitz hv q 0
    exact h1.unique h2
  have h01 : fderiv ℝ F (0, 0) (0, 1) = I * w := by
    have h1 : HasDerivAt (fun s : ℝ ↦ F (0, s)) (fderiv ℝ F (0, 0) (0, 1)) 0 :=
      hD.comp_hasDerivAt_of_eq (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ)))
        rfl
    have h2 : HasDerivAt (fun s : ℝ ↦ F (0, s)) (I * w) 0 := by
      simp_rw [hF0]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (I * w)).const_add q
    exact h1.unique h2
  have hDL : fderiv ℝ F (0, 0) = (L : (ℝ × ℝ) →L[ℝ] ℂ) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    have hab : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hab, map_add, map_smul, map_smul, h10, h01]
    simp [L, ContinuousLinearEquiv.unitsEquivAut_apply, Complex.real_smul,
      Complex.equivRealProdCLM_symm_apply]
    ring
  have hstrict : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) :=
    hDL ▸ hF.contDiffAt.hasStrictFDerivAt hD one_ne_zero
  set e := hstrict.toOpenPartialHomeomorph F
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 e.open_source _ hstrict.mem_toOpenPartialHomeomorph_source
  have hbox : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ e.source := by
    refine Subset.trans (fun p hp ↦ ?_) hball
    rw [← ball_prod_same, Real.ball_eq_Ioo] at *
    simpa using hp
  have he : (e : ℝ × ℝ → ℂ) = F := rfl
  refine ⟨r, hr, hF.continuous, fun t s ↦ ?_, he ▸ e.injOn.mono hbox,
    fun U hU hUo ↦ he ▸ e.isOpen_image_of_subset_source hUo (hU.trans hbox)⟩
  simp [F]

end TauCeti
