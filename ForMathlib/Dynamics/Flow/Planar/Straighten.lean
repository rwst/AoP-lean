/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Dynamics.Flow.Planar.Escape
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening families of planar fields which are constant near infinity

A *planar field family* (`TauCeti.IsPlaneField`) is a jointly smooth family `X p` of nowhere
vanishing vector fields on `ℂ`, all equal to `1` outside the disc of radius `R₀`, with
`X - 1` compactly supported in `(p, z)`. Its flows `TauCeti.IsPlaneField.fl` are jointly smooth in
the parameter, the time and the point.

For `R > R₀`, the *straightening map* `Ψ p (x + i y) = fl p (x + R) (-R + i y)` sends the
horizontal lines, the orbits of the constant field `1`, to the orbits of `X p`, starting from the
vertical line `Re = -R` where `X p = 1`. It is the identity left of that line and on horizontal
lines missing the disc. It is injective because backward orbits from the line `Re = -R` are
horizontal, surjective because every backward orbit escapes to the left
(`TauCeti.exists_re_flowOfLipschitz_le`), and its derivative at `w` is the derivative of the
time-`(Re w + R)` map, hence injective. So the straightening maps are diffeomorphisms with jointly
smooth inverses.

## Main results

* `TauCeti.IsPlaneField.contDiff_fl`: joint smoothness of the flows.
* `TauCeti.IsPlaneField.strt_bijective`, `TauCeti.IsPlaneField.injective_fderiv_strt`: the
  straightening maps are bijective local diffeomorphisms.
* `TauCeti.IsPlaneField.exists_forall_lt_re_fl`: a uniform exit time to the right of the disc.
-/

public section

open Set Function Filter Metric Complex
open scoped NNReal ContDiff Topology

namespace TauCeti

/-- A jointly smooth family of nowhere vanishing vector fields `X p` on `ℂ`, all equal to `1`
outside the closed disc of radius `R₀`, with `X - 1` compactly supported in `(p, z)`. -/
structure IsPlaneField (X : ℝ → ℂ → ℂ) (R₀ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry X)
  ne_zero : ∀ p z, X p z ≠ 0
  eq_one : ∀ p z, R₀ < ‖z‖ → X p z = 1
  hasCompactSupport : HasCompactSupport fun q : ℝ × ℂ ↦ X q.1 q.2 - 1

namespace IsPlaneField

variable {X : ℝ → ℂ → ℂ} {R₀ : ℝ} (h : IsPlaneField X R₀)

include h in
/-- The suspended field `(p, z) ↦ (0, X p z)` is globally Lipschitz. -/
theorem exists_lipschitzWith : ∃ K, LipschitzWith K fun q : ℝ × ℂ ↦ ((0 : ℝ), X q.1 q.2) := by
  have hW : HasCompactSupport fun q : ℝ × ℂ ↦ ((0 : ℝ), X q.1 q.2 - 1) := by
    refine h.hasCompactSupport.mono fun q hq ↦ ?_
    simp only [mem_support, ne_eq, Prod.mk_eq_zero, true_and] at hq ⊢
    exact hq
  have hWs : ContDiff ℝ 1 fun q : ℝ × ℂ ↦ ((0 : ℝ), X q.1 q.2 - 1) :=
    contDiff_const.prodMk ((h.contDiff.sub (contDiff_const (c := (1 : ℂ)))).of_le (by simp))
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hW hWs one_ne_zero
  have hC' := hC.add (LipschitzWith.const ((0 : ℝ), (1 : ℂ)))
  refine ⟨C + 0, ?_⟩
  convert hC' using 1
  funext q
  simp

/-- A Lipschitz constant of the suspended field. -/
noncomputable def K : ℝ≥0 := h.exists_lipschitzWith.choose

theorem lipschitzWith_suspend :
    LipschitzWith h.K fun q : ℝ × ℂ ↦ ((0 : ℝ), X q.1 q.2) :=
  h.exists_lipschitzWith.choose_spec

theorem lipschitzWith (p : ℝ) : LipschitzWith h.K (X p) := by
  have := LipschitzWith.prod_snd.comp (h.lipschitzWith_suspend.comp (LipschitzWith.prodMk_left p))
  rw [one_mul, mul_one] at this
  exact this

/-- The flow of `X p`. -/
noncomputable def fl (p t : ℝ) (z : ℂ) : ℂ := flowOfLipschitz (X p) (h.lipschitzWith p) t z

theorem fl_apply (p t : ℝ) (z : ℂ) :
    h.fl p t z = flowOfLipschitz (X p) (h.lipschitzWith p) t z := (rfl)

theorem fl_add (p s t : ℝ) (z : ℂ) : h.fl p (s + t) z = h.fl p s (h.fl p t z) :=
  Flow.map_add _ _ _ _

@[simp]
theorem fl_zero (p : ℝ) (z : ℂ) : h.fl p 0 z = z := Flow.map_zero_apply _ _

theorem fl_neg_fl (p t : ℝ) (z : ℂ) : h.fl p (-t) (h.fl p t z) = z := by
  rw [← fl_add, neg_add_cancel, fl_zero]

theorem hasDerivAt_fl (p t : ℝ) (z : ℂ) :
    HasDerivAt (fun t ↦ h.fl p t z) (X p (h.fl p t z)) t :=
  hasDerivAt_flowOfLipschitz _ z t

include h in
theorem contDiff_X (p : ℝ) : ContDiff ℝ ∞ (X p) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- **Joint smoothness of the flows** in the parameter, the time and the point. -/
theorem contDiff_fl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ ↦ h.fl q.1 q.2.1 q.2.2 := by
  set V : ℝ × ℂ → ℝ × ℂ := fun q ↦ ((0 : ℝ), X q.1 q.2)
  have hVs : ContDiff ℝ ∞ V := contDiff_const.prodMk h.contDiff
  have heq (p t : ℝ) (z : ℂ) :
      h.fl p t z = (flowOfLipschitz V h.lipschitzWith_suspend t (p, z)).2 := by
    have := eq_flowOfLipschitz h.lipschitzWith_suspend (γ := fun t ↦ (p, h.fl p t z))
      (fun t ↦ (hasDerivAt_const t p).prodMk (h.hasDerivAt_fl p t z)) t
    simpa using congrArg Prod.snd this
  simp_rw [heq]
  refine contDiff_infty.2 fun n ↦ ?_
  have := (contDiff_flowOfLipschitz n V h.lipschitzWith_suspend (hVs.of_le (by simp))).comp
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  exact (contDiff_snd.comp this).of_le (by exact_mod_cast Nat.le_succ n)

theorem contDiff_fl_apply (p t : ℝ) : ContDiff ℝ ∞ (h.fl p t) :=
  h.contDiff_fl.comp (f := fun z : ℂ ↦ (p, t, z))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-! ### Horizontal motion away from the disc -/

theorem fl_eq_add_of_re_lt {p : ℝ} {z : ℂ} (hz : z.re < -R₀) {t : ℝ} (ht : t ≤ 0) :
    h.fl p t z = z + t :=
  flowOfLipschitz_eq_add_of_re_lt _ (h.eq_one p) hz ht

theorem fl_eq_add_of_lt_re {p : ℝ} {z : ℂ} (hz : R₀ < z.re) {t : ℝ} (ht : 0 ≤ t) :
    h.fl p t z = z + t :=
  flowOfLipschitz_eq_add_of_lt_re _ (h.eq_one p) hz ht

theorem fl_eq_add_of_lt_abs_im {p : ℝ} {z : ℂ} (hz : R₀ < |z.im|) (t : ℝ) :
    h.fl p t z = z + t :=
  flowOfLipschitz_eq_add_of_lt_abs_im _ (h.eq_one p) hz t

/-- Once right of the disc, an orbit stays right of it. -/
theorem lt_re_fl_of_le {p t t' : ℝ} {z : ℂ} (hz : R₀ < (h.fl p t z).re) (htt' : t ≤ t') :
    R₀ < (h.fl p t' z).re := by
  have : t' = (t' - t) + t := by ring
  rw [this, fl_add, h.fl_eq_add_of_lt_re hz (by linarith)]
  simp only [add_re, ofReal_re]
  linarith

/-! ### The time-space derivative of the flow -/

/-- The derivative of `(t, z) ↦ fl p t z` at `(t, z)` is `(dt, dz) ↦ D (dt • X p z + dz)`, with
`D` the derivative of the time-`t` map at `z`. -/
theorem fderiv_fl_apply (p t : ℝ) (z : ℂ) (dt : ℝ) (dz : ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ ↦ h.fl p q.1 q.2) (t, z) (dt, dz) =
      fderiv ℝ (h.fl p t) z (dt • X p z + dz) := by
  set G : ℝ × ℂ → ℂ := fun q ↦ h.fl p q.1 q.2
  have hG : ContDiff ℝ ∞ G :=
    h.contDiff_fl.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hGd (q : ℝ × ℂ) : HasFDerivAt G (fderiv ℝ G q) q :=
    ((hG.differentiable (by simp)) q).hasFDerivAt
  have hfd (w : ℂ) : HasFDerivAt (h.fl p t) (fderiv ℝ (h.fl p t) w) w :=
    (((h.contDiff_fl_apply p t).differentiable (by simp)) w).hasFDerivAt
  -- At time zero the derivative is `(dt, dz) ↦ dt • X p z + dz`.
  have h10 : fderiv ℝ G (0, z) (1, 0) = X p z := by
    have h1 := (hGd (0, z)).comp_hasDerivAt_of_eq (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) z)) rfl
    have h2 := h.hasDerivAt_fl p 0 z
    rw [fl_zero] at h2
    exact h1.unique h2
  have h01 (dz : ℂ) : fderiv ℝ G (0, z) (0, dz) = dz := by
    have h1 := (hGd (0, z)).comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
    have h2 : HasFDerivAt (G ∘ fun w ↦ ((0 : ℝ), w)) (ContinuousLinearMap.id ℝ ℂ) z := by
      have : (G ∘ fun w ↦ ((0 : ℝ), w)) = id := funext fun w ↦ by simp [G]
      rw [this]
      exact hasFDerivAt_id z
    have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L dz) (h1.unique h2)
    simpa using this
  have h0 (dt : ℝ) (dz : ℂ) : fderiv ℝ G (0, z) (dt, dz) = dt • X p z + dz := by
    have : ((dt, dz) : ℝ × ℂ) = dt • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), dz) := by simp
    rw [this, map_add, map_smul, h10, h01]
  -- At time `t`, compose with the time-`t` map.
  have hshift : (fun q : ℝ × ℂ ↦ G (q + (t, 0))) = h.fl p t ∘ G := by
    funext q
    obtain ⟨s, z'⟩ := q
    show h.fl p (s + t) (z' + 0) = h.fl p t (h.fl p s z')
    rw [add_zero, add_comm, fl_add]
  have hcomp : fderiv ℝ G (t, z) = (fderiv ℝ (h.fl p t) z).comp (fderiv ℝ G (0, z)) := by
    have e1 := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := ((0 : ℝ), z)) ((t, 0) : ℝ × ℂ)
    rw [show ((0 : ℝ), z) + ((t, 0) : ℝ × ℂ) = (t, z) by simp] at e1
    rw [← e1, hshift]
    have := (hfd (G (0, z))).comp ((0 : ℝ), z) (hGd (0, z))
    simp only [G, fl_zero] at this
    exact this.fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, h0]

/-- The time-`t` maps have injective derivative. -/
theorem injective_fderiv_fl (p t : ℝ) (z : ℂ) : Injective (fderiv ℝ (h.fl p t) z) := by
  have hd (s : ℝ) (w : ℂ) : HasFDerivAt (h.fl p s) (fderiv ℝ (h.fl p s) w) w :=
    (((h.contDiff_fl_apply p s).differentiable (by simp)) w).hasFDerivAt
  have hc := (hd (-t) (h.fl p t z)).comp z (hd t z)
  have hid : (h.fl p (-t) ∘ h.fl p t) = id := funext fun w ↦ h.fl_neg_fl p t w
  rw [hid] at hc
  have := hc.unique (hasFDerivAt_id z)
  intro a b hab
  have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L a) this
  have h' := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L b) (hc.unique (hasFDerivAt_id z))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [← this, ← h', hab]

/-! ### The straightening maps -/

/-- The straightening map: `Ψ p (x + i y) = fl p (x + R) (-R + i y)`. -/
noncomputable def strt (R p : ℝ) (w : ℂ) : ℂ := h.fl p (w.re + R) ((-R : ℝ) + w.im * I)

theorem strt_apply (R p : ℝ) (w : ℂ) :
    h.strt R p w = h.fl p (w.re + R) ((-R : ℝ) + w.im * I) := (rfl)

theorem contDiff_strt (R : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ h.strt R q.1 q.2 :=
  h.contDiff_fl.comp (contDiff_fst.prodMk
    (((reCLM.contDiff.comp contDiff_snd).add contDiff_const).prodMk
      (contDiff_const.add ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const))))

variable {R : ℝ}

theorem strt_of_re_le (hR : R₀ < R) {p : ℝ} {w : ℂ} (hw : w.re ≤ -R) : h.strt R p w = w := by
  rw [strt, h.fl_eq_add_of_re_lt (by simp; linarith) (by linarith)]
  apply Complex.ext <;> simp

theorem strt_of_lt_abs_im {p : ℝ} {w : ℂ} (hw : R₀ < |w.im|) : h.strt R p w = w := by
  rw [strt, h.fl_eq_add_of_lt_abs_im (by simpa using hw)]
  apply Complex.ext <;> simp

theorem strt_injective (hR : R₀ < R) (p : ℝ) : Injective (h.strt R p) := by
  intro w w' hww'
  wlog hle : w.re ≤ w'.re generalizing w w'
  · exact (this hww'.symm (le_of_not_ge hle)).symm
  -- Flow back by `w'.re + R`: the start of the orbit of `w` lies on the line `Re = -R`.
  have heq := congrArg (h.fl p (-(w'.re + R))) hww'
  simp only [strt] at heq
  rw [h.fl_neg_fl, ← fl_add, h.fl_eq_add_of_re_lt (by simp; linarith) (by linarith)] at heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp at hre him
  apply Complex.ext <;> linarith

theorem strt_surjective (hR : R₀ < R) (p : ℝ) : Surjective (h.strt R p) := by
  intro w
  obtain ⟨t, ht, hb⟩ := exists_re_flowOfLipschitz_le (h.lipschitzWith p)
    ((h.contDiff_X p).of_le (by simp)) (h.ne_zero p) (h.eq_one p) w (-R)
  set b := h.fl p t w
  have hb' : b.re ≤ -R := hb
  set s := -R - b.re
  have hs : h.fl p s b = b + s := by
    refine flowOfLipschitz_eq_add_of_forall _ (h.eq_one p) fun τ hτ ↦ ?_
    rw [uIcc_of_le (by simp [s]; linarith)] at hτ
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    simp only [add_re, ofReal_re]
    exact lt_of_lt_of_le (by linarith [hτ.2]) (neg_le_abs _)
  refine ⟨⟨-t - s - R, b.im⟩, ?_⟩
  have ha : ((-R : ℝ) : ℂ) + (b.im : ℂ) * I = b + s := by
    apply Complex.ext <;> simp [s]
  simp only [strt, ha, ← hs, ← fl_add]
  have : -t - s - R + R + s = -t := by ring
  rw [this]
  exact h.fl_neg_fl p t w

theorem strt_bijective (hR : R₀ < R) (p : ℝ) : Bijective (h.strt R p) :=
  ⟨h.strt_injective hR p, h.strt_surjective hR p⟩

/-- The derivative of the straightening map at `w` is the derivative of the time-`(Re w + R)` map
at the start of the orbit. -/
theorem injective_fderiv_strt (hR : R₀ < R) (p : ℝ) (w : ℂ) :
    Injective (fderiv ℝ (h.strt R p) w) := by
  set a : ℂ := ((-R : ℝ) : ℂ) + (w.im : ℂ) * I
  have ha : X p a = 1 := by
    have hre : a.re = -R := by simp [a]
    refine h.eq_one p a (lt_of_lt_of_le (lt_of_lt_of_le hR (le_abs_self R)) ?_)
    rw [← abs_neg, ← hre]
    exact Complex.abs_re_le_norm a
  set G : ℝ × ℂ → ℂ := fun q ↦ h.fl p q.1 q.2
  set ι : ℂ → ℝ × ℂ := fun w ↦ (w.re + R, ((-R : ℝ) : ℂ) + (w.im : ℂ) * I)
  have hG : ContDiff ℝ ∞ G :=
    h.contDiff_fl.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hι : HasFDerivAt ι ((reCLM).prod ((ofRealCLM.comp imCLM).smulRight I)) w := by
    refine (reCLM.hasFDerivAt.add_const R).prodMk ?_
    have := ((ofRealCLM.comp imCLM).hasFDerivAt (x := w)).mul_const I
    convert this.const_add ((-R : ℝ) : ℂ) using 1
    all_goals first
      | (funext x; simp)
      | exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  have hstrt : h.strt R p = G ∘ ι := rfl
  have hD : fderiv ℝ (h.strt R p) w = (fderiv ℝ G (ι w)).comp
      ((reCLM).prod ((ofRealCLM.comp imCLM).smulRight I)) := by
    rw [hstrt]
    exact ((((hG.differentiable (by simp)) (ι w)).hasFDerivAt).comp w hι).fderiv
  have key (u : ℂ) : u.re • X p a + (ofRealCLM.comp imCLM).smulRight I u = u := by
    rw [ha, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, imCLM_apply,
      ofRealCLM_apply, real_smul, mul_one, smul_eq_mul, re_add_im]
  intro u v huv
  rw [hD] at huv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, reCLM_apply] at huv
  rw [show ι w = (w.re + R, a) from rfl, h.fderiv_fl_apply, h.fderiv_fl_apply, key, key] at huv
  exact h.injective_fderiv_fl p (w.re + R) a huv

/-! ### A uniform exit time -/

/-- **A uniform exit time.** There is a time after which the orbits of all `X p`, `p ∈ [0, 1]`,
started on the line `Re = -R`, are right of the disc. -/
theorem exists_forall_lt_re_fl (R : ℝ) :
    ∃ T, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ t ≥ T,
      R₀ < (h.fl p t (((-R : ℝ) : ℂ) + y * I)).re := by
  set a : ℝ → ℂ := fun y ↦ ((-R : ℝ) : ℂ) + y * I
  have hcont : Continuous fun q : ℝ × ℝ × ℝ ↦ (h.fl q.1 q.2.1 (a q.2.2)).re :=
    continuous_re.comp (h.contDiff_fl.continuous.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_const.add
        ((continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const)))))
  -- Over the compact set of parameters and heights meeting the disc, use a directed cover.
  set U : ℕ → Set (ℝ × ℝ) := fun n ↦ {q | R₀ < (h.fl q.1 n (a q.2)).re}
  have hUo (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (hcont.comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd)))
  have hmono : Monotone U := fun m n hmn q hq ↦
    h.lt_re_fl_of_le hq (by exact_mod_cast hmn)
  have hcover : Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀ ⊆ ⋃ n, U n := by
    rintro ⟨p, y⟩ -
    obtain ⟨t, ht, hle⟩ := exists_le_re_flowOfLipschitz (h.lipschitzWith p)
      ((h.contDiff_X p).of_le (by simp)) (h.ne_zero p) (h.eq_one p) (a y) (R₀ + 1)
    exact mem_iUnion.2 ⟨⌈t⌉₊, h.lt_re_fl_of_le (t := t) (by simp only [fl]; linarith)
      (Nat.le_ceil t)⟩
  obtain ⟨n, hn⟩ := (isCompact_Icc.prod isCompact_Icc).elim_directed_cover U hUo hcover
    hmono.directed_le
  refine ⟨max n (R + R₀ + 1), fun p hp y t ht ↦ ?_⟩
  rcases le_or_gt |y| R₀ with hy | hy
  · have hpy : R₀ < (h.fl p n (a y)).re := @hn (p, y) ⟨hp, abs_le.1 hy⟩
    exact h.lt_re_fl_of_le hpy (le_of_max_le_left ht)
  · rw [h.fl_eq_add_of_lt_abs_im (by simpa [a] using hy)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith [le_of_max_le_right ht]

end IsPlaneField

end TauCeti
