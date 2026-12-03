/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Dynamics.Flow.Planar.Straighten
public import ForMathlib.Analysis.Calculus.InverseFunctionTheorem.ParametricInverse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactly supported isotopies from straightening maps

Let `X` be a planar field family (`TauCeti.IsPlaneField`) whose straightening maps `Ψ p` are the
identity at `p = 0` and compactly supported at `p = 1`. Along the parameter path
`σ ↦ ρ σ`, `ρ = Real.smoothTransition`, the maps `Ψ (ρ σ)` join the identity to `Ψ 1`, but they
are not compactly supported: far to the right, `Ψ p (x + i y) = (x + c p y) + i η p y` for a
displacement `c p` and a diffeomorphism `η p` of `ℝ`. The correction

`Λ σ = V σ ∘ H σ`, `H σ (x + i y) = (x + β x * c y) + i y`,
`V σ (x + i y) = x + i (y + β x * (η y - y))`,

with `β` a slow smooth step from `0` to `1`, is the identity on the left and equals `Ψ (ρ σ)` far to
the right. Both factors are triangular, with fibre maps of positive derivative, so they have
jointly smooth inverses. The family `Φ σ = Ψ (ρ σ) ∘ (Λ σ)⁻¹` is then a compactly supported smooth
isotopy from the identity to `Ψ 1` with jointly smooth inverses.

## Main results

* `TauCeti.IsPlaneField.exists_isotopy`: the compactly supported isotopy.
-/

public section

open Set Function Filter Metric Complex
open scoped NNReal ContDiff Topology

namespace TauCeti

/-- The derivative of `Real.smoothTransition` is bounded. -/
theorem exists_abs_deriv_smoothTransition_le : ∃ B, ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro isCompact_Icc (K := Icc 0 1) fun x hx ↦ ?_
    rcases lt_or_ge x 0 with hx' | hx'
    · have hx := hx'
      have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    · have hx : 1 < x := lt_of_not_ge fun h' ↦ hx ⟨hx', h'⟩
      have : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 1 < y) ↦
          Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  exact ⟨B, fun x : ℝ ↦ by simpa using hB x⟩

namespace IsPlaneField

variable {X : ℝ → ℂ → ℂ} {R₀ : ℝ} (h : IsPlaneField X R₀) {R : ℝ}

theorem continuous_strt_mk (R : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ h.strt R q.1 ((q.2.1 : ℂ) + q.2.2 * I) :=
  (h.contDiff_strt R).continuous.comp (continuous_fst.prodMk
    ((continuous_ofReal.comp (continuous_fst.comp continuous_snd)).add
      ((continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const)))

/-- **The end form of the straightening maps.** Beyond a uniform exit time, the straightening maps
are translations along horizontal lines. -/
theorem strt_ofReal_add_eq {T₀ T : ℝ}
    (hT₀ : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∀ t ≥ T₀,
      R₀ < (h.fl p t (((-R : ℝ) : ℂ) + y * I)).re)
    (hT : T₀ ≤ T + R) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : T ≤ x) (y : ℝ) :
    h.strt R p (x + y * I) = h.strt R p (T + y * I) + ((x - T : ℝ) : ℂ) := by
  have hre (u : ℝ) : ((u : ℂ) + y * I).re = u := by simp
  have him (u : ℝ) : ((u : ℂ) + y * I).im = y := by simp
  simp only [strt_apply, hre, him]
  have : x + R = (x - T) + (T + R) := by ring
  rw [this, fl_add, h.fl_eq_add_of_lt_re (hT₀ p hp y _ hT) (by linarith)]

/-- The real parts of `Ψ p w`, `p ∈ [0, 1]`, are bounded above on every left half-plane. -/
theorem exists_re_strt_le (hR : R₀ < R) (A : ℝ) :
    ∃ N, ∀ p ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w.re ≤ A → (h.strt R p w).re ≤ N := by
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).bddAbove_image
    (f := fun q : ℝ × ℝ × ℝ ↦ (h.strt R q.1 ((q.2.1 : ℂ) + q.2.2 * I)).re)
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (-R) A ×ˢ Icc (-R₀) R₀)
    (continuous_re.comp (h.continuous_strt_mk R)).continuousOn
  refine ⟨max A N, fun p hp w hw ↦ ?_⟩
  by_cases h1 : w.re ≤ -R
  · rw [h.strt_of_re_le hR h1]
    exact le_max_of_le_left hw
  by_cases h2 : R₀ < |w.im|
  · rw [h.strt_of_lt_abs_im h2]
    exact le_max_of_le_left hw
  push Not at h1 h2
  have := hN ⟨(p, w.re, w.im), ⟨hp, ⟨h1.le, hw⟩, abs_le.1 h2⟩, rfl⟩
  simp only [re_add_im] at this
  exact le_max_of_le_right this

/-- The displacement of the straightening maps, `p ∈ [0, 1]`, along a vertical line is bounded. -/
theorem exists_abs_le_strt (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ p ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      |(h.strt R p (T + y * I)).re - T| ≤ M ∧ |(h.strt R p (T + y * I)).im - y| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ ↦ ((h.strt R q.1 (T + q.2 * I)).re - T,
      (h.strt R q.1 (T + q.2 * I)).im - q.2))
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀) (by
      have := h.continuous_strt_mk R
      refine Continuous.continuousOn ?_
      refine ((continuous_re.comp (this.comp (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd)))).sub continuous_const).prodMk
        ((continuous_im.comp (this.comp (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd)))).sub continuous_snd))
  refine ⟨max C 0, le_max_right _ _, fun p hp y ↦ ?_⟩
  rcases le_or_gt |y| R₀ with hy | hy
  · have := hC (p, y) ⟨hp, abs_le.1 hy⟩
    rw [Prod.norm_def, max_le_iff] at this
    exact ⟨this.1.trans (le_max_left _ _), this.2.trans (le_max_left _ _)⟩
  · rw [h.strt_of_lt_abs_im (by simpa using hy)]
    simp

/-- **A compactly supported isotopy from the straightening maps.** If the straightening map at
`p = 0` is the identity and the one at `p = 1` is the identity outside a disc, there is a jointly
smooth family `Φ σ` with jointly smooth inverses `Φ' σ`, equal to the identity for `σ ≤ 0`, to
`Ψ 1` for `σ ≥ 1`, and to the identity outside a fixed disc for all `σ`. -/
theorem exists_isotopy (hR : R₀ < R) (h0 : ∀ w, h.strt R 0 w = w) {R₁ : ℝ}
    (h1 : ∀ w, R₁ < ‖w‖ → h.strt R 1 w = w) :
    ∃ Φ Φ' : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry Φ) ∧ ContDiff ℝ ∞ (uncurry Φ') ∧
      (∀ σ w, Φ σ (Φ' σ w) = w) ∧ (∀ σ w, Φ' σ (Φ σ w) = w) ∧
      (∀ σ ≤ 0, ∀ w, Φ σ w = w) ∧ (∀ σ, 1 ≤ σ → ∀ w, Φ σ w = h.strt R 1 w) ∧
      ∃ R', ∀ σ w, R' < ‖w‖ → Φ σ w = w := by
  -- The parameter path and the straightening maps with their inverses.
  set ρ := Real.smoothTransition with hρdef
  have hρ01 (σ : ℝ) : ρ σ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  set Ψ := h.strt R with hΨdef
  have hΨs : ContDiff ℝ ∞ (uncurry Ψ) := h.contDiff_strt R
  obtain ⟨Ψi, hΨis, hΨiΨ, hΨΨi⟩ := exists_contDiff_parametric_inverse hΨs (by simp)
    (h.strt_bijective hR) (h.injective_fderiv_strt hR)
  -- A vertical line `Re = T` beyond which the straightening maps are horizontal translations.
  obtain ⟨T₀, hT₀⟩ := h.exists_forall_lt_re_fl R
  set T : ℝ := |T₀| + |R| + |R₀| + |R₁| + 1 with hTdef
  have hTR : T₀ ≤ T + R := by
    linarith [le_abs_self T₀, neg_abs_le R, abs_nonneg R₀, abs_nonneg R₁]
  have hTR₀ : R₀ < T := by linarith [le_abs_self R₀, abs_nonneg T₀, abs_nonneg R, abs_nonneg R₁]
  have hTmR : -R ≤ T := by linarith [neg_abs_le R, abs_nonneg T₀, abs_nonneg R₀, abs_nonneg R₁]
  have hTR₁ : R₁ < T := by linarith [le_abs_self R₁, abs_nonneg T₀, abs_nonneg R, abs_nonneg R₀]
  set c : ℝ → ℝ → ℝ := fun p y ↦ (Ψ p (T + y * I)).re - T with hcdef
  set η : ℝ → ℝ → ℝ := fun p y ↦ (Ψ p (T + y * I)).im with hηdef
  have hmk : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ Ψ q.1 ((T : ℂ) + q.2 * I) :=
    hΨs.comp (contDiff_fst.prodMk
      (contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hcs : ContDiff ℝ ∞ (uncurry c) := (reCLM.contDiff.comp hmk).sub contDiff_const
  have hηs : ContDiff ℝ ∞ (uncurry η) := imCLM.contDiff.comp hmk
  have hendc (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : T ≤ x) (y : ℝ) :
      Ψ p (x + y * I) = ((x + c p y : ℝ) : ℂ) + (η p y : ℂ) * I := by
    rw [hΨdef, h.strt_ofReal_add_eq hT₀ hTR hp hx y]
    apply Complex.ext <;> simp [c, η] <;> ring
  have hout (p y : ℝ) (hy : R₀ < |y|) : c p y = 0 ∧ η p y = y := by
    have : Ψ p ((T : ℂ) + y * I) = T + y * I := h.strt_of_lt_abs_im (by simpa using hy)
    simp [c, η, this]
  obtain ⟨M, hM0, hM⟩ := h.exists_abs_le_strt (R := R) T
  have hcM (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) : |c p y| ≤ M := (hM p hp y).1
  have hηM (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) : |η p y - y| ≤ M := (hM p hp y).2
  -- The end maps `η p` have smooth inverses, so their derivatives are positive.
  obtain ⟨N₀, hN₀⟩ := h.exists_re_strt_le hR T
  set X₀ : ℝ := |N₀| + T + M + 1 with hX₀def
  set ηi : ℝ → ℝ → ℝ := fun p y' ↦ (Ψi p (X₀ + y' * I)).im with hηidef
  have hηiη (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) : ηi p (η p y) = y := by
    have hx : T ≤ X₀ - c p y := by linarith [(abs_le.1 (hcM p hp y)).2, abs_nonneg N₀]
    have := hendc p hp (X₀ - c p y) hx y
    rw [sub_add_cancel] at this
    simp only [ηi]
    rw [← this, hΨiΨ]
    simp
  have hηpos (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) : 0 < deriv (η p) y := by
    have hηp : ContDiff ℝ ∞ (η p) := hηs.comp (contDiff_const.prodMk contDiff_id)
    have hηip : ContDiff ℝ ∞ (ηi p) := imCLM.contDiff.comp (hΨis.comp (contDiff_const.prodMk
      (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))))
    have hne (y : ℝ) : deriv (η p) y ≠ 0 := by
      have hcomp : HasDerivAt (ηi p ∘ η p) (deriv (ηi p) (η p y) * deriv (η p) y) y :=
        ((hηip.differentiable (by simp)) _).hasDerivAt.comp y
          ((hηp.differentiable (by simp)) y).hasDerivAt
      have hid : ηi p ∘ η p = id := funext (hηiη p hp)
      rw [hid] at hcomp
      have := hcomp.unique (hasDerivAt_id y)
      intro h0
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    have hdc : Continuous (deriv (η p)) := hηp.continuous_deriv (by simp)
    have h1 : deriv (η p) (|R₀| + 1) = 1 := by
      have : η p =ᶠ[𝓝 (|R₀| + 1)] id :=
        Filter.eventually_of_mem (Ioi_mem_nhds (show |R₀| < |R₀| + 1 by linarith))
          fun y (hy : |R₀| < y) ↦
            (hout p y (lt_of_le_of_lt (le_abs_self R₀) (hy.trans_le (le_abs_self y)))).2
      rw [this.deriv_eq, deriv_id]
    by_contra hle
    push Not at hle
    obtain ⟨y', hy'⟩ :=
      intermediate_value_univ y (|R₀| + 1) hdc ⟨hle, by rw [h1]; exact zero_le_one⟩
    exact hne y' hy'
  -- A slow smooth step `β` from `0` at `T` to `1` at `T + ℓ`.
  obtain ⟨B, hB⟩ := exists_abs_deriv_smoothTransition_le
  set ℓ : ℝ := |B| * M + 1 with hℓdef
  have hℓ : 0 < ℓ := by positivity
  set β : ℝ → ℝ := fun x ↦ ρ ((x - T) / ℓ) with hβdef
  have hβs : ContDiff ℝ ∞ β := hρs.comp ((contDiff_id.sub contDiff_const).div_const ℓ)
  have hβ01 (x : ℝ) : β x ∈ Icc (0 : ℝ) 1 := hρ01 _
  have hβ0 (x : ℝ) (hx : x ≤ T) : β x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le)
  have hβ1 (x : ℝ) (hx : T + ℓ ≤ x) : β x = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hℓ]; linarith)
  have hβd (x : ℝ) : HasDerivAt β (deriv ρ ((x - T) / ℓ) * (1 / ℓ)) x := by
    have hg : HasDerivAt (fun x : ℝ ↦ (x - T) / ℓ) (1 / ℓ) x :=
      ((hasDerivAt_id' x).sub_const T).div_const ℓ
    exact ((hρs.differentiable (by simp)) _).hasDerivAt.comp x hg
  have hβbd (x : ℝ) : |deriv ρ ((x - T) / ℓ) * (1 / ℓ)| * M < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ℓ)]
    have hB' := (hB ((x - T) / ℓ)).trans (le_abs_self B)
    calc |deriv ρ ((x - T) / ℓ)| * (1 / ℓ) * M ≤ |B| * (1 / ℓ) * M := by gcongr
      _ = |B| * M / ℓ := by ring
      _ < 1 := by rw [div_lt_one hℓ]; linarith
  -- The horizontal correction `H` and its inverse.
  set hf : ℝ × ℝ → ℝ → ℝ := fun q x ↦ x + β x * c (ρ q.1) q.2 with hfdef
  have hfs : ContDiff ℝ ∞ (uncurry hf) :=
    contDiff_snd.add ((hβs.comp contDiff_snd).mul (hcs.comp
      ((hρs.comp (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))))
  have hfpos (q : ℝ × ℝ) (x : ℝ) : 0 < deriv (hf q) x := by
    have hd : HasDerivAt (hf q) (1 + deriv ρ ((x - T) / ℓ) * (1 / ℓ) * c (ρ q.1) q.2) x :=
      (hasDerivAt_id' x).add ((hβd x).mul_const _)
    rw [hd.deriv]
    have hlt : |deriv ρ ((x - T) / ℓ) * (1 / ℓ) * c (ρ q.1) q.2| < 1 := by
      rw [abs_mul]
      calc _ ≤ |deriv ρ ((x - T) / ℓ) * (1 / ℓ)| * M := by gcongr; exact hcM _ (hρ01 _) _
        _ < 1 := hβbd x
    linarith [neg_abs_le (deriv ρ ((x - T) / ℓ) * (1 / ℓ) * c (ρ q.1) q.2)]
  have hfbij (q : ℝ × ℝ) : Bijective (hf q) := bijective_of_deriv_pos (hfpos q) (C := M)
    fun x ↦ by
      simp only [hf, add_sub_cancel_left, abs_mul]
      calc |β x| * |c (ρ q.1) q.2| ≤ 1 * M :=
            mul_le_mul (abs_le.2 ⟨by linarith [(hβ01 x).1], (hβ01 x).2⟩) (hcM _ (hρ01 _) _)
              (abs_nonneg _) zero_le_one
        _ = M := one_mul M
  obtain ⟨hi, hhis, hhif, hfhi⟩ := exists_contDiff_parametric_inverse hfs (by simp) hfbij
    fun q x ↦ injective_fderiv_of_deriv_ne_zero (hfpos q x).ne'
  -- The vertical correction `V` and its inverse.
  set vf : ℝ × ℝ → ℝ → ℝ := fun q y ↦ y + β q.2 * (η (ρ q.1) y - y) with hvfdef
  have hvfs : ContDiff ℝ ∞ (uncurry vf) :=
    contDiff_snd.add ((hβs.comp (contDiff_snd.comp contDiff_fst)).mul
      ((hηs.comp ((hρs.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)).sub
        contDiff_snd))
  have hvfpos (q : ℝ × ℝ) (y : ℝ) : 0 < deriv (vf q) y := by
    have hηd : HasDerivAt (η (ρ q.1)) (deriv (η (ρ q.1)) y) y :=
      ((hηs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
    have hd : HasDerivAt (vf q) (1 + β q.2 * (deriv (η (ρ q.1)) y - 1)) y :=
      (hasDerivAt_id' y).add ((hηd.sub (hasDerivAt_id' y)).const_mul (β q.2))
    rw [hd.deriv]
    have hp := hηpos (ρ q.1) (hρ01 _) y
    obtain ⟨hb0, hb1⟩ := hβ01 q.2
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [h1]
      linarith
    · nlinarith [mul_nonneg hb0 hp.le]
  have hvfbij (q : ℝ × ℝ) : Bijective (vf q) := bijective_of_deriv_pos (hvfpos q) (C := M)
    fun y ↦ by
      simp only [vf, add_sub_cancel_left, abs_mul]
      calc |β q.2| * |η (ρ q.1) y - y| ≤ 1 * M :=
            mul_le_mul (abs_le.2 ⟨by linarith [(hβ01 q.2).1], (hβ01 q.2).2⟩)
              (hηM _ (hρ01 _) _) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
  obtain ⟨vi, hvis, hvivf, hvfvi⟩ := exists_contDiff_parametric_inverse hvfs (by simp) hvfbij
    fun q y ↦ injective_fderiv_of_deriv_ne_zero (hvfpos q y).ne'
  -- The correction `Λ = V ∘ H` and its inverse.
  set Λ : ℝ → ℂ → ℂ := fun σ z ↦
    ((hf (σ, z.im) z.re : ℝ) : ℂ) + ((vf (σ, hf (σ, z.im) z.re) z.im : ℝ) : ℂ) * I with hΛdef
  set Λi : ℝ → ℂ → ℂ := fun σ w ↦
    ((hi (σ, vi (σ, w.re) w.im) w.re : ℝ) : ℂ) + ((vi (σ, w.re) w.im : ℝ) : ℂ) * I with hΛidef
  have hΛΛi (σ : ℝ) (w : ℂ) : Λ σ (Λi σ w) = w := by
    apply Complex.ext <;> simp [Λ, Λi, hfhi, hvfvi]
  have hΛiΛ (σ : ℝ) (z : ℂ) : Λi σ (Λ σ z) = z := by
    apply Complex.ext <;> simp [Λ, Λi, hvivf, hhif]
  have hΛfix (σ : ℝ) (w : ℂ)
      (hw : (c (ρ σ) w.im = 0 ∧ η (ρ σ) w.im = w.im) ∨ w.re ≤ T) : Λ σ w = w := by
    rcases hw with ⟨hc0, hη0⟩ | hw
    · apply Complex.ext <;> simp [Λ, hf, vf, hc0, hη0]
    · have h0 := hβ0 w.re hw
      apply Complex.ext <;> simp [Λ, hf, vf, h0]
  have hΛifix (σ : ℝ) (w : ℂ) (hw : Λ σ w = w) : Λi σ w = w := by
    conv_lhs => rw [← hw]
    exact hΛiΛ σ w
  -- Smoothness of the corrections.
  have hre2 : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ q.2.re := reCLM.contDiff.comp contDiff_snd
  have him2 : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ q.2.im := imCLM.contDiff.comp contDiff_snd
  have hΛs : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ Λ q.1 q.2 := by
    have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ hf (q.1, q.2.im) q.2.re :=
      hfs.comp ((contDiff_fst.prodMk him2).prodMk hre2)
    have hy : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ vf (q.1, hf (q.1, q.2.im) q.2.re) q.2.im :=
      hvfs.comp ((contDiff_fst.prodMk hx).prodMk him2)
    exact (ofRealCLM.contDiff.comp hx).add ((ofRealCLM.contDiff.comp hy).mul contDiff_const)
  have hΛis : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ Λi q.1 q.2 := by
    have hy : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ vi (q.1, q.2.re) q.2.im :=
      hvis.comp ((contDiff_fst.prodMk hre2).prodMk him2)
    have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ hi (q.1, vi (q.1, q.2.re) q.2.im) q.2.re :=
      hhis.comp ((contDiff_fst.prodMk hy).prodMk hre2)
    exact (ofRealCLM.contDiff.comp hx).add ((ofRealCLM.contDiff.comp hy).mul contDiff_const)
  -- The bound for the support on the right.
  obtain ⟨N₁, hN₁⟩ := h.exists_re_strt_le hR (T + ℓ + M)
  set N₂ : ℝ := |N₁| + 1 with hN₂def
  refine ⟨fun σ w ↦ Ψ (ρ σ) (Λi σ w), fun σ w ↦ Λ σ (Ψi (ρ σ) w),
    hΨs.comp ((hρs.comp contDiff_fst).prodMk hΛis),
    hΛs.comp (contDiff_fst.prodMk (hΨis.comp ((hρs.comp contDiff_fst).prodMk contDiff_snd))),
    fun σ w ↦ ?_, fun σ w ↦ ?_, fun σ hσ w ↦ ?_, fun σ hσ w ↦ ?_, ?_⟩
  · simp only [hΛiΛ, hΨΨi]
  · simp only [hΨiΨ, hΛΛi]
  · have hρ0 : ρ σ = 0 := Real.smoothTransition.zero_of_nonpos hσ
    have hfix : Λ σ w = w := hΛfix σ w (Or.inl (by
      simp only [c, η, hρ0, h0]
      simp))
    simp only [hΛifix σ w hfix, hρ0, h0]
  · have hρ1 : ρ σ = 1 := Real.smoothTransition.one_of_one_le hσ
    have hfix : Λ σ w = w := hΛfix σ w (Or.inl (by
      have : Ψ 1 ((T : ℂ) + w.im * I) = T + w.im * I := by
        refine h1 _ (lt_of_lt_of_le hTR₁ ?_)
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp [le_abs_self]
      simp only [c, η, hρ1, this]
      simp))
    simp only [hΛifix σ w hfix, hρ1]
  · refine ⟨R₀ + |R| + |N₂|, fun σ w hw ↦ ?_⟩
    set p := ρ σ
    have hp : p ∈ Icc (0 : ℝ) 1 := hρ01 σ
    suffices hΦ' : Λ σ (Ψi p w) = w by
      calc Ψ p (Λi σ w) = Ψ p (Λi σ (Λ σ (Ψi p w))) := by rw [hΦ']
        _ = w := by rw [hΛiΛ, hΨΨi]
    have hfixΨ (hΨw : Ψ p w = w) : Ψi p w = w := by
      conv_lhs => rw [← hΨw]
      exact hΨiΨ p w
    by_cases him : R₀ < |w.im|
    · rw [hfixΨ (h.strt_of_lt_abs_im him)]
      exact hΛfix σ w (Or.inl (hout p w.im him))
    by_cases hleft : w.re ≤ -R
    · rw [hfixΨ (h.strt_of_re_le hR hleft)]
      exact hΛfix σ w (Or.inr (by linarith))
    by_cases hright : N₂ ≤ w.re
    · set z := Ψi p w
      have hz : Ψ p z = w := hΨΨi p w
      have hzT : T + ℓ + M ≤ z.re := by
        by_contra hlt
        have : (Ψ p z).re ≤ N₁ := hN₁ p hp z (not_le.1 hlt).le
        rw [hz] at this
        linarith [le_abs_self N₁]
      have hcz := (abs_le.1 (hcM p hp z.im))
      have hx1 : β z.re = 1 := hβ1 _ (by linarith)
      have hx2 : β (z.re + c p z.im) = 1 := hβ1 _ (by linarith)
      have hΛz : Λ σ z = ((z.re + c p z.im : ℝ) : ℂ) + (η p z.im : ℂ) * I := by
        apply Complex.ext <;> simp [Λ, hf, vf, hx1, hx2, p]
      rw [hΛz, ← hz, ← hendc p hp z.re (by linarith) z.im, re_add_im]
    -- Otherwise `w` lies in a fixed box.
    exfalso
    push Not at him hleft hright
    have hre : |w.re| ≤ |R| + |N₂| := abs_le.2 ⟨by linarith [le_abs_self R, abs_nonneg N₂],
      by linarith [le_abs_self N₂, abs_nonneg R]⟩
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith

end IsPlaneField

end TauCeti
