/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Dynamics.Flow.Planar.BoundedOrbit

/-!
# Escape of orbits of planar fields which are constant near infinity

Let `v` be a globally Lipschitz vector field on `ℂ` with `v z = 1` for `‖z‖ > R₀`. Away from the
disc of radius `R₀` its orbits are horizontal lines run at unit speed: to the left of the disc in
backward time, to the right of it in forward time, and along horizontal lines missing the disc at
all times.

If `v` is moreover `C¹` and nowhere zero, every orbit reaches arbitrarily far to the right in
forward time and arbitrarily far to the left in backward time. Orbits are unbounded by Bendixson's
sack (`TauCeti.not_isBounded_image_Ici_flowOfLipschitz`), and the horizontal motion away from the
disc shows that a forward orbit staying left of a vertical line is bounded.

## Main results

* `TauCeti.flowOfLipschitz_eq_add_of_re_lt`, `TauCeti.flowOfLipschitz_eq_add_of_lt_re`,
  `TauCeti.flowOfLipschitz_eq_add_of_lt_abs_im`: horizontal motion away from the disc.
* `TauCeti.exists_le_re_flowOfLipschitz`, `TauCeti.exists_re_flowOfLipschitz_le`: escape to the
  right in forward time and to the left in backward time.
-/

public section

open Set Bornology Metric
open scoped NNReal

namespace TauCeti

variable {v : ℂ → ℂ} {K : ℝ≥0} (hv : LipschitzWith K v) {R₀ : ℝ}

include hv in
/-- Along a horizontal segment outside the disc of radius `R₀`, where the field is `1`, the flow
is translation. -/
theorem flowOfLipschitz_eq_add_of_forall (hR : ∀ z, R₀ < ‖z‖ → v z = 1) {z : ℂ} {t : ℝ}
    (ht : ∀ τ ∈ uIcc 0 t, R₀ < ‖z + τ‖) : flowOfLipschitz v hv t z = z + t := by
  have h := flowOfLipschitz_apply_eq_add_smul hv (x := z) (c := 1) (t := t)
    fun τ hτ ↦ by simpa using hR _ (ht τ hτ)
  simpa using h

include hv in
/-- Left of the disc, the backward flow is translation to the left. -/
theorem flowOfLipschitz_eq_add_of_re_lt (hR : ∀ z, R₀ < ‖z‖ → v z = 1) {z : ℂ}
    (hz : z.re < -R₀) {t : ℝ} (ht : t ≤ 0) : flowOfLipschitz v hv t z = z + t := by
  refine flowOfLipschitz_eq_add_of_forall hv hR fun τ hτ ↦ ?_
  rw [uIcc_of_ge ht] at hτ
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.ofReal_re]
  exact lt_of_lt_of_le (by linarith [hτ.2]) (neg_le_abs _)

include hv in
/-- Right of the disc, the forward flow is translation to the right. -/
theorem flowOfLipschitz_eq_add_of_lt_re (hR : ∀ z, R₀ < ‖z‖ → v z = 1) {z : ℂ}
    (hz : R₀ < z.re) {t : ℝ} (ht : 0 ≤ t) : flowOfLipschitz v hv t z = z + t := by
  refine flowOfLipschitz_eq_add_of_forall hv hR fun τ hτ ↦ ?_
  rw [uIcc_of_le ht] at hτ
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.ofReal_re]
  exact lt_of_lt_of_le (by linarith [hτ.1]) (le_abs_self _)

include hv in
/-- Horizontal lines missing the disc are orbits run at unit speed. -/
theorem flowOfLipschitz_eq_add_of_lt_abs_im (hR : ∀ z, R₀ < ‖z‖ → v z = 1) {z : ℂ}
    (hz : R₀ < |z.im|) (t : ℝ) : flowOfLipschitz v hv t z = z + t := by
  refine flowOfLipschitz_eq_add_of_forall hv hR fun τ _ ↦ ?_
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  simpa using hz

/-- Flowing back undoes flowing forward. -/
theorem flowOfLipschitz_neg_apply_apply (t : ℝ) (z : ℂ) :
    flowOfLipschitz v hv (-t) (flowOfLipschitz v hv t z) = z := by
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **Forward escape to the right.** For a nowhere vanishing globally Lipschitz `C¹` field on `ℂ`
equal to `1` outside a disc, every forward orbit reaches beyond any vertical line. -/
theorem exists_le_re_flowOfLipschitz (hv1 : ContDiff ℝ 1 v) (h0 : ∀ z, v z ≠ 0)
    (hR : ∀ z, R₀ < ‖z‖ → v z = 1) (z : ℂ) (M : ℝ) :
    ∃ t ≥ 0, M ≤ (flowOfLipschitz v hv t z).re := by
  by_contra hcon
  push Not at hcon
  refine not_isBounded_image_Ici_flowOfLipschitz hv hv1 h0 z
    ((isBounded_closedBall (x := (0 : ℂ))
      (r := |z.re| + |z.im| + |M| + 2 * |R₀|)).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  set q := flowOfLipschitz v hv t z
  have hqM : q.re < M := hcon t ht
  have ht0 : 0 ≤ t := ht
  have hback : flowOfLipschitz v hv (-t) q = z := flowOfLipschitz_neg_apply_apply hv t z
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
  have hR₀ := le_abs_self R₀
  have hM := le_abs_self M
  have hM' := neg_abs_le M
  rcases lt_or_ge R₀ |q.im| with him | him
  · -- On a horizontal line missing the disc.
    have hz : z = q + ((-t : ℝ) : ℂ) := by
      rw [← hback, flowOfLipschitz_eq_add_of_lt_abs_im hv hR him]
    have hre : z.re = q.re - t := by rw [hz]; simp [sub_eq_add_neg]
    have him' : z.im = q.im := by rw [hz]; simp
    have h1 : |q.re| ≤ |z.re| + |M| :=
      abs_le.2 ⟨by linarith [neg_abs_le z.re, abs_nonneg M], by linarith [abs_nonneg z.re]⟩
    rw [← him']
    linarith [abs_nonneg R₀]
  · rcases lt_or_ge q.re (-R₀) with hre | hre
    · -- Left of the disc: the orbit came from the left along a horizontal line.
      have hz : z = q + ((-t : ℝ) : ℂ) := by
        rw [← hback, flowOfLipschitz_eq_add_of_re_lt hv hR hre (by linarith)]
      have hzre : z.re = q.re - t := by rw [hz]; simp [sub_eq_add_neg]
      have hR0 : 0 ≤ R₀ := (abs_nonneg _).trans him
      have : |q.re| ≤ |z.re| :=
        abs_le.2 ⟨by linarith [neg_abs_le z.re], by linarith [abs_nonneg z.re]⟩
      linarith [abs_nonneg z.im, abs_nonneg M]
    · have : |q.re| ≤ |R₀| + |M| :=
        abs_le.2 ⟨by linarith [abs_nonneg R₀, abs_nonneg M], by linarith [abs_nonneg R₀]⟩
      linarith [abs_nonneg z.im, abs_nonneg z.re]

/-- **Backward escape to the left.** For a nowhere vanishing globally Lipschitz `C¹` field on `ℂ`
equal to `1` outside a disc, every backward orbit reaches beyond any vertical line. -/
theorem exists_re_flowOfLipschitz_le (hv1 : ContDiff ℝ 1 v) (h0 : ∀ z, v z ≠ 0)
    (hR : ∀ z, R₀ < ‖z‖ → v z = 1) (z : ℂ) (M : ℝ) :
    ∃ t ≤ 0, (flowOfLipschitz v hv t z).re ≤ M := by
  by_contra hcon
  push Not at hcon
  refine not_isBounded_image_Iic_flowOfLipschitz hv hv1 h0 z
    ((isBounded_closedBall (x := (0 : ℂ))
      (r := |z.re| + |z.im| + |M| + 2 * |R₀|)).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  set q := flowOfLipschitz v hv t z
  have hqM : M < q.re := hcon t ht
  have ht0 : t ≤ 0 := ht
  have hback : flowOfLipschitz v hv (-t) q = z := flowOfLipschitz_neg_apply_apply hv t z
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
  have hR₀ := le_abs_self R₀
  have hM := le_abs_self M
  have hM' := neg_abs_le M
  rcases lt_or_ge R₀ |q.im| with him | him
  · -- On a horizontal line missing the disc.
    have hz : z = q + ((-t : ℝ) : ℂ) := by
      rw [← hback, flowOfLipschitz_eq_add_of_lt_abs_im hv hR him]
    have hre : z.re = q.re - t := by rw [hz]; simp [sub_eq_add_neg]
    have him' : z.im = q.im := by rw [hz]; simp
    have h1 : |q.re| ≤ |z.re| + |M| :=
      abs_le.2 ⟨by linarith [abs_nonneg z.re], by linarith [le_abs_self z.re, abs_nonneg M]⟩
    rw [← him']
    linarith [abs_nonneg R₀]
  · rcases lt_or_ge R₀ q.re with hre | hre
    · -- Right of the disc: the orbit leaves to the right along a horizontal line.
      have hz : z = q + ((-t : ℝ) : ℂ) := by
        rw [← hback, flowOfLipschitz_eq_add_of_lt_re hv hR hre (by linarith)]
      have hzre : z.re = q.re - t := by rw [hz]; simp [sub_eq_add_neg]
      have hR0 : 0 ≤ R₀ := (abs_nonneg _).trans him
      have : |q.re| ≤ |z.re| :=
        abs_le.2 ⟨by linarith [abs_nonneg z.re], by linarith [le_abs_self z.re]⟩
      linarith [abs_nonneg z.im, abs_nonneg M]
    · have : |q.re| ≤ |R₀| + |M| :=
        abs_le.2 ⟨by linarith [abs_nonneg R₀, abs_nonneg M], by linarith [abs_nonneg R₀]⟩
      linarith [abs_nonneg z.im, abs_nonneg z.re]

end TauCeti
