/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteDimension

/-!
# The fraction, and its continuity in finite dimension

The *fraction* of `a` with respect to `e` is the greatest weight with which `a` is a component of
`e`: `frac_e(a) = sup {p ∈ [0, 1] | e = p a + p̄ b for some b}` (the book's chapter *Ensemble
spaces*, section *Fraction capacity*). It is not continuous at the boundary: on the Bloch ball it is
`0` for two different pure states and `1` for equal ones.

The book conjectures that in finite dimension the fraction is continuous in both arguments in the
algebraic interior. This is true, and more: it is jointly continuous at `(e, a)` whenever `e` is an
internal point, for every `a` (`EnsembleSpace.continuousOn_fraction`).

**Proof.** For `q ∈ (0, 1)` let `y_q(e, a) = e + q/(1-q) (e - a)`, the solution `b` of
`e = q a + q̄ b` in the normed space `V`. Let `e` be an interior point of the ensemble space
`C ⊆ V`. If `frac_e(a) > q`, then `y_q` is an interior point of `C`, because it lies strictly
between `e` and a point of `C`. If `y_q` is in the closure of `C`, then `frac_e(a) ≥ q`, because
the points `y_p` with `p < q` lie strictly between `e` and `y_q`, so they are in `C`. As `y_q` is
continuous in `(e, a)`, `frac > q` and `frac < q` are open conditions.

## Main definitions

* `EnsembleSpace.fraction e a`: the fraction of `a` with respect to `e`.

## Main results

* `EnsembleSpace.continuousOn_fraction`, `EnsembleSpace.continuous_fraction_isInternal`: the
  conjecture.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology

namespace EnsembleSpace

open Differences

/-! ### Definition -/

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-- The fraction of `a` with respect to `e`: the supremum of the weights `p` with which `e` is a
mixture `p a + p̄ b`. -/
def fraction (e a : X) : ℝ := sSup {r : ℝ | ∃ p : I, (p : ℝ) = r ∧ ∃ b : X, e = mix p a b}

lemma bddAbove_fraction (e a : X) :
    BddAbove {r : ℝ | ∃ p : I, (p : ℝ) = r ∧ ∃ b : X, e = mix p a b} :=
  ⟨1, by rintro _ ⟨p, rfl, -⟩; exact p.2.2⟩

lemma le_fraction (p : I) (a b : X) : (p : ℝ) ≤ fraction (mix p a b) a :=
  le_csSup (bddAbove_fraction _ _) ⟨p, rfl, b, rfl⟩

lemma fraction_nonneg (e a : X) : 0 ≤ fraction e a := by
  simpa using le_fraction 0 a e

lemma fraction_le_one (e a : X) : fraction e a ≤ 1 :=
  csSup_le ⟨0, 0, rfl, e, by simp⟩ (by rintro _ ⟨p, rfl, -⟩; exact p.2.2)

@[simp] lemma fraction_self (e : X) : fraction e e = 1 :=
  le_antisymm (fraction_le_one e e) (by simpa using le_fraction 1 e e)

lemma exists_of_lt_fraction {e a : X} {q : ℝ} (h : q < fraction e a) :
    ∃ p : I, q < p ∧ ∃ b : X, e = mix p a b := by
  obtain ⟨_, ⟨p, rfl, b, hb⟩, hp⟩ :=
    exists_lt_of_lt_csSup (s := {r : ℝ | ∃ p : I, (p : ℝ) = r ∧ ∃ b : X, e = mix p a b})
      ⟨0, 0, rfl, e, by simp⟩ h
  exact ⟨p, hp, b, hb⟩

end Convex

/-! ### Continuity -/

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- The solution `y` of `e = q a + q̄ y` in the normed space `V`, for the origin `x₀`. -/
def remainder (x₀ : X) (q : ℝ) (z : X × X) : Differences X :=
  embed x₀ z.1 + (q / (1 - q)) • (embed x₀ z.1 - embed x₀ z.2)

/-- If the fraction exceeds `q`, what remains is an interior point. -/
lemma remainder_mem_interior {x₀ e a : X} (he : embed x₀ e ∈ interior (range (embed x₀))) {q : ℝ}
    (hq₀ : 0 < q) (hq : q < fraction e a) :
    remainder x₀ q (e, a) ∈ interior (range (embed x₀)) := by
  obtain ⟨p, hp, b, hb⟩ := exists_of_lt_fraction hq
  have hq₁ : 0 < 1 - q := by linarith [p.2.2]
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · rw [show p = 1 from Subtype.ext hp₁, mix_one] at hb
    simpa [remainder, hb] using hb ▸ he
  -- `y_q` is between `e` and `b`
  have hp₁' : 0 < 1 - (p : ℝ) := by linarith
  have hp₀ : 0 < (p : ℝ) := hq₀.trans hp
  have hs : 0 < 1 - q * (1 - p) / (p * (1 - q)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have h := (convex_range_embed x₀).combo_interior_self_mem_interior he (mem_range_self b)
    (a := 1 - q * (1 - p) / (p * (1 - q))) (b := q * (1 - p) / (p * (1 - q))) hs (by positivity)
    (by ring)
  convert h using 1
  have hb' := congrArg (embed x₀) hb
  rw [embed_mix, coe_symm_eq] at hb'
  have hb'' : embed x₀ b = (1 - (p : ℝ))⁻¹ • (embed x₀ e - (p : ℝ) • embed x₀ a) := by
    rw [hb', add_sub_cancel_left, inv_smul_smul₀ hp₁'.ne']
  rw [remainder, hb'']
  have := hp₁'.ne'
  have := hq₁.ne'
  have := hp₀.ne'
  match_scalars <;> field_simp
  ring

/-- If what remains is in the closure of the ensemble space, the fraction is at least `q`. -/
lemma le_fraction_of_remainder_mem_closure {x₀ e a : X}
    (he : embed x₀ e ∈ interior (range (embed x₀))) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (h : remainder x₀ q (e, a) ∈ closure (range (embed x₀))) : q ≤ fraction e a := by
  refine le_of_forall_lt fun p hp ↦ ?_
  -- a weight `r` between `p` and `q`
  obtain ⟨r, hr, hrq⟩ := exists_between (max_lt hp hq₀)
  have hr₀ : 0 < r := (le_max_right _ _).trans_lt hr
  have hr₁ : 0 < 1 - r := by linarith
  have hq₁' : 0 < 1 - q := by linarith
  refine ((le_max_left p 0).trans_lt hr).trans_le ?_
  have hs : 0 < 1 - r * (1 - q) / (q * (1 - r)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨b, hb⟩ := interior_subset <| (convex_range_embed x₀).combo_interior_closure_mem_interior
    he h (a := 1 - r * (1 - q) / (q * (1 - r))) (b := r * (1 - q) / (q * (1 - r))) hs
    (by positivity) (by ring)
  have hmix : e = mix ⟨r, hr₀.le, by linarith⟩ a b := embed_injective x₀ <| by
    rw [embed_mix, coe_symm_eq, hb, remainder]
    have := hr₁.ne'
    have := hq₁'.ne'
    have := hq₀.ne'
    match_scalars <;> field_simp <;> ring
  rw [hmix]
  exact le_fraction ⟨r, _⟩ a b

/-- The fraction of `a` with respect to `e` is jointly continuous in `(e, a)` at every pair with an
internal point `e`, in a finite-dimensional ensemble space. -/
theorem continuousAt_fraction [FiniteDimensional ℝ (LinearExtension ℝ X)] {e : X}
    (he : IsInternal e) (a : X) : ContinuousAt (fun z : X × X ↦ fraction z.1 z.2) (e, a) := by
  have hc := continuous_embed e
  have he' := (isInternal_iff_mem_interior e).1 he
  have hrem (q : ℝ) : Continuous (remainder e q) := by
    unfold remainder
    fun_prop
  have hint : ∀ᶠ z : X × X in 𝓝 (e, a), embed e z.1 ∈ interior (range (embed e)) :=
    (hc.comp continuous_fst).continuousAt.eventually (isOpen_interior.mem_nhds he')
  refine tendsto_order.2 ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · -- `q < frac` is an open condition
    obtain ⟨p, hqp, hp⟩ := exists_between hq
    rcases le_or_gt p 0 with hp₀ | hp₀
    · exact Eventually.of_forall fun z ↦ (hqp.trans_le hp₀).trans_le (fraction_nonneg _ _)
    filter_upwards [hint, (hrem p).continuousAt.eventually
      (isOpen_interior.mem_nhds (remainder_mem_interior he' hp₀ hp))] with z hz hz'
    exact hqp.trans_le (le_fraction_of_remainder_mem_closure hz hp₀
      (hp.trans_le (fraction_le_one _ _)) (subset_closure (interior_subset hz')))
  · -- `frac < q` is an open condition
    obtain ⟨p, hp, hpq⟩ := exists_between hq
    have hp₀ : 0 < p := (fraction_nonneg _ _).trans_lt hp
    rcases le_or_gt 1 p with hp₁ | hp₁
    · exact Eventually.of_forall fun z ↦ (fraction_le_one _ _).trans_lt (hp₁.trans_lt hpq)
    have hnot : remainder e p (e, a) ∈ (closure (range (embed e)))ᶜ := fun h ↦
      hp.not_ge (le_fraction_of_remainder_mem_closure he' hp₀ hp₁ h)
    filter_upwards [hint, (hrem p).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds hnot)] with z hz hz'
    refine lt_of_le_of_lt (not_lt.1 fun h ↦ hz' ?_) hpq
    exact subset_closure (interior_subset (remainder_mem_interior hz hp₀ h))

/-- The fraction is jointly continuous for `e` in the algebraic interior and arbitrary `a`. -/
theorem continuousOn_fraction [FiniteDimensional ℝ (LinearExtension ℝ X)] :
    ContinuousOn (fun z : X × X ↦ fraction z.1 z.2) ({e | IsInternal e} ×ˢ univ) :=
  fun z hz ↦ (continuousAt_fraction hz.1 z.2).continuousWithinAt

/-- The book's conjecture: in a finite-dimensional ensemble space the fraction is a continuous
function of both arguments in the algebraic interior. -/
theorem continuous_fraction_isInternal [FiniteDimensional ℝ (LinearExtension ℝ X)] :
    Continuous fun z : {e : X | IsInternal e} × {e : X | IsInternal e} ↦
      fraction (z.1 : X) (z.2 : X) :=
  continuousOn_fraction.comp_continuous (f := fun z : {e : X | IsInternal e} ×
    {e : X | IsInternal e} ↦ ((z.1 : X), (z.2 : X))) (by fun_prop) fun z ↦ ⟨z.1.2, trivial⟩

end EnsembleSpace
