/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Monotone.Monovary

/-!
# Chebyshev's integral inequality

If `f` and `g` vary together (`MonovaryOn f g s`, e.g. both antitone), then
`(∫ f) * (∫ g) ≤ μ s * ∫ f * g` for `ℝ≥0∞`-valued `f` and `g`. This is the continuous
form of Chebyshev's sum inequality `Monovary.sum_mul_sum_le_card_mul_sum`.

The proof integrates the binary rearrangement inequality
`f x * g y + f y * g x ≤ f x * g x + f y * g y` over `μ ⊗ μ`. Mathlib's
`MonovaryOn.mul_add_mul_le_mul_add_mul` needs an ordered ring, so the binary inequality is
proved here again for canonically ordered semirings such as `ℝ≥0∞`.

## Main results

* `MeasureTheory.lintegral_mul_lintegral_le_of_monovaryOn`;
* `MeasureTheory.setLIntegral_mul_setLIntegral_le_of_monovaryOn`;
* `MeasureTheory.setLIntegral_mul_setLIntegral_le_of_antitoneOn`;
* `MeasureTheory.setLIntegral_mul_setLIntegral_le_of_monotoneOn`.
-/

open Set
open scoped ENNReal

@[expose] public section

section Rearrangement

variable {R : Type*} [CommSemiring R]

/-- Binary **rearrangement inequality** in a canonically ordered semiring. -/
theorem mul_add_mul_le_mul_add_mul_of_canonicallyOrdered [PartialOrder R]
    [CanonicallyOrderedAdd R] {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨x, rfl⟩ := exists_add_of_le hab
  obtain ⟨y, rfl⟩ := exists_add_of_le hcd
  calc a * (c + y) + (a + x) * c ≤ a * (c + y) + (a + x) * c + x * y := le_self_add
    _ = a * c + (a + x) * (c + y) := by ring

/-- Two functions that monovary on `s` satisfy the binary rearrangement inequality there,
in a canonically ordered semiring. -/
theorem MonovaryOn.mul_add_mul_le_mul_add_mul_of_canonicallyOrdered [LinearOrder R]
    [CanonicallyOrderedAdd R] {ι : Type*} {f g : ι → R} {s : Set ι} (hfg : MonovaryOn f g s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    f i * g j + f j * g i ≤ f i * g i + f j * g j := by
  rcases lt_trichotomy (g i) (g j) with h | h | h
  · exact _root_.mul_add_mul_le_mul_add_mul_of_canonicallyOrdered (hfg hi hj h) h.le
  · rw [h]
  · rw [add_comm (f i * g j), add_comm (f i * g i)]
    exact _root_.mul_add_mul_le_mul_add_mul_of_canonicallyOrdered (hfg hj hi h) h.le

end Rearrangement

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {s : Set α} {f g : α → ℝ≥0∞}

/-- **Chebyshev's integral inequality**: if `f` and `g` monovary on a set containing almost
every point, then `(∫ f) * (∫ g) ≤ μ univ * ∫ f * g`. -/
theorem lintegral_mul_lintegral_le_of_monovaryOn (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hfg : MonovaryOn f g s) :
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ μ univ * ∫⁻ x, f x * g x ∂μ := by
  have hfg' : AEMeasurable (fun x ↦ f x * g x) μ := hf.mul hg
  have key : ∫⁻ x, ∫⁻ y, f x * g y + f y * g x ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, f x * g x + f y * g y ∂μ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with y hy
    exact hfg.mul_add_mul_le_mul_add_mul_of_canonicallyOrdered hx hy
  have hl (x : α) : ∫⁻ y, f x * g y + f y * g x ∂μ =
      f x * (∫⁻ y, g y ∂μ) + (∫⁻ y, f y ∂μ) * g x := by
    rw [lintegral_add_left' (hg.const_mul _), lintegral_const_mul'' _ hg,
      lintegral_mul_const'' _ hf]
  have hr (x : α) : ∫⁻ y, f x * g x + f y * g y ∂μ =
      f x * g x * μ univ + ∫⁻ y, f y * g y ∂μ := by
    rw [lintegral_add_left' aemeasurable_const, lintegral_const]
  simp_rw [hl, hr] at key
  rw [lintegral_add_left' (hf.mul_const _), lintegral_mul_const'' _ hf,
    lintegral_const_mul'' _ hg, lintegral_add_left' (hfg'.mul_const _),
    lintegral_mul_const'' _ hfg', lintegral_const, ← two_mul, ← two_mul] at key
  rw [mul_comm (μ univ)]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- **Chebyshev's integral inequality** for functions that monovary everywhere. -/
theorem lintegral_mul_lintegral_le_of_monovary (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : Monovary f g) :
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ μ univ * ∫⁻ x, f x * g x ∂μ :=
  lintegral_mul_lintegral_le_of_monovaryOn (s := univ) (by simp) hf hg
    (monovaryOn_univ.2 hfg)

/-- **Chebyshev's integral inequality** on a set: if `f` and `g` monovary on `s`, then
`(∫_s f) * (∫_s g) ≤ μ s * ∫_s f * g`. -/
theorem setLIntegral_mul_setLIntegral_le_of_monovaryOn (hs : NullMeasurableSet s μ)
    (hf : AEMeasurable f (μ.restrict s)) (hg : AEMeasurable g (μ.restrict s))
    (hfg : MonovaryOn f g s) :
    (∫⁻ x in s, f x ∂μ) * ∫⁻ x in s, g x ∂μ ≤ μ s * ∫⁻ x in s, f x * g x ∂μ := by
  simpa using lintegral_mul_lintegral_le_of_monovaryOn (ae_restrict_mem₀ hs) hf hg hfg

section Order

variable [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] [OpensMeasurableSpace α]

/-- **Chebyshev's integral inequality** for two antitone functions on a set. -/
theorem setLIntegral_mul_setLIntegral_le_of_antitoneOn (hs : MeasurableSet s)
    (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
    (∫⁻ x in s, f x ∂μ) * ∫⁻ x in s, g x ∂μ ≤ μ s * ∫⁻ x in s, f x * g x ∂μ :=
  setLIntegral_mul_setLIntegral_le_of_monovaryOn hs.nullMeasurableSet
    (aemeasurable_restrict_of_antitoneOn hs hf) (aemeasurable_restrict_of_antitoneOn hs hg)
    (hf.monovaryOn hg)

/-- **Chebyshev's integral inequality** for two monotone functions on a set. -/
theorem setLIntegral_mul_setLIntegral_le_of_monotoneOn (hs : MeasurableSet s)
    (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    (∫⁻ x in s, f x ∂μ) * ∫⁻ x in s, g x ∂μ ≤ μ s * ∫⁻ x in s, f x * g x ∂μ :=
  setLIntegral_mul_setLIntegral_le_of_monovaryOn hs.nullMeasurableSet
    (aemeasurable_restrict_of_monotoneOn hs hf) (aemeasurable_restrict_of_monotoneOn hs hg)
    (hf.monovaryOn hg)

end Order

end MeasureTheory
