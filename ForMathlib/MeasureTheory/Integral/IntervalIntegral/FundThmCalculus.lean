/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fundamental theorem of calculus for a nonnegative derivative, as a lintegral

If `G` is continuous on `[a, b]` with nonnegative derivative `g` on `(a, b)`, then
`∫⁻ x in (a, b], ofReal (g x) = ofReal (G b - G a)`. Integrability of `g` is automatic
(`intervalIntegral.integrableOn_deriv_of_nonneg`), so no hypothesis on it is needed. This is
convenient for integrands with an integrable singularity at an endpoint, such as `-log t` at
`0`.

## Main results

* `intervalIntegral.lintegral_ofReal_eq_sub_of_hasDerivAt`.
-/

open MeasureTheory Set Filter

@[expose] public section

namespace intervalIntegral

/-- The fundamental theorem of calculus for a nonnegative derivative, as a lintegral. -/
theorem lintegral_ofReal_eq_sub_of_hasDerivAt {G g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn G (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt G (g x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ g x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (g x) = ENNReal.ofReal (G b - G a) := by
  have hint := integrableOn_deriv_of_nonneg hcont hderiv hpos
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] g := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hpos)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_of_le hab,
    integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint)]

end intervalIntegral
