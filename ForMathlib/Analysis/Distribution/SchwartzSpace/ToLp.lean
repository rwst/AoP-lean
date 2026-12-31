/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Lp

/-!
# The `Lᵖ` class of a Schwartz function is additive

Mathlib defines `SchwartzMap.toLp f p μ` as `0` for `p = 0`, so its linearity is not an equality by
definition. TauCeti has the rules for `0` and for scalar multiples (`SchwartzMap.zero_toLp`,
`SchwartzMap.toLp_smul`). This file adds the rules for sums, differences and negatives, for every
exponent `p`.

## Main results

* `SchwartzMap.toLp_add`, `SchwartzMap.toLp_sub`, `SchwartzMap.toLp_neg`.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
  {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞}

@[simp] theorem toLp_add (f g : 𝓢(E, F)) : (f + g).toLp p μ = f.toLp p μ + g.toLp p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp only [toLp_of_ne_zero _ hp]
    rfl

@[simp] theorem toLp_neg (f : 𝓢(E, F)) : (-f).toLp p μ = -f.toLp p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp only [toLp_of_ne_zero _ hp]
    rfl

@[simp] theorem toLp_sub (f g : 𝓢(E, F)) : (f - g).toLp p μ = f.toLp p μ - g.toLp p μ := by
  rw [sub_eq_add_neg, toLp_add, toLp_neg, sub_eq_add_neg]

end SchwartzMap
