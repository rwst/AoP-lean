/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extending a differentiable unit phase

A differentiable function `c : ℝ → ℂ` of modulus one on an open set agrees, on a compact interval
inside that set, with a differentiable function of modulus one on all of `ℝ`. The extension uses
a smooth cut-off `χ` and normalizes `χ c + (1 - χ) c(s)`, which stays away from zero where `c` is
close to `c(s)`; no logarithm is needed.

This is the gluing step for families of unitaries that are fixed only up to a phase: two local
choices differ by such a `c`, and the extension lets one of them be corrected to match the other
on a compact interval.

## Main results

* `Complex.exists_unit_extend_right`, `Complex.exists_unit_extend_left`: one-sided extensions.
* `Complex.exists_unit_extend`: extension from a compact interval to `ℝ`.
-/

@[expose] public section

open Set Filter Topology

namespace Complex

/-- **Extending a unit phase to the right.** A unit-modulus `c : ℝ → ℂ` that is differentiable on
an open set `O` agrees, on `O ∩ (-∞, s]`, with a unit-modulus function that is differentiable on
`O ∪ (s, ∞)`. -/
theorem exists_unit_extend_right {c : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O)
    (hc : ∀ t ∈ O, ‖c t‖ = 1) (hd : ∀ t ∈ O, DifferentiableAt ℝ c t) {s : ℝ} (hs : s ∈ O) :
    ∃ l : ℝ → ℂ, (∀ t ∈ O ∪ Ioi s, ‖l t‖ = 1 ∧ DifferentiableAt ℝ l t) ∧
      ∀ t ∈ O, t ≤ s → l t = c t := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO s hs
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (hd s hs).continuousAt 1 one_pos
  set δ := min ε η / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : δ < ε := by have := min_le_left ε η; linarith
  have hδη : δ < η := by have := min_le_right ε η; linarith
  have hIcc : ∀ t ∈ Icc s (s + δ), t ∈ O ∧ ‖c t - c s‖ < 1 := fun t ht => by
    have hts : dist t s < ε ∧ dist t s < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      constructor <;> linarith [ht.2]
    exact ⟨hεO (Metric.mem_ball.mpr hts.1), by simpa [dist_eq] using hηc hts.2⟩
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((s + δ - t) / δ)
  have hχd : ∀ t, DifferentiableAt ℝ χ t := fun t =>
    (Real.smoothTransition.contDiff.differentiable one_ne_zero).differentiableAt.comp t
      (((differentiableAt_const _).sub differentiableAt_id).div_const _)
  have hχ1 : ∀ t ≤ s, χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le <| by
    rw [le_div_iff₀ hδ]; linarith
  have hχ0 : ∀ t, s + δ ≤ t → χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos <| by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let z : ℝ → ℂ := fun t => (χ t : ℂ) * c t + (1 - (χ t : ℂ)) * c s
  have hzs : ∀ t, z t - c s = (χ t : ℂ) * (c t - c s) := fun t => by simp only [z]; ring
  -- `z` is differentiable on `O ∪ (s, ∞)` and nonzero there.
  have hzd : ∀ t ∈ O ∪ Ioi s, DifferentiableAt ℝ z t := by
    rintro t (htO | hts)
    · exact ((ofRealCLM.differentiableAt.comp t (hχd t)).mul (hd t htO)).add
        (((differentiableAt_const _).sub (ofRealCLM.differentiableAt.comp t (hχd t))).mul_const _)
    by_cases htO : t ∈ O
    · exact ((ofRealCLM.differentiableAt.comp t (hχd t)).mul (hd t htO)).add
        (((differentiableAt_const _).sub (ofRealCLM.differentiableAt.comp t (hχd t))).mul_const _)
    have ht : s + δ < t := by
      by_contra h
      exact htO (hIcc t ⟨le_of_lt hts, not_lt.mp h⟩).1
    refine (differentiableAt_const (c s)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [z, hχ0 u (le_of_lt hu)]
  have hz0 : ∀ t ∈ O ∪ Ioi s, z t ≠ 0 := by
    have hcs : ‖c s‖ = 1 := hc s hs
    rintro t ht h
    rcases le_or_gt t s with hts | hts
    · have htO : t ∈ O := ht.resolve_right (not_lt.mpr hts)
      have : z t = c t := by simp [z, hχ1 t hts]
      rw [this] at h
      simpa [h] using hc t htO
    rcases le_or_gt t (s + δ) with htd | htd
    · have h1 := hzs t
      rw [h, zero_sub] at h1
      have h2 : ‖c s‖ ≤ χ t * ‖c t - c s‖ := by
        rw [← norm_neg, h1, norm_mul, norm_real, Real.norm_of_nonneg (hχ01 t).1]
      have := mul_le_of_le_one_left (norm_nonneg (c t - c s)) (hχ01 t).2
      linarith [(hIcc t ⟨le_of_lt hts, htd⟩).2]
    · have : z t = c s := by simp [z, hχ0 t (le_of_lt htd)]
      rw [this] at h
      simp [h] at hcs
  refine ⟨fun t => (‖z t‖⁻¹ : ℝ) • z t, fun t ht => ⟨?_, ?_⟩, fun t htO hts => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz0 t ht))]
  · exact (((hzd t ht).norm ℝ (hz0 t ht)).inv (norm_ne_zero_iff.mpr (hz0 t ht))).smul (hzd t ht)
  · have : z t = c t := by simp [z, hχ1 t hts]
    simp [this, hc t htO]

/-- **Extending a unit phase to the left**: the mirror image of `exists_unit_extend_right`. -/
theorem exists_unit_extend_left {c : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O)
    (hc : ∀ t ∈ O, ‖c t‖ = 1) (hd : ∀ t ∈ O, DifferentiableAt ℝ c t) {s : ℝ} (hs : s ∈ O) :
    ∃ l : ℝ → ℂ, (∀ t ∈ O ∪ Iio s, ‖l t‖ = 1 ∧ DifferentiableAt ℝ l t) ∧
      ∀ t ∈ O, s ≤ t → l t = c t := by
  obtain ⟨l, hl, hlc⟩ := exists_unit_extend_right (c := fun t => c (-t)) (O := Neg.neg ⁻¹' O)
    (hO.preimage continuous_neg) (fun t ht => hc _ ht)
    (fun t ht => (hd _ ht).comp t differentiableAt_id.neg) (s := -s) (by simpa using hs)
  refine ⟨fun t => l (-t), fun t ht => ?_, fun t ht hst => ?_⟩
  · have ht' : -t ∈ Neg.neg ⁻¹' O ∪ Ioi (-s) := by
      rcases ht with ht | ht
      · exact Or.inl (by simpa using ht)
      · exact Or.inr (mem_Ioi.mpr (neg_lt_neg ht))
    exact ⟨(hl _ ht').1, (hl _ ht').2.comp t differentiableAt_id.neg⟩
  · simpa using hlc (-t) (by simpa using ht) (neg_le_neg hst)

/-- **Extending a unit phase from a compact interval.** A unit-modulus `c : ℝ → ℂ` that is
differentiable on an open set containing `[s₁, s₂]` agrees on `[s₁, s₂]` with a unit-modulus
function that is differentiable everywhere. -/
theorem exists_unit_extend {c : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O)
    (hc : ∀ t ∈ O, ‖c t‖ = 1) (hd : ∀ t ∈ O, DifferentiableAt ℝ c t) {s₁ s₂ : ℝ}
    (h₁₂ : s₁ ≤ s₂) (hsub : Icc s₁ s₂ ⊆ O) :
    ∃ l : ℝ → ℂ, (∀ t, ‖l t‖ = 1 ∧ DifferentiableAt ℝ l t) ∧ EqOn l c (Icc s₁ s₂) := by
  obtain ⟨l₁, hl₁, hl₁c⟩ := exists_unit_extend_right hO hc hd (hsub ⟨h₁₂, le_rfl⟩)
  have hO₁ : IsOpen (O ∪ Ioi s₂) := hO.union isOpen_Ioi
  obtain ⟨l₂, hl₂, hl₂c⟩ := exists_unit_extend_left hO₁ (fun t ht => (hl₁ t ht).1)
    (fun t ht => (hl₁ t ht).2) (s := s₁) (Or.inl (hsub ⟨le_rfl, h₁₂⟩))
  refine ⟨l₂, fun t => hl₂ t ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t s₁ with h | h
    · exact Or.inr h
    rcases le_or_gt t s₂ with h' | h'
    · exact Or.inl (Or.inl (hsub ⟨h, h'⟩))
    · exact Or.inl (Or.inr h')
  · rw [hl₂c t (Or.inl (hsub ht)) ht.1, hl₁c t (hsub ht) ht.2]

end Complex
