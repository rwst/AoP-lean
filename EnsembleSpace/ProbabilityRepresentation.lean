/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ComplementaryCapacity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import ForMathlib.MeasureTheory.MeasurableSpace.LoomisSikorski

/-!
# Representation by probability measures

The proposition `pm-es-probabilityRepresentation` of the book (chapter *Ensemble spaces*). The
orthogonal subspaces play the role of events. Suppose that the fraction capacity is `σ`-additive
over pairwise orthogonal subspaces, and that the fraction capacities of the orthogonal subspaces
determine the ensemble. Then the ensembles are probability measures on a measurable space: there is
an injective map `e ↦ P_e` that respects mixing, and `P_e(U)` is the fraction capacity of an
orthogonal subspace `q(U)` with respect to `e`. The map `q` sends the measurable sets onto the
orthogonal subspaces and respects complements and countable joins. The extreme points are the
ensembles for which all events have the probability zero or one.

The measurable space comes from the Loomis–Sikorski theorem, which is proved in
`ForMathlib.MeasureTheory.MeasurableSpace.LoomisSikorski`.

## Main definitions

* `EnsembleSpace.HasSigmaAdditiveCapacity X`, `EnsembleSpace.CapacitySeparatesPoints X`: the two
  assumptions.

## Main results

* `EnsembleSpace.HasSigmaAdditiveCapacity.hasComplementaryCapacity`: so the lattice of the
  orthogonal subspaces is a complete Boolean algebra;
* `EnsembleSpace.IsExtremePoint.fractionCapacity_eq_zero_or_one`;
* `EnsembleSpace.HasSigmaAdditiveCapacity.exists_probabilityMeasure`: the representation.
-/

@[expose] public section

open Convexity MeasureTheory Order Set unitInterval
open scoped ENNReal

namespace EnsembleSpace

universe u

variable {X : Type u} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

variable (X) in
/-- The fraction capacity is `σ`-additive over pairwise orthogonal subspaces. -/
def HasSigmaAdditiveCapacity : Prop :=
  ∀ (e : X) (A : ℕ → OrthogonalSubspace X), Pairwise (fun i k ↦ A i ≤ (A k)ᶜ) →
    fractionCapacity e (⨆ i, A i).extent = ∑' i, fractionCapacity e (A i).extent

variable (X) in
/-- The fraction capacities of the orthogonal subspaces determine the ensemble. -/
def CapacitySeparatesPoints : Prop :=
  ∀ a b : X, (∀ A : OrthogonalSubspace X,
    fractionCapacity a A.extent = fractionCapacity b A.extent) → a = b

/-- If the fraction capacity is `σ`-additive, then the capacities of orthogonal complements add up
to one. -/
theorem HasSigmaAdditiveCapacity.hasComplementaryCapacity (h : HasSigmaAdditiveCapacity X) :
    HasComplementaryCapacity (Orthogonal (X := X)) := by
  intro e A
  let B : ℕ → OrthogonalSubspace X := fun i ↦ if i = 0 then A else if i = 1 then Aᶜ else ⊥
  have hB (i : ℕ) : B (i + 2) = ⊥ := rfl
  have h₁ := h e B fun i k hik ↦ by
    rcases i with - | - | i
    · rcases k with - | - | k
      · exact absurd rfl hik
      · exact le_rfl
      · exact Concept.le_compl_comm.1 bot_le
    · rcases k with - | - | k
      · exact le_rfl
      · exact absurd rfl hik
      · exact Concept.le_compl_comm.1 bot_le
    · exact bot_le
  have h₂ : ⨆ i, B i = ⊤ := top_le_iff.1 <| by
    rw [← (Concept.isCompl_compl A).sup_eq_top]
    exact sup_le (le_iSup B 0) (le_iSup B 1)
  rw [h₂, Concept.extent_top, fractionCapacity_eq_one (subset_convexHull_self (mem_univ e)),
    tsum_eq_sum (s := Finset.range 2) fun i hi ↦ ?_, Finset.sum_range_succ,
    Finset.sum_range_one] at h₁
  · exact h₁.symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (Finset.mem_range.not.1 hi))
    rw [hB, Concept.extent_bot', fractionCapacity_empty]

/-- For an extreme point the fraction capacity of an orthogonal subspace is zero or one. -/
theorem IsExtremePoint.fractionCapacity_eq_zero_or_one {e : X} (he : IsExtremePoint e)
    {A : Set X} (hA : IsOrthogonalSubspace A) :
    fractionCapacity e A = 0 ∨ fractionCapacity e A = 1 := by
  by_cases h : e ∈ A
  · exact .inr (hA.fractionCapacity_eq_one_iff.2 h)
  · refine .inl (fractionCapacity_eq_zero_iff.2 fun a ha hae ↦ h ?_)
    rw [hA.isConvexSet.convexHull_eq_self] at ha
    exact he a hae ▸ ha

/-- A mean of two numbers in `[0, 1]` that is zero or one is equal to both. -/
private lemma eq_of_mix_eq_zero_or_one {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {x y z : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1)
    (h : z = ENNReal.ofReal p * x + ENNReal.ofReal (σ p) * y) (hz : z = 0 ∨ z = 1) :
    x = z ∧ y = z := by
  lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hx
  lift y to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hy
  have hσ : (σ p : ℝ) = 1 - p := coe_symm_eq p
  have hz' : z ≠ ∞ := by rcases hz with rfl | rfl <;> simp
  lift z to NNReal using hz'
  have h' : (z : ℝ) = p * x + (1 - p) * y := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (σ p).2.1, hσ] at this
  have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
  have hy' : (y : ℝ) ≤ 1 := by exact_mod_cast hy
  have hx₀ : (0 : ℝ) ≤ x := x.2
  have hy₀ : (0 : ℝ) ≤ y := y.2
  have hz₀ : (z : ℝ) = 0 ∨ (z : ℝ) = 1 := by exact_mod_cast hz
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have key : (x : ℝ) = z ∧ (y : ℝ) = z := by
    rcases hz₀ with hz₀ | hz₀ <;> rw [hz₀] at h' ⊢
    · have h₁ := mul_nonneg hp₀.le hx₀
      have h₂ := mul_nonneg hq.le hy₀
      exact ⟨by nlinarith, by nlinarith⟩
    · have h₁ := mul_nonneg hp₀.le (sub_nonneg.2 hx')
      have h₂ := mul_nonneg hq.le (sub_nonneg.2 hy')
      exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨by exact_mod_cast key.1, by exact_mod_cast key.2⟩

/-- **Representation of an ensemble space by probability measures.** Suppose that the fraction
capacity is `σ`-additive over pairwise orthogonal subspaces, and that the fraction capacities of the
orthogonal subspaces determine the ensemble. Then there are a measurable space `Ω`, a map `q` from
its measurable sets onto the lattice of the orthogonal subspaces that respects complements and
countable joins, and an injective map `P` from the ensembles to the probability measures on `Ω` that
respects mixing, such that `P_e(U) = fcap_e(q(U))`. An ensemble `e` is an extreme point if and only
if `P_e` has only the values zero and one. -/
theorem HasSigmaAdditiveCapacity.exists_probabilityMeasure (h : HasSigmaAdditiveCapacity X)
    (hX : CapacitySeparatesPoints X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (q : Set Ω → OrthogonalSubspace X)
      (P : X → ProbabilityMeasure Ω),
      (∀ A, ∃ U, MeasurableSet U ∧ q U = A) ∧ q univ = ⊤ ∧
      (∀ U, MeasurableSet U → q Uᶜ = (q U)ᶜ) ∧
      (∀ U : ℕ → Set Ω, (∀ n, MeasurableSet (U n)) → q (⋃ n, U n) = ⨆ n, q (U n)) ∧
      (∀ e U, MeasurableSet U → (P e : Measure Ω) U = fractionCapacity e (q U).extent) ∧
      Function.Injective P ∧
      (∀ (p : I) (a b : X), (P (mix p a b) : Measure Ω) =
        ENNReal.ofReal p • (P a : Measure Ω) + ENNReal.ofReal (σ p) • (P b : Measure Ω)) ∧
      ∀ e, IsExtremePoint e ↔ ∀ U, MeasurableSet U →
        (P e : Measure Ω) U = 0 ∨ (P e : Measure Ω) U = 1 := by
  have hc := h.hasComplementaryCapacity
  let := hc.completeBooleanAlgebra
  obtain ⟨Ω, _, q, hsurj, huniv, hcompl, hunion⟩ :=
    BooleanAlgebra.exists_measurableSpace_surjective (B := OrthogonalSubspace X)
      fun a ↦ ⟨⨆ n, a n, isLUB_iSup⟩
  have hunion' (U : ℕ → Set Ω) (hU : ∀ n, MeasurableSet (U n)) :
      q (⋃ n, U n) = ⨆ n, q (U n) := (hunion U hU).unique isLUB_iSup
  have hempty : q ∅ = ⊥ := by
    rw [← compl_univ, hcompl _ .univ, huniv]
    exact compl_top
  -- disjoint measurable sets give orthogonal subspaces
  have hdisj {U V : Set Ω} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : Disjoint U V) :
      q U ≤ (q V)ᶜ := by
    let W : ℕ → Set Ω := fun n ↦ if n = 0 then U else Vᶜ
    have hW : ⋃ n, W n = Vᶜ := by
      refine (iUnion_subset fun n ↦ ?_).antisymm (subset_iUnion W 1)
      by_cases hn : n = 0
      · simpa [W, hn] using hUV.subset_compl_right
      · simp [W, hn]
    have h₁ := hunion' W fun n ↦ by
      by_cases hn : n = 0
      · simpa [W, hn] using hU
      · simpa [W, hn] using hV.compl
    rw [hW, hcompl V hV] at h₁
    rw [h₁]
    exact le_iSup (fun n ↦ q (W n)) 0
  let P' (e : X) : Measure Ω := Measure.ofMeasurable
    (fun U _ ↦ fractionCapacity e (q U).extent)
    (by rw [hempty, Concept.extent_bot', fractionCapacity_empty])
    (fun U hU hd ↦ by
      rw [hunion' U hU]
      exact h e _ fun i k hik ↦ hdisj (hU i) (hU k) (hd hik))
  have hP' (e : X) {U : Set Ω} (hU : MeasurableSet U) :
      P' e U = fractionCapacity e (q U).extent := Measure.ofMeasurable_apply U hU
  have hprob (e : X) : IsProbabilityMeasure (P' e) := ⟨by
    rw [hP' e .univ, huniv, Concept.extent_top]
    exact fractionCapacity_eq_one (subset_convexHull_self (mem_univ e))⟩
  have hinj : Function.Injective fun e ↦ (⟨P' e, hprob e⟩ : ProbabilityMeasure Ω) := by
    intro a b hab
    refine hX a b fun A ↦ ?_
    obtain ⟨U, hU, rfl⟩ := hsurj A
    rw [← hP' a hU, ← hP' b hU]
    exact congrArg (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω) U) hab
  have hmix (p : I) (a b : X) : P' (mix p a b) =
      ENNReal.ofReal p • P' a + ENNReal.ofReal (σ p) • P' b := by
    ext U hU
    rw [add_apply, smul_apply, smul_apply, hP' _ hU, hP' _ hU, hP' _ hU,
      hc.fractionCapacity_mix, smul_eq_mul, smul_eq_mul]
  refine ⟨Ω, _, q, fun e ↦ ⟨P' e, hprob e⟩, hsurj, huniv, hcompl, hunion', fun e U hU ↦ hP' e hU,
    hinj, hmix, fun e ↦ ⟨fun he U hU ↦ ?_, fun he ↦ ?_⟩⟩
  · change P' e U = 0 ∨ P' e U = 1
    rw [hP' e hU]
    exact he.fractionCapacity_eq_zero_or_one (q U).isOrthogonalSubspace
  · intro a ha
    obtain ⟨p, hp₀, hp₁, b, rfl⟩ := ha.exists_lt_one
    refine hinj (Subtype.ext (Measure.ext fun U hU ↦ ?_))
    change P' a U = P' (mix p a b) U
    have h₁ : P' (mix p a b) U =
        ENNReal.ofReal p * P' a U + ENNReal.ofReal (σ p) * P' b U := by
      rw [hmix, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact (eq_of_mix_eq_zero_or_one hp₀ hp₁ prob_le_one prob_le_one h₁ (he U hU)).1

end EnsembleSpace
