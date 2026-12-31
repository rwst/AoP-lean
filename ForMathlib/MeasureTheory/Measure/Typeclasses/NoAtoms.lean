/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Disjoint sets of given measures for a measure without atoms

By **Sierpiński's theorem** (`MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq`, in Tau
Ceti), a measure `μ` without atoms takes on the measurable subsets of a measurable set `A` all
values between `0` and `μ A`. So if `μ A = ∞`, the set `A` contains pairwise disjoint sets of any
given finite measures.

## Main statements

* `MeasureTheory.NoAtoms.exists_pairwise_disjoint_measure_eq`: disjoint subsets of prescribed
  measures in a set of infinite measure.
-/

public section

open Set Function
open scoped ENNReal NNReal

namespace MeasureTheory.NoAtoms

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NoAtoms μ] {A : Set α}

/-- If `μ` has no atoms, a set of infinite measure contains pairwise disjoint subsets of any given
finite measures. -/
theorem exists_pairwise_disjoint_measure_eq (hA : MeasurableSet A) (hT : μ A = ∞)
    (v : ℕ → ℝ≥0) : ∃ s : ℕ → Set α, Pairwise (Disjoint on s) ∧
      ∀ k, s k ⊆ A ∧ MeasurableSet (s k) ∧ μ (s k) = v k := by
  -- `next k B` is the set of index `k`, disjoint from the union `B` of the sets before
  have step (k : ℕ) (B : Set α) (hB : MeasurableSet B ∧ μ B ≠ ∞) :
      ∃ C ⊆ A \ B, MeasurableSet C ∧ μ C = v k :=
    exists_measurable_subset_measure_eq (hA.diff hB.1)
      (measure_sdiff_eq_top hT hB.2 ▸ le_top)
  choose! next hsub hm hv using step
  let B : ℕ → Set α := fun n ↦ n.rec ∅ fun k B ↦ B ∪ next k B
  have hB (n : ℕ) : MeasurableSet (B n) ∧ μ (B n) ≠ ∞ := by
    induction n with
    | zero => exact ⟨.empty, by simp [B]⟩
    | succ n ih => exact ⟨ih.1.union (hm n _ ih), measure_union_ne_top ih.2 (by
        rw [hv n _ ih]; exact ENNReal.coe_ne_top)⟩
  have hmono : Monotone B := monotone_nat_of_le_succ fun n ↦ subset_union_left
  refine ⟨fun k ↦ next k (B k), fun i j hij ↦ ?_, fun k ↦
    ⟨(hsub k _ (hB k)).trans sdiff_subset, hm k _ (hB k), hv k _ (hB k)⟩⟩
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  refine disjoint_left.2 fun x hx hx' ↦ (hsub j _ (hB j) hx').2 ?_
  exact hmono (Nat.succ_le_of_lt hlt) (subset_union_right (s := B i) hx)

end MeasureTheory.NoAtoms
