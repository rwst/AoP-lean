/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# The values of a measure without atoms

**Sierpiński's theorem**: a measure without atoms takes on the subsets of a set `A` of finite
measure all values between `0` and `μ A`. The proof is a greedy construction. Starting from the empty
set, add in each step a set that is at least half as large as the largest one that still fits. If the
union stayed below the prescribed value, a small set could have been added in every step, and the
measures of the added sets would have an infinite sum.

If `μ` is `σ`-finite and `μ A = ∞`, the set `A` contains pairwise disjoint sets of any given finite
measures.

## Main statements

* `MeasureTheory.NoAtoms.exists_measurable_subset_measure_le`: subsets of arbitrarily small positive
  measure;
* `MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq`,
  `MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq_coe`: Sierpiński's theorem;
* `MeasureTheory.NoAtoms.exists_pairwise_disjoint_measure_eq`: disjoint subsets of prescribed
  measures in a set of infinite measure.
-/

public section

open Set Function
open scoped ENNReal NNReal

namespace MeasureTheory.NoAtoms

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NoAtoms μ] {A : Set α}

/-- A set of positive measure contains subsets of arbitrarily small positive measure. -/
theorem exists_measurable_subset_measure_le (hA : MeasurableSet A) (h₀ : μ A ≠ 0) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ B ⊆ A, MeasurableSet B ∧ μ B ≠ 0 ∧ μ B ≤ ε := by
  -- one step: a subset of finite measure, then halves
  obtain ⟨A', hA', hA'm, hA'₀, hA'T⟩ := exists_measurable_subset_lt hA (pos_iff_ne_zero.2 h₀)
  have key (n : ℕ) : ∃ B ⊆ A', MeasurableSet B ∧ μ B ≠ 0 ∧ μ B * 2 ^ n ≤ μ A' := by
    induction n with
    | zero => exact ⟨A', Subset.rfl, hA'm, hA'₀.ne', by simp⟩
    | succ n ih =>
      obtain ⟨B, hB, hBm, hB₀, hBn⟩ := ih
      obtain ⟨C, hC, hCm, hC₀, hCB⟩ := exists_measurable_subset_lt hBm (pos_iff_ne_zero.2 hB₀)
      have hsum : μ C + μ (B \ C) = μ B := by
        rw [measure_add_sdiff hCm.nullMeasurableSet, union_eq_self_of_subset_left hC]
      have hD₀ : μ (B \ C) ≠ 0 := fun h ↦ hCB.ne (by rw [← hsum, h, add_zero])
      rcases le_total (μ C) (μ (B \ C)) with h | h
      · refine ⟨C, hC.trans hB, hCm, hC₀.ne', le_trans ?_ hBn⟩
        calc μ C * 2 ^ (n + 1) = (μ C + μ C) * 2 ^ n := by ring
          _ ≤ μ B * 2 ^ n := by rw [← hsum]; gcongr
      · refine ⟨B \ C, sdiff_subset.trans hB, hBm.diff hCm, hD₀, le_trans ?_ hBn⟩
        calc μ (B \ C) * 2 ^ (n + 1) = (μ (B \ C) + μ (B \ C)) * 2 ^ n := by ring
          _ ≤ μ B * 2 ^ n := by rw [← hsum]; gcongr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ A' / ε < n :=
    ENNReal.exists_nat_gt (ENNReal.div_ne_top (hA'T.trans_le le_top).ne hε)
  obtain ⟨B, hB, hBm, hB₀, hBn⟩ := key n
  refine ⟨B, hB.trans hA', hBm, hB₀, ?_⟩
  by_contra! hlt
  refine (hBn.trans_lt ?_).false
  have hn₀ : (n : ℝ≥0∞) ≤ 2 ^ n := mod_cast (Nat.lt_two_pow_self (n := n)).le
  by_cases hεT : ε = ∞
  · exact absurd hlt (by simp [hεT])
  calc μ A' < n * ε := (ENNReal.div_lt_iff (.inl hε) (.inl hεT)).1 hn
    _ ≤ μ B * 2 ^ n := by rw [mul_comm]; gcongr

/-- **Sierpiński's theorem**: on the subsets of a set of finite measure, a measure without atoms
takes all values in between. -/
theorem exists_measurable_subset_measure_eq (hA : MeasurableSet A) (hT : μ A ≠ ∞) {v : ℝ≥0∞}
    (hv : v ≤ μ A) : ∃ B ⊆ A, MeasurableSet B ∧ μ B = v := by
  have hvT : v ≠ ∞ := ne_top_of_le_ne_top hT hv
  -- the sets that can be added to `B`
  let Adm (B C : Set α) : Prop := C ⊆ A \ B ∧ MeasurableSet C ∧ μ B + μ C ≤ v
  -- one of them is at least half as large as all others
  have step (B : Set α) (hB : μ B ≤ v) : ∃ C, Adm B C ∧ ∀ C', Adm B C' → μ C' ≤ 2 * μ C := by
    set s := ⨆ C : {C // Adm B C}, μ C.1 with hs
    have hle (C') (hC' : Adm B C') : μ C' ≤ s := le_iSup (fun C : {C // Adm B C} ↦ μ C.1) ⟨C', hC'⟩
    rcases eq_or_ne s 0 with h | h
    · exact ⟨∅, ⟨empty_subset _, .empty, by simpa using hB⟩, fun C' hC' ↦ (hle C' hC').trans (by
        simp [h])⟩
    have hsT : s ≠ ∞ := ne_top_of_le_ne_top hvT
      (iSup_le fun C ↦ (le_add_self).trans C.2.2.2)
    obtain ⟨C, hC⟩ := lt_iSup_iff.1 (hs ▸ ENNReal.half_lt_self h hsT)
    refine ⟨C.1, C.2, fun C' hC' ↦ (hle C' hC').trans ?_⟩
    calc s = 2 * (s / 2) := (ENNReal.mul_div_cancel (by simp) (by simp)).symm
      _ ≤ 2 * μ C.1 := by gcongr
  choose! next hnext hmax using step
  let B : ℕ → Set α := fun n ↦ n.rec ∅ fun _ B ↦ B ∪ next B
  have hBs (n : ℕ) : B (n + 1) = B n ∪ next (B n) := rfl
  have hB (n : ℕ) : B n ⊆ A ∧ MeasurableSet (B n) ∧ μ (B n) ≤ v := by
    induction n with
    | zero => exact ⟨empty_subset _, .empty, by simp [B]⟩
    | succ n ih =>
      have h := hnext _ ih.2.2
      exact ⟨union_subset ih.1 (h.1.trans sdiff_subset), ih.2.1.union h.2.1,
        (measure_union_le _ _).trans h.2.2⟩
  have hmono : Monotone B := monotone_nat_of_le_succ fun n ↦ subset_union_left
  have hU : μ (⋃ n, B n) = ⨆ n, μ (B n) := hmono.measure_iUnion
  have hUle : μ (⋃ n, B n) ≤ v := hU ▸ iSup_le fun n ↦ (hB n).2.2
  have hUm : MeasurableSet (⋃ n, B n) := .iUnion fun n ↦ (hB n).2.1
  have hUA : ⋃ n, B n ⊆ A := iUnion_subset fun n ↦ (hB n).1
  refine ⟨_, hUA, hUm, hUle.antisymm ?_⟩
  by_contra! hlt
  -- a set that could have been added in every step
  have hrest : μ (A \ ⋃ n, B n) ≠ 0 := fun h ↦ by
    refine (hlt.trans_le hv).ne ?_
    have := measure_add_sdiff (μ := μ) hUm.nullMeasurableSet A
    rw [h, add_zero, union_eq_self_of_subset_left hUA] at this
    exact this
  obtain ⟨C, hC, hCm, hC₀, hCv⟩ := exists_measurable_subset_measure_le (hA.diff hUm) hrest
    (tsub_pos_of_lt hlt).ne'
  have hCadm (n : ℕ) : Adm (B n) C := by
    refine ⟨hC.trans (sdiff_subset_sdiff_right (subset_iUnion _ _)), hCm, ?_⟩
    calc μ (B n) + μ C ≤ μ (⋃ n, B n) + (v - μ (⋃ n, B n)) := by
          gcongr
          exact subset_iUnion _ _
      _ = v := add_tsub_cancel_of_le hUle
  -- so the measures grow at least linearly
  have hgrow (n : ℕ) : n * (μ C / 2) ≤ μ (B n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hnext _ (hB n).2.2
      rw [hBs, measure_union (disjoint_left.2 fun x hx hx' ↦ (h.1 hx').2 hx) h.2.1]
      push_cast
      rw [add_mul, one_mul]
      gcongr
      exact ENNReal.div_le_of_le_mul' (hmax _ (hB n).2.2 C (hCadm n))
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hvT
    (ENNReal.div_pos hC₀ (by simp)).ne' : v / (μ C / 2) ≠ ∞)
  have hCT : μ C / 2 ≠ ∞ := ENNReal.div_ne_top
    (ne_top_of_le_ne_top hvT (hCv.trans tsub_le_self)) (by simp)
  exact ((hgrow n).trans (hB n).2.2).not_gt
    ((ENNReal.div_lt_iff (.inl (ENNReal.div_pos hC₀ (by simp)).ne') (.inl hCT)).1 hn)

/-- **Sierpiński's theorem** for a `σ`-finite measure without atoms: a set of finite or infinite
measure contains a subset of every smaller finite measure. -/
theorem exists_measurable_subset_measure_eq_coe [SigmaFinite μ] (hA : MeasurableSet A) {v : ℝ≥0}
    (hv : v ≤ μ A) : ∃ B ⊆ A, MeasurableSet B ∧ μ B = v := by
  by_cases hT : μ A = ∞
  swap
  · exact exists_measurable_subset_measure_eq hA hT hv
  obtain ⟨C, hCm, hCA, hvC, hCT⟩ := Measure.exists_subset_measure_lt_top (μ := μ) (s := A) hA
    (r := v) (hT ▸ ENNReal.coe_lt_top)
  obtain ⟨B, hBC, hB⟩ := exists_measurable_subset_measure_eq hCm hCT.ne hvC.le
  exact ⟨B, hBC.trans hCA, hB⟩

/-- If `μ` is `σ`-finite and has no atoms, a set of infinite measure contains pairwise disjoint
subsets of any given finite measures. -/
theorem exists_pairwise_disjoint_measure_eq [SigmaFinite μ] (hA : MeasurableSet A) (hT : μ A = ∞)
    (v : ℕ → ℝ≥0) : ∃ s : ℕ → Set α, Pairwise (Disjoint on s) ∧
      ∀ k, s k ⊆ A ∧ MeasurableSet (s k) ∧ μ (s k) = v k := by
  -- `next k B` is the set of index `k`, disjoint from the union `B` of the sets before
  have step (k : ℕ) (B : Set α) (hB : MeasurableSet B ∧ μ B ≠ ∞) :
      ∃ C ⊆ A \ B, MeasurableSet C ∧ μ C = v k :=
    exists_measurable_subset_measure_eq_coe (hA.diff hB.1)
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
