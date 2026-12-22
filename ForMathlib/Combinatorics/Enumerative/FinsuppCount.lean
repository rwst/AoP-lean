/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.Data.Set.Card

/-!
# Counting finitely supported functions of bounded weight

Let `g : ι → ℝ` be bounded below by `c > 0`. The weight of `n : ι →₀ ℕ` is `∑ᵢ nᵢ gᵢ`
(`Finsupp.weight g n`). This file bounds the number of the `n` with weight at most `E` by the number
of the `i` with `gᵢ ≤ E`. In physics, `gᵢ` is the energy of a mode, `n` is an occupation number of
bosons, and the count is the number of states of the system with energy at most `E`.

## Main results

* `Finsupp.finite_setOf_weight_le`, `Finsupp.ncard_setOf_weight_le_le`: there are at most
  `(#{i | gᵢ ≤ E} + 1) ^ ⌊E / c⌋` of them;
* `Finsupp.ncard_setOf_le_le_ncard_setOf_weight_le`: there are at least `#{i | gᵢ ≤ E}`;
* `Finsupp.prod_div_le_ncard_setOf_weight_le`: for every finite set `s` there are at least
  `∏_{i ∈ s} E / (#s gᵢ)`, so the count grows faster than every power of `E` if `ι` is infinite.
-/

@[expose] public section

namespace Finsupp

variable {ι : Type*} {g : ι → ℝ}

/-! ### The weight -/

lemma weight_eq_sum_support (g : ι → ℝ) (n : ι →₀ ℕ) :
    weight g n = ∑ j ∈ n.support, (n j : ℝ) * g j := by
  rw [weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun j _ => nsmul_eq_mul _ _

lemma weight_single_one (g : ι → ℝ) (j : ι) : weight g (single j 1) = g j := by
  rw [weight_single, one_smul]

lemma weight_nonneg (hg : ∀ j, 0 ≤ g j) (n : ι →₀ ℕ) : 0 ≤ weight g n := by
  rw [weight_eq_sum_support]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hg j)

lemma weight_mono (hg : ∀ j, 0 ≤ g j) {n m : ι →₀ ℕ} (h : n ≤ m) : weight g n ≤ weight g m := by
  obtain ⟨l, rfl⟩ := exists_add_of_le h
  rw [map_add]
  linarith [weight_nonneg hg l]

/-- `c ∑ⱼ nⱼ ≤ ∑ⱼ nⱼ gⱼ` if `gⱼ ≥ c`. -/
lemma mul_degree_le_weight {c : ℝ} (hc : ∀ j, c ≤ g j) (n : ι →₀ ℕ) :
    c * n.degree ≤ weight g n := by
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum, weight_eq_sum_support]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hc j) (Nat.cast_nonneg _)

/-- Induction by adding one element at a time. -/
lemma induction_add_single_one {P : (ι →₀ ℕ) → Prop} (n : ι →₀ ℕ) (h0 : P 0)
    (hadd : ∀ n j, P n → P (n + single j 1)) : P n := by
  induction hd : n.degree generalizing n with
  | zero => rwa [(degree_eq_zero_iff n).1 hd]
  | succ d ih =>
    have hn0 : n ≠ 0 := fun h => by simp [h] at hd
    obtain ⟨j, hj⟩ := support_nonempty_iff.2 hn0
    have h1 : n - single j 1 + single j 1 = n := tsub_add_cancel_of_le
      (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hj)))
    rw [← h1]
    refine hadd _ _ (ih _ ?_)
    have h2 := congrArg degree h1
    rw [map_add, degree_single] at h2
    omega

/-! ### The number of functions of bounded weight -/

/-- There are at most `(#s + 1) ^ M` functions with support in `s` and sum at most `M`. -/
lemma exists_finset_card_le_pow (s : Finset ι) (M : ℕ) : ∃ T : Finset (ι →₀ ℕ),
    T.card ≤ (s.card + 1) ^ M ∧ ∀ n : ι →₀ ℕ, n.support ⊆ s → n.degree ≤ M → n ∈ T := by
  classical
  induction M with
  | zero =>
    refine ⟨{0}, by simp, fun n _ hn => ?_⟩
    rw [Finset.mem_singleton]
    exact (degree_eq_zero_iff n).1 (Nat.le_zero.1 hn)
  | succ M ih =>
    obtain ⟨T, hT, hmem⟩ := ih
    -- the last place is empty, or it holds one of the elements of `s`
    refine ⟨(T ×ˢ Finset.insertNone s).image fun p : (ι →₀ ℕ) × Option ι =>
      p.1 + p.2.elim 0 fun i => single i 1, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_insertNone, pow_succ]
      exact Nat.mul_le_mul_right _ hT
    · intro n hn hdeg
      rw [Finset.mem_image]
      rcases eq_or_ne n 0 with rfl | h0
      · exact ⟨(0, none), Finset.mem_product.2 ⟨hmem 0 (by simp) (by simp), by simp⟩, by simp⟩
      · obtain ⟨i, hi⟩ := support_nonempty_iff.2 h0
        have h1 : single i 1 ≤ n := by
          rw [single_le_iff]
          exact Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hi)
        have h2 : n - single i 1 + single i 1 = n := tsub_add_cancel_of_le h1
        refine ⟨(n - single i 1, Option.some i), Finset.mem_product.2 ⟨hmem _ ?_ ?_, ?_⟩, h2⟩
        · exact (support_mono tsub_le_self).trans hn
        · have h3 := congrArg degree h2
          rw [map_add, degree_single] at h3
          change (n - single i 1).degree ≤ M
          omega
        · simpa using hn hi

/-- The support and the sum of an `n` with `∑ᵢ nᵢ gᵢ ≤ E`. -/
lemma le_of_weight_le {c : ℝ} (hc : 0 < c) (hg : ∀ i, c ≤ g i) {E : ℝ} {n : ι →₀ ℕ}
    (hn : weight g n ≤ E) : (∀ i ∈ n.support, g i ≤ E) ∧ n.degree ≤ ⌊E / c⌋₊ := by
  have h0 : ∀ i, 0 ≤ g i := fun i => hc.le.trans (hg i)
  rw [weight_eq_sum_support] at hn
  constructor
  · intro i hi
    refine le_trans ?_ ((Finset.single_le_sum (f := fun i => (n i : ℝ) * g i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h0 i)) hi).trans hn)
    have h1 : (1 : ℝ) ≤ n i := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hi)
    exact le_mul_of_one_le_left (h0 i) h1
  · refine Nat.le_floor ((le_div_iff₀ hc).2 (le_trans ?_ hn))
    rw [degree_apply, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (Nat.cast_nonneg _)

/-- **The upper bound.** If `gᵢ ≥ c > 0`, there are at most `(#{i | gᵢ ≤ E} + 1) ^ ⌊E / c⌋`
functions `n : ι →₀ ℕ` with `∑ᵢ nᵢ gᵢ ≤ E`. -/
theorem ncard_setOf_weight_le_le {c : ℝ} (hc : 0 < c) (hg : ∀ i, c ≤ g i) {E : ℝ}
    (hE : {i | g i ≤ E}.Finite) : {n : ι →₀ ℕ | weight g n ≤ E}.Finite ∧
      {n : ι →₀ ℕ | weight g n ≤ E}.ncard ≤ ({i | g i ≤ E}.ncard + 1) ^ ⌊E / c⌋₊ := by
  obtain ⟨T, hT, hmem⟩ := exists_finset_card_le_pow hE.toFinset ⌊E / c⌋₊
  have hsub : {n : ι →₀ ℕ | weight g n ≤ E} ⊆ (T : Set (ι →₀ ℕ)) := fun n hn => by
    obtain ⟨h1, h2⟩ := le_of_weight_le hc hg hn
    exact hmem n (fun i hi => hE.mem_toFinset.2 (h1 i hi)) h2
  refine ⟨T.finite_toSet.subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub T.finite_toSet).trans ?_
  rwa [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hE]

/-- Finitely many `n : ι →₀ ℕ` have `∑ᵢ nᵢ gᵢ ≤ E`. -/
theorem finite_setOf_weight_le {c : ℝ} (hc : 0 < c) (hg : ∀ i, c ≤ g i) {E : ℝ}
    (hE : {i | g i ≤ E}.Finite) : {n : ι →₀ ℕ | weight g n ≤ E}.Finite :=
  (ncard_setOf_weight_le_le hc hg hE).1

/-- **The lower bound by single elements**: there are at least as many `n : ι →₀ ℕ` with
`∑ᵢ nᵢ gᵢ ≤ E` as there are `i` with `gᵢ ≤ E`. -/
theorem ncard_setOf_le_le_ncard_setOf_weight_le {E : ℝ}
    (hE : {n : ι →₀ ℕ | weight g n ≤ E}.Finite) :
    {i | g i ≤ E}.Finite ∧ {i | g i ≤ E}.ncard ≤ {n : ι →₀ ℕ | weight g n ≤ E}.ncard := by
  have hinj : Set.InjOn (fun i => single i 1) {i | g i ≤ E} :=
    fun i _ k _ h => single_left_injective one_ne_zero h
  have hmap : Set.MapsTo (fun i => single i 1) {i | g i ≤ E} {n : ι →₀ ℕ | weight g n ≤ E} :=
      fun i hi => by
    rw [Set.mem_ofPred_eq, weight_single, one_smul]
    exact hi
  exact ⟨Set.Finite.of_injOn hmap hinj hE, Set.ncard_le_ncard_of_injOn _ hmap hinj hE⟩

/-- **The lower bound by a box.** Let `s` be a finite set and `E ≥ 0`. The number of the
`n : ι →₀ ℕ` with `∑ᵢ nᵢ gᵢ ≤ E` is at least `∏_{i ∈ s} E / (#s gᵢ)`. -/
theorem prod_div_le_ncard_setOf_weight_le (hg : ∀ i, 0 < g i) (s : Finset ι) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : {n : ι →₀ ℕ | weight g n ≤ E}.Finite) :
    ∏ i ∈ s, E / (s.card * g i) ≤ {n : ι →₀ ℕ | weight g n ≤ E}.ncard := by
  classical
  let b : ι → ℕ := fun i => ⌊E / (s.card * g i)⌋₊
  let B : Finset (ι →₀ ℕ) := Finset.finsupp s fun i => Finset.range (b i + 1)
  have hB : (B : Set (ι →₀ ℕ)) ⊆ {n : ι →₀ ℕ | weight g n ≤ E} := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_finsupp_iff.1 (Finset.mem_coe.1 hn)
    have h4 : weight g n = ∑ i ∈ s, n i • g i :=
      Finsupp.sum_of_support_subset _ h1 _ fun i _ => zero_smul _ _
    rw [Set.mem_ofPred_eq, h4]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hE0
    have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
    calc ∑ i ∈ s, n i • g i ≤ ∑ i ∈ s, E / s.card := Finset.sum_le_sum fun i hi => by
          have h3 : (n i : ℝ) ≤ E / (s.card * g i) :=
            (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h2 i hi)))).trans
              (Nat.floor_le (by have := hg i; positivity))
          rw [nsmul_eq_mul]
          calc (n i : ℝ) * g i ≤ E / (s.card * g i) * g i :=
                mul_le_mul_of_nonneg_right h3 (hg i).le
            _ = E / s.card := by
                have := (hg i).ne'
                field_simp
      _ = E := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
  have hcard : B.card = ∏ i ∈ s, (b i + 1) := by
    rw [Finset.card_finsupp]
    simp
  calc ∏ i ∈ s, E / (s.card * g i) ≤ ∏ i ∈ s, ((b i : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun i _ => by have := hg i; positivity)
          fun i _ => (Nat.lt_floor_add_one _).le
    _ = B.card := by rw [hcard]; push_cast; rfl
    _ ≤ _ := by
        rw [← Set.ncard_coe_finset]
        exact Nat.cast_le.2 (Set.ncard_le_ncard hB hE)

end Finsupp
