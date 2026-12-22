/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.PSeries

/-!
# Counting functions of polynomial growth

For a family of numbers `aᵢ ≥ 1` let `n(E)` be the number of the `i` with `aᵢ ≤ E`. Then `n(E)` is
bounded by a power of `E` if and only if `∑ᵢ aᵢ⁻ᵖ` converges for some `p`.

## Main results

* `ncard_setOf_le_le_of_summable_inv_pow`: `n(E) ≤ (∑ᵢ aᵢ⁻ᵖ) Eᵖ`;
* `summable_inv_pow_of_ncard_setOf_le_le`: if `n(E) ≤ C Eᵖ`, then `∑ᵢ aᵢ^{-(p + 2)}` converges;
* `exists_summable_inv_pow_iff`: the equivalence.
-/

open scoped ENNReal

@[expose] public section

variable {κ : Type*} {a : κ → ℝ} {p : ℕ}

/-- If `∑ᵢ aᵢ⁻ᵖ` converges, the number of the `aᵢ ≤ E` is at most `(∑ᵢ aᵢ⁻ᵖ) Eᵖ`. -/
theorem ncard_setOf_le_le_of_summable_inv_pow (ha : ∀ i, 0 < a i)
    (hs : Summable fun i => (a i ^ p)⁻¹) {E : ℝ} (hE : 0 < E) :
    {i | a i ≤ E}.Finite ∧ ({i | a i ≤ E}.ncard : ℝ) ≤ (∑' i, (a i ^ p)⁻¹) * E ^ p := by
  set S := ∑' i, (a i ^ p)⁻¹
  have hpos : ∀ i, 0 ≤ (a i ^ p)⁻¹ := fun i => (inv_pos.2 (pow_pos (ha i) p)).le
  have hcard : ∀ s : Finset κ, (∀ i ∈ s, a i ≤ E) → (s.card : ℝ) ≤ S * E ^ p := by
    intro s hsE
    rw [← div_le_iff₀ (by positivity)]
    refine le_trans ?_ (hs.sum_le_tsum s fun i _ => hpos i)
    rw [div_eq_mul_inv, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    exact inv_anti₀ (pow_pos (ha i) p) (pow_le_pow_left₀ (ha i).le (hsE i hi) p)
  have hfin : {i | a i ≤ E}.Finite := by
    by_contra hinf
    obtain ⟨s, hsE, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊S * E ^ p⌋₊ + 1)
    have h1 := hcard s fun i hi => hsE hi
    rw [hc] at h1
    exact absurd h1 (not_le.2 (by exact_mod_cast Nat.lt_floor_add_one (S * E ^ p)))
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard hfin.toFinset fun i hi => hfin.mem_toFinset.1 hi

/-- If the number of the `aᵢ ≤ E` is at most `C Eᵖ`, then `∑ᵢ aᵢ^{-(p + 2)}` converges. -/
theorem summable_inv_pow_of_ncard_setOf_le_le (ha : ∀ i, 1 ≤ a i) {C : ℝ}
    (h : ∀ E : ℝ, 1 ≤ E → {i | a i ≤ E}.Finite ∧ ({i | a i ≤ E}.ncard : ℝ) ≤ C * E ^ p) :
    Summable fun i => (a i ^ (p + 2))⁻¹ := by
  have ha0 : ∀ i, 0 < a i := fun i => one_pos.trans_le (ha i)
  -- sort the numbers into the intervals `[n, n + 1)`
  let f : κ → ℕ := fun i => ⌊a i⌋₊
  have hshell : ∀ n : ℕ, ∑' i : {i // f i = n}, ENNReal.ofReal (a i ^ (p + 2))⁻¹ ≤
      ENNReal.ofReal (C * 2 ^ (p + 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨hfin, hcard⟩ := h (n + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hsub : {i | f i = n} ⊆ {i | a i ≤ n + 1} := fun i hi => by
      have h1 := (Nat.lt_floor_add_one (a i)).le
      rwa [show ⌊a i⌋₊ = n from hi] at h1
    have h1 : ∀ i : {i // f i = n}, ENNReal.ofReal (a i ^ (p + 2))⁻¹ ≤
        ENNReal.ofReal ((2 / ((n : ℝ) + 1)) ^ (p + 2)) := fun i => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (n : ℝ) ≤ a i := by
        have h4 := Nat.floor_le (ha0 i).le
        rwa [show ⌊a i⌋₊ = n from i.2] at h4
      have h3 : ((n : ℝ) + 1) / 2 ≤ a i := by linarith [ha i]
      rw [← inv_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 _)
    refine (tsum_le_tsum h1).trans ?_
    have h2 : ∑' _ : {i // f i = n}, ENNReal.ofReal ((2 / ((n : ℝ) + 1)) ^ (p + 2)) =
        ({i | f i = n}.encard : ℝ≥0∞) * ENNReal.ofReal ((2 / ((n : ℝ) + 1)) ^ (p + 2)) :=
      ENNReal.tsum_set_const {i | f i = n} _
    have h3 : ({i | f i = n}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((n : ℝ) + 1) ^ p) := by
      rw [← (hfin.subset hsub).cast_ncard_eq]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hcard)
      rw [ENNReal.ofReal_natCast]
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have hC : 0 ≤ C * ((n : ℝ) + 1) ^ p := (Nat.cast_nonneg _).trans hcard
    rw [h2]
    refine (mul_le_mul_left h3 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hC]
    congr 1
    rw [div_pow, pow_add ((n : ℝ) + 1)]
    field_simp
  have hC : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (h 1 le_rfl).2
  have h1 : Summable fun n : ℕ => C * 2 ^ (p + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have h2 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h2
  have h2 : ∑' i, ENNReal.ofReal (a i ^ (p + 2))⁻¹ ≠ ⊤ := by
    rw [← (Equiv.sigmaFiberEquiv f).tsum_eq, tsum_sigma']
    exact ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (tsum_le_tsum hshell)
  refine (ENNReal.summable_toReal h2).congr fun i => ENNReal.toReal_ofReal ?_
  exact (inv_pos.2 (pow_pos (ha0 i) _)).le

/-- **Polynomial growth.** For `aᵢ ≥ 1`, the sum `∑ᵢ aᵢ⁻ᵖ` converges for some `p` if and only if the
number of the `aᵢ ≤ E` is bounded by a power of `E`, for `E ≥ 1`. -/
theorem exists_summable_inv_pow_iff (ha : ∀ i, 1 ≤ a i) : (∃ p : ℕ, Summable fun i => (a i ^ p)⁻¹) ↔
    ∃ (C : ℝ) (p : ℕ), ∀ E : ℝ, 1 ≤ E →
      {i | a i ≤ E}.Finite ∧ ({i | a i ≤ E}.ncard : ℝ) ≤ C * E ^ p :=
  ⟨fun ⟨p, hs⟩ => ⟨_, p, fun _ hE => ncard_setOf_le_le_of_summable_inv_pow
    (fun i => one_pos.trans_le (ha i)) hs (one_pos.trans_le hE)⟩,
    fun ⟨_, p, h⟩ => ⟨p + 2, summable_inv_pow_of_ncard_setOf_le_le ha h⟩⟩
