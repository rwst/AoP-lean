/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Occupation

/-!
# Weighted sums over occupation numbers, by removing one particle

Let `ψ : (ι →₀ ℕ) → ℂ` be the amplitudes of a state in the occupation number representation, and
`(aⱼ ψ)(n) = √(nⱼ + 1) ψ(n + δⱼ)` the state with one particle less in the mode `j`. For a diagonal
one-particle operator `w ≥ 0` this file expresses the means of `dΓ(w)ᴷ` and of `Γ(w)` in the state
`ψ` by the means in the states `aⱼ ψ`:

* `⟨ψ, dΓ(w)ᴷ⁺¹ ψ⟩ = ∑ᵢ (K choose i) ∑ⱼ wⱼⁱ⁺¹ ⟨aⱼ ψ, dΓ(w)ᴷ⁻ⁱ aⱼ ψ⟩`;
* `(N + 1) ⟨ψ, Γ(w) ψ⟩ = ∑ⱼ wⱼ ⟨aⱼ ψ, Γ(w) aⱼ ψ⟩`, for the part of `ψ` with `N + 1` particles.

This allows proofs by induction on `K`, or on the number of particles.

## Main definitions

* `Occupation.lower j ψ`: the amplitudes of `aⱼ ψ`;
* `Occupation.sumPow w K ψ`: `∑ₙ (∑ⱼ wⱼ nⱼ)ᴷ |ψ(n)|²`, the mean of `dΓ(w)ᴷ`;
* `Occupation.sumProd w N ψ`: `∑ₙ (∏ⱼ wⱼ^{nⱼ}) |ψ(n)|²` over the `n` with `N` particles.

## Main results

* `Occupation.tsum_weight_mul`: `∑ₙ dΓ(w)(n) F(n) |ψ(n)|² = ∑ⱼ wⱼ ∑ₙ F(n + δⱼ) |(aⱼ ψ)(n)|²`;
* `Occupation.sumPow_succ`, `Occupation.sumProd_succ`: the two formulas above.
-/

open Finsupp
open scoped ENNReal

@[expose] public noncomputable section

namespace Occupation

variable {ι : Type*} {w : ι → ℝ}

/-- The amplitudes `√(nⱼ + 1) ψ(n + δⱼ)` of the state `aⱼ ψ` with one particle less in the mode `j`.
-/
def lower (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) : ℂ := √((n j : ℝ) + 1) * ψ (n + single j 1)

lemma enorm_lower_sq (j : ι) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    ‖lower j ψ n‖ₑ ^ 2 = ((n + single j 1 : ι →₀ ℕ) j : ℝ≥0∞) * ‖ψ (n + single j 1)‖ₑ ^ 2 := by
  rw [lower, eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity), ← Nat.cast_add_one,
    ENNReal.ofReal_natCast]
  simp

lemma annihilate_eq_tsum_lower (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    annihilate f ψ n = ∑' j, (starRingEnd ℂ) (f j) * lower j ψ n := rfl

/-- `∑ₙ dΓ(w)(n) F(n) |ψ(n)|² = ∑ⱼ wⱼ ∑ₙ F(n + δⱼ) |(aⱼ ψ)(n)|²`. -/
theorem tsum_weight_mul (hw : ∀ j, 0 ≤ w j) (F : (ι →₀ ℕ) → ℝ≥0∞) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' n, ENNReal.ofReal (weight w n) * (F n * ‖ψ n‖ₑ ^ 2) =
      ∑' j, ENNReal.ofReal (w j) * ∑' n, F (n + single j 1) * ‖lower j ψ n‖ₑ ^ 2 := by
  have h1 : ∀ n : ι →₀ ℕ, ENNReal.ofReal (weight w n) = ∑' j, (n j : ℝ≥0∞) * ENNReal.ofReal (w j) :=
    fun n => by
      rw [tsum_eq_sum (s := n.support) fun j hj => by
        rw [Finsupp.notMem_support_iff.1 hj]; simp]
      rw [weight_eq_sum_support, ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (hw j)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h2 := tsum_add_single (fun (n : ι →₀ ℕ) j =>
    (n j : ℝ≥0∞) * ENNReal.ofReal (w j) * (F n * ‖ψ n‖ₑ ^ 2)) fun n j h => by simp [h]
  calc _ = ∑' n, ∑' j, (n j : ℝ≥0∞) * ENNReal.ofReal (w j) * (F n * ‖ψ n‖ₑ ^ 2) :=
        tsum_congr fun n => by rw [h1, ENNReal.tsum_mul_right]
    _ = _ := h2.symm
    _ = ∑' j, ∑' n, ENNReal.ofReal (w j) * (F (n + single j 1) * ‖lower j ψ n‖ₑ ^ 2) := by
        rw [_root_.tsum_comm]
        refine tsum_congr fun j => tsum_congr fun n => ?_
        rw [enorm_lower_sq]
        ring
    _ = _ := tsum_congr fun j => ENNReal.tsum_mul_left

/-! ### The powers of `dΓ(w)` -/

/-- `∑ₙ (∑ⱼ wⱼ nⱼ)ᴷ |ψ(n)|²`, the mean of `dΓ(w)ᴷ`. -/
def sumPow (w : ι → ℝ) (K : ℕ) (ψ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (weight w n ^ K) * ‖ψ n‖ₑ ^ 2

lemma sumPow_zero (ψ : (ι →₀ ℕ) → ℂ) : sumPow w 0 ψ = ∑' n, ‖ψ n‖ₑ ^ 2 := by
  simp [sumPow]

/-- `⟨ψ, dΓ(w)ᴷ⁺¹ ψ⟩ = ∑ᵢ (K choose i) ∑ⱼ wⱼⁱ⁺¹ ⟨aⱼ ψ, dΓ(w)ᴷ⁻ⁱ aⱼ ψ⟩`. -/
theorem sumPow_succ (hw : ∀ j, 0 ≤ w j) (K : ℕ) (ψ : (ι →₀ ℕ) → ℂ) :
    sumPow w (K + 1) ψ = ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ≥0∞) *
      ∑' j, ENNReal.ofReal (w j ^ (i + 1)) * sumPow w (K - i) (lower j ψ) := by
  have h0 : ∀ n : ι →₀ ℕ, 0 ≤ weight w n := weight_nonneg hw
  have h1 : sumPow w (K + 1) ψ =
      ∑' n, ENNReal.ofReal (weight w n) * (ENNReal.ofReal (weight w n ^ K) * ‖ψ n‖ₑ ^ 2) :=
    tsum_congr fun n => by rw [pow_succ', ENNReal.ofReal_mul (h0 n), mul_assoc]
  have h2 : ∀ (n : ι →₀ ℕ) j, ENNReal.ofReal (weight w (n + single j 1) ^ K) =
      ∑ i ∈ Finset.range (K + 1),
        (K.choose i : ℝ≥0∞) * (ENNReal.ofReal (w j ^ i) * ENNReal.ofReal (weight w n ^ (K - i))) :=
    fun n j => by
      rw [map_add, weight_single_one, add_comm, add_pow,
        ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg
          (mul_nonneg (pow_nonneg (hw j) _) (pow_nonneg (h0 n) _)) (Nat.cast_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (hw j) _) (pow_nonneg (h0 n) _)),
        ENNReal.ofReal_mul (pow_nonneg (hw j) _), ENNReal.ofReal_natCast, mul_comm]
  rw [h1, tsum_weight_mul hw]
  have h3 : ∀ j, ENNReal.ofReal (w j) *
      ∑' n, ENNReal.ofReal (weight w (n + single j 1) ^ K) * ‖lower j ψ n‖ₑ ^ 2 =
        ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ≥0∞) *
          (ENNReal.ofReal (w j ^ (i + 1)) * sumPow w (K - i) (lower j ψ)) := fun j => by
    simp only [h2, Finset.sum_mul]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumPow, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [pow_succ' (w j) i, ENNReal.ofReal_mul (hw j)]
    ring
  simp only [h3]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_congr rfl fun i _ => ENNReal.tsum_mul_left

/-! ### The product `Γ(w)` -/

/-- `∑ₙ (∏ⱼ wⱼ^{nⱼ}) |ψ(n)|²`, over the occupation numbers `n` with `N` particles. -/
def sumProd (w : ι → ℝ) (N : ℕ) (ψ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  ∑' n : ι →₀ ℕ, (if n.degree = N then ENNReal.ofReal (n.prod fun j k => w j ^ k) else 0) *
    ‖ψ n‖ₑ ^ 2

lemma sumProd_zero (ψ : (ι →₀ ℕ) → ℂ) : sumProd w 0 ψ = ‖ψ 0‖ₑ ^ 2 := by
  classical
  rw [sumProd, tsum_eq_single 0 fun n hn => by
    rw [ite_eq_right (mt (degree_eq_zero_iff n).1 hn), zero_mul]]
  simp

/-- `(N + 1) ⟨ψ, Γ(w) ψ⟩ = ∑ⱼ wⱼ ⟨aⱼ ψ, Γ(w) aⱼ ψ⟩`, for the part of `ψ` with `N + 1` particles. -/
theorem sumProd_succ (hw : ∀ j, 0 ≤ w j) (N : ℕ) (ψ : (ι →₀ ℕ) → ℂ) :
    ((N : ℝ≥0∞) + 1) * sumProd w (N + 1) ψ =
      ∑' j, ENNReal.ofReal (w j) * sumProd w N (lower j ψ) := by
  have h1 := tsum_weight_mul (w := fun _ : ι => (1 : ℝ)) (fun _ => zero_le_one) (fun n =>
    if n.degree = N + 1 then ENNReal.ofReal (n.prod fun j k => w j ^ k) else 0) ψ
  have h2 : ∀ n : ι →₀ ℕ, weight (fun _ : ι => (1 : ℝ)) n = n.degree := fun n => by
    rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
    simp
  rw [sumProd, ← ENNReal.tsum_mul_left]
  refine Eq.trans (tsum_congr fun n => ?_) (h1.trans (tsum_congr fun j => ?_))
  · rw [h2, ENNReal.ofReal_natCast]
    split_ifs with h
    · rw [h]
      push_cast
      rfl
    · simp
  · rw [ENNReal.ofReal_one, one_mul, sumProd, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h3 : (n + single j 1).prod (fun j k => w j ^ k) = w j * n.prod fun j k => w j ^ k := by
      rw [prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
        prod_single_index (h := fun j k => w j ^ k) (pow_zero _), pow_one, mul_comm]
    rw [map_add, degree_single, h3, ENNReal.ofReal_mul (hw j)]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> ring

/-- `∑ₙ (∏ⱼ wⱼ^{nⱼ}) |ψ(n)|²` is the sum over the numbers of particles. -/
lemma tsum_sumProd (ψ : (ι →₀ ℕ) → ℂ) : ∑' N, sumProd w N ψ =
    ∑' n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun j k => w j ^ k) * ‖ψ n‖ₑ ^ 2 := by
  simp only [sumProd]
  rw [_root_.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_right, tsum_eq_single n.degree fun N hN => ite_eq_right hN.symm,
    ite_eq_left rfl]

end Occupation
