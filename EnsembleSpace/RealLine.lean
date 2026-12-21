/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Boundedness

/-!
# The real line is not mixture complete

Example 13 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). The book shows on the real line, with the usual mixing
`p x + (1 - p) y`, that the partial mixtures of an infinite mixture can be bounded without
converging. With the weights `pᵢ = 2⁻ⁱ` and `xᵢ = (-1)ⁱ 2ⁱ`, `i ≥ 1`, the partial sums of `Σᵢ pᵢ xᵢ`
are `-1, 0, -1, 0, …`. So `ℝ` is not mixture complete in the sense of Definition 10
(`EnsembleSpace.BoundedMixtureComplete`), and this is seen without an entropy.

In Lean the index starts at `0`: `pᵢ = 2⁻¹ ^ (i + 1)` and `xᵢ = (-2) ^ (i + 1)`.

## Main results

* `EnsembleSpace.RealLine.partialMix_eq`: the partial mixtures;
* `EnsembleSpace.RealLine.not_boundedMixtureComplete`: **Example 13**.
-/

@[expose] public noncomputable section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace.RealLine

/-- The usual mixing of real numbers. -/
@[implicit_reducible]
def convexSpace : ConvexSpace ℝ ℝ := .ofModule

attribute [local instance] convexSpace

lemma mix_eq (p : I) (x y : ℝ) : mix p x y = p * x + (1 - p) * y := by
  rw [mix, convexCombPair_eq_sum, coe_symm_eq]
  rfl

lemma continuous_mix_real : Continuous fun q : I × ℝ × ℝ => mix q.1 q.2.1 q.2.2 := by
  simp only [mix_eq]
  fun_prop

/-- The numbers `xᵢ = (-2) ^ (i + 1)`. -/
def x (i : ℕ) : ℝ := (-2) ^ (i + 1)

/-- The partial mixtures are `-1 / Pₙ` for even `n` and `0` for odd `n`. -/
lemma partialMix_eq (n : ℕ) :
    Weights.halving.partialMix x n = (Weights.halving.P n)⁻¹ * if Even n then -1 else 0 := by
  have h1 := map_finMix (F := fun y : ℝ => y) (fun t a b => by rw [mix_eq, coe_symm_eq]) x
    (Finset.nonempty_range_add_one (n := n)) (p := Weights.halving)
      fun i _ => Weights.halving.pos i
  refine h1.trans ?_
  congr 1
  have h2 : ∀ i, Weights.halving i * x i = (-1) ^ (i + 1) := fun i => by
    rw [Weights.halving_apply, x, ← mul_pow]
    norm_num
  simp only [h2]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with hn | hn
    · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 hn.add_one
      rw [ite_eq_left hn, ite_eq_right this, hn.add_one.add_one.neg_one_pow]
      norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 hn), ite_eq_left hn.add_one,
        hn.add_one.add_one.neg_one_pow]
      norm_num

/-- **Example 13.** The real line with the usual mixing is not mixture complete: the partial
mixtures form a bounded set and do not converge. -/
theorem not_boundedMixtureComplete : ¬ BoundedMixtureComplete ℝ := by
  intro h
  have hP : ∀ n, 1 / 2 ≤ Weights.halving.P n := fun n => by
    have := Finset.single_le_sum (f := Weights.halving) (s := Finset.range (n + 1))
      (fun i _ => Weights.halving.nonneg i) (Finset.mem_range.2 n.succ_pos)
    rw [Weights.halving_apply, zero_add, pow_one] at this
    exact this
  have hle : ∀ n, 1 ≤ (Weights.halving.P n)⁻¹ ∧ (Weights.halving.P n)⁻¹ ≤ 2 := fun n =>
    ⟨(one_le_inv₀ (Weights.halving.P_pos n)).2 (Weights.halving.P_le_one n),
      inv_le_of_inv_le₀ (by norm_num) (by simpa using hP n)⟩
  have hb : range (Weights.halving.partialMix x) ⊆ Icc (-2) 0 := by
    rintro _ ⟨n, rfl⟩
    rw [partialMix_eq]
    obtain ⟨h1, h2⟩ := hle n
    split_ifs <;> constructor <;> linarith
  obtain ⟨m, hm⟩ := h Weights.halving x
    ⟨0, (isBoundedAround_of_isCompact continuous_mix_real isCompact_Icc 0).mono hb⟩
  have h1 : Tendsto (fun k => Weights.halving.partialMix x (2 * k)) atTop (𝓝 m) :=
    hm.comp (tendsto_id.const_mul_atTop' two_pos)
  have h2 : Tendsto (fun k => Weights.halving.partialMix x (2 * k + 1)) atTop (𝓝 m) :=
    hm.comp ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos))
  have h3 : m ≤ -1 := le_of_tendsto' h1 fun k => by
    rw [partialMix_eq, ite_eq_left (even_two_mul k)]
    linarith [(hle (2 * k)).1]
  have h4 : 0 ≤ m := ge_of_tendsto' h2 fun k => by
    rw [partialMix_eq, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), mul_zero]
  linarith

end EnsembleSpace.RealLine
