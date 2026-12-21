/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Order.Monotone.Basic

/-!
# Joining infinitely many finite chains

## Main results

* `Relation.TransGen.exists_chain`: the finite chain behind the transitive closure;
* `Relation.exists_seq_of_transGen`: if `x n` and `x (n + 1)` are joined by a finite chain for the
  relation `R n`, for all `n`, then these chains can be joined to one sequence.
-/

public section

namespace Relation

variable {α : Type*}

/-- The chain behind the transitive closure of a relation. -/
theorem TransGen.exists_chain {r : α → α → Prop} {a b : α} (h : TransGen r a b) :
    ∃ (L : ℕ) (c : ℕ → α), c 0 = a ∧ c (L + 1) = b ∧ ∀ i ≤ L, r (c i) (c (i + 1)) := by
  induction h with
  | @single b hab =>
    refine ⟨0, fun i ↦ i.casesOn a fun _ ↦ b, rfl, rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact hab
  | @tail b z _ hbz ih =>
    obtain ⟨L, c, h0, h1, hc⟩ := ih
    refine ⟨L + 1, fun i ↦ if i ≤ L + 1 then c i else z, by simp [h0], by simp, fun i hi ↦ ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · have h2 : ¬ L + 1 + 1 ≤ L + 1 := by omega
      simpa only [le_refl, ite_true, h2, ite_false, h1] using hbz
    · have h2 : i ≤ L + 1 := by omega
      have h3 : i + 1 ≤ L + 1 := by omega
      simpa [h2, h3] using hc i (by omega)

/-- If `x n` and `x (n + 1)` are joined by a finite chain for the relation `R n`, for all `n`, then
there is one sequence `y` that runs through all `x n` and whose steps are taken from these
chains: the `k`-th step from the chain with the number `φ k`. -/
theorem exists_seq_of_transGen {R : ℕ → α → α → Prop} {x : ℕ → α}
    (h : ∀ n, TransGen (R n) (x n) (x (n + 1))) :
    ∃ (y : ℕ → α) (φ : ℕ → ℕ), y 0 = x 0 ∧ Monotone φ ∧ (∀ n, ∃ k, φ k = n ∧ y k = x n) ∧
      ∀ k, R (φ k) (y k) (y (k + 1)) := by
  choose L c h0 h1 hc using fun n ↦ (h n).exists_chain
  -- the position `(n, i)`: the point `i` of the chain `n`
  let next : ℕ × ℕ → ℕ × ℕ := fun s ↦ if s.2 < L s.1 then (s.1, s.2 + 1) else (s.1 + 1, 0)
  let pos : ℕ → ℕ × ℕ := fun k ↦ next^[k] (0, 0)
  have hnext (k : ℕ) : pos (k + 1) = next (pos k) := Function.iterate_succ_apply' _ _ _
  have hle (k : ℕ) : (pos k).2 ≤ L (pos k).1 := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [hnext]
      by_cases hk : (pos k).2 < L (pos k).1
      · simp only [next, hk, ite_true]
        exact hk
      · simp [next, hk]
  refine ⟨fun k ↦ c (pos k).1 (pos k).2, fun k ↦ (pos k).1, h0 0, monotone_nat_of_le_succ
    fun k ↦ ?_, fun n ↦ ?_, fun k ↦ ?_⟩
  · simp only [hnext, next]
    split_ifs <;> simp
  · suffices H : ∃ k, pos k = (n, 0) by
      obtain ⟨k, hk⟩ := H
      exact ⟨k, by simp [hk], by simp [hk, h0]⟩
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      have hrun (i : ℕ) (hi : i ≤ L n) : pos (k + i) = (n, i) := by
        induction i with
        | zero => exact hk
        | succ i ih =>
          rw [← Nat.add_assoc, hnext, ih (by omega)]
          simp only [next]
          rw [ite_eq_left (by omega)]
      refine ⟨k + L n + 1, ?_⟩
      rw [hnext, hrun _ le_rfl]
      simp [next]
  · have hstep := hc (pos k).1 (pos k).2 (hle k)
    simp only [hnext, next]
    split_ifs with hk
    · exact hstep
    · have : (pos k).2 = L (pos k).1 := le_antisymm (hle k) (not_lt.1 hk)
      rw [this, h1] at hstep
      rwa [h0, this]

end Relation
