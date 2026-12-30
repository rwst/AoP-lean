/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QFT.FreeField.WickCombinatorics

/-!
# The pairings of `n + 2` points

A pairing of the points `0, …, n - 1` joins every point with another one, its mate
(`QFT.ChordPairing n` of the library on axiomatic quantum field theory, see `lakefile.toml`). Two
of its pairs cross if exactly one end of one lies between the ends of the other;
`QFT.ChordPairing.cross` counts the crossing pairs. For a function `K` of two arguments and a
sign `η`, the library defines the sum over the pairings

`QFT.wickPairingSum η K n z = ∑_P η^{cross P} ∏_{(a, b) ∈ P, a < b} K(z a, z b)`.

This file proves the expansion of that sum with respect to the mate of the first point. A pairing
of `n + 2` points is a point `j + 1`, the mate of `0`, and a pairing of the other `n` points. The
pair `(0, j + 1)` crosses the pairs that have exactly one end among the `j` points between `0` and
`j + 1`. The number of these pairs has the parity of `j`, because the other pairs take those points
two at a time. So for `η = ±1`

`wickPairingSum η K (n + 2) z = ∑_{j ≤ n} η^j K(z 0, z (j + 1)) wickPairingSum η K n (z ∘ skip j)`,

where `skip j` lists the points other than `0` and `j + 1` in their order.

## Main definitions

* `skip j`: the points of `Fin (n + 2)` other than `0` and `j + 1`;
* `insertPair j P`: the pairing of `n + 2` points with the pair `(0, j + 1)` and the pairs of `P`;
* `removePair P hj`: the pairing of the other `n` points, for a pairing `P` with the pair
  `(0, j + 1)`.

## Main results

* `bijective_insertPair`: every pairing of `n + 2` points is `insertPair j P` for exactly one `j`
  and one `P`;
* `cross_insertPair`, `pow_cross_insertPair`: the crossings of `insertPair j P`, and
  `η^{cross} = η^j η^{cross P}` for `η = ±1`;
* `wickPairingSum_succ_succ`: the expansion of the sum over the pairings;
* `wickPairingSum_zero`, `wickPairingSum_one`, `wickPairingSum_two`: the sums for at most two
  points;
* `wickPairingSum_mul`: a factor `a(x) a(y)` of `K(x, y)` gives the factor `∏ᵢ a(z i)`.
-/

open QFT Function

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

variable {n : ℕ} {M : Type*}

/-! ### The points other than `0` and `j + 1` -/

/-- The `i`-th of the points of `Fin (n + 2)` other than `0` and `j + 1`. -/
def skip (j : Fin (n + 1)) (i : Fin n) : Fin (n + 2) := (j.succAbove i).succ

lemma skip_ne_zero (j : Fin (n + 1)) (i : Fin n) : skip j i ≠ 0 := Fin.succ_ne_zero _

lemma skip_pos (j : Fin (n + 1)) (i : Fin n) : 0 < skip j i := Fin.succ_pos _

lemma skip_ne_succ (j : Fin (n + 1)) (i : Fin n) : skip j i ≠ j.succ := fun h =>
  Fin.succAbove_ne j i (Fin.succ_injective _ h)

lemma skip_injective (j : Fin (n + 1)) : Injective (skip j) := fun _ _ h =>
  Fin.succAbove_right_injective (Fin.succ_injective _ h)

lemma skip_lt_skip_iff {j : Fin (n + 1)} {a b : Fin n} : skip j a < skip j b ↔ a < b := by
  rw [skip, skip, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]

/-- The points before `j + 1` are the first `j` of them. -/
lemma skip_lt_succ_iff {j : Fin (n + 1)} {i : Fin n} : skip j i < j.succ ↔ (i : ℕ) < j := by
  rw [skip, Fin.succ_lt_succ_iff, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def, Fin.val_castSucc]

lemma succ_lt_skip_iff {j : Fin (n + 1)} {i : Fin n} : j.succ < skip j i ↔ (j : ℕ) ≤ i := by
  rw [skip, Fin.succ_lt_succ_iff, Fin.lt_succAbove_iff_le_castSucc, Fin.le_def, Fin.val_castSucc]

lemma eq_zero_or_eq_succ_or_eq_skip (j : Fin (n + 1)) (x : Fin (n + 2)) :
    x = 0 ∨ x = j.succ ∨ ∃ i, x = skip j i := by
  obtain rfl | ⟨y, rfl⟩ := Fin.eq_zero_or_eq_succ x
  · exact .inl rfl
  · by_cases hy : y = j
    · exact .inr (.inl (by rw [hy]))
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hy
      exact .inr (.inr ⟨i, by rw [skip, hi]⟩)

lemma not_exists_skip_eq_zero (j : Fin (n + 1)) : ¬∃ i, skip j i = 0 := fun ⟨i, hi⟩ =>
  skip_ne_zero j i hi

lemma not_exists_skip_eq_succ (j : Fin (n + 1)) : ¬∃ i, skip j i = j.succ := fun ⟨i, hi⟩ =>
  skip_ne_succ j i hi

/-- A product over `n + 2` points: the points `0` and `j + 1`, and the others. -/
@[to_additive /-- A sum over `n + 2` points: the points `0` and `j + 1`, and the others. -/]
lemma prod_univ_skip [CommMonoid M] (j : Fin (n + 1)) (f : Fin (n + 2) → M) :
    ∏ x, f x = f 0 * (f j.succ * ∏ i, f (skip j i)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j]
  rfl

/-! ### A pair added to a pairing -/

/-- The mate of a point in `insertPair j P`. -/
def insertMate (j : Fin (n + 1)) (P : ChordPairing n) : Fin (n + 2) → Fin (n + 2) :=
  extend (skip j) (fun i => skip j (P.mate i)) fun x => if x = 0 then j.succ else 0

lemma insertMate_zero (j : Fin (n + 1)) (P : ChordPairing n) : insertMate j P 0 = j.succ := by
  rw [insertMate, extend_apply' _ _ _ (not_exists_skip_eq_zero j), ite_eq_left rfl]

lemma insertMate_succ (j : Fin (n + 1)) (P : ChordPairing n) : insertMate j P j.succ = 0 := by
  rw [insertMate, extend_apply' _ _ _ (not_exists_skip_eq_succ j),
    ite_eq_right (Fin.succ_ne_zero j)]

lemma insertMate_skip (j : Fin (n + 1)) (P : ChordPairing n) (i : Fin n) :
    insertMate j P (skip j i) = skip j (P.mate i) :=
  (skip_injective j).extend_apply _ _ i

lemma involutive_insertMate (j : Fin (n + 1)) (P : ChordPairing n) :
    Involutive (insertMate j P) := fun x => by
  obtain rfl | rfl | ⟨i, rfl⟩ := eq_zero_or_eq_succ_or_eq_skip j x
  · rw [insertMate_zero, insertMate_succ]
  · rw [insertMate_succ, insertMate_zero]
  · rw [insertMate_skip, insertMate_skip, P.mate_mate]

/-- The pairing of `n + 2` points with the pair `(0, j + 1)`, in which the other `n` points are
paired as in `P`. -/
def insertPair (j : Fin (n + 1)) (P : ChordPairing n) : ChordPairing (n + 2) where
  mate := (involutive_insertMate j P).toPerm _
  involutive := involutive_insertMate j P
  ne_self x := by
    change insertMate j P x ≠ x
    obtain rfl | rfl | ⟨i, rfl⟩ := eq_zero_or_eq_succ_or_eq_skip j x
    · rw [insertMate_zero]
      exact Fin.succ_ne_zero j
    · rw [insertMate_succ]
      exact (Fin.succ_ne_zero j).symm
    · rw [insertMate_skip]
      exact fun h => P.ne_self i (skip_injective j h)

@[simp] lemma insertPair_mate_zero (j : Fin (n + 1)) (P : ChordPairing n) :
    (insertPair j P).mate 0 = j.succ := insertMate_zero j P

@[simp] lemma insertPair_mate_succ (j : Fin (n + 1)) (P : ChordPairing n) :
    (insertPair j P).mate j.succ = 0 := insertMate_succ j P

@[simp] lemma insertPair_mate_skip (j : Fin (n + 1)) (P : ChordPairing n) (i : Fin n) :
    (insertPair j P).mate (skip j i) = skip j (P.mate i) := insertMate_skip j P i

/-! ### The pair of the first point removed -/

section Remove

variable (P : ChordPairing (n + 2)) {j : Fin (n + 1)} (hj : P.mate 0 = j.succ)

include hj in
lemma exists_skip_eq_mate (i : Fin n) : ∃ i', skip j i' = P.mate (skip j i) := by
  obtain h | h | ⟨i', h⟩ := eq_zero_or_eq_succ_or_eq_skip j (P.mate (skip j i))
  · exact absurd (by rw [← P.mate_mate (skip j i), h, hj]) (skip_ne_succ j i)
  · exact absurd (P.mate.injective (h.trans hj.symm)) (skip_ne_zero j i)
  · exact ⟨i', h.symm⟩

/-- The mate of a point in `removePair P hj`. -/
def removeMate (i : Fin n) : Fin n := (exists_skip_eq_mate P hj i).choose

lemma skip_removeMate (i : Fin n) : skip j (removeMate P hj i) = P.mate (skip j i) :=
  (exists_skip_eq_mate P hj i).choose_spec

lemma involutive_removeMate : Involutive (removeMate P hj) := fun i =>
  skip_injective j (by rw [skip_removeMate, skip_removeMate, P.mate_mate])

/-- The pairing of the `n` points other than `0` and its mate `j + 1`. -/
def removePair : ChordPairing n where
  mate := (involutive_removeMate P hj).toPerm _
  involutive := involutive_removeMate P hj
  ne_self i h := P.ne_self (skip j i) (by
    rw [← skip_removeMate P hj]
    exact congrArg (skip j) h)

lemma skip_removePair_mate (i : Fin n) :
    skip j ((removePair P hj).mate i) = P.mate (skip j i) := skip_removeMate P hj i

theorem insertPair_removePair : insertPair j (removePair P hj) = P := by
  refine ChordPairing.ext (Equiv.ext fun x => ?_)
  obtain rfl | rfl | ⟨i, rfl⟩ := eq_zero_or_eq_succ_or_eq_skip j x
  · rw [insertPair_mate_zero, hj]
  · rw [insertPair_mate_succ, ← hj, P.mate_mate]
  · rw [insertPair_mate_skip, skip_removePair_mate]

end Remove

/-- **Every pairing of `n + 2` points** is `insertPair j P` for exactly one `j` and one `P`. -/
theorem bijective_insertPair :
    Bijective fun p : Fin (n + 1) × ChordPairing n => insertPair p.1 p.2 := by
  refine ⟨fun ⟨j, P⟩ ⟨j', P'⟩ h => ?_, fun Q => ?_⟩
  · have h0 : j = j' := Fin.succ_injective _ (by
      have h1 := congrArg (fun R : ChordPairing (n + 2) => R.mate 0) h
      simpa using h1)
    subst h0
    refine Prod.ext rfl (ChordPairing.ext (Equiv.ext fun i => skip_injective j ?_))
    have h1 := congrArg (fun R : ChordPairing (n + 2) => R.mate (skip j i)) h
    simpa using h1
  · have hj : Q.mate 0 = ((Q.mate 0).pred (Q.ne_self 0)).succ := (Fin.succ_pred _ _).symm
    exact ⟨(_, removePair Q hj), insertPair_removePair Q hj⟩

/-- A sum over the pairings of `n + 2` points, by the mate `j + 1` of the first point. -/
theorem sum_chordPairing_succ_succ [AddCommMonoid M] (f : ChordPairing (n + 2) → M) :
    ∑ Q, f Q = ∑ j : Fin (n + 1), ∑ P : ChordPairing n, f (insertPair j P) := by
  rw [← Fintype.sum_prod_type' fun j P => f (insertPair j P)]
  exact (Fintype.sum_bijective _ bijective_insertPair _ _ fun _ => rfl).symm

/-! ### The pairs and the crossings of `insertPair j P` -/

/-- A product over the pairs of a pairing, as a product over the points before their mates. -/
lemma prod_chord_eq [CommMonoid M] {k : ℕ} (Q : ChordPairing k) (g : Fin k → M) :
    ∏ c : Q.Chord, g c.1 = ∏ x : Fin k, if x < Q.mate x then g x else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype _ (by simp) g).symm

/-- The pairs of `insertPair j P` are `(0, j + 1)` and the pairs of `P`. -/
theorem prod_chord_insertPair [CommMonoid M] (j : Fin (n + 1)) (P : ChordPairing n)
    (G : Fin (n + 2) → Fin (n + 2) → M) :
    ∏ c : (insertPair j P).Chord, G c.1 ((insertPair j P).mate c.1) =
      G 0 j.succ * ∏ c : P.Chord, G (skip j c.1) (skip j (P.mate c.1)) := by
  rw [prod_chord_eq (insertPair j P) fun x => G x ((insertPair j P).mate x),
    prod_chord_eq P fun i => G (skip j i) (skip j (P.mate i)), prod_univ_skip j]
  simp only [insertPair_mate_zero, insertPair_mate_succ, insertPair_mate_skip, skip_lt_skip_iff,
    Fin.succ_pos, Fin.not_lt_zero, ite_true, ite_false, one_mul]

/-- The left ends of the pairs of `P` that cross the pair `(0, j + 1)` in `insertPair j P`: the
points among the first `j` whose mate is not. -/
def straddle (j : Fin (n + 1)) (P : ChordPairing n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i : ℕ) < j ∧ (j : ℕ) ≤ P.mate i

/-- The crossings of `insertPair j P`: those with the pair `(0, j + 1)`, and those of `P`. -/
theorem cross_insertPair (j : Fin (n + 1)) (P : ChordPairing n) :
    (insertPair j P).cross = (straddle j P).card + P.cross := by
  rw [ChordPairing.cross, ChordPairing.cross, straddle, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_univ_skip j]
  simp only [sum_univ_skip j, insertPair_mate_zero, insertPair_mate_succ, insertPair_mate_skip,
    skip_lt_skip_iff, skip_lt_succ_iff, succ_lt_skip_iff, skip_pos, Fin.not_lt_zero, lt_irrefl,
    false_and, and_false, true_and, ite_false, Finset.sum_const_zero, add_zero, zero_add]

/-- The number of pairs that cross `(0, j + 1)` has the parity of `j`. -/
theorem pow_card_straddle {η : ℂ} (hη : η = 1 ∨ η = -1) (j : Fin (n + 1)) (P : ChordPairing n) :
    η ^ (straddle j P).card = η ^ (j : ℕ) := by
  have hηη : η * η = 1 := by
    rcases hη with rfl | rfl <;> norm_num
  set L : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < j with hL
  have h1 : straddle j P = L.filter fun i => (j : ℕ) ≤ P.mate i := by
    rw [straddle, hL, Finset.filter_filter]
  have h2 : η ^ (L.filter fun i => ¬(j : ℕ) ≤ P.mate i).card = 1 := by
    rw [← Finset.prod_const]
    refine Finset.prod_involution (fun i _ => P.mate i) (fun _ _ => hηη)
      (fun i _ _ => P.ne_self i) (fun i hi => ?_) (fun i _ => P.mate_mate i)
    simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and, not_le, P.mate_mate] at hi ⊢
    exact ⟨hi.2, hi.1⟩
  have h3 : (L.filter fun i => (j : ℕ) ≤ P.mate i).card +
      (L.filter fun i => ¬(j : ℕ) ≤ P.mate i).card = j := by
    rw [Finset.card_filter_add_card_filter_not, hL, Fin.card_filter_val_lt,
      min_eq_right (Nat.lt_succ_iff.1 j.2)]
  calc η ^ (straddle j P).card
      = η ^ ((L.filter fun i => (j : ℕ) ≤ P.mate i).card +
          (L.filter fun i => ¬(j : ℕ) ≤ P.mate i).card) := by rw [pow_add, h2, mul_one, h1]
    _ = η ^ (j : ℕ) := congrArg (η ^ ·) h3

theorem pow_cross_insertPair {η : ℂ} (hη : η = 1 ∨ η = -1) (j : Fin (n + 1))
    (P : ChordPairing n) : η ^ (insertPair j P).cross = η ^ (j : ℕ) * η ^ P.cross := by
  rw [cross_insertPair, pow_add, pow_card_straddle hη]

/-! ### The sum over the pairings -/

variable {X : Type*}

/-- **The sum over the pairings of `n + 2` points**, by the mate `j + 1` of the first point. -/
theorem wickPairingSum_succ_succ {η : ℂ} (hη : η = 1 ∨ η = -1) (K : X → X → ℂ)
    (z : Fin (n + 2) → X) :
    wickPairingSum η K (n + 2) z = ∑ j : Fin (n + 1),
      η ^ (j : ℕ) * K (z 0) (z j.succ) * wickPairingSum η K n fun i => z (skip j i) := by
  rw [wickPairingSum, sum_chordPairing_succ_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wickPairingSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pow_cross_insertPair hη, prod_chord_insertPair j P fun a b => K (z a) (z b)]
  ring

/-- No point: the empty pairing. -/
theorem wickPairingSum_zero (η : ℂ) (K : X → X → ℂ) (z : Fin 0 → X) :
    wickPairingSum η K 0 z = 1 := by
  rw [wickPairingSum, Fintype.sum_unique]
  change η ^ ChordPairing.zeroPairing.cross * _ = 1
  rw [ChordPairing.cross_zero, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]

/-- One point has no pairing. -/
theorem wickPairingSum_one (η : ℂ) (K : X → X → ℂ) (z : Fin 1 → X) :
    wickPairingSum η K 1 z = 0 := by
  have := ChordPairing.isEmpty_of_odd (n := 1) odd_one
  rw [wickPairingSum, Finset.univ_eq_empty, Finset.sum_empty]

/-- Two points have one pairing. -/
theorem wickPairingSum_two (η : ℂ) (K : X → X → ℂ) (z : Fin 2 → X) :
    wickPairingSum η K 2 z = K (z 0) (z 1) := by
  have h0 : (default : ChordPairing 2).mate 0 = 1 := Equiv.swap_apply_left 0 1
  have h1 : (default : ChordPairing 2).mate 1 = 0 := Equiv.swap_apply_right 0 1
  have hc : (default : ChordPairing 2).cross = 0 := ChordPairing.cross_two
  rw [wickPairingSum, Fintype.sum_unique, hc, pow_zero, one_mul,
    prod_chord_eq default fun x => K (z x) (z ((default : ChordPairing 2).mate x)),
    Fin.prod_univ_two, h0, h1, ite_eq_left (by decide), ite_eq_right (by decide), mul_one]

/-- A factor `a(x) a(y)` of `K(x, y)` gives the factor `∏ᵢ a(z i)` of the sum. -/
theorem wickPairingSum_mul (η : ℂ) (a : X → ℂ) (K : X → X → ℂ) (z : Fin n → X) :
    wickPairingSum η (fun x y => a x * a y * K x y) n z =
      (∏ i, a (z i)) * wickPairingSum η K n z := by
  rw [wickPairingSum, wickPairingSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, ← P.prod_univ_eq_prod_chord fun i => a (z i)]
  ring

end QuantumEnsembles.FreeField
