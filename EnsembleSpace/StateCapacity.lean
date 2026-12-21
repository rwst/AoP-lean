/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ConvexSupremum
public import EnsembleSpace.OrthogonalHull
import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# State capacity

The book's section *State capacity* (chapter *Ensemble spaces*). A classical distribution that is
uniform on a region of volume `V` has the entropy `S = log V`. So `exp S` counts the states over
which an ensemble is spread (`2 ^ S` in the book, with the entropy in bits). The *state capacity* of
a set `A` of ensembles is the largest such count that mixtures of elements of `A` reach.

Mixing two ensembles can at most add their counts of states,
`exp S(p a + p̄ b) ≤ exp S(a) + exp S(b)`, with equality exactly if `a` and `b` are orthogonal and
have the weights `p : p̄ = exp S(a) : exp S(b)`. This makes the state capacity subadditive, and
additive over orthogonal sets, like a measure over disjoint sets.

## Main definitions

* `EnsembleSpace.optimalWeight a b`: the weight `exp S(a) / (exp S(a) + exp S(b))`;
* `EnsembleSpace.stateCapacity A`: the state capacity, with values in `[0, ∞]`.

## Main results

* `EnsembleSpace.Orthogonal.entropy_mix_optimalWeight`, `EnsembleSpace.Orthogonal.entropy_mix_lt`:
  the optimal mixture of orthogonal ensembles;
* `EnsembleSpace.exp_entropy_mix_le`, `EnsembleSpace.exp_entropy_mix_eq_iff`;
* `EnsembleSpace.stateCapacity_sigmaHull`, `EnsembleSpace.stateCapacity_closedHull`;
* `EnsembleSpace.stateCapacity_union_le`, `EnsembleSpace.OrthogonalSets.stateCapacity_union`,
  `EnsembleSpace.tendsto_stateCapacity`: subadditivity, additivity over orthogonal sets, continuity
  from below;
* `EnsembleSpace.stateCapacity_iUnion_le`, `EnsembleSpace.stateCapacity_iUnion`: the same for
  countably many sets.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval
open scoped ENNReal Function

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {a b : X}
  {A B : Set X}

/-! ### Mixing two ensembles -/

/-- The weight `exp S(a) / (exp S(a) + exp S(b))`, for which the mixture of two orthogonal ensembles
`a` and `b` has the largest entropy. -/
def optimalWeight (a b : X) : I :=
  ⟨exp (entropy a) / (exp (entropy a) + exp (entropy b)), by positivity,
    div_le_one_of_le₀ (by linarith [exp_pos (entropy b)]) (by positivity)⟩

lemma coe_optimalWeight (a b : X) :
    (optimalWeight a b : ℝ) = exp (entropy a) / (exp (entropy a) + exp (entropy b)) := rfl

lemma optimalWeight_pos (a b : X) : 0 < (optimalWeight a b : ℝ) := by
  rw [coe_optimalWeight]
  positivity

lemma optimalWeight_lt_one (a b : X) : (optimalWeight a b : ℝ) < 1 := by
  rw [coe_optimalWeight, div_lt_one (by positivity)]
  linarith [exp_pos (entropy b)]

/-- The entropy of a mixture is at most `log (exp S(a) + exp S(b))`. -/
theorem entropy_mix_le_log (p : I) (a b : X) :
    entropy (mix p a b) ≤ log (exp (entropy a) + exp (entropy b)) :=
  (entropy_mix_le p a b).trans (coe_symm_eq p ▸ binEntropy_add_le_log_exp_add_exp p.2.1 p.2.2)

/-- **Optimal mixing of orthogonal ensembles**: with the optimal weight the mixture has the entropy
`log (exp S(a) + exp S(b))`. By `entropy_mix_le_log` this is the largest value. -/
theorem Orthogonal.entropy_mix_optimalWeight (h : Orthogonal a b) :
    entropy (mix (optimalWeight a b) a b) = log (exp (entropy a) + exp (entropy b)) := by
  rw [h, coe_symm_eq]
  exact (binEntropy_add_eq_log_exp_add_exp_iff (optimalWeight a b).2.1
    (optimalWeight a b).2.2).2 rfl

/-- **Subadditivity of the exponential entropy, the case of equality**: `a` and `b` are orthogonal
and `p` is the optimal weight. -/
theorem entropy_mix_eq_log_iff {p : I} :
    entropy (mix p a b) = log (exp (entropy a) + exp (entropy b)) ↔
      Orthogonal a b ∧ p = optimalWeight a b := by
  refine ⟨fun h ↦ ?_, by rintro ⟨h, rfl⟩; exact h.entropy_mix_optimalWeight⟩
  have h₁ := entropy_mix_le p a b
  have h₂ := binEntropy_add_le_log_exp_add_exp (x := entropy a) (y := entropy b) p.2.1 p.2.2
  rw [← coe_symm_eq] at h₂
  have hp : p = optimalWeight a b := Subtype.ext <|
    (binEntropy_add_eq_log_exp_add_exp_iff p.2.1 p.2.2).1 <| by
      rw [← coe_symm_eq]
      exact le_antisymm h₂ (h ▸ h₁)
  refine ⟨isOrthogonalFor_of_eq p a b (hp ▸ optimalWeight_pos a b) (hp ▸ optimalWeight_lt_one a b)
    (le_antisymm h₁ (h ▸ h₂)), hp⟩

/-- For orthogonal ensembles, every other weight gives a smaller entropy. -/
theorem Orthogonal.entropy_mix_lt (h : Orthogonal a b) {p : I} (hp : p ≠ optimalWeight a b) :
    entropy (mix p a b) < entropy (mix (optimalWeight a b) a b) := by
  rw [h.entropy_mix_optimalWeight]
  exact (entropy_mix_le_log p a b).lt_of_ne fun h' ↦ hp (entropy_mix_eq_log_iff.1 h').2

/-- **Subadditivity of the exponential entropy.** -/
theorem exp_entropy_mix_le (p : I) (a b : X) :
    exp (entropy (mix p a b)) ≤ exp (entropy a) + exp (entropy b) :=
  (le_log_iff_exp_le (by positivity)).1 (entropy_mix_le_log p a b)

/-- Equality holds if and only if `a` and `b` are orthogonal and `p` is the optimal weight. -/
theorem exp_entropy_mix_eq_iff {p : I} :
    exp (entropy (mix p a b)) = exp (entropy a) + exp (entropy b) ↔
      Orthogonal a b ∧ p = optimalWeight a b := by
  rw [← entropy_mix_eq_log_iff, ← exp_injective.eq_iff (b := log _), exp_log (by positivity)]

/-! ### State capacity -/

/-- The count of states `exp S(e)` of an ensemble, in `[0, ∞]`. -/
def stateCount (e : X) : ℝ≥0∞ := ENNReal.ofReal (exp (entropy e))

lemma stateCount_pos (e : X) : 0 < stateCount e := ENNReal.ofReal_pos.2 (exp_pos _)

lemma continuous_stateCount : Continuous (stateCount (X := X)) :=
  ENNReal.continuous_ofReal.comp (continuous_exp.comp continuous_entropy)

lemma stateCount_mix_le (p : I) (a b : X) :
    stateCount (mix p a b) ≤ stateCount a + stateCount b := by
  rw [stateCount, stateCount, stateCount, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (exp_entropy_mix_le p a b)

lemma Orthogonal.stateCount_mix (h : Orthogonal a b) :
    stateCount (mix (optimalWeight a b) a b) = stateCount a + stateCount b := by
  rw [stateCount, exp_entropy_mix_eq_iff.2 ⟨h, rfl⟩,
    ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, stateCount, stateCount]

/-- **The state capacity** of a set `A` of ensembles: the supremum of the counts of states `exp S`
over the convex hull of `A`, and `0` for the empty set. It is a convex supremum. -/
def stateCapacity (A : Set X) : ℝ≥0∞ := convexSupremum stateCount 0 A

lemma stateCapacity_le_iff {c : ℝ≥0∞} :
    stateCapacity A ≤ c ↔ ∀ e ∈ convexHull ℝ A, stateCount e ≤ c := by
  simp [stateCapacity, convexSupremum_le_iff]

lemma stateCount_le_stateCapacity (h : a ∈ convexHull ℝ A) : stateCount a ≤ stateCapacity A :=
  le_convexSupremum h

@[simp] lemma stateCapacity_empty : stateCapacity (∅ : Set X) = 0 := convexSupremum_empty

@[simp] lemma stateCapacity_singleton (a : X) : stateCapacity {a} = stateCount a :=
  le_antisymm (stateCapacity_le_iff.2 fun e he ↦ by
    rw [convexHull_singleton, mem_singleton_iff] at he
    rw [he]) (stateCount_le_stateCapacity (subset_convexHull_self rfl))

@[simp] lemma stateCapacity_eq_zero_iff : stateCapacity A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  by_contra! hA
  obtain ⟨a, ha⟩ := hA
  exact ((stateCount_pos a).trans_le
    (stateCount_le_stateCapacity (subset_convexHull_self ha))).ne' h

@[simp] theorem stateCapacity_convexHull (A : Set X) :
    stateCapacity (convexHull ℝ A) = stateCapacity A := convexSupremum_convexHull A

@[simp] theorem stateCapacity_sigmaHull (A : Set X) :
    stateCapacity (sigmaHull A) = stateCapacity A :=
  convexSupremum_sigmaHull continuous_stateCount A

@[simp] theorem stateCapacity_closedHull (A : Set X) :
    stateCapacity (closedHull A) = stateCapacity A :=
  convexSupremum_closedHull continuous_stateCount A

/-- **The state capacity is increasing.** -/
theorem monotone_stateCapacity : Monotone (stateCapacity (X := X)) := monotone_convexSupremum

/-- **The state capacity is subadditive.** -/
theorem stateCapacity_union_le (A B : Set X) :
    stateCapacity (A ∪ B) ≤ stateCapacity A + stateCapacity B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  refine stateCapacity_le_iff.2 fun e he ↦ ?_
  obtain ⟨p, a, ha, b, hb, rfl⟩ := (mem_convexHull_union_iff_mix hA hB).1 he
  exact (stateCount_mix_le p a b).trans
    (add_le_add (stateCount_le_stateCapacity ha) (stateCount_le_stateCapacity hb))

/-- **The state capacity is additive over orthogonal sets.** -/
theorem OrthogonalSets.stateCapacity_union (h : OrthogonalSets A B) :
    stateCapacity (A ∪ B) = stateCapacity A + stateCapacity B := by
  refine le_antisymm (stateCapacity_union_le A B) ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  rw [stateCapacity, stateCapacity, convexSupremum_of_nonempty (fun _ ↦ zero_le) hA,
    convexSupremum_of_nonempty (fun _ ↦ zero_le) hB]
  refine ENNReal.biSup_add_biSup_le (hA.mono (subset_convexHull_self))
    (hB.mono (subset_convexHull_self)) fun a ha b hb ↦ ?_
  rw [← (h.convexHull a ha b hb).stateCount_mix]
  exact stateCount_le_stateCapacity ((mem_convexHull_union_iff_mix hA hB).2 ⟨_, a, ha, b, hb, rfl⟩)

/-- **The state capacity is continuous from below.** -/
theorem tendsto_stateCapacity {A : ℕ → Set X} (hA : Monotone A) :
    Tendsto (fun i ↦ stateCapacity (A i)) atTop (𝓝 (stateCapacity (⋃ i, A i))) :=
  tendsto_convexSupremum hA

/-- The state capacity is countably subadditive, so it is an outer measure on the set of
ensembles. -/
theorem stateCapacity_iUnion_le (A : ℕ → Set X) :
    stateCapacity (⋃ i, A i) ≤ ∑' i, stateCapacity (A i) :=
  convexSupremum_iUnion_le_tsum stateCapacity_union_le A

/-- The state capacity is additive over a finite family of pairwise orthogonal sets. -/
theorem stateCapacity_biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (h : (s : Set ι).Pairwise (OrthogonalSets on A)) :
    stateCapacity (⋃ i ∈ s, A i) = ∑ i ∈ s, stateCapacity (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, pairwise_insert] at h
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, OrthogonalSets.stateCapacity_union,
      ih h.1]
    intro a ha b hb
    obtain ⟨k, hk, hb⟩ := mem_iUnion₂.1 hb
    exact (h.2 k hk fun hik ↦ hi (hik ▸ hk)).1 a ha b hb

/-- **The state capacity is countably additive over pairwise orthogonal sets.** -/
theorem stateCapacity_iUnion {A : ℕ → Set X} (h : Pairwise (OrthogonalSets on A)) :
    stateCapacity (⋃ i, A i) = ∑' i, stateCapacity (A i) := by
  refine le_antisymm (stateCapacity_iUnion_le A) (tsum_le_of_sum_le' zero_le fun s ↦ ?_)
  rw [← stateCapacity_biUnion_finset s (h.set_pairwise _)]
  exact monotone_stateCapacity (iUnion₂_subset_iUnion _ _)

end EnsembleSpace
