/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance
import EnsembleSpace.FiniteClassical.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The mixing distance of the finite classical space

Proposition 16 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), classical
case with finitely many outcomes: the mixing distance is the total variation distance
`D(a, b) = ½ ∑ᵢ |aᵢ - bᵢ|`, the infimum in its definition is attained, and `D` is the largest
difference `a(A) - b(A)` of the probabilities that the two distributions give to an event `A`,
reached for `A = {i | aᵢ > bᵢ}`.

The proof is the note's. If `a ⊕ₖ c = b ⊕ₖ d`, then `aᵢ + k cᵢ = bᵢ + k dᵢ`, so
`k dᵢ ≥ (aᵢ - bᵢ)⁺` and, summing, `k ≥ ∑ᵢ (aᵢ - bᵢ)⁺ = T`. For `k = T > 0` the distributions
`c = (b - a)⁺ / T` and `d = (a - b)⁺ / T` hide the difference, since
`a + (b - a)⁺ = max a b = b + (a - b)⁺`.

The statements use only the convex structure: the mixing distance does not involve the entropy.

## Main definitions

* `EnsembleSpace.FiniteClassical.tvDist`: the total variation distance.

## Main results

* `EnsembleSpace.FiniteClassical.mixingDistance_eq_tvDist`: `D(a, b) = ½ ∑ᵢ |aᵢ - bᵢ|`;
* `EnsembleSpace.FiniteClassical.hides_mixingDistance`: the infimum is attained;
* `EnsembleSpace.FiniteClassical.isGreatest_sum_sub`: `D(a, b) = max_A (a(A) - b(A))`.
-/

@[expose] public noncomputable section

open Convexity Set

namespace EnsembleSpace.FiniteClassical

variable {α : Type*} [Fintype α]

/-- The total variation distance `½ ∑ᵢ |aᵢ - bᵢ|` of two distributions on a finite set. -/
def tvDist (a b : StdSimplex ℝ α) : ℝ := (∑ i, |a.weights i - b.weights i|) / 2

lemma tvDist_nonneg (a b : StdSimplex ℝ α) : 0 ≤ tvDist a b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two

lemma tvDist_comm (a b : StdSimplex ℝ α) : tvDist a b = tvDist b a := by
  simp only [tvDist, abs_sub_comm]

lemma eq_of_tvDist_eq_zero {a b : StdSimplex ℝ α} (h : tvDist a b = 0) : a = b := by
  have h' : ∑ i, |a.weights i - b.weights i| = 0 := by
    rw [tvDist] at h
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h'
  exact StdSimplex.ext (Finsupp.ext fun i ↦ sub_eq_zero.1 (abs_eq_zero.1 (h' i (by simp))))

private lemma max_sub_sub_max (x y : ℝ) : max (x - y) 0 - max (y - x) 0 = x - y := by
  rcases le_total x y with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private lemma abs_sub_eq_max_add_max (x y : ℝ) : |x - y| = max (x - y) 0 + max (y - x) 0 := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- The positive parts of `a - b` and of `b - a` have the same total mass. -/
lemma sum_max_sub_comm (a b : StdSimplex ℝ α) :
    ∑ i, max (a.weights i - b.weights i) 0 = ∑ i, max (b.weights i - a.weights i) 0 := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
    max_sub_sub_max (a.weights i) (b.weights i)
  simp only [Finset.sum_sub_distrib, StdSimplex.total_of_fintype, sub_self] at h
  linarith

/-- The total variation distance is the mass of the positive part of `a - b`. -/
lemma tvDist_eq_sum_max (a b : StdSimplex ℝ α) :
    tvDist a b = ∑ i, max (a.weights i - b.weights i) 0 := by
  rw [tvDist, Finset.sum_congr rfl fun i _ ↦ abs_sub_eq_max_add_max (a.weights i) (b.weights i),
    Finset.sum_add_distrib, ← sum_max_sub_comm]
  ring

/-- A dilution that hides the difference of `a` and `b` is at least their total variation
distance. -/
lemma tvDist_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : StdSimplex ℝ α} (h : Hides k a b) :
    tvDist a b ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have hi (i : α) : a.weights i + k * c.weights i = b.weights i + k * d.weights i := by
    have h' := congrArg (fun w : StdSimplex ℝ α ↦ w.weights i) h
    simp only [weights_dilute hk, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h'
    have h1k : (1 + k)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    exact mul_left_cancel₀ h1k (by linear_combination h')
  rw [tvDist_eq_sum_max]
  calc ∑ i, max (a.weights i - b.weights i) 0 ≤ ∑ i, k * d.weights i :=
        Finset.sum_le_sum fun i _ ↦ max_le
          (by linarith [hi i, mul_nonneg hk (c.weights_nonneg i)])
          (mul_nonneg hk (d.weights_nonneg i))
    _ = k := by rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]

/-- The total variation distance hides the difference: with `T = D(a, b) > 0`,
`a ⊕_T ((b - a)⁺ / T) = b ⊕_T ((a - b)⁺ / T)`. -/
lemma hides_tvDist (a b : StdSimplex ℝ α) : Hides (tvDist a b) a b := by
  rcases (tvDist_nonneg a b).eq_or_lt with hT | hT
  · rw [← hT, eq_of_tvDist_eq_zero hT.symm]
    exact hides_zero_self b
  set T := tvDist a b with hTdef
  have hsum (u v : StdSimplex ℝ α) (huv : tvDist u v = T) :
      ∑ i, max (u.weights i - v.weights i) 0 / T = 1 := by
    rw [← Finset.sum_div, ← tvDist_eq_sum_max, huv, div_self hT.ne']
  have hc := hsum b a (by rw [tvDist_comm])
  have hd := hsum a b rfl
  refine ⟨ofFun _ (fun i ↦ div_nonneg (le_max_right _ _) hT.le) hc,
    ofFun _ (fun i ↦ div_nonneg (le_max_right _ _) hT.le) hd,
    StdSimplex.ext (Finsupp.ext fun i ↦ ?_)⟩
  simp only [weights_dilute hT.le, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    weights_ofFun]
  have e (x : ℝ) : T * (1 + T)⁻¹ * (x / T) = (1 + T)⁻¹ * x := by
    field_simp
  rw [e, e]
  have key : a.weights i + max (b.weights i - a.weights i) 0 =
      b.weights i + max (a.weights i - b.weights i) 0 := by
    linarith [max_sub_sub_max (a.weights i) (b.weights i)]
  linear_combination (1 + T)⁻¹ * key

/-- **Proposition 16**, classical case with finitely many outcomes: the mixing distance is the
total variation distance. -/
theorem mixingDistance_eq_tvDist (a b : StdSimplex ℝ α) : mixingDistance a b = tvDist a b :=
  le_antisymm (mixingDistance_le_of_hides (tvDist_nonneg a b) (hides_tvDist a b))
    (le_csInf (nonempty_hides a b) fun _ hk ↦ tvDist_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (a b : StdSimplex ℝ α) : Hides (mixingDistance a b) a b := by
  rw [mixingDistance_eq_tvDist]
  exact hides_tvDist a b

/-- The difference of the probabilities of an event is at most the mixing distance. -/
lemma sum_sub_le_mixingDistance (a b : StdSimplex ℝ α) (A : Finset α) :
    ∑ i ∈ A, (a.weights i - b.weights i) ≤ mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_sum_max]
  calc ∑ i ∈ A, (a.weights i - b.weights i) ≤ ∑ i ∈ A, max (a.weights i - b.weights i) 0 :=
        Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
    _ ≤ ∑ i, max (a.weights i - b.weights i) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun _ _ _ ↦ le_max_right _ _

/-- The event `{i | aᵢ > bᵢ}` reaches the mixing distance. -/
lemma sum_filter_sub_eq_mixingDistance (a b : StdSimplex ℝ α) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ b.weights i < a.weights i), (a.weights i - b.weights i) =
      mixingDistance a b := by
  rw [mixingDistance_eq_tvDist, tvDist_eq_sum_max, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_lt.1 h])).symm

/-- **Proposition 16**, last statement: `D(a, b)` is the largest difference of the probabilities
that `a` and `b` give to a single event. -/
theorem isGreatest_sum_sub (a b : StdSimplex ℝ α) :
    IsGreatest (range fun A : Finset α ↦ ∑ i ∈ A, (a.weights i - b.weights i))
      (mixingDistance a b) :=
  ⟨⟨_, sum_filter_sub_eq_mixingDistance a b⟩, by
    rintro _ ⟨A, rfl⟩
    exact sum_sub_le_mixingDistance a b A⟩

end EnsembleSpace.FiniteClassical
