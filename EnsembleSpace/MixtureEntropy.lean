/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.InfiniteMixture
import Mathlib.Algebra.BigOperators.Field

/-!
# The entropy of mixtures

For a finite mixture `m_s = Σ_{i ∈ s} qᵢ eᵢ` with `qᵢ = pᵢ / P_s > 0`, the axioms of the entropy
give (the note on ensemble space completeness, `book-problems/ES4/ES4.tex`, Proposition 11)
`Σᵢ qᵢ S(eᵢ) ≤ S(m_s) ≤ H(q) + Σᵢ qᵢ S(eᵢ)`, where `H(q) = Σᵢ -qᵢ log qᵢ` is the Shannon entropy
in nats. Equality holds on the right if and only if the `eᵢ` are pairwise orthogonal.

For an infinite mixture `Σᵢ pᵢ eᵢ`: if it converges, the `eᵢ` are pairwise orthogonal and their
entropies are bounded below, then `H(p) < ∞` (Corollary 12). If `H(p) < ∞` and
`Σᵢ pᵢ |S(eᵢ)| < ∞`, the entropies of the partial mixtures converge, to a value between
`Σᵢ pᵢ S(eᵢ)` and `H(p) + Σᵢ pᵢ S(eᵢ)` (Proposition 13); the mixture itself need not converge.

## Main results

* `EnsembleSpace.orthogonal_finMix_iff`: `x ⊥ m_s` if and only if `x ⊥ eᵢ` for all `i ∈ s`.
* `EnsembleSpace.sum_mul_entropy_le_entropy_finMix`: the lower bound (concavity).
* `EnsembleSpace.entropy_finMix_le`: the upper bound.
* `EnsembleSpace.entropy_finMix_eq_iff`: equality in the upper bound holds if and only if the `eᵢ`
  are pairwise orthogonal.
* `EnsembleSpace.abs_mul_entropy_finMix_le`: a bound on `S(m_u)` uniform in the finite set `u`.
* `EnsembleSpace.Weights.summable_negMulLog_of_hasMixture`: Corollary 12.
* `EnsembleSpace.Weights.exists_tendsto_entropy_partialMix`: Proposition 13.
* `EnsembleSpace.Weights.tendsto_entropy_partialMix_of_orthogonal`: for pairwise orthogonal `eᵢ` the
  limit is the upper bound `H(p) + Σᵢ pᵢ S(eᵢ)`.
-/

@[expose] public noncomputable section

open Convexity Finset Real unitInterval Filter Topology

namespace EnsembleSpace

section Algebra

variable {ι : Type*} (t : Finset ι) (p : ι → ℝ) {P : ℝ}

/-- Grouping for the Shannon entropy: with `Q = P_t`,
`Σ_{i ∈ t} η(pᵢ / P) = (Q / P) Σ_{i ∈ t} η(pᵢ / Q) + η(Q / P)`, `η(x) = -x log x`. -/
lemma sum_negMulLog_div (hP : 0 < P) (hQ : 0 < ∑ i ∈ t, p i) :
    ∑ i ∈ t, negMulLog (p i / P) =
      (∑ i ∈ t, p i) / P * ∑ i ∈ t, negMulLog (p i / ∑ j ∈ t, p j) +
        negMulLog ((∑ i ∈ t, p i) / P) := by
  have h : ∀ i, p i / P = p i / (∑ j ∈ t, p j) * ((∑ j ∈ t, p j) / P) := fun i ↦ by
    field_simp
  simp_rw [h, negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div, div_self hQ.ne', one_mul]

lemma sum_div_mul (f : ι → ℝ) (hP : 0 < P) (hQ : 0 < ∑ i ∈ t, p i) :
    ∑ i ∈ t, p i / P * f i = (∑ i ∈ t, p i) / P * ∑ i ∈ t, p i / (∑ j ∈ t, p j) * f i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

end Algebra

variable {ι : Type*} [DecidableEq ι] {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
  [EnsembleSpace X] (p : ι → ℝ) (e : ι → X)

omit [DecidableEq ι] in
/-- The data of one induction step: `m_{a ∪ t} = F e_a + F̄ m_t` with `F = p_a / P`,
`F̄ = P_t / P`, `0 < F < 1`. -/
private lemma cons_step {a : ι} {t : Finset ι} (h : a ∉ t) (hp : ∀ i ∈ t.cons a h, 0 < p i)
    (ht : t.Nonempty) :
    let P := ∑ i ∈ t.cons a h, p i
    let F := toI (p a / P)
    (F : ℝ) = p a / P ∧ (σ F : ℝ) = (∑ i ∈ t, p i) / P ∧ 0 < (F : ℝ) ∧ (F : ℝ) < 1 ∧
      0 < P ∧ 0 < ∑ i ∈ t, p i := by
  intro P F
  have hpa := hp a (mem_cons_self a t)
  have hQ : 0 < ∑ i ∈ t, p i := Finset.sum_pos (fun i hi ↦ hp i (mem_cons_of_mem hi)) ht
  have hPQ : P = p a + ∑ i ∈ t, p i := Finset.sum_cons h
  have hP : 0 < P := by rw [hPQ]; linarith
  have hF : (F : ℝ) = p a / P :=
    coe_toI (div_nonneg hpa.le hP.le) ((div_le_one hP).2 (by rw [hPQ]; linarith))
  refine ⟨hF, ?_, by rw [hF]; positivity, by rw [hF, div_lt_one hP, hPQ]; linarith, hP, hQ⟩
  rw [coe_symm_eq, hF, eq_div_iff hP.ne', sub_mul, div_mul_cancel₀ _ hP.ne', hPQ]
  ring

omit [DecidableEq ι] in
private lemma pos_of_cons {a : ι} {t : Finset ι} {h : a ∉ t}
    (hp : ∀ i ∈ t.cons a h, 0 < p i) : ∀ i ∈ t, 0 < p i :=
  fun i hi ↦ hp i (mem_cons_of_mem hi)

/-- An ensemble is orthogonal to a finite mixture if and only if it is orthogonal to each
component. -/
theorem orthogonal_finMix_iff (x : X) {s : Finset ι} (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i) :
    Orthogonal x (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) ↔
      ∀ i ∈ s, Orthogonal x (e i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [finMix_singleton]
  | cons a t h ht ih =>
    obtain ⟨-, -, hF₀, hF₁, -, -⟩ := cons_step p h hp ht
    rw [finMix_cons e h hp ht, Orthogonal, ← isOrthogonalFor_mix_iff _ _ _ _ hF₀ hF₁,
      ← Orthogonal, ← Orthogonal, ih (pos_of_cons p hp)]
    simp

/-- Proposition 11 of the note, lower bound (concavity): `Σᵢ qᵢ S(eᵢ) ≤ S(m_s)`. -/
theorem sum_mul_entropy_le_entropy_finMix {s : Finset ι} (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 < p i) :
    ∑ i ∈ s, p i / (∑ j ∈ s, p j) * entropy (e i) ≤
      entropy (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [finMix_singleton, Finset.sum_singleton, Finset.sum_singleton,
      div_self (hp a (mem_singleton_self a)).ne', one_mul]
  | cons a t h ht ih =>
    obtain ⟨hF, hσF, -, -, hP, hQ⟩ := cons_step p h hp ht
    have hax := entropy_mix_ge (toI (p a / ∑ i ∈ t.cons a h, p i)) (e a)
      (finMix p e t (fun i hi ↦ (pos_of_cons p hp i hi).le)
        (Finset.sum_pos (pos_of_cons p hp) ht))
    rw [hF, hσF] at hax
    have ih' := mul_le_mul_of_nonneg_left (ih (pos_of_cons p hp)) (div_nonneg hQ.le hP.le)
    rw [finMix_cons e h hp ht,
      Finset.sum_cons (f := fun i ↦ p i / (∑ j ∈ t.cons a h, p j) * entropy (e i)),
      sum_div_mul t p _ hP hQ]
    linarith

/-- The common value of the two sides of the upper bound, `H(q) + Σᵢ qᵢ S(eᵢ)`. -/
def mixBound (s : Finset ι) : ℝ :=
  ∑ i ∈ s, negMulLog (p i / ∑ j ∈ s, p j) + ∑ i ∈ s, p i / (∑ j ∈ s, p j) * entropy (e i)

omit [DecidableEq ι] in
lemma mixBound_singleton (a : ι) (ha : 0 < p a) : mixBound p e {a} = entropy (e a) := by
  simp [mixBound, div_self ha.ne']

omit [DecidableEq ι] in
/-- The grouping property of `H(q) + Σᵢ qᵢ S(eᵢ)`. -/
private lemma mixBound_cons {a : ι} {t : Finset ι} (h : a ∉ t) (hp : ∀ i ∈ t.cons a h, 0 < p i)
    (ht : t.Nonempty) :
    mixBound p e (t.cons a h) = binEntropy (toI (p a / ∑ i ∈ t.cons a h, p i)) +
      (toI (p a / ∑ i ∈ t.cons a h, p i) : ℝ) * entropy (e a) +
      (σ (toI (p a / ∑ i ∈ t.cons a h, p i)) : ℝ) * mixBound p e t := by
  obtain ⟨hF, hσF, -, -, hP, hQ⟩ := cons_step p h hp ht
  have h1 : 1 - p a / ∑ i ∈ t.cons a h, p i = (∑ i ∈ t, p i) / ∑ i ∈ t.cons a h, p i := by
    rw [← hσF, coe_symm_eq, hF]
  rw [mixBound, mixBound, hF, hσF, binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1,
    Finset.sum_cons (f := fun i ↦ negMulLog (p i / ∑ j ∈ t.cons a h, p j)),
    Finset.sum_cons (f := fun i ↦ p i / (∑ j ∈ t.cons a h, p j) * entropy (e i)),
    sum_negMulLog_div t p hP hQ, sum_div_mul t p _ hP hQ]
  ring

/-- Proposition 11 of the note, upper bound: `S(m_s) ≤ H(q) + Σᵢ qᵢ S(eᵢ)`. -/
theorem entropy_finMix_le {s : Finset ι} (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i) :
    entropy (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) ≤ mixBound p e s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rw [finMix_singleton, mixBound_singleton p e a (hp a (mem_singleton_self a))]
  | cons a t h ht ih =>
    obtain ⟨-, hσF, -, -, hP, hQ⟩ := cons_step p h hp ht
    have hax := entropy_mix_le (toI (p a / ∑ i ∈ t.cons a h, p i)) (e a)
      (finMix p e t (fun i hi ↦ (pos_of_cons p hp i hi).le)
        (Finset.sum_pos (pos_of_cons p hp) ht))
    have ih' := mul_le_mul_of_nonneg_left (ih (pos_of_cons p hp))
      (σ (toI (p a / ∑ i ∈ t.cons a h, p i))).2.1
    rw [finMix_cons e h hp ht, mixBound_cons p e h hp ht]
    linarith

/-- Proposition 11 of the note, equality: `S(m_s) = H(q) + Σᵢ qᵢ S(eᵢ)` if and only if the `eᵢ`
are pairwise orthogonal. -/
theorem entropy_finMix_eq_iff {s : Finset ι} (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i) :
    entropy (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) = mixBound p e s ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Orthogonal (e i) (e j) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [finMix_singleton, mixBound_singleton p e a (hp a (mem_singleton_self a)),
      mem_singleton, true_iff]
    rintro i rfl j rfl hij
    exact absurd rfl hij
  | cons a t h ht ih =>
    obtain ⟨-, -, hF₀, hF₁, -, -⟩ := cons_step p h hp ht
    have hp' := pos_of_cons p hp
    set F := toI (p a / ∑ i ∈ t.cons a h, p i)
    set m := finMix p e t (fun i hi ↦ (hp' i hi).le) (Finset.sum_pos hp' ht)
    have hax := entropy_mix_le F (e a) m
    have hle := mul_le_mul_of_nonneg_left (entropy_finMix_le p e ht hp') (σ F).2.1
    have hσ : 0 < (σ F : ℝ) := by rw [coe_symm_eq]; linarith
    rw [finMix_cons e h hp ht, mixBound_cons p e h hp ht]
    -- pairwise orthogonality on `a ∪ t` splits into `e_a ⊥ e_i` (`i ∈ t`) and the part on `t`
    have hsplit : (∀ i ∈ t.cons a h, ∀ j ∈ t.cons a h, i ≠ j → Orthogonal (e i) (e j)) ↔
        (∀ i ∈ t, Orthogonal (e a) (e i)) ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Orthogonal (e i) (e j) := by
      constructor
      · intro H
        exact ⟨fun i hi ↦ H a (mem_cons_self a t) i (mem_cons_of_mem hi) fun hai ↦ h (hai ▸ hi),
          fun i hi j hj hij ↦ H i (mem_cons_of_mem hi) j (mem_cons_of_mem hj) hij⟩
      · rintro ⟨H₁, H₂⟩ i hi j hj hij
        rw [mem_cons] at hi hj
        rcases hi with rfl | hi <;> rcases hj with rfl | hj
        · exact absurd rfl hij
        · exact H₁ j hj
        · exact (H₁ i hi).symm
        · exact H₂ i hi j hj hij
    rw [hsplit, ← ih hp', ← orthogonal_finMix_iff p e (e a) ht hp']
    constructor
    · intro H
      have h₁ : entropy (mix F (e a) m) = binEntropy F + F * entropy (e a) + σ F * entropy m := by
        have := entropy_finMix_le p e ht hp'
        nlinarith
      refine ⟨isOrthogonalFor_of_eq F _ _ hF₀ hF₁ h₁, ?_⟩
      have : (σ F : ℝ) * entropy m = σ F * mixBound p e t := by linarith
      exact (mul_right_inj' hσ.ne').1 this
    · rintro ⟨H₁, H₂⟩
      rw [H₁ F, H₂]

/-- A uniform bound for the entropy of a finite mixture: if `P_u ≤ P' ≤ 1`, then
`|(P_u / P') S(m_u)| ≤ (1 / P') Σ_{i ∈ u} (-pᵢ log pᵢ + pᵢ |S(eᵢ)|)`. -/
theorem abs_mul_entropy_finMix_le {u : Finset ι} (hu : u.Nonempty) (hp : ∀ i ∈ u, 0 < p i)
    {P' : ℝ} (hP' : ∑ i ∈ u, p i ≤ P') (hP'1 : P' ≤ 1) :
    |(∑ i ∈ u, p i) / P' * entropy (finMix p e u (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hu))|
      ≤ (∑ i ∈ u, (negMulLog (p i) + p i * |entropy (e i)|)) / P' := by
  have hQ : 0 < ∑ i ∈ u, p i := Finset.sum_pos hp hu
  have hP : 0 < P' := hQ.trans_le hP'
  have hpi1 : ∀ i ∈ u, p i ≤ 1 := fun i hi ↦
    ((single_le_sum (fun j hj ↦ (hp j hj).le) hi).trans hP').trans hP'1
  have hlo := sum_mul_entropy_le_entropy_finMix p e hu hp
  have hhi := entropy_finMix_le p e hu hp
  rw [mixBound] at hhi
  have hQP : 0 ≤ (∑ i ∈ u, p i) / P' := div_nonneg hQ.le hP.le
  have hlo' := mul_le_mul_of_nonneg_left hlo hQP
  have hhi' := mul_le_mul_of_nonneg_left hhi hQP
  rw [mul_add] at hhi'
  rw [← sum_div_mul u p _ hP hQ] at hlo' hhi'
  rw [← sub_eq_of_eq_add (sum_negMulLog_div u p hP hQ)] at hhi'
  -- `η(Q / P') ≥ 0` and `η(pᵢ / P') ≤ η(pᵢ) / P'`
  have hη : 0 ≤ negMulLog ((∑ i ∈ u, p i) / P') := negMulLog_nonneg hQP ((div_le_one hP).2 hP')
  have hηi : ∑ i ∈ u, negMulLog (p i / P') ≤ (∑ i ∈ u, negMulLog (p i)) / P' := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h : negMulLog (p i / P') = negMulLog (p i) / P' + p i / P' * log P' := by
      rw [negMulLog, negMulLog, log_div (hp i hi).ne' hP.ne']
      ring
    have : p i / P' * log P' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hp i hi).le hP.le) (log_nonpos hP.le hP'1)
    linarith
  have habs : |∑ i ∈ u, p i / P' * entropy (e i)| ≤ (∑ i ∈ u, p i * |entropy (e i)|) / P' := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_of_nonneg (div_nonneg (hp i hi).le hP.le), div_mul_eq_mul_div]
  have hηnn : 0 ≤ (∑ i ∈ u, negMulLog (p i)) / P' :=
    div_nonneg (Finset.sum_nonneg fun i hi ↦ negMulLog_nonneg (hp i hi).le (hpi1 i hi)) hP.le
  rw [Finset.sum_add_distrib, add_div]
  rw [abs_le] at habs ⊢
  constructor <;> linarith

namespace Weights

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] (p : Weights)

/-- `H(p) = Σᵢ -pᵢ log pᵢ` and `Σ_{i ≤ n} -pᵢ log pᵢ = Pₙ H(p⁽ⁿ⁾) + η(Pₙ)` with `p⁽ⁿ⁾ᵢ = pᵢ / Pₙ`. -/
lemma sum_negMulLog_range (n : ℕ) :
    ∑ i ∈ range (n + 1), negMulLog (p i) =
      p.P n * ∑ i ∈ range (n + 1), negMulLog (p i / p.P n) + negMulLog (p.P n) := by
  simpa [P] using sum_negMulLog_div (range (n + 1)) p one_pos (p.P_pos n)

lemma negMulLog_div_P_nonneg {n i : ℕ} (hi : i ∈ range (n + 1)) : 0 ≤ negMulLog (p i / p.P n) :=
  negMulLog_nonneg (div_nonneg (p.nonneg i) (p.P_pos n).le)
    ((div_le_one (p.P_pos n)).2 (single_le_sum (fun j _ ↦ p.nonneg j) hi))

omit [TopologicalSpace X] [EnsembleSpace X] in
lemma partialMix_eq_finMix (e : ℕ → X) (n : ℕ) :
    p.partialMix e n = finMix p e (range (n + 1)) (fun i _ ↦ (p.pos i).le)
      (Finset.sum_pos (fun i _ ↦ p.pos i) nonempty_range_add_one) := rfl

/-- Corollary 12 of the note: if an infinite mixture of pairwise orthogonal ensembles with
entropies bounded below converges, then `H(p) < ∞`. -/
theorem summable_negMulLog_of_hasMixture {e : ℕ → X} {m : X} (h : p.HasMixture e m)
    (horth : Pairwise fun i j ↦ Orthogonal (e i) (e j)) {s₀ : ℝ} (hs₀ : ∀ i, s₀ ≤ entropy (e i)) :
    Summable fun i ↦ negMulLog (p i) := by
  obtain ⟨B, hB⟩ := ((continuous_entropy.tendsto m).comp h).bddAbove_range
  -- `H(p⁽ⁿ⁾) ≤ B - s₀`
  have hH : ∀ n, ∑ i ∈ range (n + 1), negMulLog (p i / p.P n) ≤ B - s₀ := fun n ↦ by
    have heq := (entropy_finMix_eq_iff p e (s := range (n + 1)) nonempty_range_add_one
      fun i _ ↦ p.pos i).2
      fun i _ j _ hij ↦ horth hij
    rw [← partialMix_eq_finMix, mixBound] at heq
    have hS : s₀ ≤ ∑ i ∈ range (n + 1), p i / (∑ j ∈ range (n + 1), p j) * entropy (e i) := by
      calc s₀ = ∑ i ∈ range (n + 1), p i / (∑ j ∈ range (n + 1), p j) * s₀ := by
            rw [← Finset.sum_mul, ← Finset.sum_div, div_self (p.sum_pos nonempty_range_add_one).ne',
              one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs₀ i)
            (div_nonneg (p.nonneg i) (p.P_pos n).le)
    have := hB ⟨n, rfl⟩
    simp only [Function.comp_apply] at this
    rw [P] at *
    linarith
  have hle1 : ∀ i, p i ≤ 1 := fun i ↦ by simpa using p.sum_le_one {i}
  refine summable_of_sum_range_le (c := B - s₀ - log (p 0))
    (fun i ↦ negMulLog_nonneg (p.nonneg i) (hle1 i)) fun n ↦ ?_
  have hP0 : p 0 ≤ p.P n := single_le_sum (fun j _ ↦ p.nonneg j) (by simp)
  have hH0 : 0 ≤ ∑ i ∈ range (n + 1), negMulLog (p i / p.P n) :=
    Finset.sum_nonneg fun i hi ↦ p.negMulLog_div_P_nonneg hi
  have h₁ : p.P n * ∑ i ∈ range (n + 1), negMulLog (p i / p.P n) ≤ B - s₀ :=
    (mul_le_of_le_one_left hH0 (p.P_le_one n)).trans (hH n)
  have h₂ : negMulLog (p.P n) ≤ -log (p 0) := by
    have hl : log (p 0) ≤ log (p.P n) := log_le_log (p.pos 0) hP0
    have hl' : log (p.P n) ≤ 0 := log_nonpos (p.P_pos n).le (p.P_le_one n)
    rw [negMulLog, neg_mul, neg_le_neg_iff]
    nlinarith [p.P_le_one n]
  calc ∑ i ∈ range n, negMulLog (p i) ≤ ∑ i ∈ range (n + 1), negMulLog (p i) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n))
          fun i _ _ ↦ negMulLog_nonneg (p.nonneg i) (hle1 i)
    _ ≤ _ := by rw [p.sum_negMulLog_range]; linarith

lemma binEntropy_le_max {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    binEntropy y ≤ binEntropy (max x 2⁻¹) := by
  by_cases hy2 : 2⁻¹ ≤ y
  · exact binEntropy_strictAntiOn.antitoneOn ⟨le_max_right _ _, max_le (hxy.trans hy) (by norm_num)⟩
      ⟨hy2, hy⟩ (max_le hxy hy2)
  · rw [max_eq_right (by linarith), binEntropy_two_inv]
    exact binEntropy_le_log_two

/-- `H(p⁽ⁿ⁾) → H(p)`, where `p⁽ⁿ⁾ᵢ = pᵢ / Pₙ`. -/
lemma tendsto_sum_negMulLog_div_P (hH : Summable fun i ↦ negMulLog (p i)) :
    Tendsto (fun n ↦ ∑ i ∈ range (n + 1), negMulLog (p i / p.P n)) atTop
      (𝓝 (∑' i, negMulLog (p i))) := by
  have h1 : Tendsto (fun n ↦ ∑ i ∈ range (n + 1), negMulLog (p i)) atTop
      (𝓝 (∑' i, negMulLog (p i))) :=
    hH.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 := (h1.sub ((continuous_negMulLog.tendsto 1).comp p.tendsto_P)).div p.tendsto_P
    one_ne_zero
  rw [negMulLog_one, sub_zero, div_one] at h2
  refine h2.congr fun n ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply]
  rw [p.sum_negMulLog_range n, add_sub_cancel_right, mul_div_cancel_left₀ _ (p.P_pos n).ne']

lemma tendsto_sum_mul_entropy_div_P (e : ℕ → X) (hA : Summable fun i ↦ p i * entropy (e i)) :
    Tendsto (fun n ↦ (∑ i ∈ range (n + 1), p i * entropy (e i)) / p.P n) atTop
      (𝓝 (∑' i, p i * entropy (e i))) := by
  have := (hA.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div p.tendsto_P one_ne_zero
  rw [div_one] at this
  exact this

lemma sum_div_P_mul_entropy (e : ℕ → X) (n : ℕ) :
    ∑ i ∈ range (n + 1), p i / (∑ j ∈ range (n + 1), p j) * entropy (e i) =
      (∑ i ∈ range (n + 1), p i * entropy (e i)) / p.P n := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [P]; ring

/-- Proposition 13 of the note: if `H(p) < ∞` and `Σᵢ pᵢ |S(eᵢ)| < ∞`, the entropies of the partial
mixtures converge, to a value `s` with `Σᵢ pᵢ S(eᵢ) ≤ s ≤ H(p) + Σᵢ pᵢ S(eᵢ)`. -/
theorem exists_tendsto_entropy_partialMix (e : ℕ → X) (hH : Summable fun i ↦ negMulLog (p i))
    (hS : Summable fun i ↦ p i * |entropy (e i)|) :
    ∃ s, Tendsto (fun n ↦ entropy (p.partialMix e n)) atTop (𝓝 s) ∧
      ∑' i, p i * entropy (e i) ≤ s ∧ s ≤ ∑' i, negMulLog (p i) + ∑' i, p i * entropy (e i) := by
  set g := fun i ↦ negMulLog (p i) + p i * |entropy (e i)| with hgdef
  have hle1 : ∀ i, p i ≤ 1 := fun i ↦ by simpa using p.sum_le_one {i}
  have hg0 : ∀ i, 0 ≤ g i := fun i ↦
    add_nonneg (negMulLog_nonneg (p.nonneg i) (hle1 i)) (mul_nonneg (p.nonneg i) (abs_nonneg _))
  have hg : Summable g := hH.add hS
  set T := fun n ↦ (∑' i, g i) - ∑ i ∈ range (n + 1), g i with hT
  have hp0 : 0 < p 0 := p.pos 0
  have hP0 : ∀ n, p 0 ≤ p.P n := fun n ↦ single_le_sum (fun j _ ↦ p.nonneg j) (by simp)
  -- `|S(mₙ)| ≤ G / p₀`
  have hbd : ∀ n, |entropy (p.partialMix e n)| ≤ (∑' i, g i) / p 0 := fun n ↦ by
    have h := abs_mul_entropy_finMix_le p e (u := range (n + 1)) nonempty_range_add_one
      (fun i _ ↦ p.pos i) le_rfl (p.P_le_one n)
    rw [div_self (p.sum_pos nonempty_range_add_one).ne', one_mul, ← partialMix_eq_finMix] at h
    refine h.trans ?_
    calc (∑ i ∈ range (n + 1), g i) / p.P n ≤ (∑' i, g i) / p.P n :=
          div_le_div_of_nonneg_right (hg.sum_le_tsum _ fun i _ ↦ hg0 i) (p.P_pos n).le
      _ ≤ (∑' i, g i) / p 0 := div_le_div_of_nonneg_left (tsum_nonneg hg0) hp0 (hP0 n)
  -- the one-step estimate
  set c := fun n ↦ (1 - p.P n) / p 0 * ((∑' i, g i) / p 0) + T n / p 0 +
    binEntropy (max (p.P n) 2⁻¹) with hc
  have hT0 : ∀ n, 0 ≤ T n := fun n ↦ sub_nonneg.2 (hg.sum_le_tsum _ fun i _ ↦ hg0 i)
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ by
    have h1 := p.P_le_one n
    have : 0 ≤ binEntropy (max (p.P n) 2⁻¹) :=
      binEntropy_nonneg (by positivity) (max_le h1 (by norm_num))
    have : 0 ≤ ∑' i, g i := tsum_nonneg hg0
    have : 0 ≤ (1 - p.P n) / p 0 * ((∑' i, g i) / p 0) := by
      apply mul_nonneg <;> apply div_nonneg <;> linarith
    have := div_nonneg (hT0 n) hp0.le
    simp only [hc]
    linarith
  have hest : ∀ n n', n ≤ n' →
      |entropy (p.partialMix e n') - entropy (p.partialMix e n)| ≤ c n := by
    intro n n' hnn
    rcases hnn.eq_or_lt with rfl | hlt
    · simpa using hc0 n
    have hss : range (n + 1) ⊆ range (n' + 1) := range_subset_range.2 (by omega)
    have hu : (range (n' + 1) \ range (n + 1)).Nonempty := ⟨n', by simp; omega⟩
    have hPu := Finset.sum_sdiff hss (f := p)
    have hupos : 0 < ∑ i ∈ range (n' + 1) \ range (n + 1), p i := p.sum_pos hu
    have hm := finMix_eq_mix e hss (fun i _ ↦ p.nonneg i) (p.sum_pos nonempty_range_add_one)
      hupos (p.sum_pos nonempty_range_add_one)
    set F := toI ((∑ i ∈ range (n + 1), p i) / ∑ i ∈ range (n' + 1), p i)
    set t := finMix p e (range (n' + 1) \ range (n + 1)) (fun i _ ↦ p.nonneg i) hupos
    have hPn' : 0 < ∑ i ∈ range (n' + 1), p i := p.P_pos n'
    have hF1 : (∑ i ∈ range (n + 1), p i) / ∑ i ∈ range (n' + 1), p i ≤ 1 :=
      (div_le_one hPn').2 (by linarith [hupos])
    have hF : (F : ℝ) = p.P n / p.P n' := coe_toI (div_nonneg (p.P_pos n).le hPn'.le) hF1
    have hσF : (σ F : ℝ) = (∑ i ∈ range (n' + 1) \ range (n + 1), p i) / p.P n' := by
      rw [coe_symm_eq, hF, eq_div_iff (p.P_pos n').ne', sub_mul, div_mul_cancel₀ _ (p.P_pos n').ne',
        one_mul, P, P, ← hPu]
      ring
    have hlo := entropy_mix_ge F (p.partialMix e n) t
    have hhi := entropy_mix_le F (p.partialMix e n) t
    rw [← p.partialMix_eq_finMix e n'] at hm
    have hm' : p.partialMix e n' = mix F (p.partialMix e n) t := by
      rw [hm]
      rfl
    -- `|σF S(t)| ≤ T n / p₀`
    have ht := abs_mul_entropy_finMix_le p e hu (fun i _ ↦ p.pos i) (P' := p.P n')
      (by rw [P, ← hPu]; linarith [p.sum_pos (s := range (n + 1)) nonempty_range_add_one])
      (p.P_le_one n')
    rw [← hσF] at ht
    have hgu : ∑ i ∈ range (n' + 1) \ range (n + 1), g i ≤ T n := by
      have := Finset.sum_sdiff hss (f := g)
      have := hg.sum_le_tsum (range (n' + 1)) fun i _ ↦ hg0 i
      simp only [hT]
      linarith
    have ht' : |(σ F : ℝ) * entropy t| ≤ T n / p 0 :=
      ht.trans ((div_le_div_of_nonneg_right hgu (p.P_pos n').le).trans
        (div_le_div_of_nonneg_left (hT0 n) hp0 (hP0 n')))
    -- `σF |S(mₙ)| ≤ (1 - Pₙ) / p₀ · G / p₀`
    have hσ1 : (σ F : ℝ) ≤ (1 - p.P n) / p 0 := by
      rw [hσF]
      have : ∑ i ∈ range (n' + 1) \ range (n + 1), p i ≤ 1 - p.P n := by
        have := p.P_le_one n'
        rw [P, ← hPu] at this
        rw [P]
        linarith
      exact (div_le_div_of_nonneg_right this (p.P_pos n').le).trans
        (div_le_div_of_nonneg_left (by linarith [p.P_le_one n]) hp0 (hP0 n'))
    have hσa : (σ F : ℝ) * |entropy (p.partialMix e n)| ≤
        (1 - p.P n) / p 0 * ((∑' i, g i) / p 0) :=
      mul_le_mul hσ1 (hbd n) (abs_nonneg _) (div_nonneg (by linarith [p.P_le_one n]) hp0.le)
    -- `I(F) ≤ I(max(Pₙ, 1/2))`
    have hI : binEntropy F ≤ binEntropy (max (p.P n) 2⁻¹) := by
      refine binEntropy_le_max ?_ F.2.2
      rw [hF]
      exact le_div_self (p.P_pos n).le hPn' (p.P_le_one n')
    have hI0 : 0 ≤ binEntropy F := binEntropy_nonneg F.2.1 F.2.2
    have hFσ : (F : ℝ) = 1 - σ F := by rw [coe_symm_eq]; ring
    rw [← hm'] at hlo hhi
    rw [abs_le] at ht' ⊢
    have hσa' := abs_le.1 (show |(σ F : ℝ) * entropy (p.partialMix e n)| ≤
      (1 - p.P n) / p 0 * ((∑' i, g i) / p 0) by
        rw [abs_mul, abs_of_nonneg (σ F).2.1]; exact hσa)
    rw [hFσ] at hlo hhi hI
    simp only [hc]
    constructor <;> linarith
  -- Cauchy and the limit
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 - p.P n) / p 0 * ((∑' i, g i) / p 0)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub p.tendsto_P).div_const (p 0)).mul_const
        ((∑' i, g i) / p 0)
    have h2 : Tendsto (fun n ↦ T n / p 0) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := ∑' i, g i)).sub
        (hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      simpa [hT] using this.div_const (p 0)
    have h3 : Tendsto (fun n ↦ binEntropy (max (p.P n) 2⁻¹)) atTop (𝓝 0) := by
      have := (binEntropy_continuous.tendsto _).comp
        (p.tendsto_P.max (tendsto_const_nhds (x := (2⁻¹ : ℝ))))
      rwa [max_eq_left (by norm_num), binEntropy_one] at this
    simpa using (h1.add h2).add h3
  have hcau : CauchySeq fun n ↦ entropy (p.partialMix e n) := cauchySeq_of_le_tendsto_0' c (fun n n' h ↦ by
    rw [Real.dist_eq, abs_sub_comm]; exact hest n n' h) hc_lim
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcau
  -- `Aₙ ≤ S(mₙ) ≤ H(p⁽ⁿ⁾) + Aₙ` with `Aₙ → Σᵢ pᵢ S(eᵢ)` and `H(p⁽ⁿ⁾) → H(p)`
  have hA : Summable fun i ↦ p i * entropy (e i) :=
    Summable.of_norm (hS.congr fun i ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p.pos i)])
  have hlim := p.tendsto_sum_mul_entropy_div_P e hA
  have hHn := p.tendsto_sum_negMulLog_div_P hH
  refine ⟨s, hs, le_of_tendsto_of_tendsto' hlim hs fun n ↦ ?_,
    le_of_tendsto_of_tendsto' hs (hHn.add hlim) fun n ↦ ?_⟩
  · have := sum_mul_entropy_le_entropy_finMix p e (s := range (n + 1)) nonempty_range_add_one
      fun i _ ↦ p.pos i
    rwa [← partialMix_eq_finMix, p.sum_div_P_mul_entropy] at this
  · have := entropy_finMix_le p e (s := range (n + 1)) nonempty_range_add_one fun i _ ↦ p.pos i
    rwa [← partialMix_eq_finMix, mixBound, p.sum_div_P_mul_entropy] at this

/-- If the ensembles are pairwise orthogonal, `H(p) < ∞` and `Σᵢ pᵢ S(eᵢ)` converges, the entropies
of the partial mixtures converge to `H(p) + Σᵢ pᵢ S(eᵢ)`. The mixture itself need not converge. -/
theorem tendsto_entropy_partialMix_of_orthogonal {e : ℕ → X}
    (horth : Pairwise fun i j ↦ Orthogonal (e i) (e j)) (hH : Summable fun i ↦ negMulLog (p i))
    (hS : Summable fun i ↦ p i * entropy (e i)) :
    Tendsto (fun n ↦ entropy (p.partialMix e n)) atTop
      (𝓝 (∑' i, negMulLog (p i) + ∑' i, p i * entropy (e i))) := by
  refine ((p.tendsto_sum_negMulLog_div_P hH).add (p.tendsto_sum_mul_entropy_div_P e hS)).congr
    fun n ↦ ?_
  have h := (entropy_finMix_eq_iff p e (s := range (n + 1)) nonempty_range_add_one
    fun i _ ↦ p.pos i).2 fun i _ j _ hij ↦ horth hij
  rw [← partialMix_eq_finMix, mixBound, p.sum_div_P_mul_entropy] at h
  exact h.symm

end Weights

end EnsembleSpace
