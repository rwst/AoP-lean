/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Budget.MixingDistance
import Mathlib.NumberTheory.Real.Irrational

/-!
# A reducible ensemble space in which the mixing distance is not continuous

Example 1 of `book-problems/ES4/ES4-op1-op1.tex`. The outcomes are the rational numbers between `0` and
`1`. The dyadic ones, `m / 2^j`, have no cost. The others, `b₁, b₂, …` in any order, have the cost
`N(b_k) = 2^k`. The ensembles are the distributions of finite entropy with open support and a mean cost
below one.

This is a reducible ensemble space with `S ≥ 0`. It is mixture complete and has no extreme points. Its
mixing distance is not continuous, and there is no Pinsker-type inequality. So the first open item of
`ES4-op1.tex` is answered: reducibility does not make the mixing distance continuous.

## Main results

* `EnsembleSpace.Budget.dense_dyadic`, `EnsembleSpace.Budget.isTopologicalBasis_isClopen`: the
  assumptions of the general theorems hold;
* `EnsembleSpace.exists_isReducible_not_continuous_mixingDistance`: the answer.
-/

@[expose] public noncomputable section

open Convexity Filter Set Topology TopologicalSpace
open scoped NNReal

namespace EnsembleSpace

namespace Budget

/-- The outcomes: the rational numbers between `0` and `1`. -/
abbrev Site : Type := Ioo (0 : ℚ) 1

instance : Nontrivial Site :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩, by
    simp only [ne_eq, Subtype.mk.injEq]
    norm_num⟩

/-- The dyadic rational numbers `m / 2^j`. -/
def IsDyadic (q : Site) : Prop := ∃ m j : ℕ, (q : ℚ) = m / 2 ^ j

/-- The dyadic numbers are dense. -/
lemma dense_dyadic : Dense {q : Site | IsDyadic q} := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  have hab' : (0 : ℚ) < b - a := sub_pos.2 hab
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ((b : ℚ) - a)) one_lt_two
  have h2 : (0 : ℚ) < 2 ^ j := by positivity
  have hj' : 1 < 2 ^ j * ((b : ℚ) - a) := (div_lt_iff₀ hab').1 hj
  have ha₀ : (0 : ℚ) < a := a.2.1
  have h₁ := Nat.lt_floor_add_one ((a : ℚ) * 2 ^ j)
  have h₂ := Nat.floor_le (mul_nonneg ha₀.le h2.le)
  set m := ⌊(a : ℚ) * 2 ^ j⌋₊
  have h₃ : (a : ℚ) < (m + 1 : ℕ) / 2 ^ j := by
    rw [lt_div_iff₀ h2]
    exact_mod_cast h₁
  have h₄ : ((m + 1 : ℕ) : ℚ) / 2 ^ j < b := by
    rw [div_lt_iff₀ h2]
    push_cast
    linarith
  exact ⟨⟨(m + 1 : ℕ) / 2 ^ j, ha₀.trans h₃, h₄.trans b.2.2⟩, ⟨m + 1, j, rfl⟩, h₃, h₄⟩

/-- Infinitely many rational numbers between `0` and `1` are not dyadic, for instance `1 / (2 k + 3)`. -/
instance infinite_not_dyadic : Infinite {q : Site // ¬ IsDyadic q} := by
  have h (k : ℕ) : (0 : ℚ) < 2 * k + 3 := by positivity
  let f (k : ℕ) : {q : Site // ¬ IsDyadic q} :=
    ⟨⟨1 / (2 * k + 3), by have := h k; positivity, by
      rw [div_lt_one (h k)]
      linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]⟩, by
      rintro ⟨m, j, hq⟩
      simp only at hq
      rw [div_eq_div_iff (h k).ne' (by positivity), one_mul] at hq
      have hq' : 2 ^ j = m * (2 * k + 3) := by exact_mod_cast hq
      have hdvd : 2 * k + 3 ∣ 2 ^ j := ⟨m, by rw [hq', mul_comm]⟩
      have hodd : Nat.Coprime (2 * k + 3) (2 ^ j) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ⟨k + 1, by ring⟩)
      have := Nat.eq_one_of_dvd_coprimes hodd dvd_rfl hdvd
      omega⟩
  refine .of_injective f fun k l hkl ↦ ?_
  have h' : (1 : ℚ) / (2 * k + 3) = 1 / (2 * l + 3) :=
    congrArg (fun q : {q : Site // ¬ IsDyadic q} ↦ ((q : Site) : ℚ)) hkl
  rw [div_eq_div_iff (h k).ne' (h l).ne'] at h'
  have : (k : ℚ) = l := by linarith
  exact_mod_cast this

/-- The clopen sets of rational numbers between `0` and `1` are a basis: an interval with irrational end
points is clopen. -/
lemma isTopologicalBasis_isClopen : IsTopologicalBasis {s : Set Site | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs ↦ IsClopen.isOpen hs) fun g U hg hU ↦ ?_
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU g hg
  set f : Site → ℝ := fun q ↦ ((q : ℚ) : ℝ) with hf
  have hfc : Continuous f := Rat.continuous_coe_real.comp continuous_subtypeVal
  obtain ⟨r₁, hi₁, h₁, h₂⟩ := exists_irrational_btwn (show f g - ε < f g by linarith)
  obtain ⟨r₂, hi₂, h₃, h₄⟩ := exists_irrational_btwn (show f g < f g + ε by linarith)
  refine ⟨f ⁻¹' Ioo r₁ r₂, ⟨?_, isOpen_Ioo.preimage hfc⟩, ⟨h₂, h₃⟩, fun q hq ↦ hb ?_⟩
  · have : f ⁻¹' Ioo r₁ r₂ = f ⁻¹' Icc r₁ r₂ := by
      ext q
      exact ⟨fun h ↦ ⟨h.1.le, h.2.le⟩, fun h ↦ ⟨h.1.lt_of_ne fun e ↦ hi₁ ⟨q, e.symm⟩,
        h.2.lt_of_ne fun e ↦ hi₂ ⟨q, e⟩⟩⟩
    rw [this]
    exact isClosed_Icc.preimage hfc
  · rw [Metric.mem_ball, Subtype.dist_eq, Rat.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2, show f q = ((q : ℚ) : ℝ) from rfl,
      show f g = ((g : ℚ) : ℝ) from rfl]

open scoped Classical in
/-- The costs of Example 1 of `ES4-op1-op1`, for an enumeration `b₁, b₂, …` of the outcomes that are not
dyadic (here numbered from `0`): dyadic outcomes are free, and `N(b_k) = 2^k`. -/
def siteCost (b : ℕ ≃ {q : Site // ¬ IsDyadic q}) (q : Site) : ℝ≥0 :=
  if h : IsDyadic q then 0 else 2 ^ (b.symm ⟨q, h⟩ + 1)

variable (b : ℕ ≃ {q : Site // ¬ IsDyadic q})

lemma siteCost_apply (k : ℕ) : siteCost b (b k) = 2 ^ (k + 1) := by
  rw [siteCost, dite_eq_right (b k).2]
  simp

lemma dense_siteCost : Dense {q | siteCost b q = 0} :=
  dense_dyadic.mono <| ofPred_subset_ofPred.2 fun q hq ↦ by rw [siteCost, dite_eq_left hq]

lemma not_bddAbove_siteCost : ¬ BddAbove (range (siteCost b)) := by
  refine not_bddAbove_iff.2 fun C ↦ ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ≥0))
  exact ⟨_, ⟨b k, rfl⟩, hk.trans (by
    rw [siteCost_apply]
    exact pow_lt_pow_right₀ one_lt_two k.lt_succ_self)⟩

instance : Nonempty (Budget (siteCost b)) :=
  have ⟨_, hg⟩ := (dense_siteCost b).nonempty
  nonempty_of_eq_zero hg

end Budget

open Budget

/-- **Example 1** of `ES4-op1-op1`, the answer to the first open item of `ES4-op1`: there is a reducible
and mixture complete ensemble space with `S ≥ 0` and without extreme points in which the mixing distance
is not continuous. In it no inequality `MS ≥ ψ(D)` holds with a `ψ` that is increasing on `[0, 1]` and
positive on `(0, 1]`. -/
theorem exists_isReducible_not_continuous_mixingDistance :
    ∃ (X : Type) (_ : ConvexSpace ℝ X) (_ : TopologicalSpace X) (_ : EnsembleSpace X),
      IsReducible X ∧ MixtureComplete X ∧ (∀ x : X, 0 ≤ entropy x) ∧ (∀ x : X, ¬ IsExtremePoint x) ∧
      (¬ Continuous fun q : X × X ↦ mixingDistance q.1 q.2) ∧
      ¬ ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Icc 0 1) ∧ (∀ u ∈ Ioc (0 : ℝ) 1, 0 < ψ u) ∧
        ∀ x y : X, ψ (mixingDistance x y) ≤ mixingEntropy x y := by
  obtain ⟨_⟩ := nonempty_denumerable {q : Site // ¬ IsDyadic q}
  let b := (Denumerable.eqv {q : Site // ¬ IsDyadic q}).symm
  have hN := dense_siteCost b
  have hN' := not_bddAbove_siteCost b
  have hB := isTopologicalBasis_isClopen
  exact ⟨Budget (siteCost b), inferInstance, inferInstance, inferInstance, isReducible hN hB,
    mixtureComplete _, entropy_nonneg, not_isExtremePoint hN hB, not_continuous_mixingDistance hN hN',
    not_exists_pinsker hN hN'⟩

end EnsembleSpace
