/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic
import EnsembleSpace.MixingDistance
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# The finite classical ensemble space

The discrete classical ensemble space over a finite set `α` of outcomes: the probability
distributions on `α`, which are Mathlib's `StdSimplex ℝ α` with their convex structure and the
topology of `α → ℝ`, and the Shannon entropy `S(w) = -∑ᵢ wᵢ log wᵢ`, in nats. This is the
simplest of the standard cases of the note on ensemble space completeness
(`book-problems/ES4/ES4.tex`, Section 7), and it satisfies the axioms of ensemble, mixture and
entropy. Two distributions are orthogonal exactly when their supports are disjoint.

The proofs are pointwise. Concavity and its strictness come from the strict concavity of
`x ↦ -x log x`. For the upper variability bound, `-x log x` is subadditive on `[0, ∞)`, with
equality only if one of the summands is zero (`Real.negMulLog_add_eq_iff`), and
`η(p x) = x η(p) + p η(x)` for `η(x) = -x log x` turns the sum of the `η(p aᵢ)` into
`η(p) + p S(a)`.

## Main definitions

* `EnsembleSpace.FiniteClassical.ofFun`: the distribution with given weights.
* `EnsembleSpace.FiniteClassical.shannon`: the Shannon entropy.
* `EnsembleSpace.FiniteClassical.instEnsembleSpace`: the ensemble space `StdSimplex ℝ α`.

## Main results

* `EnsembleSpace.FiniteClassical.upper_sub_shannon_mix`: the gap in the upper variability bound
  is a sum of non-negative terms, one for each outcome;
* `EnsembleSpace.FiniteClassical.shannon_mix_eq_upper_iff`: for `p ∈ (0, 1)` the upper bound is
  attained exactly for disjoint supports;
* `EnsembleSpace.FiniteClassical.orthogonal_iff`: orthogonality is disjointness of supports;
* `EnsembleSpace.FiniteClassical.orthogonal_single`: distinct outcomes are orthogonal, and
  `EnsembleSpace.FiniteClassical.entropy_single`: they have zero entropy.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real

namespace EnsembleSpace.FiniteClassical

variable {α : Type*} [Fintype α]

/-! ### Distributions with given weights -/

/-- The distribution on a finite set with the given non-negative weights of sum one. -/
def ofFun (f : α → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∑ i, f i = 1) : StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := by simpa using h₀ i
  total := by simpa [Finsupp.sum_fintype] using h₁

@[simp] lemma weights_ofFun (f : α → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∑ i, f i = 1) (i : α) :
    (ofFun f h₀ h₁).weights i = f i := by
  simp [ofFun]

omit [Fintype α] in
lemma weights_mix_apply (p : I) (a b : StdSimplex ℝ α) (i : α) :
    (mix p a b).weights i = p * a.weights i + σ p * b.weights i := by
  simp [weights_mix]

/-! ### The Shannon entropy -/

/-- The Shannon entropy `-∑ᵢ wᵢ log wᵢ` of a distribution on a finite set, in nats. -/
def shannon (w : StdSimplex ℝ α) : ℝ := ∑ i, negMulLog (w.weights i)

lemma shannon_nonneg (w : StdSimplex ℝ α) : 0 ≤ shannon w :=
  Finset.sum_nonneg fun i _ ↦ negMulLog_nonneg (w.weights_nonneg i) (w.weights_apply_le_one i)

@[simp] lemma shannon_single [DecidableEq α] (i : α) : shannon (StdSimplex.single i) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [StdSimplex.weights_single, Finsupp.single_apply]
  split_ifs <;> simp

lemma continuous_shannon : Continuous (shannon (α := α)) :=
  continuous_finsetSum _ fun i _ ↦
    continuous_negMulLog.comp (StdSimplex.continuous_weights_apply ℝ i)

/-- `∑ᵢ η(p aᵢ) = η(p) + p S(a)` for `η(x) = -x log x`. -/
lemma sum_negMulLog_mul (p : ℝ) (a : StdSimplex ℝ α) :
    ∑ i, negMulLog (p * a.weights i) = negMulLog p + p * shannon a := by
  simp only [shannon, negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    StdSimplex.total_of_fintype, one_mul]

/-- Concavity, outcome by outcome. -/
lemma shannon_mix_ge (p : I) (a b : StdSimplex ℝ α) :
    p * shannon a + σ p * shannon b ≤ shannon (mix p a b) := by
  simp only [shannon, Finset.mul_sum, ← Finset.sum_add_distrib, weights_mix_apply]
  exact Finset.sum_le_sum fun i _ ↦ concaveOn_negMulLog.2 (a.weights_nonneg i)
    (b.weights_nonneg i) p.2.1 (σ p).2.1 (coe_add_coe_symm p)

/-- Strict concavity. -/
lemma eq_of_shannon_mix_eq (p : I) (a b : StdSimplex ℝ α)
    (h : shannon (mix p a b) = p * shannon a + σ p * shannon b) : a = b ∨ p = 0 ∨ p = 1 := by
  by_cases hp₀ : p = 0
  · exact Or.inr (Or.inl hp₀)
  by_cases hp₁ : p = 1
  · exact Or.inr (Or.inr hp₁)
  refine Or.inl (StdSimplex.ext (Finsupp.ext fun i ↦ ?_))
  by_contra hi
  have hp : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp₀ (Subtype.ext h.symm))
  have hq : (0 : ℝ) < σ p := by
    rw [coe_symm_eq, sub_pos]
    exact lt_of_le_of_ne p.2.2 (fun h ↦ hp₁ (Subtype.ext h))
  refine h.symm.not_lt ?_
  simp only [shannon, Finset.mul_sum, ← Finset.sum_add_distrib, weights_mix_apply]
  refine Finset.sum_lt_sum (fun j _ ↦ concaveOn_negMulLog.2 (a.weights_nonneg j)
    (b.weights_nonneg j) p.2.1 (σ p).2.1 (coe_add_coe_symm p)) ⟨i, Finset.mem_univ i, ?_⟩
  exact strictConcaveOn_negMulLog.2 (a.weights_nonneg i) (b.weights_nonneg i) hi hp hq
    (coe_add_coe_symm p)

/-- The gap in the upper variability bound, as a sum over the outcomes of the non-negative terms
`η(p aᵢ) + η(p̄ bᵢ) - η(p aᵢ + p̄ bᵢ)`. -/
lemma upper_sub_shannon_mix (p : I) (a b : StdSimplex ℝ α) :
    binEntropy p + p * shannon a + σ p * shannon b - shannon (mix p a b) =
      ∑ i, (negMulLog (p * a.weights i) + negMulLog (σ p * b.weights i) -
        negMulLog (p * a.weights i + σ p * b.weights i)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_negMulLog_mul, sum_negMulLog_mul,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← coe_symm_eq]
  simp only [shannon, weights_mix_apply]
  ring

lemma negMulLog_add_le_of_mem (p : I) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (p * x + σ p * y) ≤ negMulLog (p * x) + negMulLog (σ p * y) :=
  negMulLog_add_le (mul_nonneg p.2.1 hx) (mul_nonneg (σ p).2.1 hy)

/-- Upper variability bound. -/
lemma shannon_mix_le (p : I) (a b : StdSimplex ℝ α) :
    shannon (mix p a b) ≤ binEntropy p + p * shannon a + σ p * shannon b := by
  have h := upper_sub_shannon_mix p a b
  have : 0 ≤ ∑ i, (negMulLog (p * a.weights i) + negMulLog (σ p * b.weights i) -
      negMulLog (p * a.weights i + σ p * b.weights i)) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 <|
      negMulLog_add_le_of_mem p _ _ (a.weights_nonneg i) (b.weights_nonneg i)
  linarith

/-- For `p ∈ (0, 1)` the upper variability bound is attained exactly when the supports are
disjoint. -/
lemma shannon_mix_eq_upper_iff (p : I) (a b : StdSimplex ℝ α) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    shannon (mix p a b) = binEntropy p + p * shannon a + σ p * shannon b ↔
      ∀ i, a.weights i = 0 ∨ b.weights i = 0 := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, upper_sub_shannon_mix,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.2 <|
      negMulLog_add_le_of_mem p _ _ (a.weights_nonneg i) (b.weights_nonneg i)]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, true_imp_iff]
  rw [sub_eq_zero, eq_comm,
    negMulLog_add_eq_iff (mul_nonneg p.2.1 (a.weights_nonneg i))
      (mul_nonneg (σ p).2.1 (b.weights_nonneg i)), mul_eq_zero, mul_eq_zero]
  simp [hp₀.ne', sub_eq_zero, hp₁.ne']

/-- Distributions with disjoint supports attain the upper variability bound for every `p`. -/
lemma isOrthogonalFor_of_disjoint {a b : StdSimplex ℝ α}
    (h : ∀ i, a.weights i = 0 ∨ b.weights i = 0) : IsOrthogonalFor shannon a b := by
  intro p
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, upper_sub_shannon_mix]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases h i with h | h <;> simp [h]

lemma isOrthogonalFor_iff {a b : StdSimplex ℝ α} :
    IsOrthogonalFor shannon a b ↔ ∀ i, a.weights i = 0 ∨ b.weights i = 0 := by
  refine ⟨fun h ↦ ?_, isOrthogonalFor_of_disjoint⟩
  set p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact (shannon_mix_eq_upper_iff p a b (by norm_num [p]) (by norm_num [p])).1 (h p)

/-! ### The ensemble space -/

/-- The finite classical ensemble space: distributions on a nonempty finite set, with the Shannon
entropy. -/
instance instEnsembleSpace [Nonempty α] : EnsembleSpace (StdSimplex ℝ α) where
  toT0Space :=
    have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ α).t2Space
    inferInstance
  toSecondCountableTopology :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ α).isInducing.secondCountableTopology
  nonempty := inferInstance
  continuous_mix := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ α).continuous_iff, continuous_pi_iff]
    intro i
    simp only [Function.comp_apply, weights_mix_apply]
    fun_prop
  entropy := shannon
  continuous_entropy := continuous_shannon
  entropy_mix_ge := shannon_mix_ge
  eq_of_entropy_mix_eq := eq_of_shannon_mix_eq
  entropy_mix_le := shannon_mix_le
  isOrthogonalFor_of_eq p a b hp₀ hp₁ h :=
    isOrthogonalFor_of_disjoint ((shannon_mix_eq_upper_iff p a b hp₀ hp₁).1 h)
  isOrthogonalFor_mix_iff p a b c hp₀ hp₁ := by
    have hq : (0 : ℝ) < σ p := by rw [coe_symm_eq]; linarith
    simp only [isOrthogonalFor_iff, weights_mix_apply, ← forall_and]
    refine forall_congr' fun i ↦ ?_
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 (b.weights_nonneg i))
      (mul_nonneg (σ p).2.1 (c.weights_nonneg i)), mul_eq_zero, mul_eq_zero]
    simp only [hp₀.ne', hq.ne', false_or]
    tauto

variable [Nonempty α]

@[simp] lemma entropy_eq_shannon (w : StdSimplex ℝ α) : entropy w = shannon w := rfl

/-- Two distributions are orthogonal exactly when their supports are disjoint. -/
lemma orthogonal_iff {a b : StdSimplex ℝ α} :
    Orthogonal a b ↔ ∀ i, a.weights i = 0 ∨ b.weights i = 0 :=
  isOrthogonalFor_iff

lemma entropy_single [DecidableEq α] (i : α) : entropy (StdSimplex.single (R := ℝ) i) = 0 :=
  shannon_single i

/-- Distinct outcomes are orthogonal. -/
lemma orthogonal_single [DecidableEq α] {i j : α} (h : i ≠ j) :
    Orthogonal (StdSimplex.single (R := ℝ) i) (StdSimplex.single j) := by
  rw [orthogonal_iff]
  intro k
  simp only [StdSimplex.weights_single, Finsupp.single_apply]
  by_cases hk : i = k
  · subst hk
    simp [Ne.symm h]
  · simp [hk]

end EnsembleSpace.FiniteClassical
