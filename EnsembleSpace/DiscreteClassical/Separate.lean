/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.Separate
import EnsembleSpace.InternalPoint

/-!
# Separateness in the discrete classical ensemble spaces

The statements of the book (chapter *Ensemble spaces*) on separateness and decomposability, for the
probability distributions on a countable set. They hold for every weight `w` of the entropy; the
weight `w = 1` gives the Shannon entropy.

Everything follows from one decomposition. If the outcome `i` has the probability `aᵢ < 1`, then
`a = aᵢ δᵢ + (1 - aᵢ) c`, where `c` does not contain `i`: with the probability `aᵢ` the result is
`i`, else it is distributed according to `c`. So `δᵢ` is a component of `a` as soon as `aᵢ > 0`.

## Main results

* `EnsembleSpace.DiscreteClassical.isComponent_pointMass_iff`: `δᵢ` is a component of `a` if and
  only if `aᵢ > 0`;
* `EnsembleSpace.DiscreteClassical.separate_iff`: two distributions are separate if and only if
  their supports are disjoint;
* `EnsembleSpace.DiscreteClassical.preservesSeparateness`: mixtures preserve separateness;
* `EnsembleSpace.DiscreteClassical.isExtremePoint_iff`: the extreme points are the distributions of
  entropy zero;
* `EnsembleSpace.DiscreteClassical.separatelyDecomposable`: every decomposable distribution is a
  mixture of two separate ones.
-/

@[expose] public section

open Convexity Real Set unitInterval

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-- A distribution that gives an outcome with certainty is the point mass. -/
lemma eq_pointMass [DecidableEq α] {a : Distribution w} {i : α} (h : a i = 1) :
    a = pointMass i := by
  ext j
  rw [pointMass_apply]
  split_ifs with hj
  · rw [hj, h]
  · refine le_antisymm ?_ (a.nonneg j)
    have := sum_le_hasSum {i, j} (fun k _ ↦ a.nonneg k) a.hasSum
    rw [Finset.sum_pair (Ne.symm hj), h] at this
    linarith

/-- Splitting off an outcome: `a = aᵢ δᵢ + (1 - aᵢ) c`, and `c` does not contain `i`. -/
theorem exists_eq_mix_pointMass [DecidableEq α] (a : Distribution w) {i : α} (h : a i < 1) :
    ∃ c : Distribution w, c i = 0 ∧ a = mix ⟨a i, a.nonneg i, a.le_one i⟩ (pointMass i) c := by
  have h1 : 0 < 1 - a i := sub_pos.2 h
  set f : α → ℝ := Function.update a i 0 with hf
  have hf₀ (j : α) : 0 ≤ f j := by
    rcases eq_or_ne j i with rfl | hj
    · simp [hf]
    · simpa [hf, hj] using a.nonneg j
  have hfs : HasSum f (1 - a i) := by simpa [hf, sub_eq_neg_add] using a.hasSum.update i 0
  have hfS : Summable fun j ↦ (w j : ℝ) * negMulLog (f j) := by
    refine (a.summable.update i 0).congr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hf]
    · simp [hf, hj]
  refine ⟨.ofFun (fun j ↦ (1 - a i)⁻¹ * f j) (fun j ↦ mul_nonneg (inv_nonneg.2 h1.le) (hf₀ j))
    (by simpa [h1.ne'] using hfs.mul_left (1 - a i)⁻¹)
    (summable_negMulLog_mul _ hf₀ hfs.summable hfS), by simp [hf], ?_⟩
  ext j
  rw [mix_apply, pointMass_apply, Distribution.ofFun_apply, coe_symm_eq,
    mul_inv_cancel_left₀ h1.ne']
  rcases eq_or_ne j i with rfl | hj
  · simp [hf]
  · simp [hf, hj]

/-- A component of `a` gives a positive probability only to outcomes that `a` can have. -/
lemma apply_eq_zero_of_isComponent {a c : Distribution w} (h : IsComponent c a) {i : α}
    (hi : a i = 0) : c i = 0 := by
  obtain ⟨p, hp, x, rfl⟩ := h
  rw [mix_apply, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 (c.nonneg i))
    (mul_nonneg (σ p).2.1 (x.nonneg i))] at hi
  exact (mul_eq_zero.1 hi.1).resolve_left hp.ne'

/-- The outcome `i` is a component of `a` if and only if it has a positive probability. -/
theorem isComponent_pointMass_iff [DecidableEq α] {a : Distribution w} {i : α} :
    IsComponent (pointMass i) a ↔ 0 < a i := by
  refine ⟨fun h ↦ (a.nonneg i).lt_of_ne' fun hi ↦ ?_, fun h ↦ ?_⟩
  · simpa [pointMass_apply] using apply_eq_zero_of_isComponent h hi
  rcases (a.le_one i).eq_or_lt with h₁ | h₁
  · rw [eq_pointMass h₁]
    exact .refl _
  · obtain ⟨c, -, hc⟩ := exists_eq_mix_pointMass a h₁
    exact ⟨_, h, c, hc⟩

/-- **Two distributions are separate if and only if their supports are disjoint.** -/
theorem separate_iff {a b : Distribution w} : Separate a b ↔ ∀ i, a i = 0 ∨ b i = 0 := by
  classical
  refine ⟨fun h i ↦ ?_, fun h hab ↦ ?_⟩
  · by_contra! hi
    exact h (hasCommonComponent_iff.2 ⟨pointMass i,
      isComponent_pointMass_iff.2 ((a.nonneg i).lt_of_ne' hi.1),
      isComponent_pointMass_iff.2 ((b.nonneg i).lt_of_ne' hi.2)⟩)
  · obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
    have hc (i : α) : c i = 0 :=
      (h i).elim (apply_eq_zero_of_isComponent hca) (apply_eq_zero_of_isComponent hcb)
    have h₁ := c.hasSum
    rw [show ⇑c = fun _ ↦ 0 from funext hc] at h₁
    exact zero_ne_one (hasSum_zero.unique h₁)

variable (w) in
/-- **Mixtures preserve separateness** in the discrete classical ensemble spaces. -/
theorem preservesSeparateness : PreservesSeparateness (Distribution w) := by
  intro e a b ha hb p
  rw [separate_iff] at ha hb ⊢
  intro i
  rcases ha i with h | h
  · exact .inl h
  rcases hb i with h' | h'
  · exact .inl h'
  · exact .inr (by rw [mix_apply, h, h', mul_zero, mul_zero, add_zero])

/-- A distribution whose entropy is not zero is a mixture of two distributions with disjoint
supports, with a coefficient in `(0, 1)`. -/
theorem exists_eq_mix_of_weightedEntropy_ne_zero {a : Distribution w}
    (h : weightedEntropy a ≠ 0) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ b c : Distribution w,
      (∀ i, b i = 0 ∨ c i = 0) ∧ a = mix p b c := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (w i : ℝ) * negMulLog (a i) ≠ 0 := by
    by_contra! h'
    exact h (by simp [weightedEntropy, h'])
  have h₀ : a i ≠ 0 := fun h₀ ↦ hi (by simp [h₀])
  have h₁ : a i ≠ 1 := fun h₁ ↦ hi (by simp [h₁])
  obtain ⟨c, hc, hac⟩ := exists_eq_mix_pointMass a ((a.le_one i).lt_of_ne h₁)
  refine ⟨_, (a.nonneg i).lt_of_ne' h₀, (a.le_one i).lt_of_ne h₁, pointMass i, c, fun j ↦ ?_, hac⟩
  rcases eq_or_ne j i with rfl | hj
  · exact .inr hc
  · exact .inl (by simp [pointMass_apply, hj])

variable [Countable α] [Nonempty α]

/-- The extreme points are the distributions of entropy zero. -/
theorem isExtremePoint_iff {a : Distribution w} : IsExtremePoint a ↔ weightedEntropy a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isExtremePoint_of_forall_entropy_le fun x ↦ ?_⟩
  · by_contra hS
    obtain ⟨p, hp₀, hp₁, b, c, hbc, rfl⟩ := exists_eq_mix_of_weightedEntropy_ne_zero hS
    refine isExtremePoint_iff_not_isDecomposable.1 h ⟨p, hp₀, hp₁, b, c, ?_, rfl⟩
    rintro rfl
    exact not_separate_self b (separate_iff.2 hbc)
  · rw [entropy_eq_weightedEntropy, h]
    exact weightedEntropy_nonneg x

variable (w) in
/-- **The discrete classical ensemble spaces are separately decomposable.** -/
theorem separatelyDecomposable : SeparatelyDecomposable (Distribution w) := by
  intro e he
  obtain ⟨p, hp₀, hp₁, b, c, hbc, h⟩ := exists_eq_mix_of_weightedEntropy_ne_zero
    fun h ↦ isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_iff.2 h) he
  exact ⟨p, hp₀, hp₁, b, c, separate_iff.2 hbc, h⟩

end EnsembleSpace.DiscreteClassical
