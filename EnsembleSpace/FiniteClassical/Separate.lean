/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.Separate
import EnsembleSpace.InternalPoint

/-!
# Separateness in the finite classical ensemble space

The statements of the book (chapter *Ensemble spaces*) on separateness and decomposability, for the
probability distributions on a finite set. The proofs are those of the countable case
(`EnsembleSpace.DiscreteClassical.Separate`): an outcome `i` of probability `aᵢ < 1` can be split
off, `a = aᵢ δᵢ + (1 - aᵢ) c`.

## Main results

* `EnsembleSpace.FiniteClassical.separate_iff`: two distributions are separate if and only if their
  supports are disjoint, that is, if and only if they are orthogonal
  (`EnsembleSpace.FiniteClassical.orthogonal_iff`);
* `EnsembleSpace.FiniteClassical.preservesSeparateness`: mixtures preserve separateness;
* `EnsembleSpace.FiniteClassical.isExtremePoint_iff`: the extreme points are the distributions of
  entropy zero;
* `EnsembleSpace.FiniteClassical.separatelyDecomposable`: every decomposable distribution is a
  mixture of two separate ones.
-/

@[expose] public section

open Convexity Real unitInterval

namespace EnsembleSpace.FiniteClassical

variable {α : Type*} [Fintype α]

/-- Splitting off an outcome: `a = aᵢ δᵢ + (1 - aᵢ) c`, and `c` does not contain `i`. -/
theorem exists_eq_mix_single [DecidableEq α] (a : StdSimplex ℝ α) {i : α} (h : a.weights i < 1) :
    ∃ c : StdSimplex ℝ α, c.weights i = 0 ∧
      a = mix ⟨a.weights i, a.weights_nonneg i, a.weights_apply_le_one i⟩ (.single i) c := by
  have h1 : 0 < 1 - a.weights i := sub_pos.2 h
  set f : α → ℝ := Function.update a.weights i 0 with hf
  have hf₀ (j : α) : 0 ≤ f j := by
    rcases eq_or_ne j i with rfl | hj
    · simp [hf]
    · simp [hf, hj]
  have hfs : ∑ j, f j = 1 - a.weights i := by
    rw [hf, Finset.sum_update_of_mem (Finset.mem_univ i), zero_add, ← a.total_of_fintype,
      Finset.sdiff_singleton_eq_erase, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      add_sub_cancel_right]
  refine ⟨ofFun (fun j ↦ (1 - a.weights i)⁻¹ * f j)
    (fun j ↦ mul_nonneg (inv_nonneg.2 h1.le) (hf₀ j))
    (by rw [← Finset.mul_sum, hfs, inv_mul_cancel₀ h1.ne']), by simp [hf], ?_⟩
  refine StdSimplex.ext (Finsupp.ext fun j ↦ ?_)
  rw [weights_mix_apply, weights_ofFun, StdSimplex.weights_single, coe_symm_eq,
    mul_inv_cancel_left₀ h1.ne']
  rcases eq_or_ne j i with rfl | hj
  · simp [hf]
  · simp [hf, hj]

omit [Fintype α] in
/-- A component of `a` gives a positive probability only to outcomes that `a` can have. -/
lemma weights_eq_zero_of_isComponent {a c : StdSimplex ℝ α} (h : IsComponent c a) {i : α}
    (hi : a.weights i = 0) : c.weights i = 0 := by
  obtain ⟨p, hp, x, rfl⟩ := h
  rw [weights_mix_apply, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 (c.weights_nonneg i))
    (mul_nonneg (σ p).2.1 (x.weights_nonneg i))] at hi
  exact (mul_eq_zero.1 hi.1).resolve_left hp.ne'

/-- The outcome `i` is a component of `a` if and only if it has a positive probability. -/
theorem isComponent_single_iff [DecidableEq α] {a : StdSimplex ℝ α} {i : α} :
    IsComponent (.single i) a ↔ 0 < a.weights i := by
  refine ⟨fun h ↦ (a.weights_nonneg i).lt_of_ne' fun hi ↦ ?_, fun h ↦ ?_⟩
  · simpa using weights_eq_zero_of_isComponent h hi
  rcases (a.weights_apply_le_one i).eq_or_lt with h₁ | h₁
  · suffices a = .single i from this ▸ .refl _
    refine StdSimplex.ext (Finsupp.ext fun j ↦ ?_)
    rw [StdSimplex.weights_single, Finsupp.single_apply]
    split_ifs with hj
    · rw [hj, h₁]
    · refine le_antisymm ?_ (a.weights_nonneg j)
      have := Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) a.weights_nonneg
      rw [Finset.sum_pair (Ne.symm hj), h₁, a.total_of_fintype] at this
      linarith
  · obtain ⟨c, -, hc⟩ := exists_eq_mix_single a h₁
    exact ⟨_, h, c, hc⟩

/-- **Two distributions are separate if and only if their supports are disjoint.** -/
theorem separate_iff {a b : StdSimplex ℝ α} :
    Separate a b ↔ ∀ i, a.weights i = 0 ∨ b.weights i = 0 := by
  classical
  refine ⟨fun h i ↦ ?_, fun h hab ↦ ?_⟩
  · by_contra! hi
    exact h (hasCommonComponent_iff.2 ⟨.single i,
      isComponent_single_iff.2 ((a.weights_nonneg i).lt_of_ne' hi.1),
      isComponent_single_iff.2 ((b.weights_nonneg i).lt_of_ne' hi.2)⟩)
  · obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
    have hc (i : α) : c.weights i = 0 :=
      (h i).elim (weights_eq_zero_of_isComponent hca) (weights_eq_zero_of_isComponent hcb)
    simpa [hc] using c.total_of_fintype

variable (α) in
/-- **Mixtures preserve separateness** in the finite classical ensemble space. -/
theorem preservesSeparateness [Nonempty α] : PreservesSeparateness (StdSimplex ℝ α) :=
  preservesSeparateness_of_orthogonal fun _ _ h ↦ orthogonal_iff.2 (separate_iff.1 h)

/-- A distribution whose entropy is not zero is a mixture of two distributions with disjoint
supports, with a coefficient in `(0, 1)`. -/
theorem exists_eq_mix_of_shannon_ne_zero {a : StdSimplex ℝ α} (h : shannon a ≠ 0) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ b c : StdSimplex ℝ α,
      (∀ i, b.weights i = 0 ∨ c.weights i = 0) ∧ a = mix p b c := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₀ : a.weights i ≠ 0 := fun h₀ ↦ hi (by simp [h₀])
  have h₁ : a.weights i ≠ 1 := fun h₁ ↦ hi (by simp [h₁])
  have h₁' := (a.weights_apply_le_one i).lt_of_ne h₁
  obtain ⟨c, hc, hac⟩ := exists_eq_mix_single a h₁'
  refine ⟨_, (a.weights_nonneg i).lt_of_ne' h₀, h₁', .single i, c, fun j ↦ ?_, hac⟩
  rcases eq_or_ne j i with rfl | hj
  · exact .inr hc
  · exact .inl (by simp [hj])

variable [Nonempty α]

/-- The extreme points are the distributions of entropy zero. -/
theorem isExtremePoint_iff {a : StdSimplex ℝ α} : IsExtremePoint a ↔ shannon a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isExtremePoint_of_forall_entropy_le fun x ↦ ?_⟩
  · by_contra hS
    obtain ⟨p, hp₀, hp₁, b, c, hbc, rfl⟩ := exists_eq_mix_of_shannon_ne_zero hS
    refine isExtremePoint_iff_not_isDecomposable.1 h ⟨p, hp₀, hp₁, b, c, ?_, rfl⟩
    rintro rfl
    exact not_separate_self b (separate_iff.2 hbc)
  · rw [entropy_eq_shannon, h]
    exact shannon_nonneg x

variable (α) in
/-- **The finite classical ensemble space is separately decomposable.** -/
theorem separatelyDecomposable : SeparatelyDecomposable (StdSimplex ℝ α) := by
  intro e he
  obtain ⟨p, hp₀, hp₁, b, c, hbc, h⟩ := exists_eq_mix_of_shannon_ne_zero
    fun h ↦ isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_iff.2 h) he
  exact ⟨p, hp₀, hp₁, b, c, separate_iff.2 hbc, h⟩

end EnsembleSpace.FiniteClassical
