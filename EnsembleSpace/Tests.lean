/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Differences

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The mixing distance as the advantage of the best test

A *test* is a map `F : E → [0, 1]` that respects mixing: the probability of "yes" in a yes/no
experiment whose statistics respect mixing. This file contains the results of the note
`book-problems/ES4/ES4-op1.tex` that use the normed space `V` of differences.

* Proposition 6, `mixingDistance_eq_max_tests`: `D(a, b)` is the largest value of
  `F a - F b` over all tests `F`, and the largest value is attained. The proof applies the
  Hahn–Banach theorem in `V`.
* Proposition 7, (a) ⇔ (c) ⇔ (d), `continuous_toMixingMetric_iff_tests` and
  `continuous_embed_iff`: the mixing distance is continuous if and only if tests are uniformly
  continuous at every point, and if and only if the embedding of the ensemble space into `V` is
  continuous. Item (a) ⇔ (b) is `continuous_mixingDistance_iff`.

## Implementation notes

Item (c) of the note is stated for sequences. We state it with neighbourhood filters, which needs
no countability; an ensemble space is second countable, so the two forms agree.
-/

@[expose] public noncomputable section

open Convexity Set Filter Topology unitInterval

namespace EnsembleSpace

open MixingMetric Differences

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-- A test: a map to `[0, 1]` that respects mixing. -/
def IsTest (F : X → ℝ) : Prop :=
  (∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) ∧ ∀ x, F x ∈ Icc (0 : ℝ) 1

/-- A test separates two ensembles by at most their mixing distance. -/
lemma IsTest.abs_sub_le {F : X → ℝ} (hF : IsTest F) (a b : X) :
    |F a - F b| ≤ mixingDistance a b := by
  simpa using abs_sub_le_mul_mixingDistance hF.1 (lo := 0) (hi := 1) (fun x ↦ (hF.2 x).1)
    (fun x ↦ (hF.2 x).2) a b

end Convex

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- A test that attains the mixing distance. -/
theorem exists_isTest_sub_eq (a b : X) :
    ∃ F : X → ℝ, IsTest F ∧ F a - F b = mixingDistance a b := by
  obtain ⟨g, hg, hga⟩ := exists_dual_vector'' ℝ (diff a b)
  set G : X → ℝ := fun e ↦ g (diff e b) with hG_def
  have hG : ∀ e e', G e - G e' ≤ 1 := by
    intro e e'
    have h : G e - G e' = g (diff e e') := by
      rw [hG_def, ← map_sub, diff_sub_diff]
    calc G e - G e' = g (diff e e') := h
      _ ≤ ‖g (diff e e')‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖diff e e'‖ := g.le_opNorm _
      _ ≤ 1 * 1 := by
          gcongr
          rw [norm_diff]
          exact mixingDistance_le_one e e'
      _ = 1 := one_mul 1
  have hbdd : BddBelow (range G) := ⟨G b - 1, by rintro _ ⟨e, rfl⟩; linarith [hG b e]⟩
  refine ⟨fun e ↦ G e - ⨅ e', G e', ⟨fun p e e' ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [hG_def, diff_mix_left, map_add, map_smul, smul_eq_mul]
    rw [coe_symm_eq]
    ring
  · exact sub_nonneg.2 (ciInf_le hbdd x)
  · have : G x - 1 ≤ ⨅ e', G e' := le_ciInf fun e ↦ by linarith [hG x e]
    linarith
  · simp only [sub_sub_sub_cancel_right, hG_def, diff_self, map_zero, sub_zero]
    rw [hga, norm_diff]
    rfl

/-- Proposition 6 of `ES4-op1`: `D(a, b) = max_F (F a - F b)` over all tests `F`. -/
theorem mixingDistance_eq_max_tests (a b : X) :
    IsGreatest {t | ∃ F : X → ℝ, IsTest F ∧ t = F a - F b} (mixingDistance a b) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, h⟩ := exists_isTest_sub_eq a b
    exact ⟨F, hF, h.symm⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact (le_abs_self _).trans (hF.abs_sub_le a b)

/-- `D(x, a) < ε` if and only if every test separates `x` from `a` by less than `ε`. -/
lemma mixingDistance_lt_iff_forall_isTest {x a : X} {ε : ℝ} :
    mixingDistance x a < ε ↔ ∀ F : X → ℝ, IsTest F → |F x - F a| < ε := by
  refine ⟨fun h F hF ↦ (hF.abs_sub_le x a).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨F, hF, hFx⟩ := exists_isTest_sub_eq x a
  rw [← hFx]
  exact (le_abs_self _).trans_lt (h F hF)

/-- Proposition 7, (a) ⇔ (c), of `ES4-op1`: the topology of the mixing distance is coarser than
the topology of the ensemble space if and only if, near every ensemble, all tests are close to
their value there, uniformly in the test. -/
theorem continuous_toMixingMetric_iff_tests :
    Continuous (toMixingMetric : X → MixingMetric X) ↔
      ∀ a : X, ∀ ε > 0, ∀ᶠ x in 𝓝 a, ∀ F : X → ℝ, IsTest F → |F x - F a| < ε := by
  rw [Metric.continuous_iff']
  simp only [dist_toMixingMetric, mixingDistance_lt_iff_forall_isTest]

/-- Proposition 7, (a) ⇔ (d), of `ES4-op1`: the topology of the mixing distance is coarser than
the topology of the ensemble space if and only if the embedding into the normed space `V` is
continuous. -/
theorem continuous_embed_iff (x₀ : X) :
    Continuous (embed x₀) ↔ Continuous (toMixingMetric : X → MixingMetric X) :=
  (isometry_embed x₀).isEmbedding.continuous_iff.symm

end EnsembleSpace
