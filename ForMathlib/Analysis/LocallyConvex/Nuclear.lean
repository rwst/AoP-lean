/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Nuclear spaces

A locally convex space `E` is nuclear if for every continuous semi-norm `p` there is a larger
continuous semi-norm `q` such that the canonical map between the completions of `E` for `q` and for
`p` is a nuclear operator. We use the following criterion of Pietsch as the definition
(`IsNuclearSpace`): for every continuous semi-norm `p` there are a continuous semi-norm `q`, linear
functionals `fₙ` with `|fₙ(x)| ≤ q(x)`, and numbers `cₙ ≥ 0` with `∑ₙ cₙ < ∞`, such that

`p(x) ≤ ∑ₙ cₙ |fₙ(x)|` for all `x`.

It says that the canonical maps are quasinuclear. A nuclear map is quasinuclear, and a product of
two quasinuclear maps is nuclear, so both definitions agree.

## Main definitions

* `IsNuclearSpace 𝕜 E`.

## Main results

* `IsNuclearSpace.of_countable`: any countable set of functionals can be used.

## References

* A. Pietsch, *Nuclear Locally Convex Spaces*, Springer, 1972, Sections 3.2, 3.3 and 4.1.
-/

@[expose] public section

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (𝕜 E) in
/-- **Nuclear spaces**, by the criterion of Pietsch: every continuous semi-norm `p` has a bound
`p(x) ≤ ∑ₙ cₙ |fₙ(x)|` with `∑ₙ cₙ < ∞` and functionals `fₙ` that are bounded by the same continuous
semi-norm. -/
def IsNuclearSpace : Prop :=
  ∀ p : Seminorm 𝕜 E, Continuous p → ∃ (q : Seminorm 𝕜 E) (f : ℕ → E →ₗ[𝕜] 𝕜) (c : ℕ → ℝ),
    Continuous q ∧ (∀ n x, ‖f n x‖ ≤ q x) ∧ (∀ n, 0 ≤ c n) ∧ Summable c ∧
      ∀ x, p x ≤ ∑' n, c n * ‖f n x‖

/-- The functionals in the definition of a nuclear space may be indexed by any countable type. -/
theorem IsNuclearSpace.of_countable {κ : Type*} [Countable κ]
    (h : ∀ p : Seminorm 𝕜 E, Continuous p → ∃ (q : Seminorm 𝕜 E) (f : κ → E →ₗ[𝕜] 𝕜) (c : κ → ℝ),
      Continuous q ∧ (∀ i x, ‖f i x‖ ≤ q x) ∧ (∀ i, 0 ≤ c i) ∧ Summable c ∧
        ∀ x, p x ≤ ∑' i, c i * ‖f i x‖) : IsNuclearSpace 𝕜 E := by
  classical
  intro p hp
  obtain ⟨q, f, c, hq, hf, hc0, hc, hpx⟩ := h p hp
  obtain ⟨e, he⟩ := Countable.exists_injective_nat κ
  have hc' : ∀ n, n ∉ Set.range e → Function.extend e c 0 n = 0 := fun n hn =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hn ⟨i, hi⟩
  refine ⟨q, Function.extend e f 0, Function.extend e c 0, hq, fun n x => ?_, fun n => ?_, ?_,
    fun x => ?_⟩
  · by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [he.extend_apply]
      exact hf i x
    · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hn ⟨i, hi⟩]
      simp
  · by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [he.extend_apply]
      exact hc0 i
    · exact (hc' n hn).ge
  · refine (he.summable_iff hc').1 (hc.congr fun i => ?_)
    rw [Function.comp_apply, he.extend_apply]
  · refine (hpx x).trans (le_of_eq ?_)
    rw [← he.tsum_eq (f := fun n => Function.extend e c 0 n * ‖Function.extend e f 0 n x‖)
      fun n hn => by_contra fun h => hn (by simp only [hc' n h, zero_mul])]
    exact tsum_congr fun i => by rw [he.extend_apply, he.extend_apply]
