/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteMixture
public import EnsembleSpace.MixingDistanceEntropy

/-!
# Infinite mixtures

The book defines an infinite mixture `Σᵢ pᵢ eᵢ` as the limit, in the topology of the ensemble
space, of the partial mixtures `mₙ = Σ_{i ≤ n} (pᵢ / Pₙ) eᵢ`, `Pₙ = Σ_{i ≤ n} pᵢ`. We take
weights `pᵢ > 0` with `Σᵢ pᵢ = 1`; terms of weight zero can be dropped.

Results of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`,
Proposition 8) and of its follow-up (`book-problems/ES4/ES4-op1.tex`, Proposition 2(a)):

* the partial mixtures satisfy `D(mₙ, mₙ') ≤ 1 - Pₙ` for `n ≤ n'` and form a Cauchy sequence for
  the mixing distance, whatever the ensembles `eᵢ`;
* the partial mixtures `mₙ^σ` of a reordering satisfy `D(mₙ, mₙ^σ) ≤ (1 - Pₙ) + (1 - Pₙ^σ) → 0`;
* hence a reordering that converges in the topology converges to the same ensemble.

## Main definitions

* `EnsembleSpace.Weights`: positive weights on `ℕ` with sum one.
* `EnsembleSpace.Weights.mixOn`: the mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ` over a non-empty finite set.
* `EnsembleSpace.Weights.partialMix`: the partial mixtures `mₙ`.
* `EnsembleSpace.Weights.HasMixture`: `Σᵢ pᵢ eᵢ` converges in the topology, to a given ensemble.
-/

@[expose] public noncomputable section

open Convexity Finset Filter Topology

namespace EnsembleSpace

/-- Positive weights `pᵢ` on `ℕ` with `Σᵢ pᵢ = 1`. -/
structure Weights where
  /-- The weights. -/
  toFun : ℕ → ℝ
  pos : ∀ i, 0 < toFun i
  hasSum : HasSum toFun 1

namespace Weights

instance : CoeFun Weights fun _ ↦ ℕ → ℝ := ⟨toFun⟩

variable (p : Weights)

lemma nonneg (i : ℕ) : 0 ≤ p i := (p.pos i).le

lemma sum_pos {s : Finset ℕ} (hs : s.Nonempty) : 0 < ∑ i ∈ s, p i :=
  Finset.sum_pos (fun i _ ↦ p.pos i) hs

lemma sum_le_one (s : Finset ℕ) : ∑ i ∈ s, p i ≤ 1 :=
  sum_le_hasSum s (fun i _ ↦ p.nonneg i) p.hasSum

/-- The weight `Pₙ = Σ_{i ≤ n} pᵢ` of the first `n + 1` terms. -/
def P (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), p i

lemma P_pos (n : ℕ) : 0 < p.P n := p.sum_pos nonempty_range_add_one

lemma P_le_one (n : ℕ) : p.P n ≤ 1 := p.sum_le_one _

lemma tendsto_P : Tendsto p.P atTop (𝓝 1) :=
  p.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

variable {X : Type*} [ConvexSpace ℝ X]

/-- The mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ` over a non-empty finite set `s`. -/
def mixOn (e : ℕ → X) (s : Finset ℕ) (hs : s.Nonempty) : X :=
  finMix p e s (fun i _ ↦ p.nonneg i) (p.sum_pos hs)

/-- The partial mixture `mₙ = Σ_{i ≤ n} (pᵢ / Pₙ) eᵢ`. -/
def partialMix (e : ℕ → X) (n : ℕ) : X := p.mixOn e (range (n + 1)) nonempty_range_add_one

/-- The partial mixture `mₙ^σ = Σ_{i ≤ n} (p_{σ i} / Pₙ^σ) e_{σ i}` of the reordering by `σ`. -/
def reorderMix (σ : ℕ ≃ ℕ) (e : ℕ → X) (n : ℕ) : X :=
  p.mixOn e ((range (n + 1)).map σ.toEmbedding) (by simp)

/-- For `s ⊆ s'`: `D(m_s, m_{s'}) ≤ 1 - P_s`. -/
lemma mixingDistance_mixOn_le (e : ℕ → X) {s s' : Finset ℕ} (hss : s ⊆ s') (hs : s.Nonempty) :
    mixingDistance (p.mixOn e s hs) (p.mixOn e s' (hs.mono hss)) ≤ 1 - ∑ i ∈ s, p i := by
  have h := mixingDistance_finMix_le e hss (fun i _ ↦ p.nonneg i) (p.sum_pos hs)
    (p.sum_pos (hs.mono hss))
  refine h.trans (sub_le_sub_left ?_ 1)
  exact le_div_self (p.sum_pos hs).le (p.sum_pos (hs.mono hss)) (p.sum_le_one s')

/-- Proposition 8 of the note: `D(mₙ, mₙ') ≤ 1 - Pₙ` for `n ≤ n'`. -/
theorem mixingDistance_partialMix_le (e : ℕ → X) {n n' : ℕ} (h : n ≤ n') :
    mixingDistance (p.partialMix e n) (p.partialMix e n') ≤ 1 - p.P n :=
  p.mixingDistance_mixOn_le e (range_subset_range.2 (by omega)) _

/-- Proposition 8 of the note, for reorderings: `D(mₙ, mₙ^σ) ≤ (1 - Pₙ) + (1 - Pₙ^σ)`. -/
theorem mixingDistance_partialMix_reorderMix_le (σ : ℕ ≃ ℕ) (e : ℕ → X) (n : ℕ) :
    mixingDistance (p.partialMix e n) (p.reorderMix σ e n) ≤
      (1 - p.P n) + (1 - ∑ i ∈ (range (n + 1)).map σ.toEmbedding, p i) := by
  -- both are components of `m_N` with `N` large
  set t := (range (n + 1)).map σ.toEmbedding
  obtain ⟨N, hN⟩ : ∃ N, range (n + 1) ∪ t ⊆ range (N + 1) := by
    refine ⟨(range (n + 1) ∪ t).sup id, fun i hi ↦ ?_⟩
    exact mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have h₁ := p.mixingDistance_mixOn_le e (subset_union_left.trans hN) nonempty_range_add_one
  have h₂ := p.mixingDistance_mixOn_le e (subset_union_right.trans hN) (by simp [t])
  have := mixingDistance_triangle (p.partialMix e n) (p.mixOn e (range (N + 1)) (by simp))
    (p.reorderMix σ e n)
  exact this.trans (add_le_add h₁ (by rw [mixingDistance_comm]; exact h₂))

lemma tendsto_sum_reorder (σ : ℕ ≃ ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ (range (n + 1)).map σ.toEmbedding, p i) atTop (𝓝 1) := by
  have h : HasSum (p ∘ σ) 1 := (σ.hasSum_iff (f := p)).2 p.hasSum
  simpa [Finset.sum_map, Function.comp_def] using h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- The mixing distances `D(mₙ, mₙ^σ)` tend to zero. -/
lemma tendsto_mixingDistance_partialMix_reorderMix (σ : ℕ ≃ ℕ) (e : ℕ → X) :
    Tendsto (fun n ↦ mixingDistance (p.partialMix e n) (p.reorderMix σ e n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n ↦ (1 - p.P n) + (1 - ∑ i ∈ (range (n + 1)).map σ.toEmbedding, p i))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub p.tendsto_P).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (p.tendsto_sum_reorder σ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n ↦ mixingDistance_nonneg _ _) (fun n ↦ p.mixingDistance_partialMix_reorderMix_le σ e n)

variable [TopologicalSpace X] [EnsembleSpace X]

/-- The partial mixtures form a Cauchy sequence for the mixing distance, whatever the `eᵢ`. -/
theorem cauchySeq_partialMix (e : ℕ → X) :
    CauchySeq fun n ↦ MixingMetric.toMixingMetric (p.partialMix e n) := by
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 p.tendsto_P) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [MixingMetric.dist_toMixingMetric, mixingDistance_comm]
  have h1 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h1
  exact (p.mixingDistance_partialMix_le e hn).trans_lt (by linarith)

/-- `Σᵢ pᵢ eᵢ = m`: the partial mixtures converge to `m` in the topology of the ensemble
space. -/
def HasMixture (e : ℕ → X) (m : X) : Prop := Tendsto (p.partialMix e) atTop (𝓝 m)

/-- Proposition 2(a) of `ES4-op1`: a reordering of a convergent mixture that converges, converges
to the same ensemble. -/
theorem eq_of_hasMixture_of_tendsto_reorderMix {e : ℕ → X} {m m' : X} (h : p.HasMixture e m)
    (σ : ℕ ≃ ℕ) (hσ : Tendsto (p.reorderMix σ e) atTop (𝓝 m')) : m = m' :=
  eq_of_tendsto_of_tendsto_mixingDistance h hσ (p.tendsto_mixingDistance_partialMix_reorderMix σ e)

end Weights

end EnsembleSpace
