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
Proposition 8) and of its follow-up (`book-problems/ES4/ES4-op1.tex`, Proposition 2):

* the partial mixtures satisfy `D(mₙ, mₙ') ≤ 1 - Pₙ` for `n ≤ n'` and form a Cauchy sequence for
  the mixing distance, whatever the ensembles `eᵢ`;
* the partial mixtures `mₙ^σ` of a reordering satisfy `D(mₙ, mₙ^σ) ≤ (1 - Pₙ) + (1 - Pₙ^σ) → 0`;
* hence a reordering that converges in the topology converges to the same ensemble;
* `m_{k+n+1} = (Pₙ / P_{k+n+1}) mₙ + (1 - Pₙ / P_{k+n+1}) t_{n,k}` with `t_{n,k}` the partial
  mixtures of the rest `Σ_{i > n} (pᵢ / (1 - Pₙ)) eᵢ`; if the mixture converges to `m` and the rest
  to `tₙ`, then `m = Pₙ mₙ + (1 - Pₙ) tₙ` and `D(mₙ, m) ≤ 1 - Pₙ`;
* if `ℕ` is split into the ranges of `f` and `g` and the submixtures along `f` and `g` converge,
  to `a` and `b`, then `Σᵢ pᵢ eᵢ = p_f a + p_g b` (the note, Theorem 15(c)). The regrouping
  `D(m_{N k}, p_f m^f_k + p_g m^g_k) → 0` behind it uses the convex structure only.

## Main definitions

* `EnsembleSpace.Weights`: positive weights on `ℕ` with sum one.
* `EnsembleSpace.Weights.mixOn`: the mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ` over a non-empty finite set.
* `EnsembleSpace.Weights.partialMix`: the partial mixtures `mₙ`.
* `EnsembleSpace.Weights.rest`, `EnsembleSpace.Weights.restEns`: the weights and ensembles of the
  rest `Σ_{i > n} (pᵢ / (1 - Pₙ)) eᵢ`, indexed from zero.
* `EnsembleSpace.Weights.comp`: the weights `p_{f k} / p_f` of the submixture along an injective
  `f : ℕ ↪ ℕ`, `p_f = Σₖ p_{f k}`. A reordering is the case of a bijection.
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

lemma P_succ (n : ℕ) : p.P (n + 1) = p.P n + p (n + 1) := Finset.sum_range_succ _ _

lemma P_lt_one (n : ℕ) : p.P n < 1 := by
  have := p.P_le_one (n + 1)
  rw [P_succ] at this
  linarith [p.pos (n + 1)]

/-- The rest `Σ_{i > n} (pᵢ / (1 - Pₙ)) eᵢ` has the weights `p_{i + n + 1} / (1 - Pₙ)`. -/
def rest (n : ℕ) : Weights where
  toFun i := (1 - p.P n)⁻¹ * p (i + (n + 1))
  pos i := mul_pos (inv_pos.2 (sub_pos.2 (p.P_lt_one n))) (p.pos _)
  hasSum := by
    have h := ((hasSum_nat_add_iff' (n + 1)).2 p.hasSum).mul_left (1 - p.P n)⁻¹
    rwa [← P, inv_mul_cancel₀ (sub_pos.2 (p.P_lt_one n)).ne'] at h

lemma rest_apply (n i : ℕ) : p.rest n i = (1 - p.P n)⁻¹ * p (i + (n + 1)) := rfl

/-- The weights `1/2, 1/4, 1/8, …`. -/
def halving : Weights where
  toFun i := (1 / 2) ^ (i + 1)
  pos i := by positivity
  hasSum := by
    simpa [pow_succ, div_eq_mul_inv] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)

lemma halving_apply (i : ℕ) : halving i = (1 / 2) ^ (i + 1) := rfl

variable {X : Type*} [ConvexSpace ℝ X]

/-- The mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ` over a non-empty finite set `s`. -/
def mixOn (e : ℕ → X) (s : Finset ℕ) (hs : s.Nonempty) : X :=
  finMix p e s (fun i _ ↦ p.nonneg i) (p.sum_pos hs)

/-- The partial mixture `mₙ = Σ_{i ≤ n} (pᵢ / Pₙ) eᵢ`. -/
def partialMix (e : ℕ → X) (n : ℕ) : X := p.mixOn e (range (n + 1)) nonempty_range_add_one

/-- The partial mixture `mₙ^σ = Σ_{i ≤ n} (p_{σ i} / Pₙ^σ) e_{σ i}` of the reordering by `σ`. -/
def reorderMix (σ : ℕ ≃ ℕ) (e : ℕ → X) (n : ℕ) : X :=
  p.mixOn e ((range (n + 1)).map σ.toEmbedding) (by simp)

/-- The ensembles of the rest: `e_{i + n + 1}`. -/
def restEns (e : ℕ → X) (n : ℕ) : ℕ → X := fun i ↦ e (i + (n + 1))

/-- `m_{k+n+1} = (Pₙ / P_{k+n+1}) mₙ + (1 - Pₙ / P_{k+n+1}) t_{n,k}`, where `t_{n,k}` is the
`k`-th partial mixture of the rest. -/
lemma partialMix_add_eq_mix (e : ℕ → X) (n k : ℕ) :
    p.partialMix e (k + (n + 1)) = mix (toI (p.P n / p.P (k + (n + 1)))) (p.partialMix e n)
      ((p.rest n).partialMix (restEns e n) k) := by
  have hss : range (n + 1) ⊆ range (k + (n + 1) + 1) := range_subset_range.2 (by omega)
  have hsd : range (k + (n + 1) + 1) \ range (n + 1) =
      (range (k + 1)).map (addRightEmbedding (n + 1)) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨i - (n + 1), by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have ht : 0 < ∑ i ∈ range (k + (n + 1) + 1) \ range (n + 1), p i :=
    p.sum_pos (by rw [hsd]; simp)
  rw [partialMix, mixOn, finMix_eq_mix e hss (fun i _ ↦ p.nonneg i) (p.sum_pos (by simp)) ht]
  congr 1
  rw [finMix_congr e hsd _ ht (fun i _ ↦ p.nonneg i) (hsd ▸ ht)]
  exact (finMix_comp (addRightEmbedding (n + 1)) (inv_pos.2 (sub_pos.2 (p.P_lt_one n))) e
    (range (k + 1)) _ _ _ _).symm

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

/-! ### Submixtures -/

lemma summable_comp (f : ℕ ↪ ℕ) : Summable fun k ↦ p (f k) :=
  p.hasSum.summable.comp_injective f.injective

lemma tsum_comp_pos (f : ℕ ↪ ℕ) : 0 < ∑' k, p (f k) :=
  (p.summable_comp f).tsum_pos (fun _ ↦ p.nonneg _) 0 (p.pos _)

/-- The weights `p_{f k} / p_f` of the submixture along an embedding `f`, `p_f = Σₖ p_{f k}`. -/
def comp (f : ℕ ↪ ℕ) : Weights where
  toFun k := (∑' j, p (f j))⁻¹ * p (f k)
  pos k := mul_pos (inv_pos.2 (p.tsum_comp_pos f)) (p.pos _)
  hasSum := by
    have := (p.summable_comp f).hasSum.mul_left (∑' j, p (f j))⁻¹
    rwa [inv_mul_cancel₀ (p.tsum_comp_pos f).ne'] at this

/-- The partial mixtures of the submixture along `f` are mixtures over `f(range (k + 1))`. -/
lemma partialMix_comp (f : ℕ ↪ ℕ) (e : ℕ → X) (k : ℕ) :
    (p.comp f).partialMix (e ∘ f) k = p.mixOn e ((range (k + 1)).map f) (by simp) :=
  finMix_comp f (inv_pos.2 (p.tsum_comp_pos f)) e (range (k + 1)) _ _ _ _

/-- The partial mixtures of the rest are mixtures over `range (k + 1) + n + 1`. -/
lemma partialMix_rest (e : ℕ → X) (n k : ℕ) :
    (p.rest n).partialMix (restEns e n) k =
      p.mixOn e ((range (k + 1)).map (addRightEmbedding (n + 1))) (by simp) :=
  finMix_comp (addRightEmbedding (n + 1)) (inv_pos.2 (sub_pos.2 (p.P_lt_one n))) e
    (range (k + 1)) _ _ _ _

/-- A finite set of indices lies in some `range (N + 1)`. -/
lemma exists_subset_range (s : Finset ℕ) : ∃ N, s ⊆ range (N + 1) :=
  ⟨s.sup id, fun _ hi ↦ mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩

lemma tsum_comp_add_tsum_comp {f g : ℕ ↪ ℕ} (hfg : IsCompl (Set.range f) (Set.range g)) :
    ∑' k, p (f k) + ∑' k, p (g k) = 1 := by
  rw [← tsum_range (fun i ↦ p i) f.injective, ← tsum_range (fun i ↦ p i) g.injective,
    ← hfg.compl_eq, Summable.tsum_add_tsum_compl (p.hasSum.summable.subtype _)
      (p.hasSum.summable.subtype _), p.hasSum.tsum_eq]

/-- Regrouping along a split of `ℕ` into the ranges of `f` and `g`: for suitable `N k → ∞`,
`D(m_{N k}, p_f m^f_k + p_g m^g_k) → 0`, where `m^f_k` and `m^g_k` are the partial mixtures of the
submixtures along `f` and `g`. -/
lemma exists_tendsto_mixingDistance_regroup (e : ℕ → X) {f g : ℕ ↪ ℕ}
    (hfg : IsCompl (Set.range f) (Set.range g)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ Tendsto (fun k ↦ mixingDistance (p.partialMix e (N k))
      (mix (toI (∑' k, p (f k))) ((p.comp f).partialMix (e ∘ f) k)
        ((p.comp g).partialMix (e ∘ g) k))) atTop (𝓝 0) := by
  have hsum := p.tsum_comp_add_tsum_comp hfg
  have hpg := p.tsum_comp_pos g
  set α := toI (∑' k, p (f k))
  have hα : (α : ℝ) = ∑' k, p (f k) := coe_toI (p.tsum_comp_pos f).le (by linarith)
  -- the finite sets `A k = f(range (k + 1))`, `B k = g(range (k + 1))`
  have hAB : ∀ k, Disjoint ((range (k + 1)).map f) ((range (k + 1)).map g) := fun k ↦ by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hiA
    obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hiB
    exact Set.disjoint_left.1 hfg.disjoint ⟨x, rfl⟩ ⟨y, hy⟩
  have hPA : Tendsto (fun k ↦ ∑ i ∈ (range (k + 1)).map f, p i) atTop (𝓝 (∑' k, p (f k))) := by
    simpa [Finset.sum_map, Function.comp_def] using
      (p.summable_comp f).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hPB : Tendsto (fun k ↦ ∑ i ∈ (range (k + 1)).map g, p i) atTop (𝓝 (∑' k, p (g k))) := by
    simpa [Finset.sum_map, Function.comp_def] using
      (p.summable_comp g).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  choose N hN using fun k ↦
    exists_subset_range ((range (k + 1)).map f ∪ (range (k + 1)).map g ∪ range (k + 1))
  have hNt : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    have := hN k (mem_union_right _ (self_mem_range_succ k))
    rw [mem_range] at this
    exact Nat.le_of_lt_succ this
  refine ⟨N, hNt, ?_⟩
  -- `D(m_{N k}, α m^f_k + ᾱ m^g_k) ≤ (1 - P_{A ∪ B}) + |P_A / P_{A ∪ B} - α|`
  have hbound : ∀ k, mixingDistance (p.partialMix e (N k))
      (mix α ((p.comp f).partialMix (e ∘ f) k) ((p.comp g).partialMix (e ∘ g) k)) ≤
      (1 - (∑ i ∈ (range (k + 1)).map f, p i + ∑ i ∈ (range (k + 1)).map g, p i)) +
        |(∑ i ∈ (range (k + 1)).map f, p i) /
          (∑ i ∈ (range (k + 1)).map f, p i + ∑ i ∈ (range (k + 1)).map g, p i) - α| := by
    intro k
    set A := (range (k + 1)).map f
    set C := (range (k + 1)).map g
    have hA : A.Nonempty := by simp [A]
    have hC : C.Nonempty := by simp [C]
    have hsub : A ∪ C ⊆ range (N k + 1) := subset_union_left.trans (hN k)
    have hU : ∑ i ∈ A ∪ C, p i = ∑ i ∈ A, p i + ∑ i ∈ C, p i := sum_union (hAB k)
    have h₁ := p.mixingDistance_mixOn_le e hsub (hA.mono subset_union_left)
    rw [mixingDistance_comm, hU] at h₁
    have hsd : (A ∪ C) \ A = C := union_sdiff_cancel_left (hAB k)
    have hmAC : p.mixOn e (A ∪ C) (hA.mono subset_union_left) =
        mix (toI ((∑ i ∈ A, p i) / ∑ i ∈ A ∪ C, p i)) (p.mixOn e A hA) (p.mixOn e C hC) := by
      rw [mixOn, finMix_eq_mix e subset_union_left (fun i _ ↦ p.nonneg i) (p.sum_pos hA)
        (by rw [hsd]; exact p.sum_pos hC)]
      congr 1
      exact finMix_congr e hsd _ _ _ _
    have hFc : (toI ((∑ i ∈ A, p i) / ∑ i ∈ A ∪ C, p i) : ℝ) =
        (∑ i ∈ A, p i) / (∑ i ∈ A, p i + ∑ i ∈ C, p i) := by
      rw [hU]
      exact coe_toI (div_nonneg (p.sum_pos hA).le (by linarith [p.sum_pos hA, p.sum_pos hC]))
        ((div_le_one (by linarith [p.sum_pos hA, p.sum_pos hC])).2 (by linarith [p.sum_pos hC]))
    have h₂ := mixingDistance_mix_mix_le (toI ((∑ i ∈ A, p i) / ∑ i ∈ A ∪ C, p i)) α
      (p.mixOn e A hA) (p.mixOn e C hC)
    rw [hFc] at h₂
    rw [← hmAC] at h₂
    rw [partialMix_comp, partialMix_comp]
    refine (mixingDistance_triangle _ (p.mixOn e (A ∪ C) (hA.mono subset_union_left)) _).trans
      (add_le_add h₁ (h₂.trans ?_))
    exact mul_le_of_le_one_right (abs_nonneg _) (mixingDistance_le_one _ _)
  have hlim : Tendsto (fun k ↦
      (1 - (∑ i ∈ (range (k + 1)).map f, p i + ∑ i ∈ (range (k + 1)).map g, p i)) +
        |(∑ i ∈ (range (k + 1)).map f, p i) /
          (∑ i ∈ (range (k + 1)).map f, p i + ∑ i ∈ (range (k + 1)).map g, p i) - α|)
      atTop (𝓝 0) := by
    have h1 := hPA.add hPB
    rw [hsum] at h1
    have h2 := ((hPA.div h1 one_ne_zero).sub_const (α : ℝ)).abs
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [div_one, ← hα, sub_self, abs_zero] at h2
    rw [sub_self] at h3
    simpa using h3.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ mixingDistance_nonneg _ _) hbound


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

/-- Proposition 2(b) of `ES4-op1`: if the rest `Σ_{i > n} (pᵢ / (1 - Pₙ)) eᵢ` converges to `t`,
then `Σᵢ pᵢ eᵢ = Pₙ mₙ + (1 - Pₙ) t`. -/
theorem eq_mix_of_hasMixture_rest {e : ℕ → X} {m : X} (h : p.HasMixture e m) (n : ℕ) {t : X}
    (ht : (p.rest n).HasMixture (restEns e n) t) :
    m = mix (toI (p.P n)) (p.partialMix e n) t := by
  have hl : Tendsto (fun k ↦ p.partialMix e (k + (n + 1))) atTop (𝓝 m) :=
    h.comp (tendsto_add_atTop_nat (n + 1))
  have hc : Tendsto (fun k ↦ toI (p.P n / p.P (k + (n + 1)))) atTop (𝓝 (toI (p.P n))) := by
    have := (tendsto_const_nhds (x := p.P n)).div (p.tendsto_P.comp (tendsto_add_atTop_nat (n + 1)))
      one_ne_zero
    rw [div_one] at this
    exact (continuous_projIcc.tendsto _).comp this
  have hr := (continuous_mix.tendsto (toI (p.P n), p.partialMix e n, t)).comp
    (hc.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ht))
  refine tendsto_nhds_unique hl ?_
  simpa [Function.comp_def, ← p.partialMix_add_eq_mix] using hr

/-- Proposition 2(b) of `ES4-op1`: if the rest converges, then `D(mₙ, Σᵢ pᵢ eᵢ) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture_rest {e : ℕ → X} {m : X}
    (h : p.HasMixture e m) (n : ℕ) {t : X} (ht : (p.rest n).HasMixture (restEns e n) t) :
    mixingDistance (p.partialMix e n) m ≤ 1 - p.P n := by
  rw [p.eq_mix_of_hasMixture_rest h n ht]
  refine (mixingDistance_mix_self_le _ _ _).trans_eq ?_
  rw [unitInterval.coe_symm_eq, coe_toI (p.P_pos n).le (p.P_le_one n)]

/-- Theorem 15(c) of the note: if `ℕ` is split into the ranges of `f` and `g` and the submixtures
along `f` and `g` converge, to `a` and `b`, then `Σᵢ pᵢ eᵢ = p_f a + p_g b`. -/
theorem eq_mix_of_hasMixture_comp {e : ℕ → X} {m : X} (h : p.HasMixture e m) {f g : ℕ ↪ ℕ}
    (hfg : IsCompl (Set.range f) (Set.range g)) {a b : X} (ha : (p.comp f).HasMixture (e ∘ f) a)
    (hb : (p.comp g).HasMixture (e ∘ g) b) :
    m = mix (toI (∑' k, p (f k))) a b := by
  obtain ⟨N, hNt, hD⟩ := p.exists_tendsto_mixingDistance_regroup e hfg
  have hM := (continuous_mix.tendsto (toI (∑' k, p (f k)), a, b)).comp
    (tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb))
  exact eq_of_tendsto_of_tendsto_mixingDistance (h.comp hNt) hM hD

end Weights

end EnsembleSpace
