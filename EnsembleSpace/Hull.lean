/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.InfiniteMixture
public import ForMathlib.Geometry.Convex.Hull

import EnsembleSpace.Differences

/-!
# Hulls

The three hulls of a set of ensembles of the book's section *Convex subsets and hulls* (chapter
*Ensemble spaces*). The *convex hull* is Mathlib's `Convexity.convexHull ℝ A`. The *`σ`-hull* is the
smallest set that contains `A` and is closed under infinite mixtures, the *closed hull* the smallest
closed convex set that contains `A`. All three are closure operators, so the sets that are equal to
their own hull form complete lattices, in which the infimum is the intersection.

A `σ`-convex set is convex: `p a + p̄ b` is the infinite mixture of `a, b, b, …` with the weights
`p, p̄/2, p̄/4, …`. Its partial mixtures are `(p/Pₙ) a + (1 - p/Pₙ) b`.

In the book the weights of an infinite mixture can be zero, whereas those of
`EnsembleSpace.Weights` are positive. For `σ`-convexity this makes no difference
(`EnsembleSpace.IsSigmaConvex.mem_of_tendsto_finMix`).

## Main definitions

* `EnsembleSpace.IsSigmaConvex A`: `A` is closed under infinite mixtures;
* `EnsembleSpace.sigmaHull`, `EnsembleSpace.closedHull`: the closure operators;
* `EnsembleSpace.IsPolytope P`: `P` is the convex hull of a finite nonempty set.

## Main results

* `EnsembleSpace.IsSigmaConvex.of_isClosed`, `EnsembleSpace.IsSigmaConvex.isConvexSet`: closed
  convex sets are `σ`-convex, and `σ`-convex sets are convex;
* `EnsembleSpace.convexHull_subset_sigmaHull`, `EnsembleSpace.sigmaHull_subset_closedHull`;
* `EnsembleSpace.closedHull_eq_closure`: the closed hull is the closure of the convex hull;
* `EnsembleSpace.convexHull_iUnion_of_monotone`: the convex hull is continuous from below;
* `EnsembleSpace.IsPolytope.isCompact`: polytopes are compact.
-/

@[expose] public noncomputable section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-- A set is convex if and only if it is closed under mixing. -/
lemma isConvexSet_iff_mix_mem {A : Set X} :
    IsConvexSet ℝ A ↔ ∀ (p : I), ∀ a ∈ A, ∀ b ∈ A, mix p a b ∈ A := by
  refine ⟨fun h p a ha b hb ↦ h.convexCombPair_mem ha hb _ _ _, fun h ↦ ?_⟩
  refine .of_convexCombPair_mem fun s t hs ht hst a ha b hb ↦ ?_
  rw [mix_eq_convexCombPair]
  exact h _ a ha b hb

/-- For nonempty `A` and `B` the convex hull of `A ∪ B` consists of the mixtures of an element of
the hull of `A` and one of the hull of `B`. -/
lemma mem_convexHull_union_iff_mix {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {x : X} :
    x ∈ convexHull ℝ (A ∪ B) ↔
      ∃ p : I, ∃ a ∈ convexHull ℝ A, ∃ b ∈ convexHull ℝ B, mix p a b = x := by
  rw [mem_convexHull_union_iff hA hB]
  constructor
  · rintro ⟨a, ha, b, hb, s, t, hs, ht, hst, rfl⟩
    exact ⟨_, a, ha, b, hb, (mix_eq_convexCombPair hs ht hst a b).symm⟩
  · rintro ⟨p, a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, _, _, _, _, _, rfl⟩

/-- A convex set contains the finite mixtures of its elements. -/
lemma finMix_mem {ι : Type*} {A : Set X} (hA : IsConvexSet ℝ A) {p : ι → ℝ} {e : ι → X}
    {s : Finset ι} (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i)
    (he : ∀ i ∈ s, p i ≠ 0 → e i ∈ A) : finMix p e s hp hs ∈ A := by
  classical
  refine hA.iConvexComb_mem fun i hi ↦ ?_
  rw [weights_finDist, Finsupp.smul_apply, Finsupp.finsetSum_apply] at hi
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', smul_eq_mul, ne_eq, mul_eq_zero,
    ite_eq_right_iff, not_or, not_forall] at hi
  exact he i hi.2.1 hi.2.2

/-- **The convex hull is continuous from below**: it commutes with increasing unions. -/
theorem convexHull_iUnion_of_monotone {A : ℕ → Set X} (hA : Monotone A) :
    convexHull ℝ (⋃ i, A i) = ⋃ i, convexHull ℝ (A i) :=
  convexHull_iUnion_of_directed hA.directed_le

/-- `m_{n+1} = (Pₙ / P_{n+1}) mₙ + (1 - Pₙ / P_{n+1}) e_{n+1}`. -/
lemma Weights.partialMix_succ (p : Weights) (e : ℕ → X) (n : ℕ) :
    p.partialMix e (n + 1) = mix (toI (p.P n / p.P (n + 1))) (p.partialMix e n) (e (n + 1)) := by
  have := p.partialMix_add_eq_mix e n 0
  rw [zero_add] at this
  rw [this]
  congr 1
  rw [Weights.partialMix_rest]
  exact finMix_congr e (t := {n + 1}) (by simp) _ _ (by simp [p.nonneg]) (by simp [p.pos]) |>.trans
    (finMix_singleton ..)

/-- The first weight `t`, followed by the weights `(1 - t) pᵢ`. -/
def Weights.cons (p : Weights) (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : Weights where
  toFun
    | 0 => t
    | i + 1 => (1 - t) * p i
  pos
    | 0 => h₀
    | i + 1 => mul_pos (sub_pos.2 h₁) (p.pos i)
  hasSum := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using p.hasSum.mul_left (1 - t)

end Convex

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]

/-! ### `σ`-convex sets, the `σ`-hull and the closed hull -/

variable {A B : Set X}

/-- **A `σ`-convex set** contains all infinite mixtures of its elements. -/
def IsSigmaConvex (A : Set X) : Prop :=
  ∀ (p : Weights) (e : ℕ → X) (m : X), (∀ i, e i ∈ A) → p.HasMixture e m → m ∈ A

/-- **A closed convex set is `σ`-convex.** -/
theorem IsSigmaConvex.of_isClosed (hA : IsConvexSet ℝ A) (hc : IsClosed A) : IsSigmaConvex A :=
  fun p _ _ he hm ↦ hc.mem_of_tendsto hm <| Eventually.of_forall fun _ ↦
    finMix_mem hA (fun i _ ↦ p.nonneg i) _ fun i _ _ ↦ he i

lemma IsSigmaConvex.sInter {S : Set (Set X)} (hS : ∀ A ∈ S, IsSigmaConvex A) :
    IsSigmaConvex (⋂₀ S) :=
  fun p e m he hm A hA ↦ hS A hA p e m (fun i ↦ he i A hA) hm

lemma isSigmaConvex_univ : IsSigmaConvex (univ : Set X) := fun _ _ _ _ _ ↦ mem_univ _

/-- **The `σ`-hull**: the smallest `σ`-convex set that contains `A`. -/
def sigmaHull : ClosureOperator (Set X) :=
  .ofCompletePred IsSigmaConvex fun _ ↦ .sInter

/-- **The closed hull**: the smallest closed convex set that contains `A`. -/
def closedHull : ClosureOperator (Set X) :=
  .ofCompletePred (fun A ↦ IsConvexSet ℝ A ∧ IsClosed A) fun _ h ↦
    ⟨.sInter fun A hA ↦ (h A hA).1, isClosed_sInter fun A hA ↦ (h A hA).2⟩

lemma subset_sigmaHull (A : Set X) : A ⊆ sigmaHull A := sigmaHull.le_closure A

lemma subset_closedHull (A : Set X) : A ⊆ closedHull A := closedHull.le_closure A

lemma isSigmaConvex_sigmaHull (A : Set X) : IsSigmaConvex (sigmaHull A) :=
  (sigmaHull (X := X)).isClosed_closure A

lemma isConvexSet_closedHull (A : Set X) : IsConvexSet ℝ (closedHull A) :=
  ((closedHull (X := X)).isClosed_closure A).1

lemma isClosed_closedHull (A : Set X) : IsClosed (closedHull A) :=
  ((closedHull (X := X)).isClosed_closure A).2

lemma sigmaHull_min (h : A ⊆ B) (hB : IsSigmaConvex B) : sigmaHull A ⊆ B :=
  (sigmaHull (X := X)).closure_min h hB

lemma closedHull_min (h : A ⊆ B) (hB : IsConvexSet ℝ B) (hc : IsClosed B) : closedHull A ⊆ B :=
  (closedHull (X := X)).closure_min h ⟨hB, hc⟩

/-- A set is `σ`-convex if and only if it is its own `σ`-hull. -/
theorem sigmaHull_eq_self : sigmaHull A = A ↔ IsSigmaConvex A :=
  ((sigmaHull (X := X)).isClosed_iff).symm

/-- A set is closed and convex if and only if it is its own closed hull. -/
theorem closedHull_eq_self : closedHull A = A ↔ IsConvexSet ℝ A ∧ IsClosed A :=
  ((closedHull (X := X)).isClosed_iff).symm

/-- The `σ`-hull is contained in the closed hull. -/
theorem sigmaHull_subset_closedHull (A : Set X) : sigmaHull A ⊆ closedHull A :=
  sigmaHull_min (subset_closedHull A) (.of_isClosed (isConvexSet_closedHull A)
    (isClosed_closedHull A))

/-! ### The lattices of convex, `σ`-convex and closed convex sets -/

/-- For a closure operator on the subsets of `X` the closed subsets form a complete lattice. -/
abbrev completeLatticeCloseds {Y : Type*} (c : ClosureOperator (Set Y)) :
    CompleteLattice c.Closeds := c.gi.liftCompleteLattice

/-- The infimum of closed subsets is their intersection. With the empty intersection this includes
that the whole space is closed. -/
lemma coe_sInf_closeds {Y : Type*} (c : ClosureOperator (Set Y)) (S : Set c.Closeds) :
    letI := completeLatticeCloseds c
    ((sInf S : c.Closeds) : Set Y) = ⋂ A ∈ S, (A : Set Y) :=
  let _ := completeLatticeCloseds c
  c.gi.gc.u_sInf

/-- The supremum of closed subsets is the closure of their union. -/
lemma coe_sSup_closeds {Y : Type*} (c : ClosureOperator (Set Y)) (S : Set c.Closeds) :
    letI := completeLatticeCloseds c
    ((sSup S : c.Closeds) : Set Y) = c (⋃ A ∈ S, (A : Set Y)) := by
  let _ := completeLatticeCloseds c
  rw [← c.gi.l_sSup_u_image S, sSup_image]
  rfl

/-- The convex sets, ordered by inclusion, form a complete lattice. -/
instance : CompleteLattice (Convexity.convexHull ℝ (X := X)).Closeds := completeLatticeCloseds _

/-- The `σ`-convex sets, ordered by inclusion, form a complete lattice. -/
instance : CompleteLattice (sigmaHull (X := X)).Closeds := completeLatticeCloseds _

/-- The closed convex sets, ordered by inclusion, form a complete lattice. -/
instance : CompleteLattice (closedHull (X := X)).Closeds := completeLatticeCloseds _

/-! ### `σ`-convex sets are convex -/

variable [EnsembleSpace X]

/-- `p a + p̄ b` with `p ∈ (0, 1)` is the infinite mixture of `a, b, b, …` with the weights
`p, p̄/2, p̄/4, …`. -/
lemma hasMixture_cons_halving {t : I} (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1) (a b : X) :
    (Weights.halving.cons t h₀ h₁).HasMixture (fun i ↦ i.casesOn a fun _ ↦ b) (mix t a b) := by
  set q := Weights.halving.cons t h₀ h₁
  have hq0 : q 0 = t := rfl
  have ht : ∀ n, (t : ℝ) ≤ q.P n := fun n ↦ by
    rw [← hq0]
    exact Finset.single_le_sum (f := q) (fun i _ ↦ q.nonneg i) (by simp)
  have key : ∀ n, q.partialMix (fun i ↦ i.casesOn a fun _ ↦ b) n =
      mix (toI (t / q.P n)) a b := fun n ↦ by
    induction n with
    | zero =>
      have h : q.P 0 = t := by simp [Weights.P, hq0]
      have h1 : toI ((t : ℝ) / q.P 0) = 1 :=
        Subtype.ext (by rw [h, div_self h₀.ne', coe_toI zero_le_one le_rfl]; rfl)
      rw [h1, mix_one]
      exact finMix_congr _ (t := {0}) (by simp) _ _ (by simp [q.nonneg]) (by simp [q.pos])
        |>.trans (finMix_singleton ..)
    | succ n ih =>
      have hP := q.P_pos n
      have hP' := q.P_pos (n + 1)
      have hle : q.P n ≤ q.P (n + 1) := by rw [q.P_succ]; linarith [q.pos (n + 1)]
      rw [Weights.partialMix_succ, ih]
      apply LinearExtension.of_injective (R := ℝ)
      simp only [of_mix, coe_symm_eq]
      rw [coe_toI (by positivity) ((div_le_one hP').2 hle),
        coe_toI (by positivity) ((div_le_one hP).2 (ht n)),
        coe_toI (by positivity) ((div_le_one hP').2 (ht (n + 1)))]
      match_scalars <;> field_simp
      ring
  have hlim : Tendsto (fun n ↦ toI (t / q.P n)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n ↦ (t : ℝ) / q.P n) atTop (𝓝 (t / 1)) :=
      tendsto_const_nhds.div q.tendsto_P one_ne_zero
    rw [div_one] at h1
    have h2 := (continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto (t : ℝ) |>.comp h1
    rwa [projIcc_val] at h2
  exact (((continuous_mix_left a b).tendsto t).comp hlim).congr fun n ↦ (key n).symm

/-- **A `σ`-convex set is convex.** -/
theorem IsSigmaConvex.isConvexSet (hA : IsSigmaConvex A) : IsConvexSet ℝ A := by
  refine isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ ?_
  rcases p.2.1.eq_or_lt with h₀ | h₀
  · obtain rfl : p = 0 := Subtype.ext h₀.symm
    rwa [mix_zero]
  rcases p.2.2.eq_or_lt with h₁ | h₁
  · obtain rfl : p = 1 := Subtype.ext h₁
    rwa [mix_one]
  exact hA _ _ _ (fun i ↦ by cases i <;> assumption) (hasMixture_cons_halving h₀ h₁ a b)

/-- A `σ`-convex set contains also the infinite mixtures with some weights zero, as the book allows
them. Here `n₀` is an index with `P_{n₀} > 0`, and only the ensembles of positive weight have to be
in the set. -/
theorem IsSigmaConvex.mem_of_tendsto_finMix (hA : IsSigmaConvex A) {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {e : ℕ → X} (he : ∀ i, p i ≠ 0 → e i ∈ A) {n₀ : ℕ}
    (h₀ : ∀ n, n₀ ≤ n → 0 < ∑ i ∈ Finset.range (n + 1), p i) {m : X}
    (hm : Tendsto (fun n : ℕ ↦ finMix p e (Finset.range (n₀ + n + 1)) (fun i _ ↦ hp i)
      (h₀ _ (Nat.le_add_right n₀ n))) atTop (𝓝 m)) : m ∈ A := by
  classical
  by_cases hfin : (Function.support p).Finite
  · -- finitely many positive weights: the sequence is constant from some index on
    obtain ⟨N, hN⟩ : ∃ N, ∀ i, N ≤ i → p i = 0 := by
      obtain ⟨N, hN⟩ := hfin.bddAbove
      exact ⟨N + 1, fun i hi ↦ by
        by_contra h
        exact absurd (hN h) (by omega)⟩
    have hconst : ∀ n, N ≤ n → finMix p e (Finset.range (n₀ + n + 1)) (fun i _ ↦ hp i)
        (h₀ _ (Nat.le_add_right n₀ n)) = finMix p e (Finset.range (n₀ + N + 1)) (fun i _ ↦ hp i)
        (h₀ _ (Nat.le_add_right n₀ N)) := fun n hn ↦
      finMix_eq_of_sum_sdiff_eq_zero e (Finset.range_subset_range.2 (by omega)) _ _
        (Finset.sum_eq_zero fun i hi ↦ hN i (by simp at hi; omega)) _
    have := tendsto_nhds_unique hm (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop N).mono fun n hn ↦ (hconst n hn).symm)
    rw [this]
    exact finMix_mem hA.isConvexSet _ _ fun i _ hi ↦ he i hi
  · -- infinitely many positive weights: enumerate them in increasing order
    have hinf : (Function.support p).Infinite := hfin
    have : Infinite (Function.support p) := hinf.to_subtype
    let f : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet (Function.support p)
    have hf : range f = Function.support p := Nat.orderEmbeddingOfSet_range _
    have hfp : ∀ k, p (f k) ≠ 0 := fun k ↦ by
      have : f k ∈ range f := mem_range_self k
      rwa [hf] at this
    let q : Weights :=
      { toFun k := p (f k)
        pos k := (hp _).lt_of_ne' (hfp k)
        hasSum := (f.injective.hasSum_iff fun i hi ↦ by
          rw [hf] at hi
          simpa using hi).2 hs }
    refine hA q (e ∘ f) m (fun k ↦ he _ (hfp k)) ?_
    -- the partial mixtures of the positive weights are a subsequence
    have hsub : ∀ k, q.partialMix (e ∘ f) (n₀ + k) = finMix p e
        (Finset.range (n₀ + (f (n₀ + k) - n₀) + 1)) (fun i _ ↦ hp i)
        (h₀ _ (Nat.le_add_right _ _)) := fun k ↦ by
      have hfk : n₀ + k ≤ f (n₀ + k) := f.strictMono.le_apply
      have hss : (Finset.range (n₀ + k + 1)).map f.toEmbedding ⊆
          Finset.range (n₀ + (f (n₀ + k) - n₀) + 1) := fun i hi ↦ by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hi
        have : f l ≤ f (n₀ + k) := f.monotone (by simp at hl; omega)
        simp only [Finset.mem_range]
        change f l < _
        omega
      have hpos : 0 < ∑ i ∈ (Finset.range (n₀ + k + 1)).map f.toEmbedding, p i := by
        rw [Finset.sum_map]
        exact q.P_pos _
      rw [finMix_eq_of_sum_sdiff_eq_zero e hss (fun i _ ↦ hp i) hpos ?_]
      · have := finMix_comp f.toEmbedding one_pos (p := p) e (Finset.range (n₀ + k + 1))
          (fun l _ ↦ by simpa using hp _) (by simp only [one_mul]; exact q.P_pos (n₀ + k))
          (fun i _ ↦ hp i) hpos
        rw [← this]
        simp only [one_mul]
        rfl
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        by_contra hpi
        obtain ⟨l, rfl⟩ : i ∈ range f := hf ▸ hpi
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map, not_exists, not_and] at hi
        refine hi.2 l ?_ rfl
        have : f l ≤ f (n₀ + k) := by omega
        exact Nat.lt_succ_of_le (f.le_iff_le.1 this)
    have hlim : Tendsto (fun k ↦ f (n₀ + k) - n₀) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
      have : n₀ + k ≤ f (n₀ + k) := f.strictMono.le_apply
      simp only [id]
      omega
    have h1 := (hm.comp hlim).congr fun k ↦ (hsub k).symm
    exact (tendsto_add_atTop_iff_nat n₀).1 (h1.congr fun k ↦ by rw [add_comm])

/-! ### Comparison of the hulls -/

/-- The convex hull is contained in the `σ`-hull. -/
theorem convexHull_subset_sigmaHull (A : Set X) : convexHull ℝ A ⊆ sigmaHull A :=
  convexHull_min (subset_sigmaHull A) (isSigmaConvex_sigmaHull A).isConvexSet

/-- The closure of a convex set is convex. -/
theorem isConvexSet_closure (hA : IsConvexSet ℝ A) : IsConvexSet ℝ (closure A) :=
  isConvexSet_iff_mix_mem.2 fun p _ ha _ hb ↦
    map_mem_closure₂ (f := mix p) (continuous_mix.comp (continuous_const.prodMk continuous_id))
      ha hb (isConvexSet_iff_mix_mem.1 hA p)

/-- **The closed hull is the closure of the convex hull.** -/
theorem closedHull_eq_closure (A : Set X) : closedHull A = closure (convexHull ℝ A) :=
  (closedHull_min (subset_convexHull_self.trans subset_closure) (isConvexSet_closure .convexHull)
    isClosed_closure).antisymm <| closure_minimal
      ((convexHull_subset_sigmaHull A).trans (sigmaHull_subset_closedHull A))
      (isClosed_closedHull A)

/-! ### Polytopes -/

/-- **A polytope** is the convex hull of a finite nonempty set of ensembles. -/
def IsPolytope (P : Set X) : Prop := ∃ A : Set X, A.Finite ∧ A.Nonempty ∧ P = convexHull ℝ A

/-- The convex hull of a finite set of ensembles is compact. -/
theorem isCompact_convexHull (hA : A.Finite) : IsCompact (convexHull ℝ A) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simp
  | @insert a A _ _ ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    have h : convexHull ℝ (insert a A) =
        (fun q : I × X ↦ mix q.1 a q.2) '' (univ ×ˢ convexHull ℝ A) := by
      ext x
      rw [insert_eq, mem_convexHull_union_iff_mix (singleton_nonempty a) hA]
      constructor
      · rintro ⟨p, b, hb, c, hc, rfl⟩
        rw [convexHull_singleton] at hb
        obtain rfl := hb
        exact ⟨(p, c), ⟨mem_univ _, hc⟩, rfl⟩
      · rintro ⟨⟨p, c⟩, ⟨-, hc⟩, rfl⟩
        exact ⟨p, a, by simp, c, hc, rfl⟩
    rw [h]
    exact (isCompact_univ.prod ih).image
      (continuous_mix.comp (f := fun q : I × X ↦ (q.1, a, q.2)) (by fun_prop))

/-- **Polytopes are compact.** -/
theorem IsPolytope.isCompact {P : Set X} (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨A, hA, -, rfl⟩ := hP
  exact isCompact_convexHull hA

end EnsembleSpace
