/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ConvexSupremum
public import EnsembleSpace.FiniteDimension
public import EnsembleSpace.MissingTail.Basic

import EnsembleSpace.FiniteClassical.Basic
import ForMathlib.Analysis.Convex.Tsum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differences between the hulls

The remarks of the book's section *Convex subsets and hulls* (chapter *Ensemble spaces*).

* In a finite-dimensional ensemble space the `σ`-hull is the convex hull. The book refers to
  Carathéodory's theorem, but this theorem is about finite mixtures. What is needed is that a convex
  set in a finite-dimensional space contains the infinite mixtures of its elements, whether it is
  closed or not (`Convex.hasSum_mem_of_finiteDimensional`).
* The closed hull can be larger than the `σ`-hull in finite dimension, already for the
  distributions on two outcomes.
* The `σ`-hull and the closed hull are not continuous from below, and neither the three hulls nor
  the convex supremum are continuous from above.

## Main results

* `EnsembleSpace.sigmaHull_eq_convexHull`: the hulls agree in finite dimension;
* `EnsembleSpace.TwoOutcomes.sigmaHull_ne_closedHull`;
* `EnsembleSpace.TwoOutcomes.closedHull_iUnion_ne`, `EnsembleSpace.MissingTail.sigmaHull_iUnion_ne`:
  no continuity from below;
* `EnsembleSpace.TwoOutcomes.hull_iInter_ne`, `EnsembleSpace.convexSupremum_iInter_lt`: no
  continuity from above.
-/

public noncomputable section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace

open Differences

section FiniteDimensional

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- **In a finite-dimensional ensemble space every convex set is `σ`-convex.** -/
theorem isSigmaConvex_of_finiteDimensional [FiniteDimensional ℝ (LinearExtension ℝ X)] {A : Set X}
    (hA : IsConvexSet ℝ A) : IsSigmaConvex A := by
  intro p e m he hm
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hconv : Convex ℝ (embed x₀ '' A) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨_, hA.convexCombPair_mem ha hb hs ht hst, ?_⟩
    rw [mix_eq_convexCombPair, embed_mix, coe_symm_eq]
    congr 2
    simp only
    linarith
  have hbound (i : ℕ) : ‖p i • embed x₀ (e i)‖ ≤ p i := by
    rw [norm_smul, Real.norm_of_nonneg (p.nonneg i), embed, norm_diff]
    exact mul_le_of_le_one_right (p.nonneg i) (mixingDistance_le_one _ _)
  have : ProperSpace (Differences X) := FiniteDimensional.proper_real _
  have hsum : Summable fun i ↦ p i • embed x₀ (e i) :=
    .of_norm_bounded p.hasSum.summable hbound
  have hpart (n : ℕ) : p.P n • embed x₀ (p.partialMix e n) =
      ∑ i ∈ Finset.range (n + 1), p i • embed x₀ (e i) := by
    have := map_finMix_smul (embed_mix x₀) e (Finset.nonempty_range_add_one (n := n))
      (p := p) fun i _ ↦ p.pos i
    rw [Weights.partialMix, Weights.mixOn, this, Weights.P,
      smul_inv_smul₀ (p.sum_pos Finset.nonempty_range_add_one).ne']
  have h1 : Tendsto (fun n ↦ p.P n • embed x₀ (p.partialMix e n)) atTop (𝓝 (embed x₀ m)) := by
    simpa using p.tendsto_P.smul (((continuous_embed x₀).tendsto m).comp hm)
  have h2 : HasSum (fun i ↦ p i • embed x₀ (e i)) (embed x₀ m) := by
    refine (hsum.hasSum_iff_tendsto_nat).2 ((tendsto_add_atTop_iff_nat 1).1 (h1.congr hpart))
  obtain ⟨a, ha, h⟩ := hconv.hasSum_mem_of_finiteDimensional p.pos p.hasSum
    (fun i ↦ mem_image_of_mem _ (he i)) h2
  rwa [← embed_injective x₀ h]

/-- **In a finite-dimensional ensemble space the `σ`-hull is the convex hull.** -/
theorem sigmaHull_eq_convexHull [FiniteDimensional ℝ (LinearExtension ℝ X)] (A : Set X) :
    sigmaHull A = convexHull ℝ A :=
  (sigmaHull_min subset_convexHull_self (isSigmaConvex_of_finiteDimensional .convexHull)).antisymm
    (convexHull_subset_sigmaHull A)

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- **The convex supremum is not continuous from above.** If a decreasing sequence of nonempty sets
has the empty intersection, and `f ≥ c > f₀` on the hull of the first one, then the values of the
sets are at least `c`, but the value of the intersection is `f₀`. -/
theorem convexSupremum_iInter_lt {α : Type*} [CompleteLattice α] {f : X → α} {f₀ c : α}
    (hc : f₀ < c) {A : ℕ → Set X} (hA : Antitone A) (hne : ∀ i, (A i).Nonempty)
    (hi : ⋂ i, A i = ∅) (hf : ∀ e ∈ A 0, c ≤ f e) :
    convexSupremum f f₀ (⋂ i, A i) < ⨅ i, convexSupremum f f₀ (A i) := by
  rw [hi, convexSupremum_empty]
  refine hc.trans_le (le_iInf fun i ↦ ?_)
  obtain ⟨e, he⟩ := hne i
  exact (hf e (hA (Nat.zero_le i) he)).trans (le_convexSupremum (subset_convexHull_self he))

end FiniteDimensional

/-! ### Two outcomes -/

namespace TwoOutcomes

/-- The distribution with the probability `t` of `true`. -/
def coin (t : I) : StdSimplex ℝ Bool := mix t (.single true) (.single false)

/-- The probability of `true`. -/
def prob (e : StdSimplex ℝ Bool) : ℝ := e.weights true

lemma prob_coin (t : I) : prob (coin t) = t := by
  simp [prob, coin, FiniteClassical.weights_mix_apply]

lemma prob_mix (p : I) (a b : StdSimplex ℝ Bool) :
    prob (mix p a b) = p * prob a + σ p * prob b := FiniteClassical.weights_mix_apply p a b true

lemma continuous_prob : Continuous prob := StdSimplex.continuous_weights_apply ℝ true

lemma continuous_coin : Continuous coin := continuous_mix_left _ _

lemma isConvexSet_preimage_prob {s : Set ℝ} (hs : Convex ℝ s) : IsConvexSet ℝ (prob ⁻¹' s) :=
  isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ by
    rw [mem_preimage, prob_mix]
    exact hs ha hb p.2.1 (σ p).2.1 (coe_add_coe_symm p)

/-- The set of the distributions with a positive probability of `true` is `σ`-convex. -/
lemma isSigmaConvex_prob_pos : IsSigmaConvex (prob ⁻¹' Ioi 0) := by
  intro p e m he hm
  have h1 : Tendsto (fun n ↦ p.P n * prob (p.partialMix e n)) atTop (𝓝 (1 * prob m)) :=
    p.tendsto_P.mul ((continuous_prob.tendsto m).comp hm)
  have h2 (n : ℕ) : p 0 * prob (e 0) ≤ p.P n * prob (p.partialMix e n) := by
    have := map_finMix (F := prob) prob_mix e (Finset.nonempty_range_add_one (n := n)) (p := p)
      fun i _ ↦ p.pos i
    rw [Weights.partialMix, Weights.mixOn, this, Weights.P,
      mul_inv_cancel_left₀ (p.sum_pos Finset.nonempty_range_add_one).ne']
    exact Finset.single_le_sum (f := fun i ↦ p i * prob (e i))
      (fun i _ ↦ mul_nonneg (p.nonneg i) (he i).le) (by simp)
  rw [one_mul] at h1
  exact (mul_pos (p.pos 0) (he 0)).trans_le (ge_of_tendsto' h1 h2)

lemma prob_injective : Function.Injective prob := fun a b h ↦ by
  have h1 (e : StdSimplex ℝ Bool) : e.weights true + e.weights false = 1 := by
    simpa using StdSimplex.total_of_fintype e
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  simp only [prob] at h
  cases i
  · linarith [h1 a, h1 b]
  · exact h

lemma not_isClosed_prob_pos : ¬ IsClosed (prob ⁻¹' Ioi 0) := fun hcl ↦ by
  have hlim : Tendsto (fun n : ℕ ↦ coin (toI (1 / (n + 1)))) atTop (𝓝 (coin (toI 0))) :=
    (continuous_coin.tendsto _).comp <| ((continuous_projIcc (h := zero_le_one)).tendsto _).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := hcl.mem_of_tendsto hlim <| Eventually.of_forall fun n ↦ by
    have hn : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    rw [mem_preimage, prob_coin, coe_toI (by positivity) hn]
    exact mem_Ioi.2 (by positivity)
  rw [mem_preimage, prob_coin, coe_toI le_rfl zero_le_one] at h1
  exact absurd h1 (lt_irrefl 0)

/-- **The closed hull can be larger than the `σ`-hull**, also in finite dimension: the distributions
with a positive probability of `true` form a `σ`-convex set that is not closed. -/
theorem sigmaHull_ne_closedHull : sigmaHull (prob ⁻¹' Ioi 0) ≠ closedHull (prob ⁻¹' Ioi 0) := by
  intro h
  rw [sigmaHull_eq_self.2 isSigmaConvex_prob_pos] at h
  exact not_isClosed_prob_pos (h ▸ isClosed_closedHull _)

/-- **The closed hull is not continuous from below.** The sets of the distributions with a
probability of `true` of at least `1 / (i + 1)` are closed and convex and increase to a set that is
not closed. -/
theorem closedHull_iUnion_ne : ∃ A : ℕ → Set (StdSimplex ℝ Bool), Monotone A ∧
    closedHull (⋃ i, A i) ≠ ⋃ i, closedHull (A i) := by
  refine ⟨fun i ↦ prob ⁻¹' Ici (1 / (i + 1)), fun i k h e he ↦ ?_, fun h ↦ ?_⟩
  · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)).trans
      (mem_Ici.1 he)
  · have h1 (i : ℕ) : closedHull (prob ⁻¹' Ici (1 / ((i : ℝ) + 1))) = prob ⁻¹' Ici (1 / (i + 1)) :=
      closedHull_eq_self.2 ⟨isConvexSet_preimage_prob (convex_Ici _),
        isClosed_Ici.preimage continuous_prob⟩
    simp only [h1] at h
    have h2 : ⋃ i : ℕ, prob ⁻¹' Ici (1 / ((i : ℝ) + 1)) = prob ⁻¹' Ioi 0 := by
      ext e
      simp only [mem_iUnion, mem_preimage, mem_Ici, mem_Ioi]
      exact ⟨fun ⟨i, hi⟩ ↦ lt_of_lt_of_le (by positivity) hi,
        fun he ↦ (exists_nat_one_div_lt he).imp fun i hi ↦ hi.le⟩
    rw [h2] at h
    exact not_isClosed_prob_pos (h ▸ isClosed_closedHull _)

/-- **None of the three hulls is continuous from above.** The sets consist of the distribution with
the probability `0` of `true` and of those with a probability in `(1/2, 1/2 + 1/(i + 2)]`. All hulls
contain the distribution with the probability `1/2`, but the intersection contains only the first
distribution. -/
theorem hull_iInter_ne : ∃ A : ℕ → Set (StdSimplex ℝ Bool), Antitone A ∧
    convexHull ℝ (⋂ i, A i) ≠ ⋂ i, convexHull ℝ (A i) ∧
    sigmaHull (⋂ i, A i) ≠ ⋂ i, sigmaHull (A i) ∧
    closedHull (⋂ i, A i) ≠ ⋂ i, closedHull (A i) := by
  let A : ℕ → Set (StdSimplex ℝ Bool) := fun i ↦
    prob ⁻¹' ({0} ∪ Ioc (1 / 2) (1 / 2 + 1 / (i + 2)))
  have hpos (i : ℕ) : (0 : ℝ) < 1 / (i + 2) := by positivity
  have hle (i : ℕ) : (1 : ℝ) / (i + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [i.cast_nonneg (α := ℝ)])
  have hmem (i : ℕ) : coin half ∈ convexHull ℝ (A i) := by
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = 1 / 2 + 1 / (i + 2) := ⟨_, rfl⟩
    have hx : 1 / 2 < x := by linarith [hpos i]
    have hx1 : x ≤ 1 := by linarith [hle i]
    have hx0 : (toI x : ℝ) = x := coe_toI (by linarith) hx1
    have e1 : coin (toI x) ∈ A i := by
      rw [mem_preimage, prob_coin, hx0]
      exact .inr ⟨hx, hxd.le⟩
    have e2 : coin 0 ∈ A i := by
      rw [mem_preimage, prob_coin]
      exact .inl rfl
    have e3 : coin half = mix (toI (1 / 2 / x)) (coin (toI x)) (coin 0) := by
      refine prob_injective ?_
      have : (toI (1 / 2 / x) : ℝ) = 1 / 2 / x :=
        coe_toI (by positivity) ((div_le_one (by linarith)).2 hx.le)
      rw [prob_mix, prob_coin, prob_coin, prob_coin, this, hx0, coe_half]
      have : x ≠ 0 := by linarith
      simp [this]
    rw [e3]
    exact isConvexSet_iff_mix_mem.1 .convexHull _ _ (subset_convexHull_self e1) _
      (subset_convexHull_self e2)
  have hinter : ⋂ i, A i ⊆ prob ⁻¹' {0} := fun e he ↦ by
    by_contra h0
    have h1 (i : ℕ) : prob e ∈ Ioc (1 / 2 : ℝ) (1 / 2 + 1 / (i + 2)) :=
      (mem_iInter.1 he i).resolve_left h0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h1 0).1)
    have h2 : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [(h1 n).2]
  have hnot : coin half ∉ closedHull (⋂ i, A i) := fun h ↦ by
    have := closedHull_min hinter (isConvexSet_preimage_prob (convex_singleton 0))
      (isClosed_singleton.preimage continuous_prob) h
    rw [mem_preimage, prob_coin, coe_half] at this
    norm_num at this
  have hσ := convexHull_subset_sigmaHull (X := StdSimplex ℝ Bool)
  have hc := sigmaHull_subset_closedHull (X := StdSimplex ℝ Bool)
  refine ⟨A, fun i k h ↦ preimage_mono (union_subset_union_right _ (Ioc_subset_Ioc_right ?_)),
    fun h ↦ hnot (hc _ (hσ _ (h ▸ mem_iInter.2 hmem))),
    fun h ↦ hnot (hc _ (h ▸ mem_iInter.2 fun i ↦ hσ _ (hmem i))),
    fun h ↦ hnot (h ▸ mem_iInter.2 fun i ↦ hc _ (hσ _ (hmem i)))⟩
  have : (i : ℝ) ≤ k := by exact_mod_cast h
  gcongr

end TwoOutcomes

/-! ### Infinitely many outcomes -/

/-- **The `σ`-hull is not continuous from below.** An infinite mixture `∑ᵢ pᵢ δᵢ` is in the `σ`-hull
of the set of all `δᵢ`, but not in the `σ`-hull of finitely many of them. -/
theorem MissingTail.sigmaHull_iUnion_ne (p : Procedure) :
    ∃ A : ℕ → Set (FinMixture p), Monotone A ∧ sigmaHull (⋃ i, A i) ≠ ⋃ i, sigmaHull (A i) := by
  refine ⟨fun i ↦ point p '' Iic i, fun i k h ↦ image_mono (Iic_subset_Iic.2 h), fun h ↦ ?_⟩
  have h1 : full p ∈ sigmaHull (⋃ i, point p '' Iic i) :=
    isSigmaConvex_sigmaHull _ p.toWeights (point p) _ (fun i ↦ subset_sigmaHull _
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_Iic.2 le_rfl)⟩)) hasMixture_full
  rw [h] at h1
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  -- the hull of finitely many `δᵢ` is compact, hence closed
  have h2 : closedHull (point p '' Iic i) = convexHull ℝ (point p '' Iic i) := by
    rw [closedHull_eq_closure, (isCompact_convexHull ((finite_Iic i).image _)).isClosed.closure_eq]
  have h3 : convexHull ℝ (point p '' Iic i) ⊆ {x | weight x = 0} :=
    convexHull_min (by rintro _ ⟨k, -, rfl⟩; exact weight_point k)
      (isConvexSet_iff_mix_mem.2 fun t a (ha : weight a = 0) b (hb : weight b = 0) ↦ by
        change weight (mix t a b) = 0
        rw [weight_mix, ha, hb, mul_zero, mul_zero, add_zero])
  have h4 : weight (full p) = 0 := h3 (h2 ▸ sigmaHull_subset_closedHull _ hi)
  rw [weight_full] at h4
  exact one_ne_zero h4

end EnsembleSpace
