/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Boundedness
public import EnsembleSpace.Segment
public import EnsembleSpace.SimplexBoundary

/-!
# Finite-dimensional affine subsets of an ensemble space

The section *Finite-dimensional ensemble spaces and subspaces* of the chapter *Ensemble spaces* of
*Assumptions of Physics*, for affine subsets `A` of finite dimension. The ensemble space itself can
have infinite dimension. The mixing entropy bounds these subsets, and they are closed.

**Proof.** An internal point `a` of a finite-dimensional convex set `A` is the center of a simplex
of the same dimension in `A` (`EnsembleSpace.IsInternalIn.exists_isSimplex`). The boundary of a
simplex is compact and does not contain `a`, so the mixing entropy with `a` has a positive minimum
`r` on it. Beyond the boundary it is larger, because it increases along segments, so the entropic
ball of radius `r` around `a` meets `A` only inside of the simplex. As the simplex can be shrunk
into every neighborhood of `a`, the entropic balls determine the neighborhoods of `a` in `A`. The
mixing entropy of `a` and `p a + p̄ e` tends to zero as `p → 1`, uniformly in `e`. Hence `A` is
bounded around `a`.

If `bᵢ → b` with `bᵢ ∈ A` outside of the simplex, the segments from `a` to `bᵢ` cross the boundary
at `pᵢ a + p̄ᵢ bᵢ`. A limit `p a + p̄ b` of these is in the boundary, so `p ≠ 1`, and `b` is an
affine combination of two points of `A`. Hence `A` is closed.

## Main results

* `EnsembleSpace.exists_isInternalIn`: a nonempty convex set of finite dimension has internal
  points;
* `EnsembleSpace.IsInternalIn.exists_isSimplex`;
* `EnsembleSpace.IsSimplex.exists_entropicBall_inter_subset`,
  `EnsembleSpace.IsSimplex.mem_nhdsWithin_affineHull`: an internal point of a simplex is an interior
  point relative to the affine hull;
* `EnsembleSpace.IsInternalIn.exists_entropicBall_inter_subset`: entropic balls are small;
* `EnsembleSpace.IsInternalIn.isBoundedAround`: a finite-dimensional affine subset is bounded around
  its internal points, and so is a finite-dimensional ensemble space
  (`EnsembleSpace.IsInternal.isBoundedAround_univ`);
* `EnsembleSpace.IsLine.exists_affine_bijection`: lines are bounded intervals;
* `EnsembleSpace.IsAffineSet.isClosed`: a finite-dimensional affine subset is closed.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology Real
open Cardinal hiding univ

namespace EnsembleSpace

local notation "j" => LinearExtension.of ℝ

/-! ### Simplexes around internal points -/

section Convex

variable {X : Type*} [ConvexSpace ℝ X] [IsCancellativeConvexSpace ℝ X] {A : Set X} {a : X}

omit [IsCancellativeConvexSpace ℝ X] in
/-- An affinely independent set of finite dimension is finite. -/
lemma IsAffinelyIndependent.finite {B : Set X} (hB : IsAffinelyIndependent B)
    (h : affineDim B < ℵ₀) : B.Finite := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact finite_empty
  · rw [← lt_aleph0_iff_set_finite, ← hB.affineDim_add_one hne]
    exact add_lt_aleph0 h one_lt_aleph0

/-- Mixing with `a` is an affine map. -/
lemma mix_mix_mix (p q : I) (a x y : X) :
    mix p a (mix q x y) = mix q (mix p a x) (mix p a y) := by
  refine LinearExtension.of_injective (R := ℝ) ?_
  simp only [of_mix, coe_symm_eq]
  module

omit [IsCancellativeConvexSpace ℝ X] in
/-- `x` as the affine combination of `p a + p̄ x` and `a`. -/
lemma smul_of_mix_add_smul_of {p : I} (hp : (1 - p : ℝ) ≠ 0) (a x : X) :
    (1 - p : ℝ)⁻¹ • j (mix p a x) + (1 - (1 - p : ℝ)⁻¹) • j a = j x := by
  rw [of_mix, coe_symm_eq, smul_add, inv_smul_smul₀ hp, smul_smul,
    show 1 - (1 - p : ℝ)⁻¹ = -((1 - p : ℝ)⁻¹ * p) by field_simp; ring]
  module

/-- **A nonempty convex set of finite dimension has internal points**: the equal mixture of the
elements of an affine basis. -/
theorem exists_isInternalIn (hA : IsConvexSet ℝ A) (hne : A.Nonempty) (hf : affineDim A < ℵ₀) :
    ∃ a, IsInternalIn A a := by
  obtain ⟨B, -, hBA, hB, hBhull⟩ :=
    isAffinelyIndependent_empty.exists_subset_subset (empty_subset A)
  have hBf := hB.finite <| by rwa [← affineDim_affineHull, hBhull, affineDim_affineHull]
  have hBne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, affineHull_empty] at hBhull
    exact hne.ne_empty (subset_empty_iff.1 (hBhull ▸ subset_affineHull A))
  have := hBf.fintype
  have := hBne.to_subtype
  obtain ⟨a, -, ha⟩ := exists_mem_convexHull (A := B) (u := ((↑) : B → X))
    (c := fun _ ↦ (Fintype.card B : ℝ)⁻¹) (fun _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)])
    fun b _ ↦ b.2
  exact ⟨a, (hB.isInternalIn_of_sum_eq (fun _ ↦ by positivity) Subtype.range_coe ha).mono
    (convexHull_min hBA hA) (by rw [affineHull_convexHull, hBhull])⟩

/-- **An internal point of a finite-dimensional convex set is an internal point of a simplex** in
this set, of the same dimension. With an affine basis `a, b₁, …, bₙ` the simplex has the vertices
`a + ε (bᵢ - a)` and `a - ε ∑ᵢ (bᵢ - a)`, and `a` is their equal mixture. -/
theorem IsInternalIn.exists_isSimplex (ha : IsInternalIn A a) (hA : IsConvexSet ℝ A)
    (hf : affineDim A < ℵ₀) : ∃ Δ ⊆ A, IsSimplex Δ ∧ affineHull Δ = affineHull A ∧
      affineDim Δ = affineDim A ∧ IsInternalIn Δ a := by
  classical
  -- an affine basis of the affine hull of `A` that contains `a`
  obtain ⟨B, haB, hBA, hB, hBhull⟩ := IsAffinelyIndependent.exists_subset_subset (S := {a})
    (by rintro b rfl; simp) (singleton_subset_iff.2 ha.1)
  replace haB : a ∈ B := haB rfl
  have hBdim : affineDim B = affineDim A := by
    rw [← affineDim_affineHull B, hBhull, affineDim_affineHull]
  have hBf := hB.finite (hBdim ▸ hf)
  have : Fintype ↥(B \ {a}) := hBf.sdiff.fintype
  have hli := (isAffinelyIndependent_iff_embed haB).1 hB
  replace hli : LinearIndependent ℝ fun b : ↥(B \ {a}) ↦ j (b : X) - j a := by
    have := hli.map' (Differences.val (X := X)) (LinearMap.ker_eq_bot.2 Differences.val_injective)
    exact this
  -- the vertices
  let v : ↥(B \ {a}) → LinearExtension ℝ X := fun b ↦ j (b : X) - j a
  let w : Option ↥(B \ {a}) → LinearExtension ℝ X := fun k ↦ k.elim (-∑ b, v b) v
  have hv (b) : v b ∈ vectorSpan ℝ (j '' A) :=
    vsub_mem_vectorSpan ℝ (mem_image_of_mem _ (hBA b.2.1)) (mem_image_of_mem _ ha.1)
  obtain ⟨ε, hε, hd⟩ := ha.exists_forall_add_smul hA (w := w) <| by
    rintro (_ | b)
    · exact neg_mem (sum_mem fun b _ ↦ hv b)
    · exact hv b
  choose d hdA hd using hd
  have hwsum : ∑ k, w k = 0 := by simp [w, Fintype.sum_option]
  have hdli : LinearIndependent ℝ (j ∘ d) := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    simp only [Function.comp_apply] at hg
    have hg1 : ∑ k, g k = 0 := by
      simpa [map_sum] using congrArg (LinearExtension.mass ℝ X) hg
    have hg2 : ∑ b, (g (some b) - g none) • v b = 0 := by
      simp only [← hd, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hg1, zero_smul,
        zero_add] at hg
      simp only [smul_comm _ ε, ← Finset.smul_sum, smul_eq_zero, hε.ne', false_or] at hg
      rw [Fintype.sum_option] at hg
      simp only [w, Option.elim_none, Option.elim_some, smul_neg, Finset.smul_sum] at hg
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hg]
      abel
    have hg3 (b) : g (some b) = g none :=
      sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ hg2 b)
    have hg4 : g none = 0 := by
      rw [Fintype.sum_option] at hg1
      simp only [hg3, Finset.sum_const, nsmul_eq_mul] at hg1
      have : ((Finset.univ : Finset ↥(B \ {a})).card + 1 : ℝ) * g none = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    rintro (_ | b)
    exacts [hg4, (hg3 b).trans hg4]
  have hdinj : Function.Injective d := hdli.injective.of_comp
  have hD : IsAffinelyIndependent (range d) :=
    isAffinelyIndependent_iff.2 ((linearIndepOn_range_iff hdinj _).2 hdli)
  have hDdim : affineDim (range d) = affineDim A := by
    rw [← hBdim, ← add_one_inj, hD.affineDim_add_one (range_nonempty d),
      hB.affineDim_add_one ⟨a, haB⟩, mk_range_eq d hdinj, mk_option]
    conv_rhs => rw [← insert_eq_of_mem haB, ← insert_sdiff_singleton]
    rw [mk_insert (by simp)]
  have hsub : convexHull ℝ (range d) ⊆ A := convexHull_min (range_subset_iff.2 hdA) hA
  refine ⟨convexHull ℝ (range d), hsub, ⟨_, finite_range d, range_nonempty d, hD, rfl⟩, ?_, ?_, ?_⟩
  · rw [affineHull_convexHull]
    exact affineHull_eq_of_affineDim_le (range_subset_iff.2 hdA) (range_nonempty d) hf hDdim.ge
  · rw [← affineDim_affineHull, affineHull_convexHull, affineDim_affineHull, hDdim]
  · have : Fintype (range d) := (finite_range d).fintype
    refine hD.isInternalIn_of_sum_eq (c := fun _ ↦ (Fintype.card (Option ↥(B \ {a})) : ℝ)⁻¹)
      (fun _ ↦ by positivity) rfl ?_
    simp only [← hd, smul_add, Finset.sum_add_distrib]
    simp only [smul_comm _ ε, ← Finset.smul_sum, hwsum, smul_zero, add_zero]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

end Convex

/-! ### Entropic neighborhoods and boundedness -/

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {A Δ : Set X} {a : X}

/-- **An entropic ball around an internal point of a simplex meets the affine hull only inside of
the simplex.** -/
theorem IsSimplex.exists_entropicBall_inter_subset (hΔ : IsSimplex Δ) (ha : IsInternalIn Δ a) :
    ∃ r, 0 < r ∧ r ≤ log 2 ∧ entropicBall a r ∩ affineHull Δ ⊆ Δ := by
  -- the least mixing entropy on the boundary
  obtain ⟨r, hr₀, hr₁, hr⟩ : ∃ r, 0 < r ∧ r ≤ log 2 ∧
      ∀ b ∈ algebraicBoundary Δ, r ≤ mixingEntropy a b := by
    rcases (algebraicBoundary Δ).eq_empty_or_nonempty with h | hne
    · exact ⟨log 2, log_pos one_lt_two, le_rfl, by simp [h]⟩
    · have hc : Continuous (mixingEntropy a) :=
        continuous_mixingEntropy.comp (f := fun e : X ↦ (a, e)) (by fun_prop)
      obtain ⟨b, hb, hmin⟩ := hΔ.isCompact_algebraicBoundary.exists_isMinOn hne hc.continuousOn
      refine ⟨mixingEntropy a b, mixingEntropy_pos ?_, mixingEntropy_le_log_two a b, hmin⟩
      rintro rfl
      exact hb.2 (.inl ha)
  refine ⟨r, hr₀, hr₁, fun e ⟨her, heΔ⟩ ↦ by_contra fun he ↦ ?_⟩
  obtain ⟨p, -, -, hp⟩ := hΔ.exists_mix_mem_algebraicBoundary ha ⟨heΔ, he⟩
  exact ((hr _ hp).trans (mixingEntropy_mix_le p a e)).not_gt her

/-- An internal point of a simplex is a topological interior point relative to the affine hull. -/
theorem IsSimplex.mem_nhdsWithin_affineHull (hΔ : IsSimplex Δ) (ha : IsInternalIn Δ a) :
    Δ ∈ 𝓝[affineHull Δ] a := by
  obtain ⟨r, hr₀, -, hr⟩ := hΔ.exists_entropicBall_inter_subset ha
  exact _root_.mem_nhdsWithin.2 ⟨_, isOpen_entropicBall a r, by simpa using hr₀, hr⟩

/-- **Entropic neighborhoods**: let `a` be an internal point of the finite-dimensional affine subset
`A`. Every neighborhood of `a` contains the part in `A` of an entropic ball around `a`. -/
theorem IsInternalIn.exists_entropicBall_inter_subset (ha : IsInternalIn A a) (hA : IsAffineSet A)
    (hf : affineDim A < ℵ₀) {U : Set X} (hU : U ∈ 𝓝 a) :
    ∃ r, 0 < r ∧ r ≤ log 2 ∧ entropicBall a r ∩ A ⊆ U := by
  obtain ⟨Δ, hΔA, hΔ, hhull, hdim, haΔ⟩ := ha.exists_isSimplex hA.isConvexSet hf
  rw [affineHull_eq_self.2 hA] at hhull
  obtain ⟨O, hOU, hO, haO⟩ := mem_nhds_iff.1 hU
  obtain ⟨p, hp, hpO⟩ := isBoundedAround_of_isCompact continuous_mix hΔ.isCompact a O hO haO
  replace hp : (0 : ℝ) < 1 - p := sub_pos.2 hp
  -- the contraction of `Δ` towards `a`
  have hΔc : IsConvexSet ℝ Δ := by
    obtain ⟨D, -, -, -, rfl⟩ := hΔ
    exact .convexHull
  let Δ' := mix p a '' Δ
  have hconv : IsConvexSet ℝ Δ' := by
    refine isConvexSet_iff_mix_mem.2 ?_
    rintro q _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨mix q x y, isConvexSet_iff_mix_mem.1 hΔc q x hx y hy, ?_⟩
    exact mix_mix_mix p q a x y
  have ha' : IsInternalIn Δ' a := by
    refine (isInternalIn_iff hconv).2 ⟨⟨a, haΔ.1, mix_self p a⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, y, hy, hxy⟩ := ((isInternalIn_iff hΔc).1 haΔ).2 x hx
    refine ⟨q, hq, _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← mix_mix_mix, ← hxy, mix_self]
  have hhull' : affineHull Δ' = A := by
    rw [← hhull]
    refine (affineHull_min ?_ (isAffineSet_affineHull Δ)).antisymm
      (affineHull_min (fun x hx ↦ ?_) (isAffineSet_affineHull Δ'))
    · rintro _ ⟨x, hx, rfl⟩
      exact subset_affineHull Δ (isConvexSet_iff_mix_mem.1 hΔc p a haΔ.1 x hx)
    · refine isAffineSet_affineHull Δ' (1 - p)⁻¹ _ (subset_affineHull Δ' ⟨x, hx, rfl⟩) a
        (subset_affineHull Δ' ha'.1) x (smul_of_mix_add_smul_of hp.ne' a x)
  obtain ⟨Δ₁, hsub, hΔ₁, h₁, -, ha₁⟩ := ha'.exists_isSimplex hconv <| by
    rwa [← affineDim_affineHull, hhull']
  obtain ⟨r, hr₀, hr₁, hr⟩ := hΔ₁.exists_entropicBall_inter_subset ha₁
  refine ⟨r, hr₀, hr₁, fun e he ↦ hOU ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsub (hr ⟨he.1, by rw [h₁, hhull']; exact he.2⟩)
  exact hpO x hx

/-- **A finite-dimensional affine subset is bounded around each of its internal points.** The mixing
entropy of `a` and `p a + p̄ e` is at most `binEntropy ((1 + p) / 2) / (1 + p)`, which does not
depend on `e` and tends to zero as `p → 1`. -/
theorem IsInternalIn.isBoundedAround (ha : IsInternalIn A a) (hA : IsAffineSet A)
    (hf : affineDim A < ℵ₀) : IsBoundedAround A a := by
  intro O hO haO
  obtain ⟨r, hr₀, -, hr⟩ := ha.exists_entropicBall_inter_subset hA hf (hO.mem_nhds haO)
  have hlim : Tendsto (fun p : I ↦ (1 + p : ℝ)⁻¹ * binEntropy ((1 + p) / 2)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun p : I ↦ (1 + p : ℝ)⁻¹ * binEntropy ((1 + p) / 2)) 1 := by
      refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by norm_num)) ?_
      exact binEntropy_continuous.continuousAt.comp (by fun_prop)
    have h := hc.tendsto
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨p, hpr, hp⟩ := ((hlim.eventually_lt_const hr₀).and self_mem_nhdsWithin).exists
  refine ⟨p, hp, fun e he ↦ hr ⟨(mixingEntropy_mix_le_binEntropy p a e).trans_lt hpr, ?_⟩⟩
  exact isConvexSet_iff_mix_mem.1 hA.isConvexSet p a ha.1 e he

/-- A finite-dimensional ensemble space is bounded around each of its internal points. -/
theorem IsInternal.isBoundedAround_univ [FiniteDimensional ℝ (LinearExtension ℝ X)]
    (ha : IsInternal a) : IsBoundedAround (univ : Set X) a :=
  (isInternalIn_univ_iff.2 ha).isBoundedAround (isAffineSet_univ X)
    ((affineDim_univ_lt_aleph0_iff X).2 inferInstance)

/-! ### Lines are bounded -/

/-- **Every line is affinely isomorphic to a bounded interval**: there is an affine function, the
restriction of a linear functional on the linear extension, that maps the line bijectively onto a
bounded interval. -/
theorem IsLine.exists_affine_bijection {L : Set X} (hL : IsLine L) :
    ∃ (f : LinearExtension ℝ X →ₗ[ℝ] ℝ) (J : Set ℝ), BijOn (fun e ↦ f (j e)) L J ∧
      J.OrdConnected ∧ Bornology.IsBounded J := by
  classical
  -- two points of the line
  obtain ⟨a, ha, b, hb, hab⟩ : L.Nontrivial := by
    by_contra h
    have h0 := hL.affineDim_eq
    rw [affineDim, vectorSpan_of_subsingleton ℝ ((not_nontrivial_iff.1 h).image _), rank_bot] at h0
    exact zero_ne_one h0
  have hpair := isAffinelyIndependent_pair hab
  have hab0 : 0 < mixingDistance b a :=
    (mixingDistance_nonneg b a).lt_of_ne fun h ↦ hab (eq_of_mixingDistance_eq_zero h.symm).symm
  let i₀ : ({a, b} : Set X) := ⟨a, .inl rfl⟩
  let i₁ : ({a, b} : Set X) := ⟨b, .inr rfl⟩
  let f := hpair.coord i₁
  have hfa : f (j a) = 0 := (hpair.coord_of i₁ i₀).trans <|
    ite_eq_right fun h ↦ hab (congrArg Subtype.val h)
  have hfb : f (j b) = 1 := (hpair.coord_of i₁ i₁).trans (ite_eq_left rfl)
  -- `c = a + f(c) (b - a)`
  have hsum {c : X} (hc : c ∈ L) : j c - j a = f (j c) • (j b - j a) := by
    rw [hL.eq_affineHull ha hb hab, mem_affineHull_iff_vectorSpan (mem_insert a {b}), image_pair,
      pair_comm, mem_vectorSpan_pair] at hc
    obtain ⟨t, ht⟩ := hc
    have h := congrArg f ht
    rw [vsub_eq_sub, map_smul, map_sub, map_sub, hfa, hfb] at h
    simp only [sub_zero, smul_eq_mul, mul_one] at h
    rw [← h, ← ht, vsub_eq_sub]
  refine ⟨f, _, InjOn.bijOn_image fun c hc d hd h ↦ ?_, ?_, ?_⟩
  · refine LinearExtension.of_injective (R := ℝ) (sub_left_injective (b := j a) ?_)
    change j c - j a = j d - j a
    rw [hsum hc, hsum hd, show f (j c) = f (j d) from h]
  · refine Convex.ordConnected ?_
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ s t hs ht hst
    have hs1 : s ≤ 1 := by linarith
    refine ⟨mix (toI s) c d, isConvexSet_iff_mix_mem.1 hL.1.isConvexSet _ c hc d hd, ?_⟩
    dsimp only
    rw [of_mix, coe_symm_eq, coe_toI hs hs1, map_add, map_smul, map_smul,
      show t = 1 - s by linarith]
  · refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨(mixingDistance b a)⁻¹, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, ← one_div, le_div_iff₀ hab0]
    have h : diff c a = f (j c) • diff b a :=
      Differences.val_injective (by rw [map_smul]; exact hsum hc)
    rw [← Differences.norm_diff b a, ← Real.norm_eq_abs, ← norm_smul, ← h,
      Differences.norm_diff]
    exact mixingDistance_le_one c a

/-! ### Affine subsets are closed -/

/-- **A finite-dimensional affine subset is closed.** -/
theorem IsAffineSet.isClosed (hA : IsAffineSet A) (hf : affineDim A < ℵ₀) : IsClosed A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact isClosed_empty
  obtain ⟨a, ha⟩ := exists_isInternalIn hA.isConvexSet hne hf
  obtain ⟨Δ, hΔA, hΔ, hhull, -, haΔ⟩ := ha.exists_isSimplex hA.isConvexSet hf
  rw [affineHull_eq_self.2 hA] at hhull
  refine isClosed_iff_ultrafilter.2 fun x u hux huA ↦ ?_
  by_cases hu : Δ ∈ u
  · exact hΔA (isClosed_iff_ultrafilter.1 hΔ.isCompact.isClosed x u hux hu)
  -- the segments from `a` to the points outside of `Δ` cross the boundary
  have key (b : X) : ∃ p : I, b ∈ A \ Δ → mix p a b ∈ algebraicBoundary Δ := by
    by_cases hb : b ∈ A \ Δ
    · obtain ⟨p, -, -, hp⟩ := hΔ.exists_mix_mem_algebraicBoundary haΔ (hhull.symm ▸ hb)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose p hp using key
  obtain ⟨q, hpu⟩ : ∃ q : I, Tendsto p u (𝓝 q) :=
    (isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)).imp fun _ h ↦ h.2
  have hlim : Tendsto (fun b ↦ mix (p b) a b) u (𝓝 (mix q a x)) :=
    Tendsto.comp (g := fun z : I × X × X ↦ mix z.1 z.2.1 z.2.2) (f := fun b ↦ (p b, a, b))
      (continuous_mix.tendsto (q, a, x)) (hpu.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hux))
  have hmem : mix q a x ∈ algebraicBoundary Δ := by
    refine hΔ.isCompact_algebraicBoundary.isClosed.mem_of_tendsto hlim ?_
    filter_upwards [huA, Ultrafilter.compl_mem_iff_notMem.2 hu] with b hb hb' using hp b ⟨hb, hb'⟩
  have hq : (1 - q : ℝ) ≠ 0 := by
    intro h
    obtain rfl : q = 1 := Subtype.ext (by simpa using (sub_eq_zero.1 h).symm)
    rw [mix_one] at hmem
    exact hmem.2 (.inl haΔ)
  -- so `x` is an affine combination of `a` and a point of the boundary
  exact hA (1 - q)⁻¹ _ (hhull ▸ hmem.1) a ha.1 x (smul_of_mix_add_smul_of hq a x)

/-- The closed affine hull of a set of finite dimension is its affine hull. -/
theorem closedAffineHull_eq_affineHull (hf : affineDim A < ℵ₀) :
    closedAffineHull A = affineHull A :=
  (closedAffineHull_min (subset_affineHull A) (isAffineSet_affineHull A)
    ((isAffineSet_affineHull A).isClosed (by rwa [affineDim_affineHull]))).antisymm
      (affineHull_subset_closedAffineHull A)

end EnsembleSpace
