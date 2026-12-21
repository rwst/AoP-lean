/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.LinearExtension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import ForMathlib.Analysis.Convex.Interior
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The topology of finite-dimensional ensemble spaces

Let the linear extension of the ensemble space `X` be finite-dimensional. Then the embedding
`e ↦ e - x₀` of `X` into the normed space `V` of differences is continuous
(`EnsembleSpace.continuous_embed`), so the mixing distance and all affine functions are continuous
(the book's `pm-es-affineFunctionalContinuous`, chapter *Ensemble spaces*). At an internal point the
inverse of the embedding is continuous too (`EnsembleSpace.tendsto_of_tendsto_embed`), so the
algebraic interior carries the Euclidean topology. At the boundary this may fail (the book's
example of a disk refined by parabolas).

**Proof.** Every finite set of ensembles is contained in a compact convex set on which the
embedding is continuous, because mixing with one more vertex is a continuous image of
`[0, 1] × P` (`EnsembleSpace.exists_isCompact_continuousOn_embed`). For an internal point `e` such a
polytope is a neighborhood of `e` in `V`; being compact, it carries the topology of `V`. This gives
the continuity of the inverse at `e`. For the continuity of the embedding at any `e` let `aᵢ → e`.
In `V` the `aᵢ` are bounded, so we may assume that they converge to some `v` in the closure. Mix
with an internal point `x₀`: `(aᵢ + x₀)/2 → (e + x₀)/2` in `X`, and in `V` the limit is
`(v + x₀)/2`, an interior point. There the inverse of the embedding is continuous, and `X` is
Hausdorff, so `(v + x₀)/2 = (e + x₀)/2` and `v = e`.

## Main results

* `EnsembleSpace.isInternal_iff_mem_interior`: the internal points are the interior points in `V`.
* `EnsembleSpace.exists_isInternal`: there are internal points.
* `EnsembleSpace.tendsto_of_tendsto_embed`: the inverse of the embedding is continuous at internal
  points.
* `EnsembleSpace.continuous_embed`: the embedding is continuous.
* `EnsembleSpace.continuous_mixingDistance_of_finiteDimensional`,
  `EnsembleSpace.continuous_of_affine_of_finiteDimensional`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology

namespace EnsembleSpace

open Differences

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- Mixtures with one more vertex: if the embedding is continuous on a compact set `P`, it is
continuous on the compact set of the mixtures of `a` with the points of `P`. -/
lemma isCompact_mix_image {x₀ : X} {P : Set X} (hP : IsCompact P)
    (hc : ContinuousOn (embed x₀) P) (a : X) :
    IsCompact ((fun q : I × X ↦ mix q.1 a q.2) '' (univ ×ˢ P)) ∧
      ContinuousOn (embed x₀) ((fun q : I × X ↦ mix q.1 a q.2) '' (univ ×ˢ P)) := by
  have hf : Continuous fun q : I × X ↦ mix q.1 a q.2 :=
    continuous_mix.comp (f := fun q : I × X ↦ (q.1, a, q.2)) (by fun_prop)
  have hK : IsCompact ((univ : Set I) ×ˢ P) := isCompact_univ.prod hP
  refine ⟨hK.image hf, ?_⟩
  have hg : ContinuousOn (fun q : I × X ↦ embed x₀ (mix q.1 a q.2)) (univ ×ˢ P) := by
    simp only [embed_mix]
    have h₁ : ContinuousOn (fun q : I × X ↦ embed x₀ q.2) (univ ×ˢ P) :=
      hc.comp continuous_snd.continuousOn fun q hq ↦ hq.2
    have h₂ : Continuous fun q : I × X ↦ (q.1 : ℝ) := by fun_prop
    have h₃ : Continuous fun q : I × X ↦ (σ q.1 : ℝ) := by fun_prop
    exact (h₂.continuousOn.smul continuousOn_const).add (h₃.continuousOn.smul h₁)
  -- closed sets of `V` have compact, hence closed, preimages
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨(fun q : I × X ↦ mix q.1 a q.2) ''
    ((univ ×ˢ P) ∩ (fun q : I × X ↦ embed x₀ (mix q.1 a q.2)) ⁻¹' C),
    ((hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hC)
      inter_subset_left).image hf).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, q, hq, rfl⟩
    exact ⟨⟨q, ⟨hq, hy⟩, rfl⟩, q, hq, rfl⟩
  · rintro ⟨⟨q, ⟨hq, hy⟩, rfl⟩, -⟩
    exact ⟨hy, q, hq, rfl⟩

/-- Every finite set of ensembles is contained in a compact convex set on which the embedding is
continuous (a polytope). -/
theorem exists_isCompact_continuousOn_embed (x₀ : X) {s : Set X} (hs : s.Finite) :
    ∃ P : Set X, IsCompact P ∧ s ⊆ P ∧ x₀ ∈ P ∧ Convex ℝ (embed x₀ '' P) ∧
      ContinuousOn (embed x₀) P := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨{x₀}, isCompact_singleton, by simp, by simp, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨P, hP, hsP, hx₀, hconv, hcont⟩ := ih
    obtain ⟨h₁, h₂⟩ := isCompact_mix_image hP hcont a
    have hsub : P ⊆ (fun q : I × X ↦ mix q.1 a q.2) '' (univ ×ˢ P) :=
      fun y hy ↦ ⟨(0, y), ⟨trivial, hy⟩, by simp⟩
    refine ⟨_, h₁, insert_subset ⟨(1, x₀), ⟨trivial, hx₀⟩, by simp⟩ (hsP.trans hsub), hsub hx₀,
      ?_, h₂⟩
    have himg : embed x₀ '' ((fun q : I × X ↦ mix q.1 a q.2) '' (univ ×ˢ P)) =
        convexJoin ℝ {embed x₀ a} (embed x₀ '' P) := by
      ext v
      simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, mem_convexJoin,
        mem_singleton_iff, exists_eq_left, segment_eq_image]
      constructor
      · rintro ⟨_, ⟨p, y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, σ p, (σ p).2, by simp [embed_mix]⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
        exact ⟨_, ⟨σ ⟨t, ht⟩, y, hy, rfl⟩, by simp [embed_mix]⟩
    rw [himg]
    exact (convex_singleton _).convexJoin hconv

section FiniteDimensional

variable [FiniteDimensional ℝ (LinearExtension ℝ X)]

instance : FiniteDimensional ℝ (Differences X) :=
  FiniteDimensional.of_injective val val_injective

/-! ### Internal points -/

omit [TopologicalSpace X] [EnsembleSpace X] [FiniteDimensional ℝ (LinearExtension ℝ X)] in
/-- A change of origin is a translation. -/
lemma embed_eq_embed_add (x₀ e a : X) : embed x₀ a = embed e a + embed x₀ e :=
  val_injective (by simp [embed])

/-- For an internal point `e` there is a polytope that is a neighborhood of `e` in `V`. -/
lemma IsInternal.exists_isCompact_mem_nhds {e : X} (he : IsInternal e) :
    ∃ P : Set X, IsCompact P ∧ ContinuousOn (embed e) P ∧ embed e '' P ∈ 𝓝 0 := by
  let b := Module.finBasis ℝ (Differences X)
  -- the vectors `±bᵢ` are multiples of `d - e` with `d` in a finite set
  have h (v : Differences X) : ∃ d : X, ∃ r : ℝ, 0 ≤ r ∧ v = r • embed e d := by
    have : v ∈ rootedCone e := rootedCone_eq_univ_iff.2 he ▸ mem_univ v
    obtain ⟨r, hr, d, hd⟩ := this
    exact ⟨d, r, hr, hd⟩
  choose d r hr hd using h
  obtain ⟨P, hP, hsP, heP, hconv, hcont⟩ := exists_isCompact_continuousOn_embed e
    ((finite_range fun i ↦ d (b i)).union (finite_range fun i ↦ d (-b i)))
  refine ⟨P, hP, hcont, hconv.mem_nhds_zero_of_forall_exists_smul_mem fun v ↦ ?_⟩
  have h0 : (0 : Differences X) ∈ embed e '' P := ⟨e, heP, by simp [embed]⟩
  have hmul {x : X} (hx : x ∈ P) {t : ℝ} (ht : 0 ≤ t) :
      ∃ r : ℝ, 0 < r ∧ r • t • embed e x ∈ embed e '' P := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨1, one_pos, by simpa using h0⟩
    · exact ⟨t⁻¹, inv_pos.2 ht, by rw [inv_smul_smul₀ ht.ne']; exact ⟨x, hx, rfl⟩⟩
  rw [← b.sum_repr v]
  refine Finset.sum_induction _ (fun v ↦ ∃ r : ℝ, 0 < r ∧ r • v ∈ embed e '' P) ?_
    ⟨1, one_pos, by simpa using h0⟩ fun i _ ↦ ?_
  · rintro v w ⟨r, hr, hv⟩ ⟨s, hs, hw⟩
    refine ⟨r * s / (r + s), by positivity, ?_⟩
    convert hconv hv hw (a := s / (r + s)) (b := r / (r + s)) (by positivity) (by positivity)
      (by field_simp; ring) using 1
    module
  · rcases le_total 0 (b.repr v i) with hc | hc
    · conv in b i => rw [hd (b i)]
      rw [smul_smul]
      exact hmul (hsP (.inl ⟨i, rfl⟩)) (mul_nonneg hc (hr _))
    · rw [← neg_smul_neg]
      conv in -b i => rw [hd (-b i)]
      rw [smul_smul]
      exact hmul (hsP (.inr ⟨i, rfl⟩)) (mul_nonneg (neg_nonneg.2 hc) (hr _))

/-- The internal points are the ensembles in the interior of the ensemble space, as a subset of the
normed space `V`. -/
theorem isInternal_iff_mem_interior (x₀ : X) {e : X} :
    IsInternal e ↔ embed x₀ e ∈ interior (range (embed x₀)) := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro he
    obtain ⟨P, -, -, hP⟩ := he.exists_isCompact_mem_nhds
    have h : Tendsto (fun v ↦ v - embed x₀ e) (𝓝 (embed x₀ e)) (𝓝 0) := by
      have : Continuous fun v ↦ v - embed x₀ e := by fun_prop
      simpa using this.tendsto (embed x₀ e)
    filter_upwards [h hP] with v hv
    obtain ⟨a, -, ha⟩ := hv
    exact ⟨a, by rw [embed_eq_embed_add x₀ e a, ha, sub_add_cancel]⟩
  · intro h c
    -- prolong the segment from `c` to `e` beyond `e`
    have ht : Tendsto (fun s : ℝ ↦ embed x₀ e + s • embed c e) (𝓝[>] 0) (𝓝 (embed x₀ e)) := by
      have : Continuous fun s : ℝ ↦ embed x₀ e + s • embed c e := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨d, hd⟩, hs⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
    have hs : 0 < s := hs
    have h1 : s / (1 + s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    refine ⟨toI (s / (1 + s)), by rw [coe_toI (by positivity) h1]; positivity, d,
      embed_injective c ?_⟩
    have hd' : embed c d = (1 + s) • embed c e := by
      rw [embed_eq_embed_add x₀ c d, embed_eq_embed_add x₀ c e] at hd
      linear_combination (norm := module) hd
    rw [embed_mix, hd', coe_symm_eq, coe_toI (by positivity) h1, smul_smul]
    have h₁ : (1 - s / (1 + s)) * (1 + s) = 1 := by field_simp; ring
    rw [h₁, one_smul]
    simp [embed]

/-- A finite-dimensional ensemble space has internal points. -/
theorem exists_isInternal : ∃ e : X, IsInternal e := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hspan : affineSpan ℝ (range (embed x₀)) = ⊤ := by
    have h0 : (0 : Differences X) ∈ range (embed x₀) := ⟨x₀, by simp [embed]⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩,
      vectorSpan_eq_span_vsub_set_right ℝ h0, eq_top_iff, ← span_rootedCone x₀, Submodule.span_le]
    rintro _ ⟨r, -, b, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨embed x₀ b, ⟨b, rfl⟩, by simp [embed]⟩)
  obtain ⟨_, hy⟩ := (convex_range_embed x₀).interior_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨e, rfl⟩ := interior_subset hy
  exact ⟨e, (isInternal_iff_mem_interior x₀).2 hy⟩

/-! ### The topology -/

/-- At an internal point the inverse of the embedding is continuous: convergence in `V` to an
internal point implies convergence in the ensemble space. -/
theorem tendsto_of_tendsto_embed (x₀ : X) {e : X} (he : IsInternal e) {ι : Type*} {l : Filter ι}
    {u : ι → X} (h : Tendsto (fun i ↦ embed x₀ (u i)) l (𝓝 (embed x₀ e))) :
    Tendsto u l (𝓝 e) := by
  obtain ⟨P, hP, hcont, hnhds⟩ := he.exists_isCompact_mem_nhds
  have h' : Tendsto (fun i ↦ embed e (u i)) l (𝓝 0) := by
    have h₁ (i) : embed e (u i) = embed x₀ (u i) - embed x₀ e := by
      rw [embed_eq_embed_add x₀ e (u i), add_sub_cancel_right]
    simp only [h₁]
    simpa using h.sub_const (embed x₀ e)
  intro U hU
  obtain ⟨O, hOU, hO, heO⟩ := mem_nhds_iff.1 hU
  -- the part of the polytope outside `O` is compact and does not contain `e`
  have hK : IsClosed (embed e '' (P \ O)) :=
    ((hP.diff hO).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have h0 : (0 : Differences X) ∉ embed e '' (P \ O) := by
    rintro ⟨a, ⟨-, ha⟩, ha'⟩
    refine ha ?_
    rwa [embed_injective e (ha'.trans (by simp [embed]) : embed e a = embed e e)]
  rw [Filter.mem_map]
  filter_upwards [h'.eventually hnhds, h'.eventually (hK.isOpen_compl.mem_nhds h0)]
    with i hi (hi' : embed e (u i) ∉ embed e '' (P \ O))
  obtain ⟨a, haP, ha⟩ := hi
  rw [embed_injective e ha] at haP
  by_contra hU'
  exact hi' ⟨u i, ⟨haP, fun hO' ↦ hU' (hOU hO')⟩, rfl⟩

/-- The embedding of a finite-dimensional ensemble space into the normed space of differences is
continuous. -/
theorem continuous_embed (x₀ : X) : Continuous (embed x₀) := by
  obtain ⟨y, hy⟩ := exists_isInternal (X := X)
  suffices h : Continuous (embed y) by
    have h₁ : embed x₀ = fun a ↦ embed y a + embed x₀ y := funext (embed_eq_embed_add x₀ y)
    rw [h₁]
    exact h.add continuous_const
  have : ProperSpace (Differences X) := FiniteDimensional.proper_real _
  refine continuous_iff_ultrafilter.2 fun e g hg ↦ ?_
  -- in `V` the ultrafilter converges to a point `v` of the closure
  have hball : ((g.map (embed y) : Ultrafilter (Differences X)) : Filter (Differences X)) ≤
      𝓟 (Metric.closedBall 0 1) := by
    refine le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun a ↦ ?_))
    change embed y a ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, embed, norm_diff]
    exact mixingDistance_le_one a y
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : Differences X) 1).ultrafilter_le_nhds _ hball
  have hv : Tendsto (embed y) g (𝓝 v) := hv
  have hvC : v ∈ closure (range (embed y)) :=
    mem_closure_of_tendsto hv (Eventually.of_forall fun a ↦ mem_range_self a)
  -- the midpoint with the internal point `y` is an interior point
  have hmid : (2 : ℝ)⁻¹ • v ∈ interior (range (embed y)) := by
    have := (convex_range_embed y).combo_interior_closure_mem_interior
      ((isInternal_iff_mem_interior y).1 hy) hvC (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num) (by norm_num)
    simpa [embed] using this
  obtain ⟨c, hc⟩ := interior_subset hmid
  have hembed (a : X) : embed y (mix half a y) = (2 : ℝ)⁻¹ • embed y a := by
    rw [embed_mix, coe_half]
    simp [embed]
  have h₁ : Tendsto (fun a ↦ mix half a y) g (𝓝 c) := by
    refine tendsto_of_tendsto_embed y ((isInternal_iff_mem_interior y).2 (hc ▸ hmid)) ?_
    simp only [hembed, hc]
    exact hv.const_smul _
  have h₂ : Tendsto (fun a ↦ mix half a y) g (𝓝 (mix half e y)) := by
    have : Continuous fun a : X ↦ mix half a y :=
      continuous_mix.comp (f := fun a : X ↦ ((half : I), a, y)) (by fun_prop)
    exact (this.tendsto e).mono_left hg
  have h₃ := congrArg (embed y) (tendsto_nhds_unique h₁ h₂)
  rw [hc, hembed] at h₃
  rwa [smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h₃] at hv

/-- The mixing distance of a finite-dimensional ensemble space is continuous. -/
theorem continuous_mixingDistance_of_finiteDimensional :
    Continuous fun q : X × X ↦ mixingDistance q.1 q.2 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  simp only [← dist_embed x₀]
  exact ((continuous_embed x₀).comp continuous_fst).dist ((continuous_embed x₀).comp continuous_snd)

/-- The book's `pm-es-affineFunctionalContinuous`: affine functions on a finite-dimensional ensemble
space are continuous. -/
theorem continuous_of_affine_of_finiteDimensional {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {F : X → E}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) :
    Continuous F := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have h : F = fun a ↦ ((extendLinear F hF).comp val) (embed x₀ a) + F x₀ :=
    funext fun a ↦ by simp [embed]
  rw [h]
  exact ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_embed x₀)).add
    continuous_const

end FiniteDimensional

end EnsembleSpace
