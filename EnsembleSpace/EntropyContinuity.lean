/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.EntropyUniqueness
public import EnsembleSpace.LinearExtension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Continuity of the entropy in finite dimension

A footnote to the axiom of entropy (`pm-es-axiomEntropy`) of the chapter *Ensemble spaces* of
*Assumptions of Physics* asks whether the continuity of the entropy is redundant. In finite
dimension it is, as soon as the topology is Hausdorff: the two variability bounds and the continuity
of mixing are enough. With the `T₀` axiom alone it is not redundant, see
`EnsembleSpace.RaySegment`. So in finite dimension the continuity of the entropy says exactly that
different ensembles can be separated by disjoint open sets
(`EnsembleSpace.IsEntropy.continuous_iff_t2Space`).

**Proof.** Let `F` be an injective affine map of the ensemble space into a finite-dimensional
vector space, such that the image has an interior point `F x₀`.

*The topology.* Every finite set of ensembles lies in a compact set on which `F` is continuous (a
polytope), so the inverse of `F` is continuous at interior points. To show that `F` is continuous at
`a`, let `u → a` along an ultrafilter and mix with `x₀`, with a coefficient
`t = 1 / (2 (1 + ‖F u - F x₀‖))`. In the vector space the mixtures are bounded, so they converge,
and the limit is an interior point. In the ensemble space they converge to a mixture of `a` and `x₀`.
Both limits agree because the space is Hausdorff, and this gives `F u → F a`. No entropy is used.

*The entropy.* `S` is concave, so it is continuous in the interior. By the variability bounds
`p̄ S(b)` differs from `S(p x₀ + p̄ b) - p S(x₀)` by at most `J(p)`, uniformly in `b`, and
`p x₀ + p̄ b` is in the interior. Let `p → 0`.

## Main results

* `EnsembleSpace.continuous_of_affine_of_t2Space`: in finite dimension a Hausdorff topology with
  continuous mixing is finer than the topology of the vector space;
* `EnsembleSpace.continuous_of_affine_of_bounds`: if the topology is finer than the one of a
  finite-dimensional vector space, the variability bounds imply the continuity of `S`;
* `EnsembleSpace.IsEntropy.continuous_of_finiteDimensional`: **the continuity of the entropy is
  redundant in finite dimension**, for a Hausdorff topology;
* `EnsembleSpace.IsEntropy.continuous_iff_t2Space`: it is equivalent to the Hausdorff property.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology Real

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}

lemma convex_range_of_affine
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) :
    Convex ℝ (range F) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  exact ⟨mix ⟨s, hs, by linarith⟩ a b, by simp [hF, coe_symm_eq]⟩

/-- An affine map into a finite-dimensional space can be translated into a subspace where the image
has interior points. -/
lemma exists_affine_interior_nonempty [Nonempty X] [FiniteDimensional ℝ E]
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) :
    ∃ (W : Submodule ℝ E) (G : X → W) (v : E), (∀ x, F x = G x + v) ∧
      (∀ (p : I) (a b : X), G (mix p a b) = (p : ℝ) • G a + (σ p : ℝ) • G b) ∧
      (interior (range G)).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let W : Submodule ℝ E := Submodule.span ℝ (range fun x ↦ F x - F x₀)
  let G : X → W := fun x ↦ ⟨F x - F x₀, Submodule.subset_span ⟨x, rfl⟩⟩
  have hG (p : I) (a b : X) : G (mix p a b) = (p : ℝ) • G a + (σ p : ℝ) • G b := by
    refine Subtype.ext ?_
    simp only [G, hF, Submodule.coe_add, Submodule.coe_smul, coe_symm_eq]
    module
  refine ⟨W, G, F x₀, fun x ↦ by simp [G], hG, ?_⟩
  have h0 : (0 : W) ∈ range G := ⟨x₀, by simp [G]⟩
  have hspan : Submodule.span ℝ (range G) = ⊤ := by
    refine Submodule.map_injective_of_injective W.subtype_injective ?_
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  rw [(convex_range_of_affine hG).interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩,
    vectorSpan_eq_span_vsub_set_right ℝ h0]
  simpa using hspan

/-- Mixing with an ensemble in the interior leads into the interior. -/
lemma mix_mem_interior
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) {x₀ : X}
    (hx₀ : F x₀ ∈ interior (range F)) {p : I} (hp : 0 < (p : ℝ)) (b : X) :
    F (mix p x₀ b) ∈ interior (range F) := by
  rw [hF]
  exact (convex_range_of_affine hF).combo_interior_self_mem_interior hx₀ ⟨b, rfl⟩ hp (σ p).2.1
    (coe_add_coe_symm p)

variable [TopologicalSpace X]

/-! ### The topology -/

section T2

variable [T2Space X]

/-- Every finite set of ensembles is contained in a compact set on which the affine map `F` is
continuous, with a convex image. -/
lemma exists_isCompact_continuousOn_of_affine
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) (x₀ : X)
    {s : Set X} (hs : s.Finite) :
    ∃ P : Set X, IsCompact P ∧ s ⊆ P ∧ x₀ ∈ P ∧ Convex ℝ (F '' P) ∧ ContinuousOn F P := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨{x₀}, isCompact_singleton, by simp, by simp, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨P, hP, hsP, hx₀, hconv, hcont⟩ := ih
    set m : I × X → X := fun q ↦ mix q.1 a q.2
    have hm : Continuous m := hmix.comp (f := fun q : I × X ↦ (q.1, a, q.2)) (by fun_prop)
    have hK : IsCompact ((univ : Set I) ×ˢ P) := isCompact_univ.prod hP
    have hsub : P ⊆ m '' (univ ×ˢ P) := fun y hy ↦ ⟨(0, y), ⟨trivial, hy⟩, by simp [m]⟩
    refine ⟨m '' (univ ×ˢ P), hK.image hm,
      insert_subset ⟨(1, x₀), ⟨trivial, hx₀⟩, by simp [m]⟩ (hsP.trans hsub), hsub hx₀, ?_, ?_⟩
    · have himg : F '' (m '' (univ ×ˢ P)) = convexJoin ℝ {F a} (F '' P) := by
        ext v
        simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, mem_convexJoin,
          mem_singleton_iff, exists_eq_left, segment_eq_image, m]
        constructor
        · rintro ⟨_, ⟨p, y, hy, rfl⟩, rfl⟩
          exact ⟨_, ⟨y, hy, rfl⟩, σ p, (σ p).2, by simp [hF]⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
          exact ⟨_, ⟨σ ⟨t, ht⟩, y, hy, rfl⟩, by simp [hF]⟩
      rw [himg]
      exact (convex_singleton _).convexJoin hconv
    · have hg : ContinuousOn (F ∘ m) (univ ×ˢ P) := by
        have h₁ : ContinuousOn (fun q : I × X ↦ F q.2) (univ ×ˢ P) :=
          hcont.comp continuous_snd.continuousOn fun q hq ↦ hq.2
        have h₂ : Continuous fun q : I × X ↦ (q.1 : ℝ) • F a := by fun_prop
        have h₃ : Continuous fun q : I × X ↦ (σ q.1 : ℝ) := by fun_prop
        exact (h₂.continuousOn.add (h₃.continuousOn.smul h₁)).congr fun q _ ↦ hF _ _ _
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨m '' ((univ ×ˢ P) ∩ (F ∘ m) ⁻¹' C),
        ((hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hC)
          inter_subset_left).image hm).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, q, hq, rfl⟩
        exact ⟨⟨q, ⟨hq, hy⟩, rfl⟩, q, hq, rfl⟩
      · rintro ⟨⟨q, ⟨hq, hy⟩, rfl⟩, -⟩
        exact ⟨hy, q, hq, rfl⟩

variable [FiniteDimensional ℝ E]

/-- At interior points the inverse of an injective affine map is continuous. -/
lemma tendsto_of_tendsto_affine
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
    (hinj : Function.Injective F) {e : X} (he : F e ∈ interior (range F)) {ι : Type*}
    {l : Filter ι} {u : ι → X} (h : Tendsto (F ∘ u) l (𝓝 (F e))) : Tendsto u l (𝓝 e) := by
  -- a polytope that is a neighborhood of `F e`
  obtain ⟨b, hb, hbF⟩ := exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 he)
  choose c hc using fun i ↦ hbF (subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨P, hP, hcP, -, hconv, hcont⟩ :=
    exists_isCompact_continuousOn_of_affine hmix hF e (finite_range c)
  have hnhds : F '' P ∈ 𝓝 (F e) := by
    refine mem_of_superset (mem_interior_iff_mem_nhds.1 hb) (convexHull_min ?_ hconv)
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, hcP ⟨i, rfl⟩, hc i⟩
  intro U hU
  obtain ⟨O, hOU, hO, heO⟩ := mem_nhds_iff.1 hU
  -- the part of the polytope outside `O` is compact and does not contain `e`
  have hK : IsClosed (F '' (P \ O)) :=
    ((hP.diff hO).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have he' : F e ∉ F '' (P \ O) := by
    rintro ⟨a, ⟨-, ha⟩, ha'⟩
    exact ha (hinj ha' ▸ heO)
  have h₁ : ∀ᶠ i in l, F (u i) ∈ F '' P := h hnhds
  have h₂ : ∀ᶠ i in l, F (u i) ∈ (F '' (P \ O))ᶜ := h (hK.isOpen_compl.mem_nhds he')
  change ∀ᶠ i in l, u i ∈ U
  filter_upwards [h₁, h₂] with i hi hi'
  obtain ⟨a, ha, hai⟩ := hi
  obtain rfl := hinj hai
  by_contra hU'
  exact hi' ⟨u i, ⟨ha, fun h ↦ hU' (hOU h)⟩, rfl⟩

omit [T2Space X] in
lemma tendsto_mix (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) {ι : Type*}
    {l : Filter ι} {t : ι → I} {u : ι → X} {p : I} {a b : X} (ht : Tendsto t l (𝓝 p))
    (hu : Tendsto u l (𝓝 a)) : Tendsto (fun i ↦ mix (t i) (u i) b) l (𝓝 (mix p a b)) := by
  have h : Tendsto (fun i ↦ (t i, u i, b)) l (𝓝 (p, a, b)) :=
    ht.prodMk_nhds (hu.prodMk_nhds tendsto_const_nhds)
  have h' := (hmix.tendsto' _ (mix p a b) rfl).comp h
  simpa only [Function.comp_def] using h'

/-- An injective affine map with an interior point in its image is continuous. -/
lemma continuous_of_affine_of_mem_interior
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
    (hinj : Function.Injective F) {x₀ : X} (hx₀ : F x₀ ∈ interior (range F)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro a
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl ↦ ?_
  have hl' : Tendsto id (l : Filter X) (𝓝 a) := hl
  -- the coefficient `t = 1 / (2 (1 + ‖F u - F x₀‖))`
  let n : X → ℝ := fun u ↦ ‖F u - F x₀‖
  have hn (u) : 0 ≤ n u := norm_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : X → I, ∀ u, (t u : ℝ) * (1 + n u) = 1 / 2 := by
    refine ⟨fun u ↦ ⟨1 / (2 * (1 + n u)), by have := hn u; positivity, ?_⟩, fun u ↦ ?_⟩
    · have := hn u
      rw [div_le_one (by positivity)]
      linarith
    · have := hn u
      field_simp
  have ht₀ (u) : 0 ≤ (t u : ℝ) := (t u).2.1
  have ht₂ (u) : (t u : ℝ) ≤ 1 / 2 := by nlinarith [ht u, hn u, ht₀ u]
  -- the coefficients and the mixtures converge
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (l.map t) (by simp)
  have ht' : Tendsto t l (𝓝 t') := ht'
  have htr : Tendsto (fun u ↦ (t u : ℝ)) l (𝓝 t') :=
    (continuous_subtypeVal.tendsto t').comp ht'
  have hmem (u) : (t u : ℝ) • (F u - F x₀) ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_of_nonneg (ht₀ u)]
    change (t u : ℝ) * n u ≤ 1
    nlinarith [ht u, ht₀ u]
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : E) 1).ultrafilter_le_nhds
    (l.map fun u ↦ (t u : ℝ) • (F u - F x₀)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' hmem)
  have hw : Tendsto (fun u ↦ (t u : ℝ) • (F u - F x₀)) l (𝓝 w) := hw
  have hFm (s : I) (u : X) : F (mix s u x₀) = (s : ℝ) • (F u - F x₀) + F x₀ := by
    rw [hF, coe_symm_eq]
    module
  -- the limit is in the interior
  have hconv := convex_range_of_affine hF
  have hwi : w + F x₀ ∈ interior (range F) := by
    have hcl : (2 : ℝ) • w + F x₀ ∈ closure (range F) := by
      refine mem_closure_of_tendsto ((hw.const_smul (2 : ℝ)).add_const (F x₀))
        (Eventually.of_forall fun u ↦ ?_)
      refine ⟨mix ⟨2 * t u, by linarith [ht₀ u], by linarith [ht₂ u]⟩ u x₀, ?_⟩
      rw [hFm, smul_smul]
    have := hconv.combo_interior_closure_mem_interior hx₀ hcl (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    module
  obtain ⟨z, hz⟩ := interior_subset hwi
  have h₁ : Tendsto (fun u ↦ mix (t u) u x₀) l (𝓝 z) := by
    refine tendsto_of_tendsto_affine hmix hF hinj (hz ▸ hwi) ?_
    rw [hz]
    exact (hw.add_const (F x₀)).congr fun u ↦ (hFm _ _).symm
  have h₂ : Tendsto (fun u ↦ mix (t u) u x₀) l (𝓝 (mix t' a x₀)) :=
    tendsto_mix hmix ht' hl'
  -- so `w = t' (F a - F x₀)`
  have hw' : w = (t' : ℝ) • (F a - F x₀) := by
    rw [tendsto_nhds_unique h₁ h₂, hFm] at hz
    exact (add_right_cancel hz).symm
  have ht0 : (t' : ℝ) ≠ 0 := by
    intro h0
    have e₁ : Tendsto (fun u ↦ (t u : ℝ) * n u) l (𝓝 ‖w‖) :=
      hw.norm.congr fun u ↦ by rw [norm_smul, norm_of_nonneg (ht₀ u)]
    have e₂ : Tendsto (fun u ↦ (t u : ℝ) * n u) l (𝓝 (1 / 2 - t')) :=
      (htr.const_sub (1 / 2)).congr fun u ↦ by linarith [ht u]
    have := tendsto_nhds_unique e₁ e₂
    rw [hw', h0] at this
    norm_num at this
  have hlim := ((htr.inv₀ ht0).smul hw).add_const (F x₀)
  rw [hw', inv_smul_smul₀ ht0, sub_add_cancel] at hlim
  have e (u : X) : (t u : ℝ)⁻¹ • ((t u : ℝ) • (F u - F x₀)) + F x₀ = F u := by
    have : (t u : ℝ) ≠ 0 := fun h ↦ by
      have := ht u
      rw [h, zero_mul] at this
      norm_num at this
    rw [inv_smul_smul₀ this, sub_add_cancel]
  exact hlim.congr e

/-- **In finite dimension a Hausdorff topology with continuous mixing is finer than the topology of
the vector space**: injective affine maps are continuous. -/
theorem continuous_of_affine_of_t2Space
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
    (hinj : Function.Injective F) : Continuous F := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact continuous_of_const fun x ↦ hX.elim x
  obtain ⟨W, G, v, hFG, hG, hint⟩ := exists_affine_interior_nonempty hF
  have hGinj : Function.Injective G := fun x y h ↦ hinj (by rw [hFG, hFG, h])
  obtain ⟨_, hy⟩ := hint
  obtain ⟨x₀, rfl⟩ := interior_subset hy
  have := continuous_of_affine_of_mem_interior hmix hG hGinj hy
  rw [funext hFG]
  fun_prop

end T2

/-! ### The entropy -/

/-- **Continuity from the variability bounds.** Let the topology of the ensemble space be finer than
the one of a finite-dimensional vector space. If `S` satisfies the two variability bounds with
`J(p) → 0` for `p → 0`, then `S` is continuous. -/
theorem continuous_of_affine_of_bounds [FiniteDimensional ℝ E] {J : I → ℝ} {S : X → ℝ}
    (hge : ∀ (p : I) (a b : X), p * S a + σ p * S b ≤ S (mix p a b))
    (hle : ∀ (p : I) (a b : X), S (mix p a b) ≤ J p + p * S a + σ p * S b)
    (hJ : Tendsto J (𝓝[>] 0) (𝓝 0))
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
    (hinj : Function.Injective F) (hc : Continuous F) : Continuous S := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact continuous_of_const fun x ↦ hX.elim x
  obtain ⟨W, G, v, hFG, hG, hint⟩ := exists_affine_interior_nonempty hF
  have hGinj : Function.Injective G := fun x y h ↦ hinj (by rw [hFG, hFG, h])
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (f := fun x ↦ (G x : E)) ?_ fun x ↦ (G x).2
    have : (fun x ↦ (G x : E)) = fun x ↦ F x - v := funext fun x ↦ by rw [hFG, add_sub_cancel_right]
    rw [this]
    fun_prop
  obtain ⟨_, hy⟩ := hint
  obtain ⟨x₀, rfl⟩ := interior_subset hy
  -- `S` is a concave function on the image, continuous in the interior
  let s : W → ℝ := S ∘ Function.invFun G
  have hs (x) : s (G x) = S x := congrArg S (Function.leftInverse_invFun hGinj x)
  have hconc : ConcaveOn ℝ (range G) s := by
    refine ⟨convex_range_of_affine hG, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ r q hr hq hrq
    obtain rfl : q = 1 - r := by linarith
    have h1 := hge ⟨r, hr, by linarith⟩ a b
    have h2 := hG ⟨r, hr, by linarith⟩ a b
    simp only [coe_symm_eq] at h1 h2
    rw [← h2, hs, hs, hs]
    exact h1
  have hcont {p : I} (hp : 0 < (p : ℝ)) : Continuous fun b ↦ S (mix p x₀ b) := by
    have h : Continuous fun b ↦ G (mix p x₀ b) := by
      simp only [hG]
      fun_prop
    exact (hconc.continuousOn_interior.comp_continuous h (mix_mem_interior hG hy hp)).congr
      fun b ↦ hs _
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hhalf : ∀ᶠ p : I in 𝓝[>] 0, (p : ℝ) < 1 / 2 :=
    nhdsWithin_le_nhds ((continuous_subtypeVal.tendsto (0 : I)).eventually_lt_const (by simp))
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨p, ⟨hp₂, hpJ⟩, hp₀⟩ := ((hhalf.and (hJ.eventually_lt_const
    (show 0 < ε / 4 by positivity))).and self_mem_nhdsWithin).exists
  have hp₀ : 0 < (p : ℝ) := hp₀
  filter_upwards [Metric.tendsto_nhds.1 ((hcont hp₀).tendsto b) (ε / 4) (by positivity)] with b' hb'
  rw [Real.dist_eq, abs_lt] at hb' ⊢
  have h₁ := hge p x₀ b
  have h₂ := hle p x₀ b
  have h₃ := hge p x₀ b'
  have h₄ := hle p x₀ b'
  rw [coe_symm_eq] at h₁ h₂ h₃ h₄
  constructor <;> nlinarith

end Affine

/-! ### Finite-dimensional ensemble spaces -/

variable [TopologicalSpace X] [FiniteDimensional ℝ (LinearExtension ℝ X)]

namespace IsEntropy

variable {J : I → ℝ} {S : X → ℝ} {κ : ℝ}

/-- **The continuity of the entropy is redundant in finite dimension**, for a Hausdorff topology
with continuous mixing. The condition on `J` holds for the binary entropy; see
`IsEntropy.continuous_of_eq_mul_binEntropy`. -/
theorem continuous_of_finiteDimensional [T2Space X] (h : IsEntropy J S)
    (hJ : Tendsto J (𝓝[>] 0) (𝓝 0))
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) : Continuous S := by
  have := isCancellativeConvexSpace_of_continuous_mix hmix
  let e := (Module.finBasis ℝ (LinearExtension ℝ X)).equivFun
  have hF (p : I) (a b : X) : e (LinearExtension.of ℝ (mix p a b)) =
      (p : ℝ) • e (LinearExtension.of ℝ a) + (σ p : ℝ) • e (LinearExtension.of ℝ b) := by
    rw [of_mix, map_add, map_smul, map_smul]
  have hinj : Function.Injective fun a : X ↦ e (LinearExtension.of ℝ a) :=
    e.injective.comp LinearExtension.of_injective
  exact continuous_of_affine_of_bounds h.mix_ge h.mix_le hJ hF hinj
    (continuous_of_affine_of_t2Space hmix hF hinj)

/-- The continuity of the entropy in finite dimension, if `J` is a multiple of the binary entropy,
as it is by `IsEntropy.exists_eq_mul_binEntropy`. -/
theorem continuous_of_eq_mul_binEntropy [T2Space X] (h : IsEntropy J S)
    (hJ : ∀ p : I, J p = κ * binEntropy p)
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) : Continuous S := by
  refine h.continuous_of_finiteDimensional ?_ hmix
  have : Continuous J := by
    rw [funext hJ]
    fun_prop
  simpa [hJ 0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **In finite dimension the entropy is continuous if and only if the topology is Hausdorff**, the
other axioms being given. -/
theorem continuous_iff_t2Space [Nonempty X] [T0Space X] [SecondCountableTopology X]
    (h : IsEntropy J S) (hκ : 0 < κ) (hJ : ∀ p : I, J p = κ * binEntropy p)
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) : Continuous S ↔ T2Space X := by
  refine ⟨fun hS ↦ ?_, fun _ ↦ h.continuous_of_eq_mul_binEntropy hJ hmix⟩
  let := h.ensembleSpace hκ hJ hmix hS
  infer_instance

end IsEntropy

end EnsembleSpace
