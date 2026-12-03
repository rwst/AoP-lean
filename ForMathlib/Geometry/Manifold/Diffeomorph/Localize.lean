/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Making a diffeomorphism the identity near a fixed point with derivative the identity

Let `G` be a smooth map defined near a point `c` of a finite-dimensional real normed space, with
`G c = c` and derivative the identity at `c`. Cut off its displacement, `u = χ • (G - id)` with
`χ` a bump of radius `ε` about `c`. The derivative of `G - id` is small near `c`, so `G - id` is
small to first order, and the derivative of `u` is small: the large derivative `ε⁻¹` of the bump
meets a displacement of size `O(ε)`. So `id + s • u`, `0 ≤ s ≤ 1`, is a smooth family of
diffeomorphisms (`LipschitzWith.idAddDiffeomorph`) which are the identity outside the ball of
radius `ε` and equal to `G` on the ball of radius `ε / 2` at `s = 1`
(`TauCeti.exists_contDiff_family_eq_near`).

Read through a chart, applied to the inverse of a diffeomorphism `g` of a manifold fixing `p` with
derivative the identity at `p`, and extended by the identity
(`Diffeomorph.chartExtend`), this gives a smooth family `k s` of diffeomorphisms starting at the
identity such that `g ∘ k 1` is the identity near `p`
(`TauCeti.exists_contMDiff_family_comp_eventuallyEq_id`).

## Main results

* `TauCeti.exists_contDiff_family_eq_near`: the Euclidean statement.
* `TauCeti.exists_contMDiff_family_comp_eventuallyEq_id`: localization at a fixed point with
  derivative the identity, on a manifold modelled on a finite-dimensional real normed space.
-/

public section

open Set Function Filter Metric
open scoped NNReal Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Localizing a map tangent to the identity, in a normed space.** Let `G` be smooth on an open
neighbourhood `U` of `c`, with `G c = c` and derivative the identity at `c`. There are `ε > 0` with
`closedBall c ε ⊆ U` and a jointly smooth family `τ s`, `s ∈ ℝ`, of diffeomorphisms of `E`, all
equal to the identity outside `closedBall c ε`, equal to the identity for `s ≤ 0`, and equal to
`G` on `ball c (ε / 2)` for `s ≥ 1`. -/
theorem exists_contDiff_family_eq_near {G : E → E} {U : Set E} {c : E} (hU : IsOpen U)
    (hc : c ∈ U) (hG : ContDiffOn ℝ ∞ G U) (hGc : G c = c)
    (hDG : fderiv ℝ G c = ContinuousLinearMap.id ℝ E) :
    ∃ ε > 0, closedBall c ε ⊆ U ∧ ∃ τ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ τ q.1 q.2) ∧ (∀ s, ∀ z ∉ closedBall c ε, τ s z = z) ∧
      (∀ s ≤ 0, ∀ z, τ s z = z) ∧ ∀ s, 1 ≤ s → ∀ z ∈ ball c (ε / 2), τ s z = G z := by
  -- A fixed bump `b₀` of radius `1` about `0`, with derivative bounded by `C₀`.
  let b₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (b₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((b₀.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  set C₀ := max C 0
  have hC₀ (x : E) : ‖fderiv ℝ b₀ x‖ ≤ C₀ := (hC x).trans (le_max_left _ _)
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  -- Near `c`, the derivative of `G` is within `δ` of the identity.
  set δ : ℝ := 1 / (2 * (1 + 2 * C₀)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hGc' : ContDiffAt ℝ ∞ G c := hG.contDiffAt (hU.mem_nhds hc)
  have hcont : ContinuousAt (fderiv ℝ G) c :=
    (hGc'.fderiv_right (m := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ U ∧ ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ E‖ < δ := by
    refine (hU.eventually_mem hc).and ?_
    have := hcont.eventually (Metric.ball_mem_nhds (fderiv ℝ G c) hδ0)
    filter_upwards [this] with z hz
    rwa [dist_eq_norm, hDG] at hz
  obtain ⟨ε₀, hε₀, hε₀U⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεε₀ : closedBall c ε ⊆ ball c ε₀ := closedBall_subset_ball (by linarith)
  have hballU : ball c ε₀ ⊆ U := fun z hz ↦ (hε₀U z hz).1
  -- `G - id` is `δ`-Lipschitz on `ball c ε₀`, so small there.
  have hGd (z : E) (hz : z ∈ ball c ε₀) : DifferentiableAt ℝ G z :=
    ((hG.contDiffAt (hU.mem_nhds (hballU hz))).differentiableAt (by simp))
  have hdisp (z : E) (hz : z ∈ ball c ε₀) : ‖G z - z‖ ≤ 2 * δ * ε := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z ↦ G z - z) (C := δ)
      (fun x hx ↦ (hGd x hx).sub differentiableAt_id) (fun x hx ↦ ?_) (convex_ball c ε₀)
      (mem_ball_self hε₀) hz
    · rw [hGc, sub_self, sub_zero] at h
      have : ‖z - c‖ < ε₀ := by rwa [← dist_eq_norm]
      nlinarith [norm_nonneg (z - c)]
    · have hd : HasFDerivAt (fun z ↦ G z - z) (fderiv ℝ G x - .id ℝ E) x :=
        (hGd x hx).hasFDerivAt.sub (hasFDerivAt_id x)
      rw [hd.fderiv]
      exact (hε₀U x hx).2.le
  -- The bump `χ` of radius `ε` about `c` and the cut-off displacement `u`.
  set χ : E → ℝ := fun z ↦ b₀ (ε⁻¹ • (z - c)) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    b₀.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hχd (z : E) : HasFDerivAt χ ((fderiv ℝ b₀ (ε⁻¹ • (z - c))).comp
      (ε⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
    ((b₀.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp z
      (((hasFDerivAt_id z).sub_const c).const_smul ε⁻¹)
  have hχD (z : E) : ‖(fderiv ℝ b₀ (ε⁻¹ • (z - c))).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
      C₀ * ε⁻¹ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₀ _) ?_ (norm_nonneg _)
      hC₀0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    exact mul_le_of_le_one_right (inv_pos.2 hε).le ContinuousLinearMap.norm_id_le
  have hχ0 (z : E) (hz : z ∉ closedBall c ε) : χ z = 0 := by
    refine b₀.zero_of_le_dist ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    change (1 : ℝ) ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    exact hz.le
  have hχ1 (z : E) (hz : z ∈ ball c (ε / 2)) : χ z = 1 := by
    refine b₀.one_of_mem_closedBall ?_
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    change _ ≤ (1 / 2 : ℝ)
    rw [inv_mul_eq_div, div_le_iff₀ hε]
    linarith
  have hχle (z : E) : ‖χ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg b₀.nonneg]
    exact b₀.le_one
  set u : E → E := fun z ↦ χ z • (G z - z) with hudef
  have hu0 (z : E) (hz : z ∉ closedBall c ε) : u =ᶠ[𝓝 z] fun _ ↦ 0 :=
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun y hy ↦ by
      simp [u, hχ0 y hy]
  have hus : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ ball c ε₀
    · exact hχs.contDiffAt.smul ((hG.contDiffAt (hU.mem_nhds (hballU hz))).sub contDiffAt_id)
    · exact contDiffAt_const.congr_of_eventuallyEq (hu0 z fun h ↦ hz (hεε₀ h))
  -- The derivative of `u` is at most `1 / 2` everywhere.
  have hDu (z : E) : ‖fderiv ℝ u z‖ ≤ 1 / 2 := by
    by_cases hz : z ∈ ball c ε₀
    · have h' := (hχd z).smul ((hGd z hz).hasFDerivAt.sub (hasFDerivAt_id z))
      have h : HasFDerivAt u _ z := h'
      rw [h.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have h1 := mul_le_mul (hχle z) (hε₀U z hz).2.le (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul (hχD z) (hdisp z hz) (norm_nonneg _) (by positivity)
      have h3 : C₀ * ε⁻¹ * (2 * δ * ε) = 2 * C₀ * δ := by field_simp
      have h4 : δ + 2 * C₀ * δ = 1 / 2 := by rw [hδ]; field_simp
      have h5 : (G - (id : E → E)) z = G z - z := rfl
      rw [h5]
      linarith
    · rw [(hu0 z fun h ↦ hz (hεε₀ h)).fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  have hlip : LipschitzWith (1 / 2) u := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hus.differentiable (by simp)) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    simpa using hDu z
  have hK : (1 / 2 : ℝ≥0) < 1 := by norm_num
  -- The family `τ s = id + ρ s • u`.
  set ρ := Real.smoothTransition
  have hρ (s : ℝ) : ‖ρ s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact Real.smoothTransition.le_one s
  let τ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun s ↦
    (hlip.const_smul_of_norm_le_one (hρ s)).idAddDiffeomorph hK
      (contDiff_const.smul hus) (by simp)
  have hτ (s : ℝ) (z : E) : τ s z = z + ρ s • u z := by
    simp [τ, LipschitzWith.coe_idAddDiffeomorph]
  refine ⟨ε, hε, hεε₀.trans hballU, τ, ?_, fun s z hz ↦ ?_, fun s hs z ↦ ?_, fun s hs z hz ↦ ?_⟩
  · have : (fun q : ℝ × E ↦ τ q.1 q.2) = fun q ↦ q.2 + ρ q.1 • u q.2 := funext fun q ↦ hτ _ _
    rw [this]
    exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hus.comp contDiff_snd))
  · rw [hτ, show u z = 0 by simp [u, hχ0 z hz], smul_zero, add_zero]
  · rw [hτ, show ρ s = 0 from Real.smoothTransition.zero_of_nonpos hs, zero_smul, add_zero]
  · rw [hτ, show ρ s = 1 from Real.smoothTransition.one_of_one_le hs, one_smul]
    simp [u, hχ1 z hz]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A diffeomorphism fixing `p` with derivative the identity at `p` has inverse with derivative the
identity at `p`. -/
theorem mfderiv_symm_eq_id (g : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {p : M} (hgp : g p = p)
    (hg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g p = ContinuousLinearMap.id ℝ E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g.symm p = ContinuousLinearMap.id ℝ E := by
  have hc := mfderiv_comp p ((g.symm.mdifferentiable (by simp)) (g p))
    ((g.mdifferentiable (by simp)) p)
  have hid : (g.symm ∘ g : M → M) = id := funext g.symm_apply_apply
  rw [hid, mfderiv_id, hg] at hc
  rw [hgp] at hc
  exact hc.symm

/-- **Localization at a fixed point with derivative the identity.** Let `g` be a smooth
diffeomorphism of a manifold modelled on a finite-dimensional real normed space, fixing `p` with
derivative the identity at `p`. There is a jointly smooth family `k s`, `s ∈ ℝ`, of
diffeomorphisms, equal to the identity for `s ≤ 0`, such that `g ∘ k s` is the identity near `p`
for `s ≥ 1`. Each `k s` is read through the chart at `p` and extended by the identity. -/
theorem exists_contMDiff_family_comp_eventuallyEq_id (g : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {p : M}
    (hgp : g p = p) (hg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g p = ContinuousLinearMap.id ℝ E) :
    ∃ k : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × M ↦ k q.1 q.2) ∧
      (∀ s ≤ 0, ∀ x, k s x = x) ∧ ∀ s, 1 ≤ s → ∀ᶠ x in 𝓝 p, g (k s x) = x := by
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  have hsymm : g.symm p = p := by
    calc g.symm p = g.symm (g p) := by rw [hgp]
      _ = p := g.symm_apply_apply p
  -- The inverse of `g` read in the chart at `p`.
  set G : E → E := fun z ↦ φ (g.symm (φ.symm z)) with hGdef
  set U : Set E := φ.target ∩ φ.symm ⁻¹' (g.symm ⁻¹' φ.source) with hUdef
  have hU : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) ((isOpen_extChartAt_source p).preimage g.symm.continuous)
  have hφp : φ.symm (φ p) = p := extChartAt_to_inv p
  have hcU : φ p ∈ U := ⟨mem_extChartAt_target p, by
    simp only [mem_preimage, hφp, hsymm]; exact mem_extChartAt_source p⟩
  have hGs : ContDiffOn ℝ ∞ G U := fun z hz ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm z :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz.1)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (g.symm (φ.symm z)) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact hz.2)
    exact (contMDiffAt_iff_contDiffAt.1
      (h2.comp z ((g.symm.contMDiff.contMDiffAt).comp z h1))).contDiffWithinAt
  have hGc : G (φ p) = φ p := by simp only [G, hφp, hsymm]
  have hDG : fderiv ℝ G (φ p) = ContinuousLinearMap.id ℝ E := by
    have h := ((g.symm.mdifferentiable (by simp)) p).mfderiv
    rw [mfderiv_symm_eq_id g hgp hg, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    have hw : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p g.symm = G := by
      funext z
      simp only [writtenInExtChartAt, hsymm, G, φ, Function.comp_apply]
    rw [hw] at h
    exact h.symm
  obtain ⟨ε, hε, hεU, τ, hτs, hτK, hτ0, hτ1⟩ := exists_contDiff_family_eq_near hU hcU hGs hGc hDG
  have hKc : IsCompact (closedBall (φ p) ε) := isCompact_closedBall _ _
  have hKt : closedBall (φ p) ε ⊆ interior φ.target := by
    rw [(isOpen_extChartAt_target p).interior_eq]
    exact fun z hz ↦ (hεU hz).1
  let k : ℝ → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M := fun s ↦ (τ s).chartExtend p hKc hKt (hτK s)
  have hks : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × M ↦ k q.1 q.2) := by
    have hτs' := contMDiff_iff_contDiff.2 hτs
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hτs'
    exact Diffeomorph.contMDiff_chartExtend hτs' hτK
  refine ⟨k, hks, fun s hs x ↦ ?_, fun s hs ↦ ?_⟩
  · have h : ⇑(τ s) = id := funext (hτ0 s hs)
    simp only [k, Diffeomorph.coe_chartExtend, h, chartExtend_id, id]
  · have hball : φ ⁻¹' ball (φ p) (ε / 2) ∈ 𝓝 p :=
      (continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
    have hsrc : g.symm ⁻¹' φ.source ∈ 𝓝 p :=
      g.symm.continuous.continuousAt.preimage_mem_nhds (by
        rw [hsymm]; exact extChartAt_source_mem_nhds p)
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p, hball, hsrc] with x hx hxb hxs
    simp only [k, Diffeomorph.coe_chartExtend]
    rw [chartExtend_of_mem hx, hτ1 s hs _ hxb]
    change g (φ.symm (φ (g.symm (φ.symm (φ x))))) = x
    rw [φ.left_inv hx, φ.left_inv hxs, g.apply_symm_apply]

end TauCeti
