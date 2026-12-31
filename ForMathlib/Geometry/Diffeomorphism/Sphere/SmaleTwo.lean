/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Geometry.Diffeomorphism.Sphere.FrameDeformation
public import ForMathlib.Geometry.Diffeomorphism.Plane.Smale
public import ForMathlib.Geometry.Manifold.Diffeomorph.Localize
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Diffeomorphism.Sphere.Isotopy
import TauCeti.Geometry.Diffeomorphism.Sphere.LocalIsotopy
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.UnitInterval.SmoothTransition

/-!
# Smale's theorem for the 2-sphere: `π₀ Diff(S²) = π₀ O(3)`

Every smooth diffeomorphism `f` of the unit sphere `S² ⊆ ℝ³` is joined, in the weak Whitney
topology, to an orthogonal transformation (`TauCeti.exists_joined_orthogonalToDiffSphere_two`).

Fix a point `p`. The orthogonal retraction writes `f = A · g` with `A ∈ O(3)` and `g` in its fibre
over `1`. Then:

1. `g` is joined to `g₁` with the frame of the identity at `p`, that is, `g₁ p = p` and the
   derivative of `g₁` at `p` is the identity (`TauCeti.joined_diffSphereFrameRetraction`);
2. `g₁` is joined to `g₂` equal to the identity near `p`
   (`TauCeti.exists_contMDiff_family_comp_eventuallyEq_id`, read in the chart at `p`);
3. `g₂`, read through stereographic projection from `p`, is a compactly supported diffeomorphism
   of the plane, joined to the identity by Smale's theorem for the plane
   (`TauCeti.exists_smooth_isotopy_of_compactSupport`); the isotopy extends to the sphere by the
   identity near `p`.

## Main results

* `TauCeti.mfderiv_eq_id_of_sphereFrame_eq`: a self-map with the frame of the identity at `p`
  fixes `p` with derivative the identity.
* `TauCeti.exists_joined_eventuallyEq_id_of_sphereFrame_eq`: step 2.
* `TauCeti.exists_contDiff_family_euclideanSpace_two`: Smale's theorem for the plane `ℝ²`, as a
  smooth family of diffeomorphisms.
* `TauCeti.joined_one_of_eventuallyEq_id`: step 3.
* `TauCeti.exists_joined_orthogonalToDiffSphere_two`: **Smale's theorem**, `π₀` form.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology EuclideanSpace TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

section Frame

variable {n : ℕ} {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}

/-- A self-map of the sphere with the frame of the identity at `p` fixes `p`. -/
theorem apply_eq_self_of_sphereFrame_eq {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hf : sphereFrame p f = sphereFrame p id) : f p = p := by
  have h := congrFun hf 0
  rw [sphereFrame_zero, sphereFrame_zero, id] at h
  exact Subtype.ext h

/-- A self-map of the sphere, differentiable at `p`, with the frame of the identity at `p` has
derivative the identity at `p`: the derivative of the inclusion of the sphere is injective. -/
theorem mfderiv_eq_id_of_sphereFrame_eq {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hfd : MDifferentiableAt (𝓡 n) (𝓡 n) f p) (hf : sphereFrame p f = sphereFrame p id) :
    mfderiv (𝓡 n) (𝓡 n) f p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hfp := apply_eq_self_of_sphereFrame_eq hf
  have hval : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun k ↦ ?_)
  apply injective_mvfderiv_subtypeVal_sphere p
  have h := congrFun hf k.succ
  rw [sphereFrame_succ, sphereFrame_succ] at h
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact (mvfderiv_comp_apply_of_eq p hval hfd hfp _).symm.trans h

variable (p)

/-- **Localization at `p`.** A smooth diffeomorphism of the sphere with the frame of the identity
at `p` is joined to one equal to the identity near `p`. -/
theorem exists_joined_eventuallyEq_id_of_sphereFrame_eq
    (g : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞)
    (hg : sphereFrame p g = sphereFrame p id) :
    ∃ g₂ : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞,
      Joined g g₂ ∧ ⇑g₂ =ᶠ[𝓝 p] id := by
  obtain ⟨k, hk, hk0, hk1⟩ := exists_contMDiff_family_comp_eventuallyEq_id g
    (apply_eq_self_of_sphereFrame_eq hg)
    (mfderiv_eq_id_of_sphereFrame_eq ((g.mdifferentiable (by simp)) p) hg)
  set F : ℝ → Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞ := fun s ↦ g * k s
  have hF : Continuous F :=
    ContMDiff.continuous_diffeomorphWeakWhitney (f := F) (g.contMDiff.comp hk)
  refine ⟨F 1, ⟨{
      toFun t := F t
      continuous_toFun := hF.comp continuous_subtypeVal
      source' := ?_
      target' := rfl }⟩, (hk1 1 le_rfl).mono fun x hx ↦ hx⟩
  ext x
  simp only [F, Diffeomorph.mul_apply, Set.Icc.coe_zero, hk0 0 le_rfl]

end Frame

section Plane

/-- **Smale's theorem for the plane `ℝ²`**, as a smooth family of diffeomorphisms. Let `F` be a
smooth map of `ℝ²` with a smooth left inverse, equal to the identity outside a ball. There is a
jointly smooth family `τ s`, `s ∈ ℝ`, of diffeomorphisms of `ℝ²`, all equal to the identity
outside a fixed closed ball, equal to the identity for `s ≤ 0` and to `F` for `s ≥ 1`. -/
theorem exists_contDiff_family_euclideanSpace_two {F F' : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (hFF : ∀ z, F' (F z) = z) {R₀ : ℝ}
    (hsupp : ∀ z, R₀ < ‖z‖ → F z = z) :
    ∃ R : ℝ, ∃ τ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ τ q.1 q.2) ∧
      (∀ s, ∀ z ∉ closedBall 0 R, τ s z = z) ∧ (∀ s ≤ 0, ∀ z, τ s z = z) ∧
      ∀ s, 1 ≤ s → ∀ z, τ s z = F z := by
  set e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set φ : ℂ → ℂ := fun w ↦ e.symm (F (e w))
  set ψ : ℂ → ℂ := fun w ↦ e.symm (F' (e w))
  have hφ : ContDiff ℝ ∞ φ := e.symm.contDiff.comp (hF.comp e.contDiff)
  have hψ : ContDiff ℝ ∞ ψ := e.symm.contDiff.comp (hF'.comp e.contDiff)
  have hψφ (w : ℂ) : ψ (φ w) = w := by
    simp only [φ, ψ, LinearIsometryEquiv.apply_symm_apply, hFF,
      LinearIsometryEquiv.symm_apply_apply]
  have hsupp' (w : ℂ) (hw : R₀ < ‖w‖) : φ w = w := by
    simp only [φ, hsupp (e w) (by rwa [LinearIsometryEquiv.norm_map]),
      LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨Φ, Φ', hΦ, hΦ', hΦΦ', hΦ'Φ, hΦ0, hΦ1, R', hR'⟩ :=
    exists_smooth_isotopy_of_compactSupport hφ hψ hψφ hsupp'
  have hslice {Ψ : ℝ → ℂ → ℂ} (hΨ : ContDiff ℝ ∞ (uncurry Ψ)) (s : ℝ) :
      ContDiff ℝ ∞ fun z ↦ e (Ψ s (e.symm z)) :=
    e.contDiff.comp ((hΨ.comp (contDiff_const.prodMk contDiff_id)).comp e.symm.contDiff)
  let τ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun s ↦
    { toFun := fun z ↦ e (Φ s (e.symm z))
      invFun := fun z ↦ e (Φ' s (e.symm z))
      left_inv := fun z ↦ by simp [hΦ'Φ]
      right_inv := fun z ↦ by simp [hΦΦ']
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hslice hΦ s)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hslice hΦ' s) }
  have hτ (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : τ s z = e (Φ s (e.symm z)) := rfl
  refine ⟨max R' 0, τ, ?_, fun s z hz ↦ ?_, fun s hs z ↦ ?_, fun s hs z ↦ ?_⟩
  · exact e.contDiff.comp (hΦ.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  · rw [mem_closedBall, dist_zero_right, not_le] at hz
    rw [hτ, hR' s _ (by rw [LinearIsometryEquiv.norm_map]; exact (le_max_left _ _).trans_lt hz),
      LinearIsometryEquiv.apply_symm_apply]
  · rw [hτ, hΦ0 s hs, LinearIsometryEquiv.apply_symm_apply]
  · rw [hτ, hΦ1 s hs]
    simp [φ]

end Plane

section Sphere

/-- **Diffeomorphisms of `S²` equal to the identity near a point are isotopic to the identity.**
Read through stereographic projection from `p`, such a diffeomorphism is a compactly supported
diffeomorphism of the plane, joined to the identity by Smale's theorem for the plane; the
isotopy extends to the sphere by the identity near `p`. -/
theorem joined_one_of_eventuallyEq_id {p : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
    {g : Diff (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞} (hg : ⇑g =ᶠ[𝓝 p] id) :
    Joined 1 g := by
  -- Stereographic projection from `p`: the chart at `-p`.
  set ψ := extChartAt (𝓡 2) (-p) with hψ
  have hsrc : ψ.source = {p}ᶜ := by
    rw [hψ, extChartAt_sphere, neg_neg]; exact stereographic'_source p
  have htgt : ψ.target = univ := by
    rw [hψ, extChartAt_sphere, neg_neg]; exact stereographic'_target p
  have hsymm_src (z : EuclideanSpace ℝ (Fin 2)) : ψ.symm z ∈ ψ.source :=
    ψ.map_target (by rw [htgt]; trivial)
  have hgp : g p = p := hg.eq_of_nhds
  -- Diffeomorphisms fixing `p` read in the chart are smooth everywhere.
  have hread (h : Diff (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞) (hp : h p = p) :
      ContDiff ℝ ∞ fun z ↦ ψ (h (ψ.symm z)) := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ contMDiffAt_iff_contDiffAt.1 ?_
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ ψ.symm z :=
      (contMDiffOn_extChartAt_symm (-p)).contMDiffAt
        ((isOpen_extChartAt_target (-p)).mem_nhds (by rw [← hψ, htgt]; trivial))
    have hne : h (ψ.symm z) ≠ p := by
      intro hh
      have := hsymm_src z
      rw [hsrc, mem_compl_singleton_iff] at this
      exact this (h.injective (hh.trans hp.symm))
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (h (ψ.symm z)) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 2), ← hψ, hsrc]; exact hne)
    exact h2.comp z (h.contMDiff.contMDiffAt.comp z h1)
  have hgsp : g.symm p = p := by
    calc g.symm p = g.symm (g p) := by rw [hgp]
      _ = p := g.symm_apply_apply p
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ ψ (g (ψ.symm z))
  set F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ ψ (g.symm (ψ.symm z))
  have hgsrc (x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (hx : x ∈ ψ.source) :
      g x ∈ ψ.source := by
    rw [hsrc, mem_compl_singleton_iff] at hx ⊢
    exact fun h ↦ hx (g.injective (h.trans hgp.symm))
  have hFF (z : EuclideanSpace ℝ (Fin 2)) : F' (F z) = z := by
    simp only [F, F', ψ.left_inv (hgsrc _ (hsymm_src z)), Diffeomorph.symm_apply_apply]
    exact ψ.right_inv (by rw [htgt]; trivial)
  -- `F` is the identity outside a ball: the points of the sphere moved by `g` stay away from `p`.
  obtain ⟨s, hs, hsg⟩ := hg.exists_mem
  have hC : IsCompact (interior s)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hCsrc : (interior s)ᶜ ⊆ ψ.source := by
    rw [hsrc]
    exact compl_subset_compl.2 (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hs))
  obtain ⟨R₀, hR₀⟩ := (hC.image_of_continuousOn
    ((continuousOn_extChartAt (-p)).mono hCsrc)).isBounded.subset_closedBall 0
  have hsupp (z : EuclideanSpace ℝ (Fin 2)) (hz : R₀ < ‖z‖) : F z = z := by
    have hz' : ψ.symm z ∈ s := by
      by_contra hn
      have := hR₀ ⟨ψ.symm z, fun h ↦ hn (interior_subset h), ψ.right_inv (by rw [htgt]; trivial)⟩
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    simp only [F, hsg hz', id]
    exact ψ.right_inv (by rw [htgt]; trivial)
  obtain ⟨R, τ, hτs, hτK, hτ0, hτ1⟩ :=
    exists_contDiff_family_euclideanSpace_two (hread g hgp) (hread g.symm hgsp) hFF hsupp
  -- The isotopy, extended through the chart.
  have hKc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := isCompact_closedBall _ _
  have hKt : closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ interior ψ.target := by
    rw [htgt, interior_univ]; exact subset_univ _
  let k : ℝ → Diff (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞ := fun σ ↦
    (τ σ).chartExtend (-p) hKc hKt (hτK σ)
  have hks : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ↦ k q.1 q.2) := by
    have hτs' := contMDiff_iff_contDiff.2 hτs
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hτs'
    exact Diffeomorph.contMDiff_chartExtend hτs' hτK
  have hk : Continuous k := hks.continuous_diffeomorphWeakWhitney
  refine ⟨{
      toFun t := k t
      continuous_toFun := hk.comp continuous_subtypeVal
      source' := ?_
      target' := ?_ }⟩
  · ext x
    have h : ⇑(τ ((0 : unitInterval) : ℝ)) = id := funext (hτ0 _ le_rfl)
    simp only [k, Diffeomorph.coe_chartExtend, h, chartExtend_id, id, Diffeomorph.one_apply]
  · refine Diffeomorph.ext fun x ↦ ?_
    simp only [k, Diffeomorph.coe_chartExtend, Set.Icc.coe_one]
    by_cases hx : x ∈ ψ.source
    · rw [chartExtend_of_mem hx, hτ1 1 le_rfl]
      change ψ.symm (ψ (g (ψ.symm (ψ x)))) = g x
      rw [ψ.left_inv hx, ψ.left_inv (hgsrc x hx)]
    · rw [chartExtend_of_notMem hx]
      rw [hsrc, mem_compl_singleton_iff, not_not] at hx
      rw [hx, hgp]

/-- **Smale's theorem for the 2-sphere, `π₀` form.** Every smooth diffeomorphism of the unit
sphere `S² ⊆ ℝ³` is joined, in the weak Whitney topology, to an orthogonal transformation. -/
theorem exists_joined_orthogonalToDiffSphere_two
    (f : Diff (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞) :
    ∃ A : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ, Joined f (orthogonalToDiffSphere 2 ∞ A) := by
  obtain ⟨p⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hm : (1 : ℕ∞ω) ≤ ∞ := by simp
  set g := (diffSphereHomeomorphProd p hm f).2
  set g₁ := diffSphereFrameRetraction p hm g
  obtain ⟨g₂, h2, hg₂⟩ := exists_joined_eventuallyEq_id_of_sphereFrame_eq p g₁ g₁.property
  have hg1 :=
    ((joined_diffSphereFrameRetraction p hm g).trans h2).trans
      (joined_one_of_eventuallyEq_id hg₂).symm
  refine ⟨diffSphereToOrthogonal p hm f, ?_⟩
  have h := hg1.map
    (continuous_const_mul (orthogonalToDiffSphere 2 ∞ (diffSphereToOrthogonal p hm f)))
  rwa [coe_diffSphereHomeomorphProd_apply_snd, mul_inv_cancel_left, mul_one] at h

/-- **Smale's theorem for the 2-sphere, two classes.** For a fixed orthogonal transformation `R`
of determinant `-1`, every smooth diffeomorphism of `S²` is joined to the identity or to `R`. -/
theorem joined_one_or_joined_orthogonalToDiffSphere_two
    {R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ}
    (hR : (R : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ).det = -1)
    (f : Diff (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞) :
    Joined 1 f ∨ Joined (orthogonalToDiffSphere 2 ∞ R) f := by
  obtain ⟨A, hA⟩ := exists_joined_orthogonalToDiffSphere_two f
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup A.2 with h | h
  · refine Or.inl (Joined.trans ?_ hA.symm)
    rw [← map_one (orthogonalToDiffSphere 2 ∞)]
    exact joined_orthogonalToDiffSphere_iff.2 (by rw [h]; simp)
  · exact Or.inr ((joined_orthogonalToDiffSphere_iff.2 (by rw [h, hR])).trans hA.symm)

end Sphere

section Isotopy

variable {n : ℕ}

/-- **Isotopies from the identity as smooth real families.** A smooth diffeomorphism of the
sphere `Sⁿ` joined to the identity in the weak Whitney topology is the time-`1` map of a family
`φ t`, `t ∈ ℝ`, jointly smooth in `t` and the point, with jointly smooth inverses `ψ t` and
`φ 0 = id`. It is a diffeotopy (`TauCeti.joined_iff_exists_diffeotopy_mul_final_eq`)
reparametrized by the smooth step `ℝ → [0, 1]`. -/
theorem exists_contMDiff_isotopy_of_joined_one
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞} (h : Joined 1 f) :
    ∃ φ ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ ψ p.1 p.2) ∧
      (∀ t y, φ t (ψ t y) = y) ∧ (∀ t x, ψ t (φ t x) = x) ∧ (∀ x, φ 0 x = x) ∧
      ∀ x, φ 1 x = f x := by
  obtain ⟨Φ, hΦ⟩ := (joined_iff_exists_diffeotopy_mul_final_eq (by simp)).1 h
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ unitInterval.smoothTransition :=
    contMDiff_id.smoothTransition le_rfl
  refine ⟨fun t x ↦ Φ (unitInterval.smoothTransition t, x),
    fun t y ↦ Φ.symm (unitInterval.smoothTransition t, y),
    Φ.contMDiff.comp ((hσ.comp contMDiff_fst).prodMk contMDiff_snd),
    Φ.symm.contMDiff.comp ((hσ.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t y ↦ Φ.apply_mk_symm_apply _ y, fun t x ↦ Φ.symm_apply_mk_apply _ x,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [unitInterval.smoothTransition_zero, Φ.apply_zero]
  · rw [← hΦ, one_mul, Φ.final_apply]
    simp only [unitInterval.smoothTransition_one]

end Isotopy

end TauCeti
