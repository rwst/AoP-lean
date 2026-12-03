/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Diffeomorphism.Sphere.OrthogonalRetraction
public import TauCeti.Topology.Homotopy.DeformationRetract
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.InnerProductSpace.Radial.Stretch
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Normalising the frame in the fibre of the orthogonal retraction of `Diff(Sⁿ)`

The orthogonal retraction `TauCeti.diffSphereToOrthogonal p hm : Diff(Sⁿ) → O(n + 1)` splits
`Diff(Sⁿ)` as `O(n + 1)` times its fibre over `1` (`TauCeti.diffSphereHomeomorphProd`). A
diffeomorphism `f` in that fibre has the frame of the identity at `p` times an upper triangular
matrix `b` with positive diagonal. Postcomposing `f` with the radial projection `x ↦ ‖A x‖⁻¹ • A x`
of the linear automorphism `A` of `ℝⁿ⁺¹` sending the frame of `f` to `(1 - t)` times it plus `t`
times the frame of the identity replaces `b` by `(1 - t) • b + t • 1`, which is again upper
triangular with positive diagonal. As `t` runs from `0` to `1` this deforms the fibre onto the
diffeomorphisms whose frame at `p` is the frame of the identity, that is, which fix `p` with
derivative the identity there, fixing those throughout (`TauCeti.diffSphereFrameDeformation`). So
the fibre is homotopy equivalent to that subspace (`TauCeti.diffSphereFrameHomotopyEquiv`).

This is the first step of the reduction of Smale's theorem `Diff(S²) ≃ O(3)` to diffeomorphisms of
a disc.

The file is taken from the closed Tau Ceti pull request #48871 (by the author of this
repository), re-assembled against the pinned Tau Ceti. Private helpers of the pinned modules
`TauCeti.Geometry.Diffeomorphism.Sphere` and
`TauCeti.Geometry.Diffeomorphism.Sphere.OrthogonalRetraction` that the pull request used are
duplicated here as private declarations. The fact that the triangular factor lies in the positive
upper triangular group is derived from the public `TauCeti.diffSphereToOrthogonal_eq_one_iff`.

## Main definitions

* `ContinuousLinearEquiv.unitSphereNormalizeDiffeomorph`: the radial projection
  `x ↦ ‖e x‖⁻¹ • e x` of a continuous linear equivalence `e`, a `C^m` diffeomorphism between the
  unit spheres.
* `TauCeti.PosUpperTriangularGroup.lineMap`: the segment between two positive upper triangular
  matrices, as an invertible matrix.
* `TauCeti.diffSphereFrameRetraction p hm`: the retraction of the fibre onto the diffeomorphisms
  with the frame of the identity at `p`.
* `TauCeti.diffSphereFrameDeformation p hm`: the deformation of the fibre onto them, relative to
  them.
* `TauCeti.diffSphereFrameHomotopyEquiv p hm`: the inclusion as a homotopy equivalence.

## Main results

* `Continuous.toContMDiffMap_unitSphereNormalizeDiffeomorph`: the radial projection of a
  continuous family of continuous linear equivalences is continuous in the weak Whitney topology.
* `TauCeti.inner_sphereFrame_zero_succ`: the derivative vectors of the frame are orthogonal to the
  first vector.
* `TauCeti.sphereFrame_unitSphereNormalizeDiffeomorph_comp`: postcomposing with the radial
  projection of `e` applies `e` to the frame, when `e` keeps `f p` a unit vector orthogonal to the
  images of the derivative vectors.
* `TauCeti.sphereFrame_diffSphereFrameDeformation_apply`: the frame of the deformation at time `t`
  is `1 - t` times the frame of `f` plus `t` times the frame of the identity.
* `TauCeti.contractibleSpace_diffSphereToOrthogonal_eq_one_iff`: the fibre is contractible exactly
  when the diffeomorphisms with the frame of the identity at `p` form a contractible space.
-/

public section

open Metric Module Matrix Function Filter
open scoped Manifold ContDiff EuclideanSpace Topology InnerProductSpace
  TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

/-! ### Normalisation commutes with positively homogeneous maps -/

/-- A map commuting with dilations by nonnegative scalars commutes with normalization up to
normalization: `normalize (g (normalize z)) = normalize (g z)`. -/
private theorem normalize_apply_normalize' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ∀ c : ℝ, 0 ≤ c → ∀ y, g (c • y) = c • g y) (z : E) :
    NormedSpace.normalize (g (NormedSpace.normalize z)) = NormedSpace.normalize (g z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : NormedSpace.normalize z = ‖z‖⁻¹ • z := (rfl)
  rw [hz', hg _ (inv_nonneg.2 (norm_nonneg z)),
    NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hz))]

/-! ### Radial projections of linear automorphisms -/

namespace TauCeti.SphereNormalize

open TopologicalSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

variable (n) in
/-- The invertible continuous linear maps from `E` to `F`, an open subset of `E →L[ℝ] F`. -/
private def invertibleOpens : Opens (E →L[ℝ] F) :=
  haveI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  haveI := FiniteDimensional.completeSpace ℝ E
  ⟨{T | T.IsInvertible}, ContinuousLinearMap.isOpen_setOfPred_isInvertible⟩

private theorem mem_invertibleOpens_iff {T : E →L[ℝ] F} :
    T ∈ invertibleOpens n ↔ T.IsInvertible :=
  Iff.rfl

private theorem apply_ne_zero_of_mem_invertibleOpens (T : invertibleOpens n (E := E) (F := F))
    (x : sphere (0 : E) 1) : (T : E →L[ℝ] F) x ≠ 0 := by
  obtain ⟨e, he⟩ := mem_invertibleOpens_iff.mp T.property
  rw [← he, ContinuousLinearEquiv.coe_coe]
  exact (map_ne_zero_iff e e.injective).mpr (ne_zero_of_mem_unit_sphere x)

/-- Apply an invertible linear map to a point of the unit sphere and renormalise. -/
private noncomputable def normalizedApply
    (z : invertibleOpens n (E := E) (F := F) × sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖(z.1 : E →L[ℝ] F) z.2‖⁻¹ • (z.1 : E →L[ℝ] F) z.2, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (apply_ne_zero_of_mem_invertibleOpens z.1 z.2)⟩

private theorem contMDiff_normalizedApply :
    ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) (𝓡 k) m
      (normalizedApply (n := n) (E := E) (F := F)) := by
  have hpair : ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) 𝓘(ℝ, (E →L[ℝ] F) × E) m
      fun z : invertibleOpens n (E := E) (F := F) × sphere (0 : E) 1 ↦
        ((z.1 : E →L[ℝ] F), (z.2 : E)) :=
    (contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd)
  have happ : ContDiff ℝ m fun p : (E →L[ℝ] F) × E ↦ p.1 p.2 :=
    isBoundedBilinearMap_apply.contDiff
  have hval : ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) 𝓘(ℝ, F) m
      fun z ↦ (normalizedApply (n := n) (E := E) (F := F) z : F) := by
    intro z
    have hne := apply_ne_zero_of_mem_invertibleOpens z.1 z.2
    exact (((happ.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
      happ.contDiffAt).comp_contMDiffAt (hpair z)
  exact hval.codRestrict_sphere fun z ↦ (normalizedApply z).property

/-- A continuous linear equivalence, as a point of `invertibleOpens`. -/
private def toInvertibleOpens (e : E ≃L[ℝ] F) : invertibleOpens n (E := E) (F := F) :=
  ⟨e, mem_invertibleOpens_iff.mpr ⟨e, rfl⟩⟩

private theorem normalize_symm_normalize (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    NormedSpace.normalize (e.symm (NormedSpace.normalize (e x))) = x := by
  rw [normalize_apply_normalize' (fun c _ y ↦ e.symm.map_smul c y),
    ContinuousLinearEquiv.symm_apply_apply,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]

end TauCeti.SphereNormalize

namespace ContinuousLinearEquiv

open TauCeti.SphereNormalize

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

/-- **The radial projection of a continuous linear equivalence** `e : E ≃L[ℝ] F` to the unit
spheres: the `C^m` diffeomorphism `x ↦ ‖e x‖⁻¹ • e x` of the unit sphere of `E` onto that of `F`,
with inverse the radial projection of `e.symm`. -/
noncomputable def unitSphereNormalizeDiffeomorph (e : E ≃L[ℝ] F) (m : ℕ∞ω) :
    sphere (0 : E) 1 ≃ₘ^m⟮𝓡 n, 𝓡 k⟯ sphere (0 : F) 1 where
  toFun x := normalizedApply (toInvertibleOpens (n := n) e, x)
  invFun y := normalizedApply (toInvertibleOpens (n := k) e.symm, y)
  left_inv x := Subtype.ext (normalize_symm_normalize e x)
  right_inv y := Subtype.ext <| by
    have h := normalize_symm_normalize e.symm y
    rw [ContinuousLinearEquiv.symm_symm] at h
    exact h
  contMDiff_toFun := contMDiff_normalizedApply.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_normalizedApply.comp (contMDiff_const.prodMk contMDiff_id)

/-- The radial projection of `e` sends a unit vector `x` to the normalisation of `e x`. -/
@[simp]
theorem coe_unitSphereNormalizeDiffeomorph_apply (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    (e.unitSphereNormalizeDiffeomorph (n := n) (k := k) m x : F) =
      NormedSpace.normalize (e x) :=
  (rfl)

/-- The inverse of the radial projection of `e` is the radial projection of `e.symm`. -/
@[simp]
theorem unitSphereNormalizeDiffeomorph_symm (e : E ≃L[ℝ] F) :
    (e.unitSphereNormalizeDiffeomorph (n := n) (k := k) m).symm =
      e.symm.unitSphereNormalizeDiffeomorph m :=
  (rfl)

/-- The radial projection of the identity is the identity. -/
@[simp]
theorem unitSphereNormalizeDiffeomorph_refl :
    (ContinuousLinearEquiv.refl ℝ E).unitSphereNormalizeDiffeomorph (n := n) (k := n) m =
      _root_.Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) m :=
  _root_.Diffeomorph.ext fun x ↦ Subtype.ext <| by
    rw [ContinuousLinearEquiv.coe_unitSphereNormalizeDiffeomorph_apply,
      ContinuousLinearEquiv.coe_refl', id, _root_.Diffeomorph.coe_refl, id,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]

end ContinuousLinearEquiv

namespace TauCeti.SphereNormalize

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

/-- The radial projection to the unit spheres of a continuous family of continuous linear
equivalences is a continuous family of `C^m` maps between the spheres, for the weak Whitney
topology. Continuity of the family is asked for in the operator-norm topology. -/
theorem _root_.Continuous.toContMDiffMap_unitSphereNormalizeDiffeomorph {X : Type*}
    [TopologicalSpace X] {e : X → E ≃L[ℝ] F} (he : Continuous fun x ↦ (e x : E →L[ℝ] F)) :
    Continuous fun x ↦
      ((e x).unitSphereNormalizeDiffeomorph (n := n) (k := k) m).toContMDiffMap := by
  let f : C^m⟮𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n), invertibleOpens n (E := E) (F := F) ×
      sphere (0 : E) 1; 𝓡 k, sphere (0 : F) 1⟯ :=
    ⟨normalizedApply, contMDiff_normalizedApply⟩
  have hlift : Continuous fun x ↦ toInvertibleOpens (n := n) (e x) :=
    he.subtype_mk _
  convert (ContMDiffMap.manifoldWeakWhitneyCurry f).continuous.comp hlift using 1
  funext x
  ext y : 2
  rw [Function.comp_apply, ContMDiffMap.manifoldWeakWhitneyCurry_apply]
  rfl

end TauCeti.SphereNormalize

/-! ### The segment between positive upper triangular matrices -/

namespace TauCeti.PosUpperTriangularGroup

open scoped ComplexOrder

variable {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [RCLike 𝕜]

private theorem lineMap_aux {b c : GL ι 𝕜} (hb : b ∈ posUpperTriangularGroup ι 𝕜)
    (hc : c ∈ posUpperTriangularGroup ι 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (AffineMap.lineMap (b : Matrix ι ι 𝕜) c t).IsUpperTriangular ∧
      ∀ i, 0 < AffineMap.lineMap (b : Matrix ι ι 𝕜) c t i i := by
  obtain ⟨hbt, hbd⟩ := mem_iff.mp hb
  obtain ⟨hct, hcd⟩ := mem_iff.mp hc
  simp only [AffineMap.lineMap_apply_module, Matrix.add_apply, Matrix.smul_apply]
  refine ⟨fun i j hij ↦ by simp [hbt hij, hct hij], fun i ↦ ?_⟩
  obtain ⟨x, hx, hxb⟩ := RCLike.pos_iff_exists_ofReal.mp (hbd i)
  obtain ⟨y, hy, hyc⟩ := RCLike.pos_iff_exists_ofReal.mp (hcd i)
  have h := (convex_Ioi (0 : ℝ)).lineMap_mem hx hy ht
  rw [AffineMap.lineMap_apply_module, Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at h
  rw [← hxb, ← hyc, RCLike.real_smul_ofReal, RCLike.real_smul_ofReal]
  exact_mod_cast h

/-- The point at parameter `t ∈ [0, 1]` of the segment `AffineMap.lineMap b c t` between two
positive upper-triangular matrices `b` and `c`, as an invertible matrix. -/
noncomputable def lineMap {b c : GL ι 𝕜} (hb : b ∈ posUpperTriangularGroup ι 𝕜)
    (hc : c ∈ posUpperTriangularGroup ι 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : GL ι 𝕜 :=
  GeneralLinearGroup.mkOfDetNeZero _ <|
    (lineMap_aux hb hc ht).1.det_ne_zero_iff.mpr fun i ↦ ((lineMap_aux hb hc ht).2 i).ne'

@[simp]
theorem coe_lineMap {b c : GL ι 𝕜} (hb : b ∈ posUpperTriangularGroup ι 𝕜)
    (hc : c ∈ posUpperTriangularGroup ι 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (lineMap hb hc ht : Matrix ι ι 𝕜) = AffineMap.lineMap (b : Matrix ι ι 𝕜) c t :=
  (rfl)

/-- The segment between two positive upper-triangular matrices stays in the positive
upper-triangular group. -/
theorem lineMap_mem {b c : GL ι 𝕜} (hb : b ∈ posUpperTriangularGroup ι 𝕜)
    (hc : c ∈ posUpperTriangularGroup ι 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lineMap hb hc ht ∈ posUpperTriangularGroup ι 𝕜 :=
  mem_iff.mpr (lineMap_aux hb hc ht)

end TauCeti.PosUpperTriangularGroup

namespace TauCeti

variable {n : ℕ} {m : ℕ∞ω}

/-! ### Frames and radial projections -/

section Frame

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The derivative vectors of the frame of a self-map `f` of the sphere differentiable at `p` are
orthogonal to its first vector `f p`: they are tangent to the sphere at `f p`. -/
theorem inner_sphereFrame_zero_succ {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f p) (k : Fin n) :
    ⟪sphereFrame p f 0, sphereFrame p f k.succ⟫_ℝ = 0 := by
  have hchain : sphereFrame p f k.succ =
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (f p)
          (mfderiv (𝓡 n) (𝓡 n) f p (EuclideanSpace.single k 1)) := by
    rw [sphereFrame_succ]
    exact mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero) hf _
  rw [sphereFrame_zero, hchain]
  exact inner_coe_mvfderiv_subtypeVal_sphere (f p) _

/-- Postcomposing a self-map `f` of the sphere `Sⁿ ⊆ ℝⁿ⁺¹`, differentiable at `p`, with the radial
projection of a continuous linear automorphism `e` of `ℝⁿ⁺¹` applies `e` to every vector of the
frame of `f`, provided `e` keeps `f p` a unit vector and keeps the images of the derivative vectors
of the frame orthogonal to it. -/
theorem sphereFrame_unitSphereNormalizeDiffeomorph_comp
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f p) (hnorm : ‖e (f p)‖ = 1)
    (horth : ∀ k : Fin n, ⟪e (f p), e (sphereFrame p f k.succ)⟫_ℝ = 0) :
    sphereFrame p (e.unitSphereNormalizeDiffeomorph (n := n) (k := n) m ∘ f) =
      e ∘ sphereFrame p f := by
  set ψ := e.unitSphereNormalizeDiffeomorph (n := n) (k := n) m
  have hψp : (ψ (f p) : EuclideanSpace ℝ (Fin (n + 1))) = e (f p) := by
    rw [ContinuousLinearEquiv.coe_unitSphereNormalizeDiffeomorph_apply,
      NormedSpace.normalize_eq_self_of_norm_eq_one hnorm]
  refine funext fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
  · rw [sphereFrame_zero, Function.comp_apply, hψp, Function.comp_apply, sphereFrame_zero]
  have hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1)))) p :=
    (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero).comp p hf
  have hne : e (f p) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hN : DifferentiableAt ℝ NormedSpace.normalize (e (f p)) :=
    (NormedSpace.contDiffAt_normalize (n := 1) hne).differentiableAt one_ne_zero
  have hfun : (fun x ↦ ((ψ ∘ f) x : EuclideanSpace ℝ (Fin (n + 1)))) =
      (NormedSpace.normalize ∘ e) ∘ fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1))) :=
    funext fun x ↦ e.coe_unitSphereNormalizeDiffeomorph_apply (n := n) (k := n) (m := m) (f x)
  have hchain : sphereFrame p (ψ ∘ f) k.succ =
      fderiv ℝ (NormedSpace.normalize ∘ e) (f p : _) (sphereFrame p f k.succ) := by
    rw [sphereFrame_succ, hfun, sphereFrame_succ]
    exact mvfderiv_comp_apply_of_differentiableAt
      (g := fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1)))) (hN.comp _ e.differentiableAt) hg _
  -- The derivative of the normalisation at the unit vector `e (f p)` fixes the vectors orthogonal
  -- to it, since normalisation is the radial stretch with exponent `-1`.
  have hfix (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ⟪e (f p), w⟫_ℝ = 0) :
      fderiv ℝ NormedSpace.normalize (e (f p)) w = w := by
    have hstretch : (NormedSpace.normalize : EuclideanSpace ℝ (Fin (n + 1)) → _) =
        fun y ↦ ‖y‖ ^ ((0 : ℝ) - 1) • y :=
      funext fun y ↦ by rw [zero_sub, Real.rpow_neg_one, NormedSpace.normalize]
    rw [hstretch, fderiv_norm_rpow_smul_self_apply_of_inner_eq_zero 0 hne hw, hnorm,
      Real.one_rpow, one_smul]
  rw [hchain, fderiv_comp _ hN e.differentiableAt]
  simpa [e.fderiv] using hfix _ (horth k)

end Frame

/-! ### Frame matrices -/

section FrameMatrix

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The matrix whose columns are the frame of `f` at `p`. -/
private noncomputable def frameMatrix (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (sphereFrame p f j).ofLp i

private theorem frameMatrix_apply (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i j : Fin (n + 1)) :
    frameMatrix p f i j = (sphereFrame p f j).ofLp i :=
  rfl

private theorem col_frameMatrix (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (j : Fin (n + 1)) :
    (frameMatrix p f).col j = (sphereFrame p f j).ofLp :=
  rfl

private theorem isUnit_frameMatrix (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    IsUnit (frameMatrix p f) := by
  have hcol : (frameMatrix p f).col =
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap ∘ sphereFrame p f :=
    funext fun j ↦ (col_frameMatrix p f j).trans (WithLp.linearEquiv_apply 2 ℝ _ _).symm
  rw [← linearIndependent_col_iff_isUnit, hcol]
  exact (linearIndependent_sphereFrame_diffeomorph p hm f).map' _ (WithLp.linearEquiv 2 ℝ _).ker

/-- The frame matrix of a diffeomorphism, as an invertible matrix. -/
private noncomputable def frameGL (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) : GL (Fin (n + 1)) ℝ :=
  (isUnit_frameMatrix p hm f).unit

private theorem coe_frameGL (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = frameMatrix p f :=
  (isUnit_frameMatrix p hm f).unit_spec

private theorem coe_frameGL_mulVec_single (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) (j : Fin (n + 1)) :
    (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single j 1 =
      (sphereFrame p f j).ofLp := by
  rw [mulVec_single_one, coe_frameGL, col_frameMatrix]

private theorem continuous_frameGL (hm : 1 ≤ m) : Continuous (frameGL (m := m) p hm) := by
  refine IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr
    (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, coe_frameGL, frameMatrix_apply]
  exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
    ((continuous_apply j).comp (continuous_sphereFrame_diffeomorph p hm)))

private theorem frameMatrix_mulVec
    (g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v : Fin (n + 1) → ℝ) :
    frameMatrix p g *ᵥ v = (∑ i, v i • sphereFrame p g i).ofLp := by
  rw [mulVec_eq_sum, WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [op_smul_eq_smul, WithLp.ofLp_smul, ← col_frameMatrix, col_def]

private theorem frameMatrix_eq_mul_iff
    (f g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    frameMatrix p f = frameMatrix p g * B ↔
      ∀ j, sphereFrame p f j = ∑ i, B i j • sphereFrame p g i := by
  rw [← col_inj, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [col_mul_eq_mulVec_col, col_frameMatrix, frameMatrix_mulVec,
    (WithLp.ofLp_injective 2).eq_iff]
  simp only [col_apply]

end FrameMatrix

/-- A diffeomorphism whose frame at `p` is the frame of the identity lies in the fibre of the
orthogonal retraction over `1`. -/
theorem diffSphereToOrthogonal_eq_one_of_sphereFrame_eq
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hm : 1 ≤ m)
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : sphereFrame p f = sphereFrame p id) :
    diffSphereToOrthogonal p hm f = 1 :=
  (diffSphereToOrthogonal_eq_one_iff p hm f).mpr
    ⟨1, one_mem _, fun j ↦ by simp [hf, Matrix.one_apply]⟩

section FrameNormalization

/-! ### Normalising the frame inside the fibre -/

variable (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hm : 1 ≤ m)

/-- The triangular factor of the frame of `f` against the frame of the identity. -/
private noncomputable def frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) : GL (Fin (n + 1)) ℝ :=
  (frameGL p hm 1)⁻¹ * frameGL p hm f

private theorem frameGL_eq_mul_frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    (frameGL p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      frameMatrix p id * (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  have h1 : (frameGL p hm 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = frameMatrix p id := by
    rw [coe_frameGL, Diffeomorph.coe_one]
  rw [← h1, ← Units.val_mul, frameFactor, mul_inv_cancel_left]

/-- In the fibre, the triangular factor lies in the positive upper triangular group: it is the
matrix of `TauCeti.diffSphereToOrthogonal_eq_one_iff`, by uniqueness of coordinates in the frame
of the identity. -/
private theorem frameFactor_mem
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : diffSphereToOrthogonal p hm f = 1) :
    frameFactor p hm f ∈ posUpperTriangularGroup (Fin (n + 1)) ℝ := by
  obtain ⟨b, hb, hfb⟩ := (diffSphereToOrthogonal_eq_one_iff p hm f).mp hf
  have hmat : frameMatrix p f = frameMatrix p id * (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    (frameMatrix_eq_mul_iff p f id _).mpr fun j ↦ by simpa using hfb j
  have h : frameFactor p hm f = b := by
    refine Units.ext ?_
    have h1 : (frameGL p hm 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = frameMatrix p id := by
      rw [coe_frameGL, Diffeomorph.coe_one]
    rw [frameFactor, Units.val_mul, coe_frameGL, hmat, ← h1, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [h]
  exact hb

/-- The frame of `f` in terms of the frame of the identity and the triangular factor. -/
private theorem sphereFrame_eq_sum_frameFactor
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) (j : Fin (n + 1)) :
    sphereFrame p f j = ∑ i, (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
      sphereFrame p id i :=
  (frameMatrix_eq_mul_iff p f id _).mp ((coe_frameGL p hm f).symm.trans
    (frameGL_eq_mul_frameFactor p hm f)) j

/-- The inner product of `p` with a combination of the frame of the identity at `p` is the
coefficient of its first vector `p`. -/
private theorem inner_sum_smul_sphereFrame_id (c : Fin (n + 1) → ℝ) :
    ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), ∑ i, c i • sphereFrame p id i⟫_ℝ = c 0 := by
  have h (k : Fin n) : ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), sphereFrame p id k.succ⟫_ℝ = 0 := by
    simpa using inner_sphereFrame_zero_succ p mdifferentiableAt_id k
  rw [Fin.sum_univ_succ, inner_add_right, inner_sum]
  simp only [real_inner_smul_right, h, mul_zero, Finset.sum_const_zero, add_zero, sphereFrame_zero,
    id, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]

/-- In the fibre, the first row of the triangular factor is that of the identity matrix. -/
private theorem frameFactor_zero_apply
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : diffSphereToOrthogonal p hm f = 1) (j : Fin (n + 1)) :
    (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j = if j = 0 then 1 else 0 := by
  have hfp := apply_eq_self_of_diffSphereToOrthogonal_eq_one p hm hf
  have h := inner_sum_smul_sphereFrame_id p
    fun i ↦ (frameFactor p hm f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j
  rw [← sphereFrame_eq_sum_frameFactor] at h
  rw [← h]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [hfp, norm_eq_of_mem_sphere]
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    simpa [hfp] using inner_sphereFrame_zero_succ p
      (f.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hm).ne') k

private theorem lineMap_one_apply (b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ)
    (i j : Fin (n + 1)) :
    AffineMap.lineMap b 1 t i j =
      (1 - t) * b i j + t * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by
  simp only [AffineMap.lineMap_apply_module, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem coe_lineMap_frameFactor
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    (PosUpperTriangularGroup.lineMap (frameFactor_mem p hm x.snd.property) (one_mem _)
        x.fst.property : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) := by
  rw [PosUpperTriangularGroup.coe_lineMap, Units.val_one]

/-- The invertible matrix of the linear map moving the frame of `f` along the segment to the frame
of the identity: `frame(id) * segment * frame(f)⁻¹`. -/
private noncomputable def deformGL
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    GL (Fin (n + 1)) ℝ :=
  frameGL p hm 1 * PosUpperTriangularGroup.lineMap (frameFactor_mem p hm x.snd.property)
    (one_mem _) x.fst.property * (frameGL p hm x.snd)⁻¹

private noncomputable def deformCLE
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (deformGL p hm x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).toEuclideanCLE
    (deformGL p hm x).det_ne_zero

private theorem ofLp_deformCLE_apply
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (deformCLE p hm x v).ofLp =
      (deformGL p hm x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.ofLp := by
  rw [deformCLE, Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

private theorem deformCLE_sphereFrame
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (j : Fin (n + 1)) :
    deformCLE p hm x (sphereFrame p x.snd j) =
      ∑ i, AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) i j • sphereFrame p id i := by
  apply WithLp.ofLp_injective
  have hmat : (deformGL p hm x * frameGL p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      frameMatrix p id * AffineMap.lineMap
        (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (x.fst : ℝ) := by
    rw [← Units.val_mul, deformGL, inv_mul_cancel_right, Units.val_mul, coe_frameGL,
      Diffeomorph.coe_one, coe_lineMap_frameFactor]
  rw [ofLp_deformCLE_apply, ← coe_frameGL_mulVec_single p hm, mulVec_mulVec, hmat,
    ← mulVec_mulVec, mulVec_single_one, frameMatrix_mulVec]
  simp only [Matrix.col_apply]

/-- The deformation of the fibre at a time `t` and a diffeomorphism `f`: `f` followed by the
radial projection of `deformCLE`. -/
private noncomputable def deform
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m :=
  (deformCLE p hm x).unitSphereNormalizeDiffeomorph (n := n) (k := n) m *
    (x.snd : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m)

private theorem continuous_deform : Continuous (deform (n := n) (m := m) p hm) := by
  have hf : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦ frameGL p hm x.snd :=
    (continuous_frameGL p hm).comp (continuous_subtypeVal.comp continuous_snd)
  have hb : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦
      (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Units.continuous_val.comp (continuous_const.mul hf)
  have hseg : Continuous fun x : unitInterval ×
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↦
      PosUpperTriangularGroup.lineMap (frameFactor_mem p hm x.snd.property) (one_mem _)
        x.fst.property := by
    refine IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr ?_
    have h := AffineMap.lineMap_continuous_uncurry (R := ℝ)
      (P := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) |>.comp
        (hb.prodMk ((continuous_const (y := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).prodMk
          (continuous_subtypeVal.comp continuous_fst)))
    exact h.congr fun x ↦ (coe_lineMap_frameFactor p hm x).symm
  have hcle : Continuous fun x ↦ (deformCLE (n := n) (m := m) p hm x :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
    have hA : Continuous (deformGL (n := n) (m := m) p hm) :=
      ((continuous_const (y := frameGL p hm 1)).mul hseg).mul hf.inv
    exact GeneralLinearGroup.continuous_toEuclideanCLE hA
  exact (Diffeomorph.continuous_weakWhitney_iff.mpr
    (hcle.toContMDiffMap_unitSphereNormalizeDiffeomorph (n := n) (k := n) (m := m))).mul
    (continuous_subtypeVal.comp continuous_snd)

private theorem sphereFrame_deform
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) (j : Fin (n + 1)) :
    sphereFrame p (deform p hm x) j =
      ∑ i, AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) i j • sphereFrame p id i := by
  have hS := (PosUpperTriangularGroup.mem_iff.mp (PosUpperTriangularGroup.lineMap_mem
    (frameFactor_mem p hm x.snd.property) (one_mem _) x.fst.property)).1
  rw [coe_lineMap_frameFactor] at hS
  have hrow (j : Fin (n + 1)) :
      AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
        (x.fst : ℝ) 0 j = if j = 0 then 1 else 0 := by
    simp only [lineMap_one_apply, frameFactor_zero_apply p hm x.snd.property, Matrix.one_apply,
      eq_comm (a := (0 : Fin (n + 1)))]
    split_ifs <;> ring
  have hp : deformCLE p hm x (x.snd.val p) = p := by
    have hcol (i : Fin n) : AffineMap.lineMap
        (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1 (x.fst : ℝ)
          i.succ 0 = 0 :=
      hS (Fin.succ_pos i)
    rw [← sphereFrame_zero p x.snd.val, deformCLE_sphereFrame, Fin.sum_univ_succ]
    simp [hrow, hcol]
  have hframe := sphereFrame_unitSphereNormalizeDiffeomorph_comp p (m := m) (deformCLE p hm x)
    ((x.snd : Diff (𝓡 n) _ m).contMDiff.mdifferentiableAt (zero_lt_one.trans_le hm).ne')
    (by rw [hp, norm_eq_of_mem_sphere]) fun k ↦ by
      rw [hp, deformCLE_sphereFrame, inner_sum_smul_sphereFrame_id, hrow]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
  rw [deform, Diffeomorph.coe_mul, hframe, Function.comp_apply, deformCLE_sphereFrame]

private theorem deform_mem
    (x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    diffSphereToOrthogonal p hm (deform p hm x) = 1 :=
  (diffSphereToOrthogonal_eq_one_iff p hm _).mpr
    ⟨_, PosUpperTriangularGroup.lineMap_mem (frameFactor_mem p hm x.snd.property) (one_mem _)
      x.fst.property, fun j ↦ by
        rw [sphereFrame_deform, coe_lineMap_frameFactor]⟩

private theorem deform_eq_self
    {x : unitInterval × {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}}
    (hx : AffineMap.lineMap (frameFactor p hm x.snd : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 1
      (x.fst : ℝ) = frameFactor p hm x.snd) :
    deform p hm x = x.snd := by
  have hmat : deformGL p hm x = 1 := by
    rw [deformGL, show PosUpperTriangularGroup.lineMap (frameFactor_mem p hm x.snd.property)
      (one_mem _) x.fst.property = frameFactor p hm x.snd from
      Units.ext ((coe_lineMap_frameFactor p hm x).trans hx), frameFactor,
      mul_inv_cancel_left, mul_inv_cancel]
  refine Diffeomorph.ext fun y ↦ Subtype.ext ?_
  have hy : deformCLE p hm x (x.snd.val y) = x.snd.val y :=
    WithLp.ofLp_injective 2 (by rw [ofLp_deformCLE_apply, hmat, Units.val_one, Matrix.one_mulVec])
  rw [deform, Diffeomorph.mul_apply, ContinuousLinearEquiv.coe_unitSphereNormalizeDiffeomorph_apply,
    hy, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

/-- The diffeomorphisms whose frame at `p` is the frame of the identity lie in the fibre of the
orthogonal retraction over `1`. -/
theorem setOf_sphereFrame_eq_subset_diffSphereToOrthogonal :
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m |
        sphereFrame p f = sphereFrame p id} ⊆ {f | diffSphereToOrthogonal p hm f = 1} :=
  fun _ ↦ diffSphereToOrthogonal_eq_one_of_sphereFrame_eq p hm

private theorem frameFactor_eq_one
    {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m}
    (hf : sphereFrame p f = sphereFrame p id) : frameFactor p hm f = 1 := by
  have h : frameGL p hm f = frameGL p hm 1 := Units.ext <| by
    rw [coe_frameGL, coe_frameGL, Diffeomorph.coe_one]
    exact Matrix.ext fun i j ↦ by rw [frameMatrix_apply, frameMatrix_apply, hf]
  rw [frameFactor, h, inv_mul_cancel]

private theorem deform_eq_self_of_sphereFrame_eq (t : unitInterval)
    {f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}}
    (hf : sphereFrame p f = sphereFrame p id) : deform p hm (t, f) = f :=
  deform_eq_self p hm (by rw [frameFactor_eq_one p hm hf, Units.val_one,
    AffineMap.lineMap_same_apply])

/-- The retraction of the fibre of the orthogonal retraction over `1` onto the diffeomorphisms
whose frame at `p` is the frame of the identity: the end of the deformation
`TauCeti.diffSphereFrameDeformation`. -/
noncomputable def diffSphereFrameRetraction :
    C({f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1},
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id}) where
  toFun f := ⟨deform p hm (1, f), funext fun j ↦ by
    simp [sphereFrame_deform, AffineMap.lineMap_apply_one, Matrix.one_apply]⟩
  continuous_toFun :=
    ((continuous_deform p hm).comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The retraction is a left inverse of the inclusion. -/
@[simp]
theorem diffSphereFrameRetraction_inclusion
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      sphereFrame p f = sphereFrame p id}) :
    diffSphereFrameRetraction p hm
      (ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm) f) = f :=
  Subtype.ext (deform_eq_self_of_sphereFrame_eq p hm 1 f.property)

/-- **Normalising the frame in the fibre of the orthogonal retraction.** A deformation of the fibre
over `1` of `TauCeti.diffSphereToOrthogonal p hm` onto the diffeomorphisms whose frame at `p` is
the frame of the identity, fixing those throughout. At time `t` it postcomposes `f` with the radial
projection of a linear automorphism of `ℝⁿ⁺¹` fixing `p`, chosen so that the frame of the result is
`1 - t` times the frame of `f` plus `t` times the frame of the identity
(`TauCeti.sphereFrame_diffSphereFrameDeformation_apply`). -/
noncomputable def diffSphereFrameDeformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id _)
      ((ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm)).comp
        (diffSphereFrameRetraction p hm))
      {f | sphereFrame p f.val = sphereFrame p id} where
  toFun x := ⟨deform p hm x, deform_mem p hm x⟩
  continuous_toFun := (continuous_deform p hm).subtype_mk _
  map_zero_left _ := Subtype.ext (deform_eq_self p hm (AffineMap.lineMap_apply_zero _ _))
  map_one_left _ := (rfl)
  prop' t _ hf := Subtype.ext (deform_eq_self_of_sphereFrame_eq p hm t hf)

private theorem coe_diffSphereFrameDeformation_apply (t : unitInterval)
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    (diffSphereFrameDeformation p hm (t, f) : Diff (𝓡 n) _ m) = deform p hm (t, f) :=
  (rfl)

/-- The frame at `p` of the deformation `TauCeti.diffSphereFrameDeformation` at time `t` is
`1 - t` times the frame of `f` plus `t` times the frame of the identity. -/
theorem sphereFrame_diffSphereFrameDeformation_apply (t : unitInterval)
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    sphereFrame p (diffSphereFrameDeformation p hm (t, f) : Diff (𝓡 n) _ m) =
      (1 - (t : ℝ)) • sphereFrame p f + (t : ℝ) • sphereFrame p id := by
  funext j
  rw [coe_diffSphereFrameDeformation_apply, sphereFrame_deform, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, sphereFrame_eq_sum_frameFactor p hm f j, Finset.smul_sum]
  simp [lineMap_one_apply, add_smul, Finset.sum_add_distrib, mul_smul, Matrix.one_apply]

/-- **The fibre of the orthogonal retraction is homotopy equivalent to the diffeomorphisms with the
frame of the identity.** The inclusion of the diffeomorphisms whose frame at `p` is that of the
identity, that is, which fix `p` with derivative the identity there, into the fibre of the
orthogonal retraction over `1` is a homotopy equivalence, with homotopy inverse the retraction
`TauCeti.diffSphereFrameRetraction`. -/
noncomputable def diffSphereFrameHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id}
      {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} :=
  .ofDeformationRetraction
    (.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm))
    (diffSphereFrameRetraction p hm) (diffSphereFrameRetraction_inclusion p hm)
    ⟨(diffSphereFrameDeformation p hm).toHomotopy.symm⟩

@[simp]
theorem coe_diffSphereFrameHomotopyEquiv :
    ⇑(diffSphereFrameHomotopyEquiv p hm) =
      ContinuousMap.inclusion (setOf_sphereFrame_eq_subset_diffSphereToOrthogonal p hm) :=
  congrArg DFunLike.coe (ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun ..)

@[simp]
theorem coe_diffSphereFrameHomotopyEquiv_symm :
    ⇑(diffSphereFrameHomotopyEquiv p hm).symm = diffSphereFrameRetraction p hm :=
  funext fun _ ↦ ContinuousMap.HomotopyEquiv.ofDeformationRetraction_symm_apply ..

/-- The fibre of the orthogonal retraction over `1` is contractible exactly when the
diffeomorphisms whose frame at `p` is the frame of the identity form a contractible space. -/
theorem contractibleSpace_diffSphereToOrthogonal_eq_one_iff :
    ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        diffSphereToOrthogonal p hm f = 1} ↔
      ContractibleSpace {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
        sphereFrame p f = sphereFrame p id} :=
  (diffSphereFrameHomotopyEquiv p hm).contractibleSpace_iff.symm

/-- **Every diffeomorphism in the fibre is joined to one with the frame of the identity.** The
path is the deformation `TauCeti.diffSphereFrameDeformation` at the given diffeomorphism. -/
theorem joined_diffSphereFrameRetraction
    (f : {f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m //
      diffSphereToOrthogonal p hm f = 1}) :
    Joined (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m)
      (diffSphereFrameRetraction p hm f) :=
  ⟨{ toFun t := deform p hm (t, f)
     continuous_toFun := (continuous_deform p hm).comp (continuous_id.prodMk continuous_const)
     source' := deform_eq_self p hm (AffineMap.lineMap_apply_zero _ _)
     target' := (rfl) }⟩

end FrameNormalization

end TauCeti
