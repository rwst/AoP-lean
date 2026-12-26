/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Rotations of a Euclidean space of dimension at least three

A rotation is a linear isometry `R` with `LinearMap.det R.toLinearMap = 1`.

## Main results

* `InnerProductSpace.exists_rotation_fixing`: the rotations that fix `u` act transitively on the
  vectors of a given length orthogonal to `u`.
* `InnerProductSpace.exists_rotation`: the rotations act transitively on the vectors of a given
  length.
* `InnerProductSpace.exists_halfTurn`: every vector is reversed by a rotation that is an
  involution.
-/

@[expose] public section

open Module

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- In dimension at least three, any two vectors have a common nonzero orthogonal vector. -/
theorem exists_ne_zero_orthogonal (hE : 3 ≤ finrank ℝ E) (u v : E) :
    ∃ z : E, z ≠ 0 ∧ ⟪u, z⟫ = 0 ∧ ⟪v, z⟫ = 0 := by
  classical
  set P : Submodule ℝ E := Submodule.span ℝ {u, v}
  have h1 : finrank ℝ P ≤ 2 :=
    (finrank_span_le_card ({u, v} : Set E)).trans (by simpa using Finset.card_le_two)
  have h2 := P.finrank_add_finrank_orthogonal
  have h3 : Pᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨z, hz0, ?_, ?_⟩
  · exact (Submodule.mem_orthogonal _ _).1 hz u (Submodule.subset_span (by simp))
  · exact (Submodule.mem_orthogonal _ _).1 hz v (Submodule.subset_span (by simp))

/-- The reflection in a hyperplane has determinant `-1`. -/
theorem det_reflection_singleton {z : E} (hz : z ≠ 0) :
    LinearMap.det ((ℝ ∙ z)ᗮ.reflection.toLinearMap) = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hz, pow_one]

omit [FiniteDimensional ℝ E] in
/-- The reflection in the hyperplane orthogonal to `z` fixes the vectors orthogonal to `z`. -/
theorem reflection_eq_self {z x : E} (h : ⟪z, x⟫ = 0) : (ℝ ∙ z)ᗮ.reflection x = x :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)

/-- The rotations that fix `u` act transitively on the vectors of a given length orthogonal
to `u`. -/
theorem exists_rotation_fixing (hE : 3 ≤ finrank ℝ E) {u x y : E} (hx : ⟪u, x⟫ = 0)
    (hy : ⟪u, y⟫ = 0) (h : ‖x‖ = ‖y‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearMap = 1 ∧ R u = u ∧ R x = y := by
  by_cases hxy : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp, rfl, hxy⟩
  obtain ⟨z, hz, hzu, hzy⟩ := exists_ne_zero_orthogonal hE u y
  refine ⟨((ℝ ∙ (x - y))ᗮ.reflection).trans (ℝ ∙ z)ᗮ.reflection, ?_, ?_, ?_⟩
  · have : (((ℝ ∙ (x - y))ᗮ.reflection).trans (ℝ ∙ z)ᗮ.reflection).toLinearMap =
        (ℝ ∙ z)ᗮ.reflection.toLinearMap ∘ₗ (ℝ ∙ (x - y))ᗮ.reflection.toLinearMap := rfl
    rw [this, LinearMap.det_comp, det_reflection_singleton hz,
      det_reflection_singleton (sub_ne_zero.2 hxy)]
    norm_num
  · rw [LinearIsometryEquiv.trans_apply, reflection_eq_self (x := u),
      reflection_eq_self (by rwa [real_inner_comm])]
    rw [inner_sub_left, real_inner_comm, hx, real_inner_comm, hy, sub_zero]
  · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub h,
      reflection_eq_self (by rwa [real_inner_comm])]

/-- The rotations act transitively on the vectors of a given length. -/
theorem exists_rotation (hE : 3 ≤ finrank ℝ E) {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearMap = 1 ∧ R x = y := by
  obtain ⟨R, h1, -, h2⟩ := exists_rotation_fixing hE (u := 0) (inner_zero_left x)
    (inner_zero_left y) h
  exact ⟨R, h1, h2⟩

/-- Every vector is reversed by a half-turn. -/
theorem exists_halfTurn (hE : 3 ≤ finrank ℝ E) (w : E) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearMap = 1 ∧ R w = -w ∧ ∀ x, R (R x) = x := by
  by_cases hw : w = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp, by simp [hw], fun _ => rfl⟩
  obtain ⟨z, hz, hwz, -⟩ := exists_ne_zero_orthogonal hE w w
  have hli : LinearIndependent ℝ ![w, z] :=
    LinearIndependent.pair_iff.2 fun a b hab => by
      have h1 := congrArg (fun y => ⟪w, y⟫) hab
      have h2 := congrArg (fun y => ⟪z, y⟫) hab
      simp only [inner_add_right, inner_smul_right, hwz, real_inner_comm w z, inner_zero_right,
        mul_zero, add_zero, zero_add, mul_eq_zero, inner_self_eq_zero, hw, hz, or_false] at h1 h2
      exact ⟨h1, h2⟩
  set P : Submodule ℝ E := Submodule.span ℝ (Set.range ![w, z])
  have hP : finrank ℝ P = 2 := by simpa using finrank_span_eq_card hli
  refine ⟨Pᗮ.reflection, ?_, ?_, Pᗮ.reflection_reflection⟩
  · rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, hP]; norm_num
  · rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_mem_subspace_eq_self]
    exact Submodule.subset_span ⟨0, rfl⟩

/-- On the sphere through `w`, the inner product with `w` takes all values allowed by the
Cauchy–Schwarz inequality. -/
theorem exists_norm_eq_inner_eq (hE : 3 ≤ finrank ℝ E) (w : E) {s : ℝ} (hs : |s| ≤ ‖w‖ ^ 2) :
    ∃ y : E, ‖y‖ = ‖w‖ ∧ ⟪y, w⟫ = s := by
  by_cases hw : w = 0
  · subst hw
    have : s = 0 := by simpa using hs
    exact ⟨0, rfl, by simp [this]⟩
  obtain ⟨z, hz, hwz, -⟩ := exists_ne_zero_orthogonal hE w w
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hd : 0 ≤ ‖w‖ ^ 2 - s ^ 2 / ‖w‖ ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity), ← sq_abs s]
    nlinarith [abs_nonneg s]
  have hzw : ⟪z, w⟫ = 0 := by rwa [real_inner_comm]
  refine ⟨(s / ‖w‖ ^ 2) • w + (√(‖w‖ ^ 2 - s ^ 2 / ‖w‖ ^ 2) / ‖z‖) • z, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hn.le, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, hwz, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      div_pow, div_pow, Real.sq_sqrt hd]
    field_simp
    ring
  · rw [inner_add_left, inner_smul_left, inner_smul_left, hzw, real_inner_self_eq_norm_sq]
    simp
    field_simp

end InnerProductSpace
