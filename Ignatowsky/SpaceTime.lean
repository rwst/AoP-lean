/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Linear transformations of space-time

Space-time is `ℝ × E`, time first, with a Euclidean space `E`. Transformations are elements of the
group of linear equivalences of `ℝ × E`. No metric on space-time is assumed.

## Main definitions

* `e₀`: the unit vector `(1, 0)` of the time axis. The velocity of `L` is the space part of `L e₀`
  divided by its time part.
* `rot R`: the isometry `R` of space, acting on space-time.
* `Pres K L`: `L` preserves the quadratic form `t² - K |x|²`.
* `restGroup E`, `galileiGroup E`, `lorentzGroup E c`: the isometries of space, the homogeneous
  Galilei group, the orthochronous Lorentz group with the invariant speed `c`. All three contain
  the reflections of space; the intersections with `detOne E` are the proper groups.
-/

@[expose] public section

open Module

namespace Ignatowsky

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The time axis. -/
def e₀ : ℝ × E := (1, 0)

/-- A linear isometry of space, as a transformation of space-time that keeps the time. -/
def rot (R : E ≃ₗᵢ[ℝ] E) : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) :=
  (LinearEquiv.refl ℝ ℝ).prodCongr R.toLinearEquiv

@[simp] theorem rot_apply (R : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) : rot R p = (p.1, R p.2) := rfl

theorem det_rot [FiniteDimensional ℝ E] (R : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (rot R : (ℝ × E) →ₗ[ℝ] (ℝ × E)) = LinearMap.det R.toLinearMap := by
  have : (rot R : (ℝ × E) →ₗ[ℝ] (ℝ × E)) = LinearMap.prodMap LinearMap.id R.toLinearMap := rfl
  rw [this, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

theorem mul_app (L M : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) (p : ℝ × E) : (L * M) p = L (M p) := rfl

theorem inv_apply (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) (p : ℝ × E) : L⁻¹ (L p) = p := L.symm_apply_apply p

theorem apply_inv (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) (p : ℝ × E) : L (L⁻¹ p) = p := L.apply_symm_apply p

/-- `L` preserves the quadratic form `t² - K |x|²`. -/
def Pres (K : ℝ) (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : Prop :=
  ∀ p, (L p).1 ^ 2 - K * ‖(L p).2‖ ^ 2 = p.1 ^ 2 - K * ‖p.2‖ ^ 2

/-- `L` keeps the time, and the lengths of the vectors of space. -/
def IsGal (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : Prop :=
  (∀ p, (L p).1 = p.1) ∧ ∀ x : E, ‖(L (0, x)).2‖ = ‖x‖

namespace Pres

variable {K : ℝ} {L M : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)}

theorem one : Pres K (1 : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) := fun _ => rfl

theorem mul (hL : Pres K L) (hM : Pres K M) : Pres K (L * M) := fun p => (hL (M p)).trans (hM p)

theorem inv (hL : Pres K L) : Pres K L⁻¹ := fun p => by
  have := hL (L⁻¹ p)
  rw [apply_inv] at this
  exact this.symm

theorem polar (hL : Pres K L) (p q) :
    (L p).1 * (L q).1 - K * ⟪(L p).2, (L q).2⟫ = p.1 * q.1 - K * ⟪p.2, q.2⟫ := by
  have h1 := hL (p + q)
  have h2 := hL p
  have h3 := hL q
  simp only [map_add, Prod.fst_add, Prod.snd_add, norm_add_sq_real] at h1
  linarith

theorem rot (R : E ≃ₗᵢ[ℝ] E) : Pres K (rot R) := fun p => by simp

/-- the time component of `L p` -/
theorem fst_apply (hL : Pres K L) (p) : (L p).1 = p.1 * (L⁻¹ e₀).1 - K * ⟪p.2, (L⁻¹ e₀).2⟫ := by
  have := hL.polar p (L⁻¹ e₀)
  rw [apply_inv] at this
  simpa [e₀] using this

theorem inv_fst (hL : Pres K L) : (L⁻¹ e₀).1 = (L e₀).1 := by
  have := hL.fst_apply e₀
  simpa [e₀] using this.symm

theorem apply_e₀ (hL : Pres K L) : (L e₀).1 ^ 2 - K * ‖(L e₀).2‖ ^ 2 = 1 := by
  have := hL e₀
  simpa [e₀] using this

end Pres

namespace IsGal

variable {L M : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)}

theorem one : IsGal (1 : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem apply_zero (hL : IsGal L) (x : E) : L (0, x) = (0, (L (0, x)).2) := Prod.ext (hL.1 _) rfl

theorem mul (hL : IsGal L) (hM : IsGal M) : IsGal (L * M) :=
  ⟨fun p => (hL.1 _).trans (hM.1 p), fun x => by
    rw [mul_app, hM.apply_zero, hL.2, hM.2]⟩

theorem inv (hL : IsGal L) : IsGal L⁻¹ := by
  have h : ∀ p, (L⁻¹ p).1 = p.1 := fun p => by
    have := hL.1 (L⁻¹ p)
    rw [apply_inv] at this
    exact this.symm
  refine ⟨h, fun x => ?_⟩
  have h1 : L⁻¹ (0, x) = (0, (L⁻¹ (0, x)).2) := Prod.ext (h _) rfl
  have h2 := hL.2 (L⁻¹ (0, x)).2
  rw [← h1, apply_inv] at h2
  exact h2.symm

theorem rot (R : E ≃ₗᵢ[ℝ] E) : IsGal (rot R) := ⟨fun p => rfl, fun x => by simp⟩

end IsGal

/-- A transformation that fixes the time axis and preserves space with its lengths is an isometry
of space. -/
theorem exists_eq_rot [FiniteDimensional ℝ E] {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} (h0 : L e₀ = e₀)
    (h1 : ∀ x : E, (L (0, x)).1 = 0) (h2 : ∀ x : E, ‖(L (0, x)).2‖ = ‖x‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, L = rot R := by
  let f : E →ₗᵢ[ℝ] E :=
    { toLinearMap := LinearMap.snd ℝ ℝ E ∘ₗ (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) ∘ₗ LinearMap.inr ℝ ℝ E
      norm_map' := h2 }
  refine ⟨f.toLinearIsometryEquiv rfl, LinearEquiv.ext fun p => ?_⟩
  have h3 : p = p.1 • (e₀ : ℝ × E) + (0, p.2) := by ext <;> simp [e₀]
  have h4 : L (0, p.2) = (0, f p.2) := Prod.ext (h1 _) rfl
  conv_lhs => rw [h3, map_add, map_smul, h0, h4]
  ext <;> simp [e₀]

/-- A transformation that preserves `t² - K |x|²`, `K ≠ 0`, and the time axis is an isometry of
space. -/
theorem Pres.exists_eq_rot [FiniteDimensional ℝ E] {K : ℝ} (hK : K ≠ 0)
    {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} (hL : Pres K L) (h0 : L e₀ = e₀) :
    ∃ R : E ≃ₗᵢ[ℝ] E, L = Ignatowsky.rot R := by
  have h1 : ∀ x : E, (L (0, x)).1 = 0 := fun x => by
    have := hL.polar (0, x) e₀
    rw [h0] at this
    simpa [e₀] using this
  refine Ignatowsky.exists_eq_rot h0 h1 fun x => ?_
  have := hL (0, x)
  rw [h1] at this
  have h3 : ‖(L (0, x)).2‖ ^ 2 = ‖x‖ ^ 2 := by
    apply mul_left_cancel₀ hK
    simp only at this
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-! ## The groups -/

theorem rot_mul (R R' : E ≃ₗᵢ[ℝ] E) : rot (R * R') = rot R * rot R' := rfl

theorem rot_inv (R : E ≃ₗᵢ[ℝ] E) : rot R⁻¹ = (rot R)⁻¹ := rfl

/-- The isometries of space. -/
def restGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E)) where
  carrier := {L | ∃ R : E ≃ₗᵢ[ℝ] E, L = rot R}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨R, rfl⟩ ⟨R', rfl⟩
    exact ⟨R * R', rfl⟩
  inv_mem' := by
    rintro _ ⟨R, rfl⟩
    exact ⟨R⁻¹, rfl⟩

/-- The homogeneous Galilei group, `(t, x) ↦ (t, R x + t v)`; see `mem_galileiGroup_iff`. -/
def galileiGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E)) where
  carrier := {L | IsGal L}
  one_mem' := IsGal.one
  mul_mem' := IsGal.mul
  inv_mem' := IsGal.inv

/-- The time component of a product of two orthochronous transformations is positive. -/
theorem Pres.mul_fst_pos {K : ℝ} (hK : 0 ≤ K) {L M : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} (hL : Pres K L)
    (hM : Pres K M) (hL0 : 0 < (L e₀).1) (hM0 : 0 < (M e₀).1) : 0 < ((L * M) e₀).1 := by
  rw [mul_app, hL.fst_apply, hL.inv_fst]
  have h1 := hM.apply_e₀
  have h2 := hL.inv.apply_e₀
  rw [hL.inv_fst] at h2
  have h3 := real_inner_le_norm (M e₀).2 (L⁻¹ e₀).2
  set a := ‖(M e₀).2‖
  set b := ‖(L⁻¹ e₀).2‖
  have h4 : (K * (a * b)) ^ 2 < ((M e₀).1 * (L e₀).1) ^ 2 := by
    have h5 : 0 ≤ K * a ^ 2 := by positivity
    have h6 : 0 ≤ K * b ^ 2 := by positivity
    calc (K * (a * b)) ^ 2 = (K * a ^ 2) * (K * b ^ 2) := by ring
      _ < (1 + K * a ^ 2) * (1 + K * b ^ 2) := by nlinarith
      _ = ((M e₀).1 * (L e₀).1) ^ 2 := by
          rw [mul_pow, show 1 + K * a ^ 2 = (M e₀).1 ^ 2 by linarith,
            show 1 + K * b ^ 2 = (L e₀).1 ^ 2 by linarith]
  have h5 := abs_lt_of_sq_lt_sq h4 (by positivity)
  have h6 := (abs_lt.1 h5).2
  have h7 := mul_le_mul_of_nonneg_left h3 hK
  linarith

/-- The orthochronous Lorentz group with the invariant speed `c`: the linear maps that preserve
`t² - |x|²/c²` and the direction of time. -/
def lorentzGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) :
    Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E)) where
  carrier := {L | Pres (1 / c ^ 2) L ∧ 0 < (L e₀).1}
  one_mem' := ⟨Pres.one, one_pos⟩
  mul_mem' := fun h h' => ⟨h.1.mul h'.1, h.1.mul_fst_pos (by positivity) h'.1 h.2 h'.2⟩
  inv_mem' := fun h => ⟨h.1.inv, by rw [h.1.inv_fst]; exact h.2⟩

/-- The linear maps of determinant one. -/
noncomputable def detOne (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup ((ℝ × E) ≃ₗ[ℝ] (ℝ × E)) :=
  (LinearEquiv.det : ((ℝ × E) ≃ₗ[ℝ] (ℝ × E)) →* ℝˣ).ker

theorem mem_restGroup {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} :
    L ∈ restGroup E ↔ ∃ R : E ≃ₗᵢ[ℝ] E, L = rot R := Iff.rfl

theorem mem_lorentzGroup {c : ℝ} {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} :
    L ∈ lorentzGroup E c ↔ Pres (1 / c ^ 2) L ∧ 0 < (L e₀).1 := Iff.rfl

theorem mem_galileiGroup {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} : L ∈ galileiGroup E ↔ IsGal L := Iff.rfl

theorem mem_detOne {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} : L ∈ detOne E ↔ LinearEquiv.det L = 1 := Iff.rfl

/-- The elements of the Galilei group are the maps `(t, x) ↦ (t, t v + R x)`. -/
theorem mem_galileiGroup_iff [FiniteDimensional ℝ E] {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)} :
    L ∈ galileiGroup E ↔
      ∃ (v : E) (R : E ≃ₗᵢ[ℝ] E), ∀ p : ℝ × E, L p = (p.1, p.1 • v + R p.2) := by
  constructor
  · intro hL
    let f : E →ₗᵢ[ℝ] E :=
      { toLinearMap := LinearMap.snd ℝ ℝ E ∘ₗ (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) ∘ₗ LinearMap.inr ℝ ℝ E
        norm_map' := hL.2 }
    refine ⟨(L e₀).2, f.toLinearIsometryEquiv rfl, fun p => ?_⟩
    have h3 : p = p.1 • (e₀ : ℝ × E) + (0, p.2) := by ext <;> simp [e₀]
    refine Prod.ext (hL.1 p) ?_
    conv_lhs => rw [h3, map_add, map_smul]
    rfl
  · rintro ⟨v, R, h⟩
    exact ⟨fun p => by rw [h], fun x => by rw [h]; simp⟩

end Ignatowsky
