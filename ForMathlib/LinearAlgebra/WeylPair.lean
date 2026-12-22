/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Two maps that commute up to a factor have no finite-dimensional invariant subspace

Let `u` and `w` be injective linear maps with `u w = c • w u`. If `d` is the dimension of a finite
dimensional subspace that both map to itself, then the determinant of the relation gives
`c ^ d = 1`. So if `c` is not a root of unity, such a subspace is zero.

## Main results

* `Submodule.eq_bot_or_not_finiteDimensional_of_smul_commute`
-/

public section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- If `u w = c • w u` for injective linear maps `u` and `w`, and `c` is not a root of unity, then a
subspace that `u` and `w` map to itself is zero or has infinite dimension. -/
theorem Submodule.eq_bot_or_not_finiteDimensional_of_smul_commute {u w : Module.End K E}
    (hu : Function.Injective u) (hw : Function.Injective w) {c : K}
    (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1)
    (huw : ∀ x, u (w x) = c • w (u x)) {S : Submodule K E} (hSu : ∀ x ∈ S, u x ∈ S)
    (hSw : ∀ x ∈ S, w x ∈ S) : S = ⊥ ∨ ¬ FiniteDimensional K S := by
  by_contra! h
  obtain ⟨hne, hfin⟩ := h
  have hdet : ∀ {f : Module.End K E} (_ : Function.Injective f) (hS : ∀ x ∈ S, f x ∈ S),
      LinearMap.det (f.restrict hS) ≠ 0 := fun {f} hf hS => by
    have h1 : LinearMap.ker (f.restrict hS) = ⊥ := LinearMap.ker_eq_bot.2 fun x y hxy =>
      Subtype.ext (hf (congrArg Subtype.val hxy))
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2 h1)).ne_zero
  have h1 : u.restrict hSu * w.restrict hSw = c • (w.restrict hSw * u.restrict hSu) :=
    LinearMap.ext fun x => Subtype.ext (huw x)
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, LinearMap.det_smul, map_mul, mul_comm (LinearMap.det (w.restrict hSw))] at h2
  have h3 := mul_right_cancel₀ (mul_ne_zero (hdet hu hSu) (hdet hw hSw)) ((one_mul _).trans h2)
  exact hc _ (Module.finrank_pos_iff.2 ((Submodule.nontrivial_iff_ne_bot).2 hne)) h3.symm
