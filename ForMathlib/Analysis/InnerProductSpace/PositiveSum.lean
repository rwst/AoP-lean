/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Cauchy–Schwarz for finitely many positive operators

Let `T₁, …, Tₙ` be positive operators on a complex Hilbert space with `∑ᵢ ⟪x, Tᵢ x⟫ ≤ ‖x‖²`, for
example the effects of a measurement with finitely many outcomes. Then for real `cᵢ`

`‖∑ᵢ cᵢ Tᵢ x‖² ≤ ∑ᵢ cᵢ² ⟪x, Tᵢ x⟫`.

For the effects `Tᵢ = E(Bᵢ)` of a measurement and a step function `f = ∑ᵢ cᵢ 1_{Bᵢ}`, the left side
is `‖(∫ f dE) x‖²` and the right side `∫ f² dμ_x`.

## Main results

* `ContinuousLinearMap.norm_sum_smul_apply_sq_le`.
-/

open scoped InnerProductSpace

public section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `⟪y, T x⟫ = ⟪√T y, √T x⟫` for a positive operator `T`. -/
lemma inner_apply_eq_inner_sqrt {T : E →L[ℂ] E} (hT : 0 ≤ T) (x y : E) :
    ⟪y, T x⟫_ℂ = ⟪CFC.sqrt T y, CFC.sqrt T x⟫_ℂ := by
  have hs : star (CFC.sqrt T) = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self T hT]
  change ⟪y, CFC.sqrt T (CFC.sqrt T x)⟫_ℂ = _
  rw [← adjoint_inner_left, ← star_eq_adjoint, hs]

/-- `re ⟪x, T x⟫ = ‖√T x‖²` for a positive operator `T`. -/
lemma re_inner_apply_self_eq {T : E →L[ℂ] E} (hT : 0 ≤ T) (x : E) :
    RCLike.re ⟪x, T x⟫_ℂ = ‖CFC.sqrt T x‖ ^ 2 := by
  rw [inner_apply_eq_inner_sqrt hT, ← inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **Cauchy–Schwarz for finitely many positive operators** `Tᵢ` with `∑ᵢ ⟪x, Tᵢ x⟫ ≤ ‖x‖²`:
`‖∑ᵢ cᵢ Tᵢ x‖² ≤ ∑ᵢ cᵢ² ⟪x, Tᵢ x⟫` for real `cᵢ`. -/
theorem norm_sum_smul_apply_sq_le {ι : Type*} (s : Finset ι) {T : ι → E →L[ℂ] E}
    (hT : ∀ i, 0 ≤ T i) (hs : ∀ x, ∑ i ∈ s, RCLike.re ⟪x, T i x⟫_ℂ ≤ ‖x‖ ^ 2) (c : ι → ℝ) (x : E) :
    ‖∑ i ∈ s, (c i : ℂ) • T i x‖ ^ 2 ≤ ∑ i ∈ s, c i ^ 2 * RCLike.re ⟪x, T i x⟫_ℂ := by
  set z := ∑ i ∈ s, (c i : ℂ) • T i x
  set S := fun i => CFC.sqrt (T i)
  -- `‖z‖² = ∑ᵢ cᵢ re ⟪√Tᵢ z, √Tᵢ x⟫`
  have h1 : ‖z‖ ^ 2 = ∑ i ∈ s, c i * RCLike.re ⟪S i z, S i x⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    conv_lhs => rw [show ⟪z, z⟫_ℂ = ⟪z, ∑ i ∈ s, (c i : ℂ) • T i x⟫_ℂ from rfl]
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_apply_eq_inner_sqrt (hT i)]
    exact Complex.re_ofReal_mul _ _
  have h2 : ‖z‖ ^ 2 ≤ ∑ i ∈ s, ‖S i z‖ * (|c i| * ‖S i x‖) := by
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    calc c i * RCLike.re ⟪S i z, S i x⟫_ℂ ≤ |c i * RCLike.re ⟪S i z, S i x⟫_ℂ| := le_abs_self _
      _ = |c i| * |RCLike.re ⟪S i z, S i x⟫_ℂ| := abs_mul _ _
      _ ≤ |c i| * (‖S i z‖ * ‖S i x‖) := by
          gcongr
          exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = _ := by ring
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖S i z‖) fun i => |c i| * ‖S i x‖
  have h4 : ∑ i ∈ s, ‖S i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa only [re_inner_apply_self_eq (hT _)] using hs z
  have h5 : ∑ i ∈ s, (|c i| * ‖S i x‖) ^ 2 = ∑ i ∈ s, c i ^ 2 * RCLike.re ⟪x, T i x⟫_ℂ :=
    Finset.sum_congr rfl fun i _ => by rw [re_inner_apply_self_eq (hT i), mul_pow, sq_abs]
  rw [h5] at h3
  set R := ∑ i ∈ s, c i ^ 2 * RCLike.re ⟪x, T i x⟫_ℂ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by
    rw [re_inner_apply_self_eq (hT i)]; positivity
  -- `‖z‖⁴ ≤ ‖z‖² R`
  have h6 : (‖z‖ ^ 2) ^ 2 ≤ ‖z‖ ^ 2 * R :=
    (pow_le_pow_left₀ (by positivity) h2 2).trans (h3.trans (by gcongr))
  rcases (sq_nonneg ‖z‖).eq_or_lt with h0 | h0
  · rw [← h0]; exact hR
  · nlinarith

end ContinuousLinearMap
