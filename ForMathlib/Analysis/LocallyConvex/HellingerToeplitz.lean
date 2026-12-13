/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# The Hellinger–Toeplitz theorem for barrelled spaces

Let `V` be a barrelled space with a continuous linear map `j : V → H` with dense range into an inner
product space. A linear map `A : V → H` with `⟪A v, j w⟫ = ⟪j v, A w⟫` for all `v`, `w` is
continuous: the seminorm `w ↦ ‖A w‖` is the supremum of the continuous seminorms `w ↦ |⟪A v, j w⟫|`
over the `v` with `‖j v‖ ≤ 1`, hence lower semicontinuous, hence continuous. For a Hilbert space
`V = H` and `j = id` this is the Hellinger–Toeplitz theorem. The closed graph theorem is not needed.

## Main results

* `LinearMap.continuous_of_inner_map_eq`.
-/

open scoped InnerProductSpace

public section

/-- **Hellinger–Toeplitz.** Symmetric operators defined on a whole barrelled space are continuous.
-/
theorem LinearMap.continuous_of_inner_map_eq {𝕜 V H : Type*} [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul 𝕜 V]
    [BarrelledSpace 𝕜 V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {j A : V →ₗ[𝕜] H}
    (hj : Continuous j) (hd : DenseRange j) (hA : ∀ v w, ⟪j v, A w⟫_𝕜 = ⟪A v, j w⟫_𝕜) :
    Continuous A := by
  have hcl : LowerSemicontinuous ((normSeminorm 𝕜 H).comp A) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have : ((normSeminorm 𝕜 H).comp A) ⁻¹' Set.Iic c =
        {w | 0 ≤ c} ∩ ⋂ v : V, {w | ‖⟪A v, j w⟫_𝕜‖ ≤ ‖j v‖ * c} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Seminorm.comp_apply, coe_normSeminorm,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · refine fun h => ⟨(norm_nonneg _).trans h, fun v => ?_⟩
        rw [← hA]
        exact (norm_inner_le_norm _ _).trans (by gcongr)
      · rintro ⟨hc, h⟩
        have h' : ∀ x : H, ‖⟪x, A w⟫_𝕜‖ ≤ ‖x‖ * c := fun x =>
          hd.induction_on (p := fun x => ‖⟪x, A w⟫_𝕜‖ ≤ ‖x‖ * c) x
            (isClosed_le (by fun_prop) (by fun_prop)) fun v => by rw [hA]; exact h v
        rcases (norm_nonneg (A w)).eq_or_lt with h0 | h0
        · rwa [← h0]
        · have := h' (A w)
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at this
          nlinarith
    rw [this]
    refine isClosed_const.inter (isClosed_iInter fun v => isClosed_le ?_ continuous_const)
    exact (continuous_const.inner hj).norm
  have h0 := (Seminorm.continuous_of_lowerSemicontinuous (𝕜 := 𝕜) _ hcl).tendsto 0
  rw [map_zero] at h0
  refine continuous_of_continuousAt_zero A ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact h0
