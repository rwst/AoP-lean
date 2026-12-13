/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Schwartz space is barrelled; symmetric operators on it are continuous

For a complete space `F`, the Schwartz space `𝓢(E, F)` is complete and its uniformity is countably
generated, so it is a Baire space and hence barrelled.

As an application, a linear map `A : 𝓢(E, ℂ) → L²(E)` with `⟪φ, A ψ⟫ = ⟪A φ, ψ⟫` for all Schwartz
functions `φ`, `ψ` is continuous. This is the Hellinger–Toeplitz theorem for the Schwartz space: the
seminorm `ψ ↦ ‖A ψ‖` is the supremum of the continuous seminorms `ψ ↦ |⟪A φ, ψ⟫|` over the Schwartz
functions `φ` with `‖φ‖ ≤ 1`, hence lower semicontinuous, hence continuous. The usual proof by the
closed graph theorem for Fréchet spaces is not needed.

## Main results

* `SchwartzMap.instBaireSpace`: `𝓢(E, F)` is a Baire space, for `F` complete;
* `SchwartzMap.instBarrelledSpace`: it is barrelled;
* `SchwartzMap.continuous_of_inner_map_eq`: symmetric operators on `𝓢(E, ℂ)` are continuous into
  `L²`.
-/

open MeasureTheory TopologicalSpace
open scoped SchwartzMap InnerProductSpace ENNReal

public section

namespace SchwartzMap

section Baire

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

instance instBaireSpace : BaireSpace 𝓢(E, F) := by
  have : (uniformity 𝓢(E, F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let := UniformSpace.pseudoMetricSpace 𝓢(E, F)
  infer_instance

instance instBarrelledSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : BarrelledSpace 𝕜 𝓢(E, F) :=
  inferInstance

end Baire

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Symmetric operators defined on the whole Schwartz space are continuous.** -/
theorem continuous_of_inner_map_eq (A : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E))
    (hA : ∀ f g : 𝓢(E, ℂ), ⟪f.toLp 2, A g⟫_ℂ = ⟪A f, g.toLp 2⟫_ℂ) : Continuous A := by
  have hd : DenseRange (fun f : 𝓢(E, ℂ) => f.toLp 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hcl : LowerSemicontinuous ((normSeminorm ℂ (Lp ℂ 2 (volume : Measure E))).comp A) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have : ((normSeminorm ℂ (Lp ℂ 2 (volume : Measure E))).comp A) ⁻¹' Set.Iic c =
        {g | 0 ≤ c} ∩ ⋂ f : 𝓢(E, ℂ),
          {g | ‖⟪A f, g.toLp 2⟫_ℂ‖ ≤ ‖f.toLp 2 (volume : Measure E)‖ * c} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_Iic, Seminorm.comp_apply, coe_normSeminorm,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · refine fun h => ⟨(norm_nonneg _).trans h, fun f => ?_⟩
        rw [← hA]
        exact (norm_inner_le_norm _ _).trans (by gcongr)
      · rintro ⟨hc, h⟩
        have h' : ∀ v : Lp ℂ 2 (volume : Measure E), ‖⟪v, A g⟫_ℂ‖ ≤ ‖v‖ * c := fun v =>
          hd.induction_on (p := fun v => ‖⟪v, A g⟫_ℂ‖ ≤ ‖v‖ * c) v
            (isClosed_le (by fun_prop) (by fun_prop)) fun f => by rw [hA]; exact h f
        rcases (norm_nonneg (A g)).eq_or_lt with h0 | h0
        · rwa [← h0]
        · have := h' (A g)
          rw [inner_self_eq_norm_sq_to_K, norm_pow] at this
          simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at this
          nlinarith
    rw [this]
    refine isClosed_const.inter (isClosed_iInter fun f => isClosed_le ?_ continuous_const)
    exact (continuous_const.inner (toLpCLM ℂ ℂ 2 (volume : Measure E)).continuous).norm
  have h0 := (Seminorm.continuous_of_lowerSemicontinuous (𝕜 := ℂ) _ hcl).tendsto 0
  rw [map_zero] at h0
  refine continuous_of_continuousAt_zero A ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact h0

end SchwartzMap
