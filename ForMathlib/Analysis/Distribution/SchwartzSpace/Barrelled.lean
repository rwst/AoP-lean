/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
public import ForMathlib.Analysis.LocallyConvex.HellingerToeplitz
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Schwartz space is barrelled; symmetric operators on it are continuous

For a complete space `F`, the Schwartz space `𝓢(E, F)` is complete and its uniformity is countably
generated, so it is a Baire space and hence barrelled.

As an application, a linear map `A : 𝓢(E, ℂ) → L²(E)` with `⟪φ, A ψ⟫ = ⟪A φ, ψ⟫` for all Schwartz
functions `φ`, `ψ` is continuous, by the Hellinger–Toeplitz theorem for barrelled spaces
(`LinearMap.continuous_of_inner_map_eq`).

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
    (hA : ∀ f g : 𝓢(E, ℂ), ⟪f.toLp 2, A g⟫_ℂ = ⟪A f, g.toLp 2⟫_ℂ) : Continuous A :=
  LinearMap.continuous_of_inner_map_eq (j := (toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap)
    (toLpCLM ℂ ℂ 2 (volume : Measure E)).continuous
    (SchwartzMap.denseRange_toLpCLM (by norm_num)) hA

end SchwartzMap
