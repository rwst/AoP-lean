/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.MasslessEvolution
public import SchwartzEnsembles.FreeField.PositionMean
public import SchwartzEnsembles.FreeField.SpacetimeField
import ForMathlib.Analysis.MeanInequalities
import SchwartzEnsembles.FreeField.MovingFrame

/-!
# The distances of the particles from a point grow at most with the speed of light

Proposition 6 of the note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`), with the first bound in Eq. (8). For an ensemble `ρ` over `V` let
`X = E[dΓ((x - x₀)²)|ρ]` be the sum over the particles of the mean square distance from a point
`x₀`, `P = E[dΓ((p - p₀)²)|ρ]` the same for the momenta, and `N̄` the average number of particles.
Let `X_t`, `P_t`, `N̄_t` be the same at the time `t`. Then `N̄_t = N̄`, `P_t = P` and

`√X_t ≤ √X + c |t| √N̄`.

The note has `x₀ = 0` and `p₀ = 0`.

**The mass `0`**, a part of Proposition 11 (3). The time evolution of the massless field does not
map `V` to `V`, so `X_t` is not the average of an observable on `V`. It is the number
`positionMean x₀ ρ_t ∈ [0, ∞]`, given by the functions of the positions of the particles, see
`PositionMean`. The bound holds, so `X_t` is finite.

**The proof.** For one particle `x U(t) = U(t) (x + t v)` with `|v| < c`, and
`sqrt_expectation_dGamma_gammaEquiv_le` gives the bound for the field. For the mass `0` the bound is
the limit of those for small masses: `Γ(e^{-iωt})` is strongly continuous in the mass, and the mean
is lower semicontinuous.

## Main results

* `expectation_numberOp_fieldEvolution`, `expectation_sumMomentumSq_fieldEvolution`: `N̄` and `P` do
  not depend on the time;
* `sqrt_sumPositionSq_fieldEvolution_le`: **Proposition 6, the bound for the distances**, for a mass
  `m ≠ 0`;
* `positionMean_masslessEvolution_le`: **the bound for the mass `0`**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The space `ℝ³`. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin 3)

variable {c m ħ : ℝ}

/-! ### Position and momentum, on the functions of the momentum -/

/-- On the functions of the momentum, `xᵢ` is `iħ ∂/∂pᵢ`. -/
lemma fromModes_onePosition (hħ : 0 < ħ) (x₀ : 𝓔) (i : Fin 3) (f : OneParticle modeValue) :
    fromModes hħ (onePosition x₀ i f) =
      positionOp 3 ħ i (fromModes hħ f) - (x₀ i : ℂ) • fromModes hħ f := by
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  have h1 : posOpN 3 i g = coordMulCLM i g := by
    ext x
    rw [coordMulCLM_apply, posOpN_apply]
  rw [onePosition, onModes_apply, oneParticleEquiv_apply, oneParticleEquiv_apply,
    fromModes_toOneParticle, fromModes_toOneParticle, positionOp_toMomentum, ← h1,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]

/-- On the functions of the momentum, `(p - p₀)²` is a multiplication operator. -/
lemma fromModes_momentumSq (hħ : 0 < ħ) (p₀ : 𝓔) (f : OneParticle modeValue) :
    fromModes hħ (onModes (momentumSq ħ p₀) f) =
      ∑ i, (posOpN 3 i - (p₀ i : ℂ) • 1) ((posOpN 3 i - (p₀ i : ℂ) • 1) (fromModes hħ f)) := by
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have h1 : ∀ i (g : 𝓢₃), toMomentum hħ (momOpN 3 ħ i g) = posOpN 3 i (toMomentum hħ g) :=
    fun i g => by
      have h3 : momOpN 3 ħ i g = (-I * ħ) • coordDerivCLM i g := rfl
      have h4 := congrArg ((ħ : ℂ) • ·) (momentum_toMomentum hħ i g)
      simp only [smul_smul, mul_inv_cancel₀ hħ', one_smul] at h4
      rw [h4, h3, map_smul, mul_comm]
  have h2 : ∀ i (g : 𝓢₃), toMomentum hħ ((momOpN 3 ħ i - (p₀ i : ℂ) • 1) g) =
      (posOpN 3 i - (p₀ i : ℂ) • 1) (toMomentum hħ g) := fun i g => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, h1]
  rw [onModes_apply, oneParticleEquiv_apply, oneParticleEquiv_apply, fromModes_toOneParticle,
    fromModes_toOneParticle, momentumSq, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, h2, h2]

/-- `⟨(x - x₀)²⟩ = ∑ᵢ ‖(xᵢ - x₀ᵢ) f‖²`. -/
lemma inner_onModes_positionSq_sub (hħ : 0 < ħ) (x₀ : 𝓔) (f : OneParticle modeValue) :
    (⟪diagonalInclusion modeValue f,
        diagonalInclusion modeValue (onModes (positionSq x₀) f)⟫_ℂ).re =
      ∑ i, ‖schwartzInclusion 3
        (positionOp 3 ħ i (fromModes hħ f) - (x₀ i : ℂ) • fromModes hħ f)‖ ^ 2 := by
  rw [onModes_positionSq, LinearMap.sum_apply, map_sum, inner_sum, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, ← isSymmetricOneBody_onePosition, ← fromModes_onePosition,
    norm_fromModes]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-! ### One particle -/

/-- The time evolution of one particle, as a linear bijection of the states in `𝒮`. -/
def evolveOneEquiv (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) :
    OneParticle modeValue ≃ₗ[ℂ] OneParticle modeValue where
  toFun := (fromModes hħ).symm ∘ evolutionCLM 3 c m ħ t ∘ fromModes hħ
  invFun := (fromModes hħ).symm ∘ evolutionCLM 3 c m ħ (-t) ∘ fromModes hħ
  map_add' f g := by simp only [Function.comp_apply, map_add]
  map_smul' z f := by simp only [Function.comp_apply, map_smul, RingHom.id_apply]
  left_inv f := by
    have h1 := evolveOne_neg hc hm hħ (-t) f
    rwa [neg_neg] at h1
  right_inv f := evolveOne_neg hc hm hħ t f

lemma fromModes_evolveOneEquiv (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (f : OneParticle modeValue) :
    fromModes hħ (evolveOneEquiv hc hm hħ t f) = evolutionCLM 3 c m ħ t (fromModes hħ f) :=
  LinearEquiv.apply_symm_apply _ _

lemma diagonalInclusion_evolveOneEquiv (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (f : OneParticle modeValue) : diagonalInclusion modeValue (evolveOneEquiv hc hm hħ t f) =
      groupEquiv (oneEvolution hc hm hħ) t (diagonalInclusion modeValue f) :=
  diagonalInclusion_evolveOne hc hm hħ t f

/-- **The speed limit for one particle**: `⟨(x - x₀)²⟩_t^{1/2} ≤ ⟨(x - x₀)²⟩^{1/2} + c |t| ‖f‖`. -/
theorem sqrt_sum_positionOp_evolution_le {n : ℕ} (hc : 0 < c) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    √(∑ i, ‖schwartzInclusion n (positionOp n ħ i (evolutionCLM n c m ħ t f) -
        (x₀ i : ℂ) • evolutionCLM n c m ħ t f)‖ ^ 2) ≤
      √(∑ i, ‖schwartzInclusion n (positionOp n ħ i f - (x₀ i : ℂ) • f)‖ ^ 2) +
        c * |t| * ‖schwartzInclusion n f‖ := by
  have h1 : ∀ i, ‖schwartzInclusion n (positionOp n ħ i (evolutionCLM n c m ħ t f) -
      (x₀ i : ℂ) • evolutionCLM n c m ħ t f)‖ =
        ‖schwartzInclusion n (positionOp n ħ i f - (x₀ i : ℂ) • f) +
          (t : ℂ) • schwartzInclusion n (velocityOp n c m i f)‖ := fun i => by
    rw [positionOp_evolution hc hm hħ, ← map_smul (evolutionCLM n c m ħ t), ← map_sub,
      norm_evolutionCLM hc hm, ← map_smul (schwartzInclusion n), ← map_add]
    congr 2
    abel
  simp only [h1]
  refine (sqrt_sum_norm_add_sq_le _ _).trans (add_le_add_right ?_ _)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_norm_velocityOp_le hc hm f) (sq_nonneg t)).trans
    (le_of_eq (by ring))

/-! ### The ensembles of the field, for a mass `m ≠ 0` -/

variable {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}

lemma groupEquiv_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) :
    groupEquiv (fieldEvolution hc hm hħ) t = gammaEquiv (groupEquiv (oneEvolution hc hm hħ) t) :=
  congrFun (groupEquiv_gammaGroup _) t

/-- **The average number of particles does not depend on the time.** -/
theorem expectation_numberOp_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue)
        ((groupEquiv (fieldEvolution hc hm hħ) t).conjStarAlgEquiv ρ) =
      expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ := by
  rw [groupEquiv_fieldEvolution]
  exact expectation_numberOp_gammaEquiv (diagonalInclusion_evolveOneEquiv hc hm hħ t) hρ

/-- **The average of `dΓ((p - p₀)²)` does not depend on the time.** -/
theorem expectation_sumMomentumSq_fieldEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (p₀ : 𝓔)
    (t : ℝ) (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' p₀)
        ((groupEquiv (fieldEvolution hc hm hħ) t).conjStarAlgEquiv ρ) =
      expectation (incl modeValue) (incl modeValue ∘ₗ sumMomentumSq hħ.ne' p₀) ρ := by
  have hsym := (isSymmetricOnS_momentumSq hħ.ne' p₀).inner_onModes
  rw [groupEquiv_fieldEvolution]
  refine expectation_dGamma_gammaEquiv (diagonalInclusion_evolveOneEquiv hc hm hħ t) hsym hsym _ _
    (fun f => (fromModes hħ).injective ?_) hρ
  have h1 : ∀ i (g : 𝓢₃), (posOpN 3 i - (p₀ i : ℂ) • 1) (evolutionCLM 3 c m ħ t g) =
      evolutionCLM 3 c m ħ t ((posOpN 3 i - (p₀ i : ℂ) • 1) g) := fun i g => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      posOpN_evolution hc hm]
  rw [fromModes_momentumSq, fromModes_evolveOneEquiv, fromModes_evolveOneEquiv,
    fromModes_momentumSq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h1, h1]

/-- **Proposition 6, the bound for the distances**: `√X_t ≤ √X + c |t| √N̄` for every ensemble `ρ`
over `V`, where `X_t` is the sum of the mean square distances of the particles from a point `x₀` at
the time `t`. -/
theorem sqrt_sumPositionSq_fieldEvolution_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (x₀ : 𝓔)
    (t : ℝ) (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀)
        ((groupEquiv (fieldEvolution hc hm hħ) t).conjStarAlgEquiv ρ)).re ≤
      √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re +
        c * |t| * √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  have h1 := sqrt_expectation_dGamma_gammaEquiv_le (K := 1) (a := c * |t|)
    (diagonalInclusion_evolveOneEquiv hc hm hħ t) (isSymmetricOnS_positionSq x₀).inner_onModes
    (isSymmetricOnS_positionSq x₀).isBoundedOneBody
    (fun f => by
      rw [inner_onModes_positionSq_sub hħ]
      positivity) zero_le_one (by positivity) (fun δ hδ f => ?_) hρ
  · rw [one_mul, ← groupEquiv_fieldEvolution] at h1
    exact h1
  · rw [inner_onModes_positionSq_sub hħ, inner_onModes_positionSq_sub hħ, fromModes_evolveOneEquiv,
      ← norm_fromModes hħ, one_pow, mul_one, mul_assoc, ← mul_pow]
    have h2 := (Real.sqrt_le_left (by positivity)).1
      (sqrt_sum_positionOp_evolution_le hc hm hħ.ne' x₀ t (fromModes hħ f))
    refine h2.trans ((Real.add_sq_le_of_pos hδ _ _).trans (le_of_eq ?_))
    rw [Real.sq_sqrt (by positivity)]

/-- The average of `dΓ((x - x₀)²)` is not negative. -/
lemma expectation_sumPositionSq_nonneg (hħ : 0 < ħ) (x₀ : 𝓔)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    0 ≤ (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re :=
  expectation_dGamma_nonneg (isSymmetricOnS_positionSq x₀).inner_onModes _ (fun f => by
    rw [inner_onModes_positionSq_sub hħ]
    positivity) hρ

/-! ### The mass `0` -/

/-- The time evolution of one particle with any mass `m`, also `m = 0`. -/
def anyMassEvolution (c : ℝ) (hħ : 0 < ħ) (t m : ℝ) : ℓ²(Fin 3 → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ) :=
  ((modesIsometry hħ).trans (L2.mulEvolution (continuous_frequency c m ħ).measurable t)).trans
    (modesIsometry hħ).symm

lemma anyMassEvolution_zero (hħ : 0 < ħ) (t : ℝ) :
    anyMassEvolution c hħ t 0 = oneMasslessEvolution c hħ t := rfl

lemma anyMassEvolution_of_ne_zero (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) :
    anyMassEvolution c hħ t m = groupEquiv (oneEvolution hc hm hħ) t :=
  LinearIsometryEquiv.ext fun _ => rfl

/-- **The time evolution of one particle depends continuously on the mass.** -/
lemma continuous_anyMassEvolution (hħ : 0 < ħ) (t : ℝ) (f : ℓ²(Fin 3 → ℕ, ℂ)) :
    Continuous fun m => anyMassEvolution c hħ t m f := by
  refine (modesIsometry hħ).symm.continuous.comp (continuous_iff_continuousAt.2 fun m => ?_)
  refine L2.tendsto_mulEvolution (continuous_frequency c m ħ).measurable
    (fun m => (continuous_frequency c m ħ).measurable)
    (ae_of_all _ fun p => ?_) t _
  have h1 : Continuous fun m : ℝ => frequency c m ħ p := by
    unfold frequency Relativity.energy
    fun_prop
  exact h1.tendsto m

/-- The matrix elements of `Γ(u) ρ Γ(u)†` depend continuously on the mass. -/
lemma tendsto_inner_anyMassEvolution (hħ : 0 < ħ) (t : ℝ) (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    Tendsto (fun m => ⟪x, (gammaEquiv (anyMassEvolution c hħ t m)).conjStarAlgEquiv ρ x⟫_ℂ) (𝓝 0)
      (𝓝 ⟪x, (gammaEquiv (anyMassEvolution c hħ t 0)).conjStarAlgEquiv ρ x⟫_ℂ) := by
  have h1 : ∀ m, ⟪x, (gammaEquiv (anyMassEvolution c hħ t m)).conjStarAlgEquiv ρ x⟫_ℂ =
      ⟪(gammaEquiv (anyMassEvolution c hħ t m)).symm x,
        ρ ((gammaEquiv (anyMassEvolution c hħ t m)).symm x)⟫_ℂ := fun m => by
    have h4 := (gammaEquiv (anyMassEvolution c hħ t m)).symm.inner_map_map x
      (gammaEquiv (anyMassEvolution c hħ t m)
        (ρ ((gammaEquiv (anyMassEvolution c hħ t m)).symm x)))
    rw [LinearIsometryEquiv.symm_apply_apply] at h4
    exact h4.symm
  have h2 : ∀ m, (gammaEquiv (anyMassEvolution c hħ t m)).symm x =
      gammaEquiv (anyMassEvolution c hħ (-t) m) x := fun m => rfl
  simp only [h1, h2]
  have h3 : Continuous fun m => gammaEquiv (anyMassEvolution c hħ (-t) m) x :=
    continuous_gamma (u := fun m => (anyMassEvolution c hħ (-t) m).toLinearIsometry)
      (continuous_anyMassEvolution hħ (-t)) x
  exact (h3.inner (ρ.continuous.comp h3)).tendsto 0

/-- **Proposition 11 (3): the bound for the distances holds for the mass `0` too.** For every
ensemble `ρ` over `V` the mean square distances of the particles from a point stay finite, and
`√X_t ≤ √X + c |t| √N̄`. -/
theorem positionMean_masslessEvolution_le (hc : 0 < c) (hħ : 0 < ħ) (x₀ : 𝓔) (t : ℝ)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    positionMean x₀ ((gammaEquiv (oneMasslessEvolution c hħ t)).conjStarAlgEquiv ρ) ≠ ⊤ ∧
      √(positionMean x₀ ((gammaEquiv (oneMasslessEvolution c hħ t)).conjStarAlgEquiv ρ)).toReal ≤
        √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re + c * |t| *
          √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re := by
  set B := √(expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re + c * |t| *
    √(expectation (incl modeValue) (incl modeValue ∘ₗ numberOp modeValue) ρ).re
  have hB : 0 ≤ B := by positivity
  have h1 : positionMean x₀ ((gammaEquiv (oneMasslessEvolution c hħ t)).conjStarAlgEquiv ρ) ≤
      ENNReal.ofReal (B ^ 2) := by
    refine sumSqMean_le_of_tendsto (l := 𝓝[≠] (0 : ℝ))
      (σ := fun m => (gammaEquiv (anyMassEvolution c hħ t m)).conjStarAlgEquiv ρ)
      (fun x => (tendsto_inner_anyMassEvolution hħ t x).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with m hm'
    have hm : m ≠ 0 := hm'
    have h2 := sqrt_sumPositionSq_fieldEvolution_le hc hm hħ x₀ t hρ
    have h3 : IsEnsemble (incl modeValue) (fieldObs modeValue ħ)
        ((groupEquiv (fieldEvolution hc hm hħ) t).conjStarAlgEquiv ρ) := by
      rw [groupEquiv_fieldEvolution]
      exact isEnsemble_gammaEquiv (diagonalInclusion_evolveOneEquiv hc hm hħ t) hρ
    have h4 := (positionMean_eq_expectation x₀ h3).trans_le
      (ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hB).1 h2))
    rw [groupEquiv_fieldEvolution] at h4
    rw [anyMassEvolution_of_ne_zero hc hm hħ t]
    exact h4
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, (Real.sqrt_le_left hB).2 ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) h1

end QuantumEnsembles.FreeField
