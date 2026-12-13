/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy
public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
import EnsembleSpace.ContinuousClassical.MixingDistance
import EnsembleSpace.MixingDistanceEntropy
import ForMathlib.InformationTheory.JensenShannon

/-!
# The Briët–Harremoës bounds, and the coarsest admissible topology

Proposition 17 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
continuous classical space (`EnsembleSpace.ContinuousClassical.Basic`): in nats, the mixing entropy
and the mixing distance satisfy

`log 2 - I((1 + D) / 2) ≤ MS ≤ D log 2`  and  `D² / 2 ≤ log 2 - I((1 + D) / 2)`.

They are the inequalities between the Jensen–Shannon divergence and the total variation distance
from `ForMathlib.InformationTheory.JensenShannon`, since `MS` is the integral of the midpoint gap of
`η(x) = -x log x`.

Both bounds are attained for every value of `D`. If `a`, `b`, `c` are pairwise orthogonal, then
`p a + p̄ b` and `p̄ a + p b` attain the lower one, and `p a + p̄ c` and `p b + p̄ c` the upper one.

It follows that `MS` and `D` have the same limits and the same Cauchy sequences, and Theorem 18 (b):
every topology that satisfies the axioms with the same entropy contains `τ_S`.

## Main results

* `EnsembleSpace.ContinuousClassical.mixingEntropy_eq_integral`: `MS` as an integral;
* `EnsembleSpace.ContinuousClassical.mixingEntropy_le`: `MS ≤ D log 2`;
* `EnsembleSpace.ContinuousClassical.le_mixingEntropy`: `log 2 - I((1 + D) / 2) ≤ MS`;
* `EnsembleSpace.ContinuousClassical.sq_div_two_le_mixingEntropy`: `D² / 2 ≤ MS`;
* `EnsembleSpace.ContinuousClassical.mixingEntropy_eq_lower`,
  `EnsembleSpace.ContinuousClassical.mixingEntropy_eq_upper`: both bounds are sharp;
* `EnsembleSpace.ContinuousClassical.tendsto_mixingEntropy_iff`: `MS → 0` if and only if `D → 0`;
* `EnsembleSpace.ContinuousClassical.continuous_of_entropy_eq`,
  `EnsembleSpace.ContinuousClassical.le_of_ensembleSpace`: Theorem 18 (b).
-/

public section

open Convexity Filter MeasureTheory Real Set Topology unitInterval

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-! ### The bounds -/

/-- The mixing entropy is the integral of the midpoint gap of `η(x) = -x log x`. -/
lemma mixingEntropy_eq_integral (a b : Density μ) :
    mixingEntropy a b = ∫ x, negMulLogGap (a x) (b x) ∂μ := by
  have h (x : Ω) : (a x + b x) / 2 = 2⁻¹ * a x + 2⁻¹ * b x := by ring
  rw [integral_negMulLogGap_eq a.integrable b.integrable a.nonneg b.nonneg a.integrable_negMulLog
    b.integrable_negMulLog, mixingEntropy, entropy_eq_diffEntropy, integral_negMulLog_mix]
  simp only [coe_half, coe_symm_half, h, entropy_eq_diffEntropy, diffEntropy]
  ring

/-- **Proposition 17**, upper bound: `MS ≤ D log 2`. -/
theorem mixingEntropy_le (a b : Density μ) : mixingEntropy a b ≤ mixingDistance a b * log 2 := by
  rw [mixingEntropy_eq_integral, mixingDistance_eq_tvDist]
  exact integral_negMulLogGap_le a.integrable b.integrable a.nonneg b.nonneg

/-- **Proposition 17** (Briët–Harremoës), lower bound: `log 2 - I((1 + D) / 2) ≤ MS`. -/
theorem le_mixingEntropy (a b : Density μ) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  rw [mixingEntropy_eq_integral, mixingDistance_eq_tvDist]
  exact le_integral_negMulLogGap a.integrable b.integrable a.nonneg b.nonneg a.integral_eq_one
    b.integral_eq_one

/-- **Proposition 17**, the quadratic lower bound: `D² / 2 ≤ MS`. -/
theorem sq_div_two_le_mixingEntropy (a b : Density μ) :
    mixingDistance a b ^ 2 / 2 ≤ mixingEntropy a b :=
  (sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg a b], mixingDistance_le_one a b⟩).trans
    (le_mixingEntropy a b)

/-! ### Sharpness -/

/-- The mixing distance of two mixtures of orthogonal densities is the difference of the
coefficients. -/
lemma mixingDistance_mix_mix_of_orthogonal {a b : Density μ} (h : Orthogonal a b) (p q : I) :
    mixingDistance (mix p a b) (mix q a b) = |(p : ℝ) - q| := by
  have h₁ : ∫ x, |a x - b x| ∂μ = 2 := by
    have h₂ : (2 : ℝ) = ∫ x, a x ∂μ + ∫ x, b x ∂μ := by
      rw [a.integral_eq_one, b.integral_eq_one]
      norm_num
    rw [h₂, ← integral_add a.integrable b.integrable]
    refine integral_congr_ae ?_
    filter_upwards [orthogonal_iff.1 h, a.nonneg, b.nonneg] with x hx ha hb
    simp only [Pi.zero_apply] at ha hb
    rcases hx with hx | hx <;> simp [hx, ha, hb, abs_of_nonneg]
  rw [mixingDistance_eq_tvDist, tvDist]
  have h₂ : ∫ x, |mix p a b x - mix q a b x| ∂μ = ∫ x, |(p : ℝ) - q| * |a x - b x| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [mix_ae p a b, mix_ae q a b] with x hp hq
    rw [hp, hq, ← abs_mul, coe_symm_eq, coe_symm_eq]
    congr 1
    ring
  rw [h₂, integral_const_mul, h₁, mul_div_cancel_right₀ _ two_ne_zero]

/-- The lower bound is sharp: `p a + p̄ b` and `p̄ a + p b` attain it if `a` and `b` are
orthogonal. Their distance is `|2p - 1|`. -/
theorem mixingEntropy_eq_lower {a b : Density μ} (h : Orthogonal a b) (p : I) :
    mixingEntropy (mix p a b) (mix (σ p) a b) =
      log 2 - binEntropy ((1 + mixingDistance (mix p a b) (mix (σ p) a b)) / 2) := by
  rw [mixingEntropy_mix_mix_symm h, mixingDistance_mix_mix_of_orthogonal h, coe_symm_eq,
    log_two_sub_binEntropy_abs]
  congr 2
  ring

/-- The upper bound is sharp: `p a + p̄ c` and `p b + p̄ c` attain it if `a`, `b`, `c` are pairwise
orthogonal. Their distance is `p`. -/
theorem mixingEntropy_eq_upper {a b c : Density μ} (hab : Orthogonal a b) (hca : Orthogonal c a)
    (hcb : Orthogonal c b) (p : I) :
    mixingDistance (mix p a c) (mix p b c) = p ∧
      mixingEntropy (mix p a c) (mix p b c) = mixingDistance (mix p a c) (mix p b c) * log 2 := by
  have h₁ := mixingEntropy_mix_left_of_orthogonal hca hcb p
  rw [mixingEntropy_eq_log_two_iff.2 hab] at h₁
  have h₂ : mixingDistance (mix p a c) (mix p b c) = p := by
    refine le_antisymm ((mixingDistance_mix_le' _ _ _ _).trans
      (mul_le_of_le_one_right p.2.1 (mixingDistance_le_one _ _))) ?_
    exact le_of_mul_le_mul_right (h₁ ▸ mixingEntropy_le _ _) (log_pos one_lt_two)
  exact ⟨h₂, h₁.trans (by rw [h₂])⟩

/-! ### The mixing entropy and the mixing distance define the same convergence -/

/-- `MS → 0` if and only if `D → 0`, for any two families of densities. So `MS` and `D` have the
same limits and the same Cauchy sequences. -/
theorem tendsto_mixingEntropy_iff {ι : Type*} {l : Filter ι} {u v : ι → Density μ} :
    Tendsto (fun n ↦ mixingEntropy (u n) (v n)) l (𝓝 0) ↔
      Tendsto (fun n ↦ mixingDistance (u n) (v n)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : Tendsto (fun n ↦ √(2 * mixingEntropy (u n) (v n))) l (𝓝 0) := by
      simpa using (h.const_mul 2).sqrt
    refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ le_sqrt_of_sq_le ?_) h'
    linarith [sq_div_two_le_mixingEntropy (u n) (v n)]
  · exact squeeze_zero (fun _ ↦ mixingEntropy_nonneg _ _) (fun _ ↦ mixingEntropy_le _ _)
      (by simpa using h.mul_const (log 2))

/-! ### Theorem 18 (b) -/

/-- A map from any ensemble space into `Density μ` that respects mixtures and the entropy is
continuous. -/
theorem continuous_of_entropy_eq {Y : Type*} [ConvexSpace ℝ Y] [TopologicalSpace Y]
    [EnsembleSpace Y] {f : Y → Density μ}
    (hf : ∀ (p : I) (a b : Y), f (mix p a b) = mix p (f a) (f b))
    (hS : ∀ a, diffEntropy (f a) = entropy a) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff.2 ⟨?_, ?_⟩
  · rw [← tendsto_mixingEntropy_iff]
    refine (tendsto_mixingEntropy tendsto_id).congr fun b ↦ ?_
    simp only [mixingEntropy, entropy_eq_diffEntropy, ← hf, hS, id]
  · simp only [hS]
    exact continuous_entropy.tendsto a

/-- **Theorem 18 (b)**, continuous classical case: `τ_S` is the coarsest topology that satisfies the
axioms with the entropy `-∫ ρ log ρ dμ`. -/
theorem le_of_ensembleSpace (t : TopologicalSpace (Density μ))
    (E : @EnsembleSpace (Density μ) _ t) (hE : ∀ a, E.entropy a = diffEntropy a) :
    t ≤ instTopologicalSpaceDensity := by
  rw [← continuous_id_iff_le]
  exact @continuous_of_entropy_eq Ω _ μ _ _ _ (Density μ) _ t E id (fun _ _ _ ↦ rfl)
    fun a ↦ (hE a).symm

end EnsembleSpace.ContinuousClassical
