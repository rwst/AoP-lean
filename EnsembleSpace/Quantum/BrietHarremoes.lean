/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingEntropy
public import EnsembleSpace.Quantum.EntropicTopology
public import EnsembleSpace.Quantum.MixingDistance
import EnsembleSpace.FiniteQuantum.BrietHarremoes
import EnsembleSpace.Quantum.FiniteCutoff

/-!
# The Briët–Harremoës bounds for the quantum space

Proposition 17 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case on a Hilbert space `E` of any dimension: in nats, the mixing entropy and the mixing distance of
two density operators of finite entropy satisfy

`D² / 2 ≤ log 2 - I((1 + D) / 2) ≤ MS ≤ D log 2`.

The note shows more, and so does this file.

* *A sharper variability bound*, equation (3):
  `S(p ρ + p̄ τ) ≤ p S(ρ) + p̄ S(τ) + D(ρ, τ) I(p)`.
* *A yes/no test does not increase the gap in the concavity of the entropy*, equation (4): for an
  effect `0 ≤ A ≤ 1` with the probabilities `x` and `y` of "yes",
  `I(p x + p̄ y) - p I(x) - p̄ I(y) ≤ S(p ρ + p̄ τ) - p S(ρ) - p̄ S(τ)`.

For density matrices this is `EnsembleSpace.FiniteQuantum.BrietHarremoes`. The operators are cut off
to finitely many vectors of a Hilbert basis. The entropies of the cutoffs need not converge, but the
gap and the mixing distance do (`EnsembleSpace.Quantum.FiniteCutoff`).

## Main results

* `EnsembleSpace.Quantum.vnEntropy_mix_le_mixingDistance`: equation (3);
* `EnsembleSpace.Quantum.binEntropy_sub_le`: equation (4);
* `EnsembleSpace.Quantum.mixingEntropy_le`, `EnsembleSpace.Quantum.le_mixingEntropy`,
  `EnsembleSpace.Quantum.sq_div_two_le_mixingEntropy`: Proposition 17;
* `EnsembleSpace.Quantum.tendsto_mixingEntropy_iff`: `MS → 0` if and only if `D → 0`.
-/

@[expose] public noncomputable section

open Convexity Filter QuantumMechanics Real Set Topology unitInterval
open scoped InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The bounds for every mixture -/

/-- The upper variability bound, sharpened by the mixing distance:
`S(p ρ + p̄ τ) ≤ p S(ρ) + p̄ S(τ) + D(ρ, τ) I(p)`. -/
theorem vnEntropy_mix_le_mixingDistance (p : I) (ρ τ : DensityOperator E) :
    vnEntropy (mix p ρ τ) ≤
      p * vnEntropy ρ + σ p * vnEntropy τ + mixingDistance ρ τ * binEntropy p := by
  classical
  obtain ⟨w, b, ⟨i₀⟩⟩ := exists_hilbertBasis_index ρ
  have h := le_of_tendsto_of_tendsto'
    (((tendsto_mixingDistance_cutoffMatrix b i₀ ρ τ).const_sub 1).mul_const (binEntropy p))
    (tendsto_mixingGap_cutoff b i₀ p ρ τ) fun F ↦ by
      have := FiniteQuantum.vonNeumann_mix_le_mixingDistance p (cutoffMatrix b i₀ F ρ)
        (cutoffMatrix b i₀ F τ)
      rw [mixingGap]
      linarith
  rw [mixingGap] at h
  linarith

/-- The probability of "yes" in the embedding of a density matrix. -/
private lemma prob_ofDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] {v : n → E}
    (hv : Orthonormal ℂ v) (A : E →L[ℂ] E) (M : FiniteQuantum.DensityMatrix n ℂ) :
    prob A (ofDensityMatrix hv M) =
      FiniteQuantum.yesProb (Matrix.of fun i j ↦ ⟪v i, A (v j)⟫_ℂ) M := by
  unfold FiniteQuantum.yesProb
  exact congrArg Complex.re (trace_mul_ofMatrix A v M.1 _)

/-- The probability of "yes" is continuous for the mixing distance. -/
lemma tendsto_prob {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E} {ρ : DensityOperator E}
    (h : Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0)) {A : E →L[ℂ] E} (hA : 0 ≤ A)
    (hA₁ : A ≤ 1) : Tendsto (fun n ↦ prob A (u n)) l (𝓝 (prob A ρ)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ abs_le.2
    ⟨by linarith [mixingDistance_comm (u n) ρ ▸ prob_sub_le_mixingDistance ρ (u n) hA hA₁],
      prob_sub_le_mixingDistance (u n) ρ hA hA₁⟩) h

/-- A yes/no test does not increase the gap in the concavity of the entropy. For the effect `A` with
the probabilities `x` and `y` of "yes" in `ρ` and `τ`,
`I(p x + p̄ y) - p I(x) - p̄ I(y) ≤ S(p ρ + p̄ τ) - p S(ρ) - p̄ S(τ)`. -/
theorem binEntropy_sub_le {A : E →L[ℂ] E} (hA : 0 ≤ A) (hA₁ : A ≤ 1) (p : I)
    (ρ τ : DensityOperator E) :
    binEntropy (p * prob A ρ + σ p * prob A τ) -
        p * binEntropy (prob A ρ) - σ p * binEntropy (prob A τ) ≤
      vnEntropy (mix p ρ τ) - p * vnEntropy ρ - σ p * vnEntropy τ := by
  classical
  obtain ⟨w, b, ⟨i₀⟩⟩ := exists_hilbertBasis_index ρ
  have hρ := tendsto_prob (tendsto_mixingDistance_cutoff b i₀ ρ) hA hA₁
  have hτ := tendsto_prob (tendsto_mixingDistance_cutoff b i₀ τ) hA hA₁
  have hI {f : Finset w → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x)) :
      Tendsto (fun F ↦ binEntropy (f F)) atTop (𝓝 (binEntropy x)) :=
    (binEntropy_continuous.tendsto x).comp hf
  have h := le_of_tendsto_of_tendsto' (((hI ((hρ.const_mul (p : ℝ)).add
      (hτ.const_mul (σ p : ℝ)))).sub ((hI hρ).const_mul (p : ℝ))).sub
      ((hI hτ).const_mul (σ p : ℝ)))
    ((tendsto_mixingGap_cutoff b i₀ p ρ τ).const_sub (binEntropy p)) fun F ↦ by
      have hv := orthonormal_restrict b (insert i₀ F)
      have := FiniteQuantum.binEntropy_sub_le (posSemidef_of_inner hA fun i : ↥(insert i₀ F) ↦ b i)
        (posSemidef_one_sub_of_inner hA₁ hv) p (cutoffMatrix b i₀ F ρ) (cutoffMatrix b i₀ F τ)
      rw [prob_ofDensityMatrix, prob_ofDensityMatrix, mixingGap]
      linarith
  rw [mixingGap] at h
  linarith

/-! ### Proposition 17 -/

variable [TopologicalSpace.SeparableSpace E] [Nontrivial E]

/-- **Proposition 17**, upper bound, quantum case: `MS ≤ D log 2`. -/
theorem mixingEntropy_le (ρ τ : DensityOperator E) :
    mixingEntropy ρ τ ≤ mixingDistance ρ τ * log 2 := by
  have := vnEntropy_mix_le_mixingDistance half ρ τ
  rw [coe_half, coe_symm_half, binEntropy_two_inv] at this
  rw [mixingEntropy]
  simp only [entropy_eq_vnEntropy]
  linarith

/-- **Proposition 17** (Briët–Harremoës), lower bound, quantum case:
`log 2 - I((1 + D) / 2) ≤ MS`. -/
theorem le_mixingEntropy (ρ τ : DensityOperator E) :
    log 2 - binEntropy ((1 + mixingDistance ρ τ) / 2) ≤ mixingEntropy ρ τ := by
  classical
  obtain ⟨w, b, ⟨i₀⟩⟩ := exists_hilbertBasis_index ρ
  exact le_of_tendsto_of_tendsto' ((continuous_log_two_sub_binEntropy.tendsto _).comp
    (tendsto_mixingDistance_cutoffMatrix b i₀ ρ τ))
    (tendsto_mixingEntropy_cutoffMatrix b i₀ ρ τ) fun _ ↦ FiniteQuantum.le_mixingEntropy _ _

/-- **Proposition 17**, the quadratic lower bound: `D² / 2 ≤ MS`. -/
theorem sq_div_two_le_mixingEntropy (ρ τ : DensityOperator E) :
    mixingDistance ρ τ ^ 2 / 2 ≤ mixingEntropy ρ τ :=
  (sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg ρ τ], mixingDistance_le_one ρ τ⟩).trans
    (le_mixingEntropy ρ τ)

/-- `MS → 0` if and only if `D → 0`, for any two families of density operators. So `MS` and `D` have
the same limits and the same Cauchy sequences. -/
theorem tendsto_mixingEntropy_iff {ι : Type*} {l : Filter ι} {u v : ι → DensityOperator E} :
    Tendsto (fun k ↦ mixingEntropy (u k) (v k)) l (𝓝 0) ↔
      Tendsto (fun k ↦ mixingDistance (u k) (v k)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun k ↦ le_sqrt_of_sq_le ?_)
      (show Tendsto (fun k ↦ √(2 * mixingEntropy (u k) (v k))) l (𝓝 0) by
        simpa using (h.const_mul 2).sqrt)
    linarith [sq_div_two_le_mixingEntropy (u k) (v k)]
  · exact squeeze_zero (fun _ ↦ mixingEntropy_nonneg _ _) (fun _ ↦ mixingEntropy_le _ _)
      (by simpa using h.mul_const (log 2))

end EnsembleSpace.Quantum
