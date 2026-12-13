/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.Quantum.EntropicTopology
public import EnsembleSpace.Quantum.MixingDistance
import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture

/-!
# Mixtures of orthonormal states

Let `ψ` be an orthonormal family of vectors of a Hilbert space `E`, with the index set `α`.
Selecting the pure state `|ψᵢ⟩⟨ψᵢ|` with the probability `aᵢ` turns a distribution `a` on `α` into
the density operator `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|`. This map from the discrete classical ensemble space with the
Shannon entropy to the quantum space preserves mixtures and the entropy. So it does not increase the
mixing distance. The probability of finding `ψᵢ` is `aᵢ`.

It is used to carry the example for Theorem 18 (c) of the note on ensemble space completeness
(`book-problems/ES4/ES4.tex`) over to the quantum space
(`EnsembleSpace.Quantum.EntropyDiscontinuity`).

## Main definitions

* `EnsembleSpace.Quantum.mixOrthonormal`: the density operator `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|`.

## Main results

* `EnsembleSpace.Quantum.mixOrthonormal_mix`: the map preserves mixtures;
* `EnsembleSpace.Quantum.vnEntropy_mixOrthonormal`: the von Neumann entropy of `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|` is
  the Shannon entropy of `a`;
* `EnsembleSpace.Quantum.mixingDistance_mixOrthonormal_le`: the map does not increase `D`;
* `EnsembleSpace.Quantum.prob_proj_mixOrthonormal`: `ψᵢ` is found with the probability `aᵢ`.
-/

@[expose] public noncomputable section

open Convexity QuantumMechanics QuantumMechanics.Wigner Real Set unitInterval
open EnsembleSpace.DiscreteClassical (Distribution weightedEntropy)
open scoped ENNReal InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The probability of finding the state `x` is `⟨x, ρ x⟩`. -/
lemma prob_proj {x : E} (hx : ‖x‖ = 1) (ρ : DensityOperator E) :
    prob (proj x) ρ = (⟪x, ρ.1 x⟫_ℂ).re :=
  re_trace_proj_mul ρ.isDensityOperator hx

variable {α : Type*} {ψ : α → E} (hψ : Orthonormal ℂ ψ)

lemma tsum_ofReal_negMulLog_eq (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    ∑' i, ENNReal.ofReal (negMulLog (a i)) = ENNReal.ofReal (weightedEntropy a) := by
  have h : ∀ i, ((1 : α → Ioc (0 : ℝ) 1) i : ℝ) * negMulLog (a i) = negMulLog (a i) :=
    fun i ↦ by simp
  have hs := a.summable
  simp only [h] at hs
  rw [weightedEntropy, tsum_congr h,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ negMulLog_nonneg (a.nonneg i) (a.le_one i)) hs]

include hψ in
lemma tsum_smul_proj_mem (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    ∑' i, (a i : ℂ) • proj (ψ i) ∈ densityOperators E :=
  ⟨isDensityOperator_tsum_smul_proj hψ a.nonneg a.hasSum, by
    rw [vonNeumannEntropy_tsum_smul_proj hψ a.nonneg a.hasSum, tsum_ofReal_negMulLog_eq]
    exact ENNReal.ofReal_ne_top⟩

/-- The density operator `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|`: the state `ψᵢ` is selected with the probability `aᵢ`. -/
def mixOrthonormal (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) : DensityOperator E :=
  ⟨∑' i, (a i : ℂ) • proj (ψ i), tsum_smul_proj_mem hψ a⟩

/-- The von Neumann entropy of `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|` is the Shannon entropy of `a`. -/
@[simp] lemma vnEntropy_mixOrthonormal (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    vnEntropy (mixOrthonormal hψ a) = weightedEntropy a := by
  rw [vnEntropy, mixOrthonormal, vonNeumannEntropy_tsum_smul_proj hψ a.nonneg a.hasSum,
    tsum_ofReal_negMulLog_eq, ENNReal.toReal_ofReal (DiscreteClassical.weightedEntropy_nonneg a)]

/-- Mixing the distributions mixes the density operators. -/
lemma mixOrthonormal_mix (p : I) (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    mixOrthonormal hψ (mix p a b) = mix p (mixOrthonormal hψ a) (mixOrthonormal hψ b) := by
  refine DensityOperator.ext ?_
  have ha := (summable_smul_proj hψ a.hasSum.summable).const_smul ((p : ℝ) : ℂ)
  have hb := (summable_smul_proj hψ b.hasSum.summable).const_smul ((1 - p : ℝ) : ℂ)
  rw [val_mix']
  simp only [mixOrthonormal]
  rw [← (summable_smul_proj hψ a.hasSum.summable).tsum_const_smul,
    ← (summable_smul_proj hψ b.hasSum.summable).tsum_const_smul, ← ha.tsum_add hb]
  refine tsum_congr fun i ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul, DiscreteClassical.mix_apply, coe_symm_eq]
  push_cast
  rfl

/-- The map does not increase the mixing distance. -/
lemma mixingDistance_mixOrthonormal_le (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) :
    mixingDistance (mixOrthonormal hψ a) (mixOrthonormal hψ b) ≤ mixingDistance a b :=
  mixingDistance_map_le (mixOrthonormal_mix hψ) a b

/-- In the state `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|` the vector `ψᵢ` is found with the probability `aᵢ`. -/
lemma prob_proj_mixOrthonormal (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) (i : α) :
    prob (proj (ψ i)) (mixOrthonormal hψ a) = a i := by
  rw [prob_proj (hψ.1 i), mixOrthonormal, tsum_smul_proj_apply_self hψ a.hasSum.summable,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hψ.1 i]
  simp

/-- The probabilities of one outcome differ by at most the mixing distance of the density
operators. -/
lemma sub_le_mixingDistance_mixOrthonormal (a b : Distribution (1 : α → Ioc (0 : ℝ) 1)) (i : α) :
    a i - b i ≤ mixingDistance (mixOrthonormal hψ a) (mixOrthonormal hψ b) := by
  rw [← prob_proj_mixOrthonormal hψ a i, ← prob_proj_mixOrthonormal hψ b i]
  exact (isGreatest_prob_sub _ _).2 ⟨_, isStarProjection_proj (hψ.1 i), rfl⟩

end EnsembleSpace.Quantum
