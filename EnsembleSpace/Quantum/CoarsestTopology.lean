/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Quantum.EntropicTopology
import EnsembleSpace.Quantum.BrietHarremoes

/-!
# The coarsest admissible topology of the quantum space

Theorem 18 (b) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case on a separable Hilbert space of any dimension: every topology on the density operators of
finite entropy that satisfies the axioms of ensemble, mixture and entropy, with the von Neumann
entropy, contains the topology `τ_S` of the metric `D + |ΔS|`.

The proof is the one of the note. The mixing entropy is continuous for every topology that satisfies
the axioms, so `ρ → τ` gives `MS(ρ, τ) → 0`, and then `D(ρ, τ) → 0` by the lower bound of
Proposition 17 (`EnsembleSpace.Quantum.sq_div_two_le_mixingEntropy`). The entropy converges by
axiom.

In infinite dimension `τ_S` is strictly finer than the topology of `D` alone
(`EnsembleSpace.Quantum.lt_mixingTopology`), so the trace distance does not define an admissible
topology.

## Main results

* `EnsembleSpace.Quantum.continuous_of_entropy_eq`: a map from any ensemble space into the density
  operators that respects mixtures and the entropy is continuous;
* `EnsembleSpace.Quantum.le_of_ensembleSpace`: Theorem 18 (b).
-/

@[expose] public noncomputable section

open Convexity Filter Topology unitInterval

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [Nontrivial E]

/-- A map from any ensemble space into the density operators that respects mixtures and the entropy
is continuous. -/
theorem continuous_of_entropy_eq {Y : Type*} [ConvexSpace ℝ Y] [TopologicalSpace Y]
    [EnsembleSpace Y] {f : Y → DensityOperator E}
    (hf : ∀ (p : I) (a b : Y), f (mix p a b) = mix p (f a) (f b))
    (hS : ∀ a, vnEntropy (f a) = entropy a) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff.2 ⟨?_, ?_⟩
  · rw [← tendsto_mixingEntropy_iff]
    refine (tendsto_mixingEntropy tendsto_id).congr fun b ↦ ?_
    simp only [mixingEntropy, entropy_eq_vnEntropy, ← hf, hS, id]
  · simp only [hS]
    exact continuous_entropy.tendsto a

/-- **Theorem 18 (b)**, quantum case: every topology on the density operators of finite entropy that
satisfies the axioms with the von Neumann entropy contains `τ_S`. -/
theorem le_of_ensembleSpace (t : TopologicalSpace (DensityOperator E))
    (A : @EnsembleSpace (DensityOperator E) _ t) (hA : ∀ ρ, A.entropy ρ = vnEntropy ρ) :
    t ≤ instTopologicalSpaceDensityOperator := by
  rw [← continuous_id_iff_le]
  exact @continuous_of_entropy_eq E _ _ _ _ _ (DensityOperator E) _ t A id (fun _ _ _ ↦ rfl)
    fun ρ ↦ (hA ρ).symm

end EnsembleSpace.Quantum
