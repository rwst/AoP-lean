/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic
public import ForPhyslib.QuantumMechanics.VonNeumannEntropy
import ForPhyslib.QuantumMechanics.EntropyOfMixing

/-!
# The density operators of finite entropy

Let `E` be a complex Hilbert space of any dimension. The density operators on `E` (positive
operators of trace one) whose von Neumann entropy is finite form a convex space with the mixtures
`p ρ + (1 - p) τ`. This is the convex structure of the quantum standard case of the note on ensemble
space completeness (`book-problems/ES4/ES4.tex`, Section 7). Mixtures stay in the space because
`S(p ρ + (1 - p) τ) ≤ p S(ρ) + (1 - p) S(τ) + I(p)`.

The topology and the entropy are in `EnsembleSpace.Quantum.EntropicTopology`. The mixing distance
uses the convex structure only.

## Main definitions

* `EnsembleSpace.Quantum.DensityOperator E`: the density operators of finite entropy.

## Main results

* `EnsembleSpace.Quantum.val_mix`: mixing is the convex combination of operators.
-/

@[expose] public noncomputable section

open Convexity unitInterval QuantumMechanics

namespace EnsembleSpace.Quantum

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The density operators on `E` of finite von Neumann entropy. -/
def densityOperators : Set (E →L[ℂ] E) := {ρ | IsDensityOperator ρ ∧ vonNeumannEntropy ρ ≠ ⊤}

/-- The density operators on `E` of finite von Neumann entropy, as a type. It is not reducible to a
subtype of the bounded operators, whose norm topology is coarser. -/
def DensityOperator : Type _ := densityOperators E

lemma isConvexSet_densityOperators :
    letI := ConvexSpace.ofModule (R := ℝ) (M := E →L[ℂ] E)
    IsConvexSet ℝ (densityOperators E) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := E →L[ℂ] E)
  refine .of_convexCombPair_mem fun p q hp hq hpq ρ hρ τ hτ ↦ ?_
  obtain rfl : q = 1 - p := by linarith
  have hp1 : p ≤ 1 := by linarith
  rw [convexCombPair_eq_sum, ← Complex.coe_smul p ρ, ← Complex.coe_smul (1 - p) τ]
  exact ⟨hρ.1.smul_add_smul hτ.1 hp hp1,
    vonNeumannEntropy_smul_add_smul_ne_top hρ.1 hτ.1 hρ.2 hτ.2 hp hp1⟩

instance : ConvexSpace ℝ (DensityOperator E) :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := E →L[ℂ] E)
  ConvexSpace.subtype _ (isConvexSet_densityOperators E)

variable {E}

/-- Density operators that agree as operators are equal. -/
lemma DensityOperator.ext {ρ τ : DensityOperator E} (h : ρ.1 = τ.1) : ρ = τ := Subtype.ext h

lemma DensityOperator.isDensityOperator (ρ : DensityOperator E) : IsDensityOperator ρ.1 := ρ.2.1

lemma DensityOperator.vonNeumannEntropy_ne_top (ρ : DensityOperator E) :
    vonNeumannEntropy ρ.1 ≠ ⊤ := ρ.2.2

/-- Mixing density operators is their convex combination. -/
lemma val_mix (p : I) (ρ τ : DensityOperator E) :
    (mix p ρ τ).1 = (p : ℝ) • ρ.1 + (σ p : ℝ) • τ.1 := by
  let := ConvexSpace.ofModule (R := ℝ) (M := E →L[ℂ] E)
  rw [mix]
  erw [subtypeVal_convexCombPair _ (isConvexSet_densityOperators E)]
  rw [convexCombPair_eq_sum]

end EnsembleSpace.Quantum
