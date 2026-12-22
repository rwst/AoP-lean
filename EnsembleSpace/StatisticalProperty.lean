/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingEntropy

/-!
# Statistical properties and the equation of state

From the sections *Statistical quantities* and *Macrostates and thermodynamics* of the chapter
*Ensemble spaces* of *Assumptions of Physics*. A *statistical property* is a continuous map to a
convex topological space that respects mixing; a *statistical quantity* is a real-valued one. A
*coarse graining* over a property `F` selects for every value `x` an ensemble `ψ(x)` of the largest
entropy among those with `F = x`. The *equation of state* `x ↦ S(ψ(x))` is strictly concave.

## Main definitions

* `EnsembleSpace.IsStatisticalProperty F`, `EnsembleSpace.IsStatisticalQuantity F`;
* `EnsembleSpace.IsCoarseGraining F ψ`, `EnsembleSpace.equationOfState ψ`.

## Main results

* `EnsembleSpace.isStatisticalProperty_pi_iff`: a family of statistical quantities is one
  statistical property with values in `ℝ^ι` (stated for properties with any values);
* `EnsembleSpace.IsCoarseGraining.equationOfState_mix_ge`,
  `EnsembleSpace.IsCoarseGraining.equationOfState_mix_eq_iff`: strict concavity.

## Implementation notes

The concavity of the equation of state does not use the continuity of `F`, so
`EnsembleSpace.IsCoarseGraining` assumes only that `F` respects mixing where this is needed. As in
the book, `ψ` is defined on all of the value space `Q`; if `F` is not surjective, `Q` is the range
of `F`, a convex set.
-/

@[expose] public noncomputable section

open Convexity unitInterval

namespace EnsembleSpace

section Property

variable {X Q : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [ConvexSpace ℝ Q]
  [TopologicalSpace Q]

/-- A statistical property: a continuous map that respects mixing. For `Q = ℝ` it is a statistical
quantity. -/
structure IsStatisticalProperty (F : X → Q) : Prop where
  continuous : Continuous F
  map_mix (p : I) (a b : X) : F (mix p a b) = mix p (F a) (F b)

/-- A statistical quantity: a real-valued statistical property. The mixture of two real numbers is
their weighted average. -/
structure IsStatisticalQuantity (F : X → ℝ) : Prop where
  continuous : Continuous F
  map_mix (p : I) (a b : X) : F (mix p a b) = p * F a + σ p * F b

/-- A statistical quantity is a statistical property with values in the real line. -/
lemma isStatisticalQuantity_iff_isStatisticalProperty {F : X → ℝ} :
    letI := ConvexSpace.ofModule (R := ℝ) (M := ℝ)
    IsStatisticalQuantity F ↔ IsStatisticalProperty F := by
  let := ConvexSpace.ofModule (R := ℝ) (M := ℝ)
  have h (p : I) (x y : ℝ) : mix p x y = p * x + σ p * y := by
    rw [mix, convexCombPair_eq_sum]
    rfl
  exact ⟨fun hF ↦ ⟨hF.1, fun p a b ↦ (hF.2 p a b).trans (h p _ _).symm⟩,
    fun hF ↦ ⟨hF.1, fun p a b ↦ (hF.2 p a b).trans (h p _ _)⟩⟩

end Property

/-- Mixing in a product of convex spaces is mixing in each factor. -/
lemma mix_apply {ι : Type*} {Q : ι → Type*} [∀ i, ConvexSpace ℝ (Q i)] (p : I) (f g : ∀ i, Q i)
    (i : ι) : mix p f g i = mix p (f i) (g i) :=
  Pi.convexCombPair_apply _ _ _ _ _ f g i

/-- **A family of statistical properties is one statistical property** with values in the product.
For statistical quantities the product is `ℝ^ι`. -/
theorem isStatisticalProperty_pi_iff {X ι : Type*} {Q : ι → Type*} [ConvexSpace ℝ X]
    [TopologicalSpace X] [∀ i, ConvexSpace ℝ (Q i)] [∀ i, TopologicalSpace (Q i)]
    {F : ∀ i, X → Q i} :
    IsStatisticalProperty (fun e i ↦ F i e) ↔ ∀ i, IsStatisticalProperty (F i) := by
  refine ⟨fun h i ↦ ⟨(continuous_apply i).comp h.continuous, fun p a b ↦ ?_⟩,
    fun h ↦ ⟨continuous_pi fun i ↦ (h i).continuous, fun p a b ↦ funext fun i ↦ ?_⟩⟩
  · exact (congrFun (h.map_mix p a b) i).trans (mix_apply p _ _ i)
  · exact ((h i).map_mix p a b).trans
      (mix_apply p (fun i ↦ F i a) (fun i ↦ F i b) i).symm

section CoarseGraining

variable {X Q : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {F : X → Q}
  {ψ : Q → X}

/-- A coarse graining over `F`: `ψ(x)` has the largest entropy among the ensembles with `F = x`. -/
structure IsCoarseGraining (F : X → Q) (ψ : Q → X) : Prop where
  map_eq (x : Q) : F (ψ x) = x
  entropy_le (e : X) : entropy e ≤ entropy (ψ (F e))

/-- The equation of state: the entropy as a function of the value of the property. -/
def equationOfState (ψ : Q → X) (x : Q) : ℝ := entropy (ψ x)

lemma IsCoarseGraining.injective (h : IsCoarseGraining F ψ) : Function.Injective ψ :=
  Function.LeftInverse.injective h.map_eq

variable [ConvexSpace ℝ Q]

/-- The entropy of `p ψ(x) + p̄ ψ(y)` is at most the value of the equation of state at
`p x + p̄ y`. -/
lemma IsCoarseGraining.entropy_mix_le_equationOfState (h : IsCoarseGraining F ψ)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = mix p (F a) (F b)) (p : I) (x y : Q) :
    entropy (mix p (ψ x) (ψ y)) ≤ equationOfState ψ (mix p x y) := by
  simpa [hF, h.map_eq, equationOfState] using h.entropy_le (mix p (ψ x) (ψ y))

/-- **The equation of state is concave.** -/
theorem IsCoarseGraining.equationOfState_mix_ge (h : IsCoarseGraining F ψ)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = mix p (F a) (F b)) (p : I) (x y : Q) :
    p * equationOfState ψ x + σ p * equationOfState ψ y ≤ equationOfState ψ (mix p x y) :=
  (entropy_mix_ge p (ψ x) (ψ y)).trans (h.entropy_mix_le_equationOfState hF p x y)

/-- **The equation of state is strictly concave**: equality holds if and only if `x = y` or
`p ∈ {0, 1}`. -/
theorem IsCoarseGraining.equationOfState_mix_eq_iff (h : IsCoarseGraining F ψ)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = mix p (F a) (F b)) (p : I) (x y : Q) :
    equationOfState ψ (mix p x y) = p * equationOfState ψ x + σ p * equationOfState ψ y ↔
      x = y ∨ p = 0 ∨ p = 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · refine (eq_of_entropy_mix_eq p (ψ x) (ψ y) (le_antisymm ?_ (entropy_mix_ge p _ _))).imp_left
      fun hxy ↦ h.injective hxy
    exact (h.entropy_mix_le_equationOfState hF p x y).trans_eq heq
  · rintro (rfl | rfl | rfl)
    · rw [mix_self, ← add_mul, coe_add_coe_symm, one_mul]
    · simp
    · simp

end CoarseGraining

end EnsembleSpace
