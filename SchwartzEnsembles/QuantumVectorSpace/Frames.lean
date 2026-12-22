/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction

/-!
# Changes of frame act continuously on the ensembles

Proposition 16 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`), for every quantum vector space `V`.

Let the defining observables span the generators of a unitary representation `U` of a connected Lie
group `G`, and let `U(g) V ⊆ V`. The proof uses only the following consequence, and this is the
assumption `IsFrameAction` here:

* `g ↦ U(g) ψ` is continuous for every `ψ ∈ V`,
* `U(g) V ⊆ V`,
* `U(g)† X_a U(g) = ∑_b c_{ab}(g) X_b` on `V`, with continuous functions `c_{ab}`. For the
  generators of a Lie group this is the adjoint action.

`G` can be any topological space. The file `PhaseSpaceFrames` proves the assumption for the
translations in position and momentum together with the phases.

**Proposition 16.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for
`τ_V`. It respects mixing and leaves the entropy unchanged. So it is also continuous on `D_S(V)` for
`τ_VS`.

**The proof.** By induction on `A ∈ 𝒜`, `U(g)† A U(g)` is a polynomial of the `X_a` with
coefficients that are continuous in `g`. So `‖A U(g) v‖ ≤ f(g) ‖C v‖` with a continuous `f` and some
`C ∈ 𝒜`, and `M_A(U(g) ρ U(g)†) ≤ f(g)² M_C(ρ)`. This is a special case of the transformations in
the file `ControlledAction`, where the rest of the proof is: the means are bounded along a
convergent family, and `U(g) ρ U(g)†` converges in trace norm, because `U` is strongly continuous.

## Main definitions

* `IsFrameAction j X U c`: the assumptions on `U`;
* `IsFrameAction.act`, `IsFrameAction.actFinite`: the map `ρ ↦ U(g) ρ U(g)†` on `D(V)` and `D_S(V)`.

## Main results

* `IsFrameAction.isControlledAction`: a change of frame satisfies the assumptions of
  `ControlledAction`;
* `IsFrameAction.meanSq_conj_le`: the bound of `M_A(U(g) ρ U(g)†)`;
* `IsFrameAction.continuous_act`, `IsFrameAction.act_mix`, `IsFrameAction.entropy_act`,
  `IsFrameAction.continuous_actFinite`: **Proposition 16**.
-/

open Convexity unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace
open scoped ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} [TopologicalSpace G]

/-- **The assumptions of Proposition 16.** The unitaries `U(g)` depend strongly continuously on `g`,
map `V` to itself, and `U(g)† X_a U(g) = ∑_b c_{ab}(g) X_b` on `V` with continuous coefficients. -/
structure IsFrameAction [Fintype ι] (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (U : G → H ≃ₗᵢ[ℂ] H)
    (c : ι → ι → G → ℂ) : Prop where
  continuous_apply (v : V) : Continuous fun g => U g (j v)
  exists_eq (g : G) (v : V) : ∃ w, j w = U g (j v)
  continuous_coeff (a b : ι) : Continuous (c a b)
  obs_apply (a : ι) (g : G) (v w : V) : j w = U g (j v) →
    j (X a w) = U g (j (∑ b, c a b g • X b v))

namespace IsFrameAction

variable [Fintype ι] {U : G → H ≃ₗᵢ[ℂ] H} {c : ι → ι → G → ℂ} (hU : IsFrameAction j X U c)
  [CompleteSpace H] (h : IsStateSpace j X)
include hU h

/-- `X_a U(g) = U(g) ∑_b c_{ab}(g) X_b`, and `∑_b c_{ab}(g) X_b` is a controlled family. -/
lemma exists_isControlled (a : ι) : ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
    ∀ g v w, j w = U g (j v) → j (X a w) = U g (j (F g v)) := by
  refine ⟨fun g => ∑ b, c a b g • X b, isControlled_sum h _ fun b =>
    isControlled_smul (Algebra.subset_adjoin ⟨b, rfl⟩) (hU.continuous_coeff a b),
    fun g v w hw => ?_⟩
  rw [hU.obs_apply a g v w hw, LinearMap.sum_apply]
  rfl

/-- For every `A ∈ 𝒜` there are `C ∈ 𝒜` and a continuous `f` with `‖A U(g) v‖ ≤ f(g) ‖C v‖`. -/
lemma exists_norm_le {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧
      ∀ g v w, j w = U g (j v) → ‖j (A w)‖ ≤ f g * ‖j (C v)‖ :=
  IsControlledAction.exists_continuous_bound h (hU.exists_isControlled h) hA

/-- **A change of frame is continuous on `V`, locally uniformly.** -/
theorem isControlledAction : IsControlledAction j X U :=
  .of_exists_eq h hU.continuous_apply hU.exists_eq (hU.exists_isControlled h)

/-- **The means in another frame**: `M_A(U(g) ρ U(g)†) ≤ f(g)² M_C(ρ)`, with a continuous function
`f` and `C ∈ 𝒜` that depend only on `A`. -/
theorem meanSq_conj_le {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧ ∀ g ρ, IsEnsemble j X ρ →
      meanSq j (j ∘ₗ A) ((U g).conjStarAlgEquiv ρ) ≤
        ENNReal.ofReal (f g ^ 2) * meanSq j (j ∘ₗ C) ρ := by
  obtain ⟨C, hC, f, hf, hf0, hle⟩ := hU.exists_norm_le h hA
  exact ⟨C, hC, f, hf, hf0, fun g ρ hρ =>
    h.meanSq_conj_le (hU.exists_eq g) hA hC (hf0 g) (hle g) hρ⟩

/-- `U(g) ρ U(g)†` is an ensemble over `V`. -/
theorem isEnsemble_conj (g : G) {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) :
    IsEnsemble j X ((U g).conjStarAlgEquiv ρ) := (hU.isControlledAction h).isEnsemble_conj h g hρ

/-- **The change of frame** `ρ ↦ U(g) ρ U(g)†` on `D(V)`. -/
def act (g : G) (ρ : Ensembles j X) : Ensembles j X := (hU.isControlledAction h).act h g ρ

/-- **The change of frame** on `D_S(V)`. -/
def actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) : h.FiniteEntropyEnsembles :=
  (hU.isControlledAction h).actFinite h g ρ

/-! ### Proposition 16 -/

/-- **Proposition 16.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for
`τ_V`. -/
theorem continuous_act : Continuous fun q : G × Ensembles j X => hU.act h q.1 q.2 :=
  (hU.isControlledAction h).continuous_act h

/-- **Proposition 16.** A change of frame respects mixing. -/
theorem act_mix (g : G) (p : I) (ρ τ : Ensembles j X) :
    letI := h.convexSpaceEnsembles
    hU.act h g (mix p ρ τ) = mix p (hU.act h g ρ) (hU.act h g τ) :=
  (hU.isControlledAction h).act_mix h g p ρ τ

/-- **Proposition 16.** A change of frame leaves the entropy unchanged. -/
theorem entropy_act (g : G) (ρ : Ensembles j X) :
    vonNeumannEntropy (hU.act h g ρ).1 = vonNeumannEntropy ρ.1 :=
  (hU.isControlledAction h).entropy_act h g ρ

/-- **Proposition 16**, for the ensemble space `D_S(V)`: the change of frame is continuous for
`τ_VS`. -/
theorem continuous_actFinite :
    Continuous fun q : G × h.FiniteEntropyEnsembles => hU.actFinite h q.1 q.2 :=
  (hU.isControlledAction h).continuous_actFinite h

/-- A change of frame of `D_S(V)` respects mixing. -/
theorem actFinite_mix (g : G) (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    hU.actFinite h g (mix p ρ τ) = mix p (hU.actFinite h g ρ) (hU.actFinite h g τ) :=
  (hU.isControlledAction h).actFinite_mix h g p ρ τ

end IsFrameAction

end QuantumEnsembles
