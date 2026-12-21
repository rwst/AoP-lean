/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Frames
public import SchwartzEnsembles.QuantumVectorSpace.PhaseSpaceTranslations

/-!
# Translations in position and momentum act continuously on the ensembles

Proposition 16 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`), for the group of the translations in position and momentum
together with the phases. It acts on `L²(ℝⁿ)` by `(U(a, b, t) ψ)(x) = e^{i(t + ⟨x, b⟩)} ψ(x + a)`.

Let `V` satisfy the assumptions of Proposition 14 of `QM3-op1` (`IsPhaseSpaceInvariant`), for
instance `V = 𝓢(ℝⁿ)`. The adjoint action is `U(a, b, t)† X U(a, b, t) = X + λ I`, where `λ = -a_i`
for the position `X_i`, `λ = ħ b_i` for the momentum `P_i`, and `λ = 0` for the identity. It is
derived from the group law, for every such `V`: the observables are the derivatives of `U` at the
unit element, and `U(q) U(p) = U(p) U(p⁻¹ q p)`.

## Main definitions

* `Heisenberg.conjInv p`: the linear map `q ↦ p⁻¹ q p` on `ℝⁿ × ℝⁿ × ℝ`;
* `phaseSpaceCoeff ħ`: the coefficients of the adjoint action.

## Main results

* `IsPhaseSpaceInvariant.isFrameAction`: the assumptions of **Proposition 16** hold;
* `IsPhaseSpaceInvariant.continuous_act`: `(p, ρ) ↦ U(p) ρ U(p)†` is continuous for `τ_V`;
* `isFrameAction_schwartz`: the Schwartz space.
-/

open Complex Heisenberg MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace Heisenberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `q ↦ p⁻¹ q p` of the polarized Heisenberg group. It is linear:
`(u, w, s) ↦ (u, w, s + ⟪u, b⟫ - ⟪a, w⟫)` for `p = (a, b, t)`. -/
def conjInv (p : E × E × ℝ) : E × E × ℝ →L[ℝ] E × E × ℝ :=
  (ContinuousLinearMap.fst ℝ E (E × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)) +
        (innerSL ℝ p.2.1).comp (ContinuousLinearMap.fst ℝ E (E × ℝ)) -
          (innerSL ℝ p.1).comp
            ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))))

lemma conjInv_apply (p q : E × E × ℝ) :
    conjInv p q = (q.1, q.2.1, q.2.2 + ⟪p.2.1, q.1⟫_ℝ - ⟪p.1, q.2.1⟫_ℝ) := rfl

/-- `q p = p (p⁻¹ q p)`. -/
lemma mul_conjInv (p q : E × E × ℝ) : mul p (conjInv p q) = mul q p := by
  rw [conjInv_apply]
  ext
  · simp [mul, add_comm]
  · simp [mul, add_comm]
  · simp only [mul]
    rw [real_inner_comm q.1 p.2.1]
    ring

end Heisenberg

namespace QuantumEnsembles

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {j : V →ₗ[ℂ] L2 (Fin n)}
  {X : ObsN n → Module.End ℂ V} {ħ : ℝ}

/-- The shift `λ` in `U(p)† X_a U(p) = X_a + λ I`: `-a_i` for the position `X_i`, `ħ b_i` for the
momentum `P_i`, and `0` for the identity. -/
def phaseSpaceShift (ħ : ℝ) (a : ObsN n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ⟪p.2.1, (lieBasis ħ a).1⟫_ℝ - ⟪p.1, (lieBasis ħ a).2.1⟫_ℝ

lemma phaseSpaceShift_pos (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    phaseSpaceShift ħ (.pos i) p = -p.1 i := by
  simp [phaseSpaceShift, lieBasis, unitVec, EuclideanSpace.inner_single_right]

lemma phaseSpaceShift_mom (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    phaseSpaceShift ħ (.mom i) p = ħ * p.2.1 i := by
  simp [phaseSpaceShift, lieBasis, unitVec, inner_smul_right, EuclideanSpace.inner_single_right]

open scoped Classical in
/-- The coefficients `c_{ab}(p)` of the adjoint action `U(p)† X_a U(p) = ∑_b c_{ab}(p) X_b`. -/
def phaseSpaceCoeff (ħ : ℝ) (a b : ObsN n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) : ℂ :=
  (if b = a then 1 else 0) + if b = .one then (phaseSpaceShift ħ a p : ℂ) else 0

namespace IsPhaseSpaceInvariant

variable (hU : IsPhaseSpaceInvariant ħ j X)
include hU

/-- **The adjoint action**: `X_a U(p) v = U(p) (X_a + λ_a(p) I) v`. -/
lemma obs_schrodinger (a : ObsN n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) {v w : V}
    (hw : j w = schrodinger p (j v)) :
    j (X a w) = schrodinger p (j (X a v) + (phaseSpaceShift ħ a p : ℂ) • j (X .one v)) := by
  set D := fderiv ℝ (fun q => schrodinger q (j v)) 0
  have hD : HasFDerivAt (fun q => schrodinger q (j v)) D 0 :=
    ((hU.contDiff v).differentiable (by simp)).differentiableAt.hasFDerivAt
  -- `U(q) U(p) v = U(p) U(p⁻¹ q p) v`
  have h1 : (fun q => schrodinger q (j w)) =
      fun q => schrodinger p (schrodinger (conjInv p q) (j v)) := funext fun q => by
    rw [hw, schrodinger_schrodinger, schrodinger_schrodinger, mul_conjInv]
  let L : L2 (Fin n) →L[ℝ] L2 (Fin n) :=
    (schrodinger p).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hD' : HasFDerivAt (fun q => schrodinger q (j v)) D (conjInv p 0) := by rwa [map_zero]
  have h2 : HasFDerivAt (fun q => schrodinger q (j w)) (L.comp (D.comp (conjInv p))) 0 := by
    rw [h1]
    exact L.hasFDerivAt.comp 0 (hD'.comp 0 (conjInv p).hasFDerivAt)
  have h3 : conjInv p (lieBasis ħ a) = lieBasis ħ a + phaseSpaceShift ħ a p • lieBasis ħ .one := by
    rw [conjInv_apply, phaseSpaceShift]
    ext <;> simp [lieBasis]
    ring
  rw [hU.obs_eq a w, h2.fderiv, hU.obs_eq a v, hU.obs_eq .one v]
  change -I • schrodinger p (D (conjInv p (lieBasis ħ a))) = _
  rw [h3, map_add, map_smul, ← map_smul, smul_add, Complex.coe_smul,
    smul_comm (-I) (phaseSpaceShift ħ a p)]
  rfl

/-- **The assumptions of Proposition 16** hold for the translations in position and momentum
together with the phases. -/
theorem isFrameAction : IsFrameAction j X schrodinger (phaseSpaceCoeff ħ) where
  continuous_apply v := (hU.contDiff v).continuous
  exists_eq := hU.exists_eq
  continuous_coeff a b := by
    unfold phaseSpaceCoeff phaseSpaceShift
    refine continuous_const.add ?_
    split_ifs
    · fun_prop
    · exact continuous_const
  obs_apply a p v w hw := by
    classical
    rw [hU.obs_schrodinger a p hw, map_sum]
    congr 1
    simp only [phaseSpaceCoeff, add_smul, ite_smul, one_smul, zero_smul, map_add, map_smul,
      Finset.sum_add_distrib, apply_ite j, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Proposition 16** for the translations in position and momentum together with the phases: the
map `(p, ρ) ↦ U(p) ρ U(p)†` is continuous for `τ_V`. -/
theorem continuous_act (h : IsStateSpace j X) :
    Continuous fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ×
      Ensembles j X => hU.isFrameAction.act h q.1 q.2 :=
  hU.isFrameAction.continuous_act h

end IsPhaseSpaceInvariant

/-- **Proposition 16** applies to the Schwartz space `𝓢(ℝⁿ)`, `n ≥ 1`. -/
theorem isFrameAction_schwartz [NeZero n] (ħ : ℝ) :
    IsFrameAction (schwartzInclusion n) (obsN n ħ) schrodinger (phaseSpaceCoeff ħ) :=
  (isPhaseSpaceInvariant_schwartz ħ).isFrameAction

end QuantumEnsembles
