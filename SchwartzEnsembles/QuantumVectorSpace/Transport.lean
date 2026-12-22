/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction

/-!
# Unitary equivalence of quantum vector spaces

Let `V` and `V'` be quantum vector spaces with the inclusions `j` and `j'` in their Hilbert spaces,
`T` a bounded operator between the Hilbert spaces, and `S : V' → V` a linear map with
`j (S v) = T (j' v)`. This file shows that `S` is continuous. So two quantum vector spaces that are
related by a unitary operator are the same, with the same topology, and transformations and unitary
groups can be transported from one to the other.

## Main definitions

* `conjGroup T U`: the unitary group `t ↦ T† U(t) T`.

## Main results

* `IsStateSpace.exists_norm_le_of_intertwine`: for every `A ∈ 𝒜` there is `C ∈ 𝒜'` with
  `‖A S v‖ ≤ ‖C v‖`. The proof uses that `V'` is barrelled, not the closed graph theorem;
* `IsControlledAction.transport`: the transport of transformations;
* `IsGeneratedOn.transport`: the transport of a unitary group and of its generator.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u v

variable {V V' : Type*} {H : Type u} {H' : Type v} {ι ι' : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup V'] [Module ℂ V']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {j : V →ₗ[ℂ] H} {j' : V' →ₗ[ℂ] H'}
  {X : ι → Module.End ℂ V} {X' : ι' → Module.End ℂ V'}

/-- **A linear map `S : V' → V` that is given by a bounded operator `T` of the Hilbert spaces is
continuous**: for every `A ∈ 𝒜` there is `C ∈ 𝒜'` with `‖A S v‖ ≤ ‖C v‖`. -/
theorem IsStateSpace.exists_norm_le_of_intertwine (h : IsStateSpace j X)
    (h' : IsStateSpace j' X') (T : H' →L[ℂ] H) {S : V' →ₗ[ℂ] V} (hS : ∀ v, j (S v) = T (j' v))
    {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C ∈ algebra X', ∀ v, ‖j (A (S v))‖ ≤ ‖j' (C v)‖ := by
  obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
  let := topology (core j') X'
  have hp := QuantumVectorSpaces.withSeminorms (core j') X'
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  have := h'.barrelledSpace
  have hj : Continuous j' := by
    have h1 := continuous_induced_dom (f := evalAlgebra j' X') (t := inferInstance)
    rw [← topology_core_eq] at h1
    exact (continuous_apply (1 : algebra X')).comp h1
  let B : V' →ₗ[ℂ] H := j ∘ₗ A ∘ₗ S
  have hB : ∀ v w, ⟪B v, j w⟫_ℂ = ⟪T (j' v), j (A' w)⟫_ℂ := fun v w => by
    rw [← hS]
    exact hadj _ _
  -- `v ↦ ‖A S v‖` is a supremum of continuous functions
  have hcl : LowerSemicontinuous ((normSeminorm ℂ H).comp B) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have h1 : ((normSeminorm ℂ H).comp B) ⁻¹' Set.Iic c =
        {v | 0 ≤ c} ∩ ⋂ w : V, {v | ‖⟪T (j' v), j (A' w)⟫_ℂ‖ ≤ c * ‖j w‖} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Iic, Seminorm.comp_apply, coe_normSeminorm,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← hB]
      constructor
      · refine fun h2 => ⟨(norm_nonneg _).trans h2, fun w => ?_⟩
        exact (norm_inner_le_norm _ _).trans (by gcongr)
      · rintro ⟨hc, h2⟩
        have h3 : ∀ x : H, ‖⟪B v, x⟫_ℂ‖ ≤ c * ‖x‖ := fun x =>
          h.denseRange.induction_on (p := fun x => ‖⟪B v, x⟫_ℂ‖ ≤ c * ‖x‖) x
            (isClosed_le (by fun_prop) (by fun_prop)) h2
        have h4 := h3 (B v)
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h4
        rcases (norm_nonneg (B v)).eq_or_lt with h0 | h0
        · rwa [← h0]
        · nlinarith
    rw [h1]
    refine isClosed_const.inter (isClosed_iInter fun w => isClosed_le ?_ continuous_const)
    exact ((T.continuous.comp hj).inner continuous_const).norm
  have hc := Seminorm.continuous_of_lowerSemicontinuous (𝕜 := ℂ) _ hcl
  exact h'.exists_norm_bound _ hc

section Transport

variable {G : Type*} [TopologicalSpace G] (T : H' ≃ₗᵢ[ℂ] H) {S : V' ≃ₗ[ℂ] V}

/-- **The transport of transformations** with a unitary operator `T` that maps `V'` to `V`. -/
theorem IsControlledAction.transport {U : G → H ≃ₗᵢ[ℂ] H} (hU : IsControlledAction j X U)
    (h : IsStateSpace j X) (h' : IsStateSpace j' X') (hS : ∀ v, j (S v) = T (j' v)) :
    IsControlledAction j' X' fun g => (T.trans (U g)).trans T.symm where
  continuous_apply v := by
    refine T.symm.continuous.comp ((hU.continuous_apply (S v)).congr fun g => ?_)
    rw [hS]
    rfl
  exists_eq g v := by
    obtain ⟨w, hw⟩ := hU.exists_eq g (S v)
    refine ⟨S.symm w, T.injective ?_⟩
    rw [← hS, S.apply_symm_apply, hw, hS]
    exact (T.apply_symm_apply _).symm
  exists_norm_le A hA g₀ := by
    have hS' : ∀ v, j' (S.symm v) = T.symm (j v) := fun v => T.injective (by
      rw [← hS, S.apply_symm_apply, T.apply_symm_apply])
    obtain ⟨B, hB, hAB⟩ := h'.exists_norm_le_of_intertwine h
      (T.symm.toContinuousLinearEquiv : H →L[ℂ] H') (S := S.symm.toLinearMap) hS' hA
    obtain ⟨C, hC, M, hM, hle⟩ := hU.exists_norm_le B hB g₀
    obtain ⟨D, hD, hCD⟩ := h.exists_norm_le_of_intertwine h'
      (T.toContinuousLinearEquiv : H' →L[ℂ] H) (S := S.toLinearMap) hS hC
    refine ⟨D, hD, M, hM, hle.mono fun g hg v w hw => ?_⟩
    have h1 : j (S w) = U g (j (S v)) := by
      rw [hS, hw, hS]
      exact T.apply_symm_apply _
    have h2 := hAB (S w)
    simp only [LinearEquiv.coe_toLinearMap, S.symm_apply_apply] at h2
    exact h2.trans ((hg _ _ h1).trans (mul_le_mul_of_nonneg_left (hCD v) hM))

variable [CompleteSpace H] [CompleteSpace H'] {ħ : ℝ} {A : Module.End ℂ V}

/-- The unitary group `t ↦ T† U(t) T`. -/
def conjGroup (T : H' ≃ₗᵢ[ℂ] H) (U : StronglyContinuousUnitaryGroup H) :
    StronglyContinuousUnitaryGroup H' where
  toFun t := ((T.trans (groupEquiv U t)).trans T.symm).toContinuousLinearEquiv
  mem_unitary t := (Unitary.linearIsometryEquiv.symm ((T.trans (groupEquiv U t)).trans T.symm)).2
  map_zero := ContinuousLinearMap.ext fun x => by
    change T.symm (U 0 (T x)) = x
    rw [U.map_zero, one_apply_eq_self, T.symm_apply_apply]
  map_add s t := ContinuousLinearMap.ext fun x => by
    change T.symm (U (s + t) (T x)) = T.symm (U s (T (T.symm (U t (T x)))))
    rw [U.map_add, T.apply_symm_apply]
    rfl
  continuous_apply x := T.symm.continuous.comp (U.continuous_apply (T x))

lemma conjGroup_apply (U : StronglyContinuousUnitaryGroup H) (t : ℝ) (x : H') :
    conjGroup T U t x = T.symm (U t (T x)) := rfl

lemma groupEquiv_conjGroup (U : StronglyContinuousUnitaryGroup H) :
    groupEquiv (conjGroup T U) = fun t => (T.trans (groupEquiv U t)).trans T.symm :=
  funext fun _ => LinearIsometryEquiv.ext fun _ => rfl

/-- **The transport of a unitary group and of its generator.** -/
theorem IsGeneratedOn.transport {U : StronglyContinuousUnitaryGroup H}
    (hU : IsGeneratedOn ħ j A U) (hS : ∀ v, j (S v) = T (j' v)) :
    IsGeneratedOn ħ j' (S.symm.toLinearMap ∘ₗ A ∘ₗ S.toLinearMap) (conjGroup T U) where
  exists_eq t v := by
    obtain ⟨w, hw⟩ := hU.exists_eq t (S v)
    refine ⟨S.symm w, T.injective ?_⟩
    rw [← hS, S.apply_symm_apply, hw, hS, conjGroup_apply, T.apply_symm_apply]
  hasDerivAt_zero v := by
    have h1 := ((T.symm.toContinuousLinearEquiv : H →L[ℂ] H').restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) (hU.hasDerivAt_zero (S v))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · change T.symm ((Complex.I * ħ)⁻¹ • j (A (S v))) = (Complex.I * ħ)⁻¹ • j' (S.symm (A (S v)))
      rw [map_smul]
      congr 1
      exact T.injective (by rw [T.apply_symm_apply, ← hS, S.apply_symm_apply])
    · change T.symm (U t (T (j' v))) = T.symm (U t (j (S v)))
      rw [hS]

end Transport

end QuantumEnsembles
