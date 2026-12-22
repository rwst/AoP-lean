/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.GramSpectralSubspace
public import ForMathlib.LinearAlgebra.WeylPair
public import SchwartzEnsembles.QuantumVectorSpace.GibbsSum

/-!
# When the trace of `e^{-A†A}` is infinite

Lemma 1 and Theorem 2 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Let `A` be an operator on a quantum vector space `V`, and let `T_A`
be the positive self-adjoint operator `A* Ā`.

* **Lemma 1.** If `V` contains infinitely many orthonormal states on which `‖A v‖` is bounded, then
  `tr e^{-T_A} = ∞`.
* **Theorem 2.** Let `U` and `W` be unitary operators that map `V` onto `V`, commute with `A` on
  `V`, and satisfy `U W = c W U`, where `c` is not a root of unity. Then for every `L` there are
  either no states with `T_A ≤ L`, or infinitely many independent ones. So `tr e^{-T_A} = ∞`.

**The proof of Theorem 2.** `U` and `W` commute with `T_A`, so they act on the space of the states
with `T_A ≤ L`. If it had a finite dimension `d > 0`, the determinant of `U W = c W U` would give
`cᵈ = 1`.

The space of the states with `T_A ≤ L` is `LinearPMap.gramSpectralSubspace`, the range of the
spectral projection of `T_A` for `[0, L]`.

## Main definitions

* `IsSymmetryOf j A U`: the unitary `U` maps `V` onto `V` and commutes with `A` on `V`.

## Main results

* `gibbsSum_eq_top_of_orthonormal`: **Lemma 1**;
* `gramSpectralSubspace_eq_bot_or_not_finiteDimensional`: **Theorem 2**, the first part;
* `gibbsSum_eq_top_of_weyl`: **Theorem 2**, the trace.
-/

open Filter Topology QuantumMechanics
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j A A' : V →ₗ[ℂ] H} {β : ℝ}

/-- **Lemma 1.** If `V` contains infinitely many orthonormal states with `‖A v‖² ≤ L`, then
`tr e^{-β T_A} = ∞`. -/
theorem gibbsSum_eq_top_of_orthonormal {κ : Type*} [Infinite κ] (hβ : 0 ≤ β) {v : κ → V}
    (hv : Orthonormal ℂ fun i => j (v i)) {L : ℝ} (hL : ∀ i, ‖A (v i)‖ ^ 2 ≤ L) :
    gibbsSum j A β = ⊤ := by
  by_contra hZ
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal (Real.exp (-(β * L))))
    (by simpa using Real.exp_pos _) hZ
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq κ n
  have h1 := card_mul_exp_le_gibbsSum hβ s hv fun i _ => hL i
  rw [hs] at h1
  exact absurd hn (not_lt.2 h1)

/-- The unitary `U` maps `V` onto `V`, and it commutes with `A` on `V`. -/
structure IsSymmetryOf (j A : V →ₗ[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) : Prop where
  map (v : V) : ∃ w, j w = U (j v) ∧ A w = U (A v)
  map_symm (v : V) : ∃ w, j w = U.symm (j v) ∧ A w = U.symm (A v)

namespace IsSymmetryOf

variable {U : H ≃ₗᵢ[ℂ] H}

/-- It is enough that `U` and `U⁻¹` map `V` to `V`, and that `A` commutes with `U`. -/
lemma of_map (h : ∀ v, ∃ w, j w = U (j v)) (h' : ∀ v, ∃ w, j w = U.symm (j v))
    (hA : ∀ v w, j w = U (j v) → A w = U (A v)) : IsSymmetryOf j A U where
  map v := let ⟨w, hw⟩ := h v; ⟨w, hw, hA v w hw⟩
  map_symm v := by
    obtain ⟨w, hw⟩ := h' v
    refine ⟨w, hw, ?_⟩
    rw [hA w v (by rw [hw, U.apply_symm_apply]), U.symm_apply_apply]

protected lemma symm (h : IsSymmetryOf j A U) : IsSymmetryOf j A U.symm :=
  ⟨h.map_symm, by simpa using h.map⟩

/-- `U` commutes with the closure of `A`. -/
lemma isInvariantUnder (h : IsSymmetryOf j A U) (hj : DenseRange j)
    (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ) : (closureOp j A).IsInvariantUnder U := by
  intro x
  obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff hj hA).1 ⟨x.2, rfl⟩
  choose w hw hw' using h.map
  refine (closureOp_eq_iff hj hA).2 ⟨fun n => w (u n), ?_, ?_⟩
  · simp only [hw]
    exact (U.continuous.tendsto _).comp hu
  · simp only [hw']
    exact (U.continuous.tendsto _).comp hu'

end IsSymmetryOf

variable [CompleteSpace H] {U W : H ≃ₗᵢ[ℂ] H} {c : ℂ}

/-- **Theorem 2.** Let the unitary operators `U` and `W` map `V` onto `V` and commute with `A` on
`V`, and let `U W = c W U`, where `c` is not a root of unity. Then for every `L` there are either no
states with `T_A ≤ L`, or infinitely many independent ones. -/
theorem gramSpectralSubspace_eq_bot_or_not_finiteDimensional (hj : DenseRange j)
    (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ) (hU : IsSymmetryOf j A U) (hW : IsSymmetryOf j A W)
    (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1) (hUW : ∀ x, U (W x) = c • W (U x)) (L : ℝ) :
    (closureOp j A).gramSpectralSubspace L = ⊥ ∨
      ¬ FiniteDimensional ℂ ((closureOp j A).gramSpectralSubspace L) := by
  have hT := isClosed_closureOp hj hA
  exact Submodule.eq_bot_or_not_finiteDimensional_of_smul_commute
    (u := U.toLinearEquiv.toLinearMap) (w := W.toLinearEquiv.toLinearMap) U.injective W.injective
    hc hUW
    (fun _ => (hU.isInvariantUnder hj hA).map_mem_gramSpectralSubspace
      (hU.symm.isInvariantUnder hj hA) hT)
    (fun _ => (hW.isInvariantUnder hj hA).map_mem_gramSpectralSubspace
      (hW.symm.isInvariantUnder hj hA) hT)

/-- **Theorem 2, the trace.** Under the same assumptions `tr e^{-β T_A} = ∞`, if `V ≠ 0`. -/
theorem gibbsSum_eq_top_of_weyl [Nontrivial H] (hj : DenseRange j)
    (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ) (hU : IsSymmetryOf j A U) (hW : IsSymmetryOf j A W)
    (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1) (hUW : ∀ x, U (W x) = c • W (U x)) (hβ : 0 ≤ β) :
    gibbsSum j A β = ⊤ := by
  by_contra hZ
  have hT := isClosed_closureOp hj hA
  obtain ⟨w, b, ω, v, hb, hv, h, -⟩ := hT.exists_isGramEigenbasis (dense_domain_closureOp hj hA)
    one_pos (hT.isCompactOperator_regularization one_pos
      (exists_finiteDimensional_of_gibbsSum_ne_top hj hA hβ hZ))
  rw [gibbsSum_eq_partitionFn hj hA hβ hb] at hZ
  -- there is an eigenvalue `ωₖ`, and finitely many eigenvalues are at most `ωₖ`
  have : Nonempty w := by
    by_contra hw
    rw [not_nonempty_iff] at hw
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx ((b.hasSum_repr x).unique (by simp only [hasSum_empty]))
  obtain ⟨k⟩ := this
  rcases gramSpectralSubspace_eq_bot_or_not_finiteDimensional hj hA hU hW hc hUW (ω k) with h0 | h0
  · have hk : b k ∈ (closureOp j A).gramSpectralSubspace (ω k) :=
      (hT.mem_gramSpectralSubspace_iff hb.nonneg hv h).2 fun l hl =>
        b.orthonormal.2 fun hkl => hl.ne' (hkl ▸ rfl)
    rw [h0, Submodule.mem_bot] at hk
    exact b.orthonormal.ne_zero k hk
  · exact h0 (hT.finiteDimensional_gramSpectralSubspace hb.nonneg hv h (finite_setOf_le hβ hZ _))

end QuantumEnsembles
