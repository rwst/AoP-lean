/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Pairing

/-!
# Diagonal elements of a trace-class operator in an orthonormal family

Let `K` be a trace-class operator and `(eᵢ)` an orthonormal family, not necessarily a basis. Then
the real parts of the diagonal elements `⟨eᵢ, K eᵢ⟩` sum to at most the trace norm:
`∑_{i ∈ F} re ⟨eᵢ, K eᵢ⟩ ≤ ‖K‖₁` for every finite `F`. The sum is the trace of `Q K`, with the
projector `Q = ∑_{i ∈ F} |eᵢ⟩⟨eᵢ|` of norm at most one.

## Main results

* `PhyslibAlpha.ProbabilisticTheory.TraceClass.trace_rankOne_mul`: `tr (|e⟩⟨e| K) = ⟨e, K e⟩`;
* `PhyslibAlpha.ProbabilisticTheory.TraceClass.norm_sum_rankOne_le`: `‖∑_{i ∈ F} |eᵢ⟩⟨eᵢ|‖ ≤ 1`;
* `PhyslibAlpha.ProbabilisticTheory.TraceClass.sum_re_inner_le_traceNorm`: the bound for finite
  sums;
* `PhyslibAlpha.ProbabilisticTheory.TraceClass.tsum_ofReal_re_inner_le`: the bound for the whole
  family, in
  `[0, ∞]`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal
open InnerProductSpace

namespace PhyslibAlpha.ProbabilisticTheory

namespace TraceClass

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `tr (|e⟩⟨e| K) = ⟨e, K e⟩`. -/
lemma trace_rankOne_mul (K : H →L[ℂ] H) (e : H) (h : IsTraceClass (rankOne ℂ e e * K)) :
    trace (rankOne ℂ e e * K) h = ⟪e, K e⟫_ℂ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [trace_eq_of_hilbertBasis h b, ← ContinuousLinearMap.adjoint_inner_left K e e,
    ← (b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint K e) e).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [mul_apply_eq_comp, rankOne_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, mul_comm]

omit [CompleteSpace H] in
/-- The projector onto finitely many orthonormal vectors has norm at most one. -/
lemma norm_sum_rankOne_le {e : κ → H} (he : Orthonormal ℂ e) (F : Finset κ) :
    ‖∑ i ∈ F, rankOne ℂ (e i) (e i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hQ : (∑ i ∈ F, rankOne ℂ (e i) (e i)) x = ∑ i ∈ F, ⟪e i, x⟫_ℂ • e i := by
    simp [rankOne_apply]
  rw [hQ, one_mul]
  have h1 : ‖∑ i ∈ F, ⟪e i, x⟫_ℂ • e i‖ ^ 2 = ∑ i ∈ F, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
    have := he.inner_sum (fun i => ⟪e i, x⟫_ℂ) (fun i => ⟪e i, x⟫_ℂ) F
    rw [inner_self_eq_norm_sq_to_K] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.conj_mul', Complex.re_sum] at h2
    exact_mod_cast h2
  have h3 := he.sum_inner_products_le x (s := F)
  rw [← h1] at h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- **The diagonal of a trace-class operator in an orthonormal family**:
`∑_{i ∈ F} re ⟨eᵢ, K eᵢ⟩ ≤ ‖K‖₁`. -/
theorem sum_re_inner_le_traceNorm {K : H →L[ℂ] H} (hK : IsTraceClass K) {e : κ → H}
    (he : Orthonormal ℂ e) (F : Finset κ) :
    ∑ i ∈ F, (⟪e i, K (e i)⟫_ℂ).re ≤ traceNorm K hK := by
  set T : TraceClass H := ofOperator K hK
  have key : ∑ i ∈ F, ⟪e i, K (e i)⟫_ℂ =
      tracePairing (∑ i ∈ F, rankOne ℂ (e i) (e i)) T := by
    rw [← tracePairingContinuousLinearMap_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tracePairingContinuousLinearMap_apply, tracePairing_apply]
    exact (trace_rankOne_mul K (e i) _).symm
  rw [← Complex.re_sum, key]
  refine (Complex.re_le_norm _).trans ?_
  calc ‖tracePairing (∑ i ∈ F, rankOne ℂ (e i) (e i)) T‖
      ≤ ‖tracePairing (∑ i ∈ F, rankOne ℂ (e i) (e i))‖ * ‖T‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖T‖ := by
        gcongr
        exact (norm_tracePairing_le _).trans (norm_sum_rankOne_le he F)
    _ = traceNorm K hK := one_mul _

/-- **The diagonal of a trace-class operator in an orthonormal family**, summed in `[0, ∞]`:
`∑ᵢ (re ⟨eᵢ, K eᵢ⟩)⁺ ≤ ‖K‖₁`. -/
theorem tsum_ofReal_re_inner_le {K : H →L[ℂ] H} (hK : IsTraceClass K) {e : κ → H}
    (he : Orthonormal ℂ e) :
    ∑' i, ENNReal.ofReal (⟪e i, K (e i)⟫_ℂ).re ≤ ENNReal.ofReal (traceNorm K hK) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  classical
  set F' := F.filter fun i => 0 ≤ (⟪e i, K (e i)⟫_ℂ).re
  have h1 : ∑ i ∈ F, ENNReal.ofReal (⟪e i, K (e i)⟫_ℂ).re =
      ∑ i ∈ F', ENNReal.ofReal (⟪e i, K (e i)⟫_ℂ).re := by
    rw [Finset.sum_filter_of_ne fun i _ hi => ?_]
    by_contra h0
    exact hi (ENNReal.ofReal_of_nonpos (le_of_not_ge h0))
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i hi => (Finset.mem_filter.1 hi).2]
  exact ENNReal.ofReal_le_ofReal (sum_re_inner_le_traceNorm hK he F')

end TraceClass

end PhyslibAlpha.ProbabilisticTheory
