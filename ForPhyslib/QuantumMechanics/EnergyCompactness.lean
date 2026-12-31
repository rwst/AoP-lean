/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.EntropyContinuity
public import ForPhyslib.QuantumMechanics.NoncommutativeScheffe

/-!
# Density operators of bounded energy form a compact set

## i. Overview

Let `H = ∑ₖ ωₖ |bₖ⟩⟨bₖ|` be a Hamiltonian with finitely many eigenvalues `ωₖ ≤ L` for every `L`. The
density operators with energy `tr ρH ≤ c` form a compact set in the trace norm. So every sequence
of density operators of bounded energy has a convergent subsequence, and the limit is a density
operator.

The proof cuts off at the energy `L`. Let `Q` be the projector on the eigenvectors with `ωₖ ≤ L`. It
has finite rank, and `tr (1 - Q)ρ ≤ c/L`. By the gentle measurement bound, `‖ρ - QρQ‖₁` is small for
large `L`, for all `ρ` together. The operators `QρQ` are in a bounded set of finite dimension.

## ii. Key results

- `QuantumMechanics.totallyBounded_setOf_energy_le`: the set is totally bounded.
- `QuantumMechanics.isClosed_setOf_isDensityOperator`: the density operators are closed in the trace
  class.
- `QuantumMechanics.exists_subseq_tendsto_of_energy_le`: convergent subsequences.
-/

open Filter InnerProductSpace PhyslibAlpha.ProbabilisticTheory TraceClass Topology
open ContinuousLinearMap (posTrace posTrace_eq_tsum re_inner_apply_nonneg)
open scoped InnerProductSpace ENNReal

public section

namespace QuantumMechanics

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {b : HilbertBasis κ ℂ E} {ω : κ → ℝ}

/-- **The tail of a density operator of bounded energy**: `1 - tr(Qρ) ≤ c/L`, if `Q` projects on
eigenvectors that include all those with `ωₖ ≤ L`. -/
lemma one_sub_finiteTrace_le {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) {F : Finset κ} {L c : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c) (hF : ∀ k, ω k ≤ L → k ∈ F)
    (hE : energy b ω ρ ≤ ENNReal.ofReal c) : 1 - finiteTrace b F ρ ≤ c / L := by
  classical
  set a : κ → ℝ := fun k => (⟪b k, ρ (b k)⟫_ℂ).re
  have ha : ∀ k, 0 ≤ a k := fun k => re_inner_apply_nonneg hρ.nonneg _
  have h1 : ∑' k, ENNReal.ofReal (a k) = 1 := by
    rw [← hρ.posTrace_eq_one, posTrace_eq_tsum hρ.nonneg b]
  have hs : Summable a := (summable_iff_tsum_ofReal_ne_top ha).2 (by rw [h1]; simp)
  have h2 : ∑' k, a k = 1 := by
    rwa [← ENNReal.ofReal_tsum_of_nonneg ha hs, ENNReal.ofReal_eq_one] at h1
  have h3 : ENNReal.ofReal L * ∑' k, ENNReal.ofReal (if k ∈ F then 0 else a k) ≤
      ENNReal.ofReal c := by
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun k => ?_).trans hE
    split_ifs with hk
    · simp
    · have : L ≤ ω k := le_of_not_ge fun h => hk (hF k h)
      gcongr
  have hs' : Summable fun k => if k ∈ F then 0 else a k :=
    hs.of_nonneg_of_le (fun k => by split_ifs <;> simp [ha]) fun k => by split_ifs <;> simp [ha]
  have h4 : ∑' k, (if k ∈ F then 0 else a k) = 1 - finiteTrace b F ρ := by
    have h5 : ∀ k, (if k ∈ F then 0 else a k) = a k - if k ∈ F then a k else 0 := fun k => by
      split_ifs <;> simp
    have h6 : HasSum (fun k => if k ∈ F then a k else 0) (∑ k ∈ F, a k) := by
      simpa using hasSum_sum_of_ne_finset_zero (s := F) (f := fun k => if k ∈ F then a k else 0)
        (by intro k hk; simp [hk])
    rw [tsum_congr h5, hs.tsum_sub h6.summable, h2, h6.tsum_eq]
    rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by split_ifs <;> simp [ha]) hs', h4,
    ← ENNReal.ofReal_mul hL.le, ENNReal.ofReal_le_ofReal_iff hc] at h3
  rwa [le_div_iff₀ hL, mul_comm]

/-- **Density operators of bounded energy form a totally bounded set** in the trace norm, if there
are finitely many eigenvalues `ωₖ ≤ L` for every `L`. -/
theorem totallyBounded_setOf_energy_le (hω : ∀ L : ℝ, {k | ω k ≤ L}.Finite) {c : ℝ} (hc : 0 ≤ c) :
    TotallyBounded {T : TraceClass E | IsDensityOperator T.1 ∧
      energy b ω T.1 ≤ ENNReal.ofReal c} := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  set L := (c + 1) / η ^ 2
  have hL : 0 < L := by positivity
  set F := (hω L).toFinset
  -- the operators `Q T Q` are in a bounded set of finite dimension
  let Φ : (F → F → ℂ) → TraceClass E := fun m =>
    ∑ i, ∑ k, m i k • ofOperator (rankOne ℂ (b i) (b k)) (TraceClass.isTraceClass_rankOne _ _)
  have hΦ : Continuous Φ := by fun_prop
  have hΦt : TotallyBounded (Φ '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hΦ).totallyBounded
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hΦt (ε / 2) (by positivity)
  refine ⟨t, ht, fun T ⟨hT, hE⟩ => ?_⟩
  set m : F → F → ℂ := fun i k => ⟪b i, T.1 (b k)⟫_ℂ
  have hm : m ∈ Metric.closedBall (0 : F → F → ℂ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1, one_mul]
    simpa [b.orthonormal.1] using T.1.le_of_opNorm_le hT.norm_le_one (b k)
  have hΦm : (Φ m).1 = finiteProj b F * T.1 * finiteProj b F := by
    rw [finiteProj_mul_mul_finiteProj, ← toOperator_apply]
    simp only [Φ, map_sum, map_smul, toOperator_apply, ofOperator_coe]
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort F fun k =>
      ⟪b i, T.1 (b k)⟫_ℂ • rankOne ℂ (b i) (b k)
  obtain ⟨y, hy, hTy⟩ := Set.mem_iUnion₂.1 (hcov ⟨m, hm, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  have h1 : ‖T - Φ m‖ ≤ 2 * η := by
    have h2 := one_sub_finiteTrace_le hT hL hc (fun k hk => (hω L).mem_toFinset.2 hk) hE
    have h3 := traceENorm_sub_finiteProj_le b.orthonormal F hT hη0
    have h4 : traceENorm (T.1 - (Φ m).1) = ENNReal.ofReal ‖T - Φ m‖ :=
      traceENorm_eq_ofReal (T - Φ m).2
    rw [← hΦm, h4] at h3
    have h5 : c / L ≤ η ^ 2 := by
      rw [div_le_iff₀ hL]
      simp only [L]
      rw [mul_div_cancel₀ _ (by positivity)]
      linarith
    have h6 : (1 - finiteTrace b F T.1) / η ≤ η := by
      rw [div_le_iff₀ hη0, ← sq]
      exact h2.trans h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      (h3.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [Metric.mem_ball] at hTy ⊢
  have h7 := dist_triangle T (Φ m) y
  have h8 : dist T (Φ m) = ‖T - Φ m‖ := dist_eq_norm _ _
  linarith

/-- The density operators are closed in the trace class. -/
theorem isClosed_setOf_isDensityOperator : IsClosed {T : TraceClass E | IsDensityOperator T.1} := by
  have hset : {T : TraceClass E | IsDensityOperator T.1} = {T | 0 ≤ T.1} ∩ {T | ‖T‖ = 1} := by
    ext T
    refine isDensityOperator_iff.trans (and_congr_right fun h0 => ?_)
    rw [Set.mem_ofPred_eq, norm_eq_traceNorm, traceNorm_of_nonneg h0, ENNReal.toReal_eq_one_iff]
  rw [hset]
  have h1 : IsClosed {T : TraceClass E | 0 ≤ T.1} :=
    IsClosed.preimage (f := fun T : TraceClass E => T.1) toOperator.continuous
      CStarAlgebra.isClosed_nonneg
  exact h1.inter (isClosed_eq continuous_norm continuous_const)

/-- **Convergent subsequences.** A sequence of density operators of bounded energy has a subsequence
that converges in the trace norm to a density operator, if there are finitely many eigenvalues
`ωₖ ≤ L` for every `L`. -/
theorem exists_subseq_tendsto_of_energy_le (hω : ∀ L : ℝ, {k | ω k ≤ L}.Finite) {c : ℝ}
    (hc : 0 ≤ c) {ρ : ℕ → E →L[ℂ] E} (hρ : ∀ n, IsDensityOperator (ρ n))
    (hE : ∀ n, energy b ω (ρ n) ≤ ENNReal.ofReal c) :
    ∃ (φ : ℕ → ℕ) (σ : E →L[ℂ] E), StrictMono φ ∧ IsDensityOperator σ ∧
      Tendsto (fun n => traceENorm (ρ (φ n) - σ)) atTop (𝓝 0) := by
  have hK := (totallyBounded_setOf_energy_le (b := b) hω hc).closure.isCompact_of_isClosed
    isClosed_closure
  obtain ⟨σ, hσ, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => ofOperator (ρ n) (hρ n).isTraceClass) fun n => subset_closure ⟨hρ n, hE n⟩
  refine ⟨φ, σ.1, hφ, closure_minimal (t := {T : TraceClass E | IsDensityOperator T.1})
    (fun _ hT => And.left hT) isClosed_setOf_isDensityOperator hσ, ?_⟩
  exact (tendsto_ofOperator_iff (fun n => (hρ (φ n)).isTraceClass) σ.2).1 hlim

end QuantumMechanics
