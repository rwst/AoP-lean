/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.TraceNorm
public import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Pairing

/-!
# Density operators as limits of finite mixtures

## i. Overview

A density operator is a mixture `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` of countably many orthonormal eigenstates. The
series converges in the trace norm, so the finite mixtures `cₛ⁻¹ ∑_{i ∈ s} pᵢ |ψᵢ⟩⟨ψᵢ|` with
`cₛ = ∑_{i ∈ s} pᵢ` converge to `ρ` in the trace norm. If the eigenstates are approximated by
vectors of a dense subspace, `ρ` is a limit of finite mixtures of pure states of that subspace.

The trace of a trace-class operator is computed here in a Hilbert basis with any index type; in
physlib the index type is a set of vectors.

## ii. Key results

- `QuantumMechanics.trace_eq_tsum_inner`: `tr T = ∑ᵢ ⟨bᵢ, T bᵢ⟩` for every Hilbert basis.
- `QuantumMechanics.exists_hasSum_rankOne`: an absolutely convergent sum of rank-one operators is
  trace class.
- `QuantumMechanics.exists_isDensityOperator_hasSum`: a mixture of pure states with weights of sum
  one is a density operator.
- `QuantumMechanics.IsDensityOperator.exists_spectral_decomposition`: countably many orthonormal
  eigenvectors with positive weights.
- `QuantumMechanics.IsDensityOperator.exists_seq_finite_mixture`: the truncated spectral
  decompositions converge in the trace norm.
- `QuantumMechanics.convex_isDensityOperator`: the density operators form a convex set.
- `QuantumMechanics.IsDensityOperator.exists_seq_convexHull`: if the unit vectors in `S` are dense
  in the unit sphere, every density operator is a trace-norm limit of finite mixtures of pure states
  of `S`.

## iii. Table of contents

- A. The trace in a Hilbert basis, sums of rank-one operators
- B. The truncated spectral decomposition
- C. Mixtures of states from a dense set
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology PhyslibAlpha.ProbabilisticTheory PhyslibAlpha.ProbabilisticTheory.TraceClass
  QuantumMechanics.Wigner

namespace QuantumMechanics

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## A. The trace in a Hilbert basis -/

/-- `tr T = ∑ᵢ ⟨bᵢ, T bᵢ⟩` for every Hilbert basis, with any index type. -/
theorem trace_eq_tsum_inner {T : E →L[ℂ] E} (hT : IsTraceClass T) {κ : Type*}
    (b : HilbertBasis κ ℂ E) : trace T hT = ∑' k, ⟪b k, T (b k)⟫_ℂ := by
  have hr : Submodule.span ℂ (Set.range ((↑) : Set.range b → E)) =
      Submodule.span ℂ (Set.range b) := by rw [Subtype.range_coe]
  set c : HilbertBasis (Set.range b) ℂ E :=
    HilbertBasis.mk b.orthonormal.toSubtypeRange (by rw [hr, b.dense_span])
  rw [trace_eq_of_hilbertBasis hT c]
  have hc : ∀ i, c i = (i : E) := fun i => by rw [HilbertBasis.coe_mk]
  simp_rw [hc]
  exact tsum_range (fun x : E => ⟪x, T x⟫_ℂ) b.orthonormal.linearIndependent.injective

/-- The coercion from trace-class to bounded operators is continuous. -/
lemma continuous_traceClass_val : Continuous fun T : TraceClass E => (T.1 : E →L[ℂ] E) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun T : TraceClass E => (T.1 : E →L[ℂ] E)) fun _ _ => rfl) 1 fun T => by
      rw [one_mul]
      exact opNorm_le_traceNorm (TraceClass.isTraceClass_coe T)

/-- `tr |x⟩⟨y| = ⟨y, x⟩`. -/
lemma trace_rankOne_eq_inner (x y : E) :
    trace (InnerProductSpace.rankOne ℂ x y) (isTraceClass_rankOne x y) = ⟪y, x⟫_ℂ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  rw [trace_eq_tsum_inner _ b, ← (b.hasSum_inner_mul_inner y x).tsum_eq]
  exact tsum_congr fun i => by rw [InnerProductSpace.rankOne_apply, inner_smul_right]

/-- **Sums of rank-one operators.** If `∑ᵢ ‖xᵢ‖ ‖yᵢ‖ < ∞`, then `∑ᵢ |xᵢ⟩⟨yᵢ|` converges to a trace
class operator `T` with `‖T‖₁ ≤ ∑ᵢ ‖xᵢ‖ ‖yᵢ‖` and `tr T = ∑ᵢ ⟨yᵢ, xᵢ⟩`. -/
theorem exists_hasSum_rankOne {κ : Type*} {x y : κ → E} (h : Summable fun i => ‖x i‖ * ‖y i‖) :
    ∃ (T : E →L[ℂ] E) (hT : IsTraceClass T), (∀ ψ, HasSum (fun i => ⟪y i, ψ⟫_ℂ • x i) (T ψ)) ∧
      traceNorm T hT ≤ ∑' i, ‖x i‖ * ‖y i‖ ∧ HasSum (fun i => ⟪y i, x i⟫_ℂ) (trace T hT) := by
  set t : κ → TraceClass E := fun i =>
    ofOperator (InnerProductSpace.rankOne ℂ (x i) (y i)) (isTraceClass_rankOne _ _)
  have ht : ∀ i, ‖t i‖ ≤ ‖x i‖ * ‖y i‖ := fun i => traceNorm_rankOne_le _ _
  have hs := (Summable.of_norm_bounded h ht).hasSum
  refine ⟨(∑' i, t i).1, isTraceClass_coe _, fun ψ => ?_, tsum_of_norm_bounded h.hasSum ht, ?_⟩
  · have h1 := hs.map (AddMonoidHom.mk' (fun T : TraceClass E => T.1) fun _ _ => rfl)
      continuous_traceClass_val
    exact h1.mapL (ContinuousLinearMap.apply ℂ E ψ)
  · have h1 := hs.mapL (tracePairing (1 : E →L[ℂ] E))
    rw [tracePairing_apply, trace_transport (one_mul _)] at h1
    refine h1.congr_fun fun i => ?_
    rw [tracePairing_apply, trace_transport (one_mul _)]
    exact (trace_rankOne_eq_inner _ _).symm

/-! ## B. The truncated spectral decomposition -/

lemma traceClass_val_sum {κ : Type*} (s : Finset κ) (T : κ → TraceClass E) :
    (∑ i ∈ s, T i).1 = ∑ i ∈ s, (T i).1 :=
  map_sum (AddMonoidHom.mk' (fun T : TraceClass E => (T.1 : E →L[ℂ] E)) fun _ _ => rfl) T s

/-- A mixture of unit vectors converges in the trace norm. -/
lemma hasSum_ofOperator_smul_proj {κ : Type*} {ψ : κ → E} (hψ : ∀ i, ‖ψ i‖ = 1) {p : κ → ℝ}
    (hp : Summable p) {ρ : E →L[ℂ] E} (hρ : IsTraceClass ρ)
    (h : HasSum (fun i => (p i : ℂ) • proj (ψ i)) ρ) :
    HasSum (fun i => (p i : ℂ) • ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i)))
      (ofOperator ρ hρ) := by
  have hs : Summable fun i =>
      (p i : ℂ) • ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i)) := by
    refine Summable.of_norm_bounded hp.abs fun i => le_of_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      (isDensityOperator_proj (hψ i)).norm_ofOperator, mul_one]
  have h1 := hs.hasSum.map (AddMonoidHom.mk' (fun T : TraceClass E => T.1) fun _ _ => rfl)
    continuous_traceClass_val
  convert hs.hasSum
  exact Subtype.ext (h.unique h1)

/-- **Mixtures of pure states.** For unit vectors `φᵢ` and weights `pᵢ ≥ 0` with sum one there is a
density operator `ρ = ∑ᵢ pᵢ |φᵢ⟩⟨φᵢ|`. The `φᵢ` need not be orthogonal. -/
theorem exists_isDensityOperator_hasSum {κ : Type*} {φ : κ → E} (hφ : ∀ i, ‖φ i‖ = 1) {p : κ → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : HasSum p 1) :
    ∃ ρ : E →L[ℂ] E, IsDensityOperator ρ ∧
      ∀ x, HasSum (fun i => (p i : ℂ) • proj (φ i) x) (ρ x) := by
  have hs : Summable fun i => ‖(p i : ℂ) • φ i‖ * ‖φ i‖ := by
    refine hp.summable.congr fun i => ?_
    rw [norm_smul, hφ, mul_one, mul_one, Complex.norm_of_nonneg (hp0 i)]
  obtain ⟨ρ, hρ, hdec, -, htr⟩ := exists_hasSum_rankOne hs
  have hdec' : ∀ x, HasSum (fun i => (p i : ℂ) • proj (φ i) x) (ρ x) := fun x =>
    (hdec x).congr_fun fun i => by rw [proj_apply, smul_comm]
  have htr1 : trace ρ hρ = 1 := by
    refine htr.unique ?_
    have h1 := Complex.hasSum_ofReal.2 hp
    rw [Complex.ofReal_one] at h1
    refine h1.congr_fun fun i => ?_
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
    simp
  refine ⟨ρ, ⟨?_, hρ, htr1⟩, hdec'⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h1 : HasSum (fun i => ((p i * ‖⟪x, φ i⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, ρ x⟫_ℂ := by
    refine ((hdec' x).mapL (innerSL ℂ x)).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_proj_apply, norm_inner_symm]
    push_cast
    rfl
  have h2 := Complex.hasSum_re h1
  simp only [Complex.ofReal_re] at h2
  have h3 := h1.unique (Complex.hasSum_ofReal.2 h2)
  have h4 : ⟪ρ x, x⟫_ℂ = ((⟪x, ρ x⟫_ℂ).re : ℂ) := by
    rw [← inner_conj_symm, h3, Complex.conj_ofReal, Complex.ofReal_re]
  rw [h4]
  exact ⟨by simp, by simpa using h2.nonneg fun i => mul_nonneg (hp0 i) (sq_nonneg _)⟩

/-- **The spectral decomposition.** Every density operator `ρ` is a mixture `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` of
countably many orthonormal eigenvectors `ψᵢ`, with weights `pᵢ > 0`. -/
theorem IsDensityOperator.exists_spectral_decomposition {ρ : E →L[ℂ] E}
    (hρ : IsDensityOperator ρ) :
    ∃ (κ : Type u) (_ : Countable κ) (p : κ → ℝ) (ψ : κ → E), Orthonormal ℂ ψ ∧
      (∀ i, 0 < p i) ∧ (∀ i, ρ (ψ i) = (p i : ℂ) • ψ i) ∧
        ∀ x, HasSum (fun i => (p i : ℂ) • proj (ψ i) x) (ρ x) := by
  obtain ⟨κ, _, ψ, p, hψ, hp0, hp, rfl⟩ := hρ.exists_tsum_smul_proj
  have hS := (summable_smul_proj hψ hp.summable).hasSum
  refine ⟨{i // p i ≠ 0}, inferInstance, fun i => p i, fun i => ψ i,
    hψ.comp _ Subtype.val_injective, fun i => (hp0 i).lt_of_ne' i.2,
    fun i => tsum_smul_proj_apply_self hψ hp.summable _, fun x => ?_⟩
  have hx := hS.mapL (ContinuousLinearMap.apply ℂ E x)
  refine (hasSum_subtype_iff_of_support_subset (s := {i | p i ≠ 0})
    (f := fun i => (p i : ℂ) • proj (ψ i) x) fun i hi => ?_).2 hx
  rintro h0
  exact hi (by simp [h0])

/-- **The truncated spectral decomposition.** A density operator `ρ` is a mixture of orthonormal
eigenvectors `ψᵢ` with weights `pᵢ`, and there are finite sets `sₙ` of indices of total weight at
least `½` such that the renormalized finite mixtures `∑_{i ∈ sₙ} (pᵢ / cₙ) |ψᵢ⟩⟨ψᵢ|` converge to `ρ`
in the trace norm. -/
theorem IsDensityOperator.exists_seq_finite_mixture {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) :
    ∃ (κ : Type u) (ψ : κ → E) (p : κ → ℝ) (s : ℕ → Finset κ), Orthonormal ℂ ψ ∧ (∀ i, 0 ≤ p i) ∧
      (∀ i, ρ (ψ i) = (p i : ℂ) • ψ i) ∧ HasSum (fun i => (p i : ℂ) • proj (ψ i)) ρ ∧
        (∀ n, 1 / 2 < ∑ i ∈ s n, p i) ∧
          Tendsto (fun n => traceENorm
            (∑ i ∈ s n, ((p i / ∑ j ∈ s n, p j : ℝ) : ℂ) • proj (ψ i) - ρ)) atTop (𝓝 0) := by
  obtain ⟨κ, _, ψ, p, hψ, hp0, hp, rfl⟩ := hρ.exists_tsum_smul_proj
  have hS := (summable_smul_proj hψ hp.summable).hasSum
  set ρ := ∑' i, (p i : ℂ) • proj (ψ i)
  have hT := hasSum_ofOperator_smul_proj hψ.1 hp.summable hρ.isTraceClass hS
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hp.comp hu).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  have hu' : Tendsto (fun n => u (n + N)) atTop atTop := hu.comp (tendsto_add_atTop_nat N)
  refine ⟨κ, ψ, p, fun n => u (n + N), hψ, hp0, tsum_smul_proj_apply_self hψ hp.summable, hS,
    fun n => hN _ (Nat.le_add_left N n), ?_⟩
  -- `cₙ⁻¹ → 1` and the partial sums converge in the trace norm
  have hc : Tendsto (fun n => (((∑ i ∈ u (n + N), p i)⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 := (hp.comp hu').inv₀ one_ne_zero
    rw [inv_one] at h1
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    rwa [Complex.ofReal_one] at h2
  have h2 := hc.smul (hT.comp hu')
  rw [one_smul] at h2
  have hcoe : ∀ n, ((((∑ i ∈ u (n + N), p i)⁻¹ : ℝ) : ℂ) • ∑ i ∈ u (n + N),
      (p i : ℂ) • ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i))).1 =
        ∑ i ∈ u (n + N), ((p i / ∑ j ∈ u (n + N), p j : ℝ) : ℂ) • proj (ψ i) := fun n => by
    change (((∑ i ∈ u (n + N), p i)⁻¹ : ℝ) : ℂ) • (∑ i ∈ u (n + N),
      (p i : ℂ) • ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i))).1 = _
    rw [traceClass_val_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ • ((p i : ℂ) • proj (ψ i)) = _
    rw [smul_smul, div_eq_inv_mul, Complex.ofReal_mul]
  simp_rw [← hcoe]
  exact (tendsto_ofOperator_iff (fun n => isTraceClass_coe _) hρ.isTraceClass).1 h2

/-! ## C. Mixtures of states from a dense set -/

/-- The density operators form a convex set. -/
theorem convex_isDensityOperator : Convex ℝ {ρ : E →L[ℂ] E | IsDensityOperator ρ} := by
  intro ρ hρ σ hσ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have := hρ.smul_add_smul hσ ha (by linarith)
  rwa [Complex.coe_smul, Complex.coe_smul] at this

/-- If every unit vector is a limit of vectors `S`, then every density operator is a limit, in the
trace norm, of finite mixtures of the `|φ⟩⟨φ|` with `φ ∈ S`. -/
theorem IsDensityOperator.exists_seq_convexHull {S : Set E}
    (hS : ∀ ψ : E, ‖ψ‖ = 1 → ψ ∈ closure S) {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) :
    ∃ σ : ℕ → E →L[ℂ] E, (∀ n, σ n ∈ convexHull ℝ (proj '' S)) ∧
      Tendsto (fun n => traceENorm (σ n - ρ)) atTop (𝓝 0) := by
  set K : Set (TraceClass E) := {T | T.1 ∈ convexHull ℝ (proj '' S)}
  have hK : Convex ℝ K := fun T hT T' hT' a b ha hb hab =>
    convex_convexHull ℝ (proj '' S) hT hT' ha hb hab
  -- the closure of `K` contains the pure states
  have hpure : ∀ ψ : E, ‖ψ‖ = 1 → ofOperator (proj ψ) (isTraceClass_rankOne_self ψ) ∈ closure K :=
    fun ψ hψ => map_mem_closure continuous_ofOperator_proj (hS ψ hψ)
      fun φ hφ => subset_convexHull ℝ _ ⟨φ, hφ, rfl⟩
  -- hence the finite mixtures, hence `ρ`
  obtain ⟨κ, ψ, p, s, hψ, hp0, -, -, hs, hlim⟩ := hρ.exists_seq_finite_mixture
  have hmem : ofOperator ρ hρ.isTraceClass ∈ closure K := by
    have hfin : ∀ n, (∑ i ∈ s n, (p i / ∑ j ∈ s n, p j) •
        ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i))) ∈ closure K := fun n =>
      hK.closure.sum_mem (fun i _ => div_nonneg (hp0 i) (Finset.sum_nonneg fun j _ => hp0 j))
        (by rw [← Finset.sum_div, div_self (by linarith [hs n])]) fun i _ => hpure _ (hψ.1 i)
    refine isClosed_closure.mem_of_tendsto
      ((tendsto_ofOperator_iff (f := fun n => ∑ i ∈ s n, ((p i / ∑ j ∈ s n, p j : ℝ) : ℂ) •
        proj (ψ i)) (fun n => ?_) hρ.isTraceClass).2 hlim) (.of_forall fun n => ?_)
    · have := isTraceClass_coe (∑ i ∈ s n, ((p i / ∑ j ∈ s n, p j : ℝ) : ℂ) •
        ofOperator (proj (ψ i)) (isTraceClass_rankOne_self (ψ i)))
      rwa [traceClass_val_sum] at this
    · convert hfin n using 1
      refine Subtype.ext (Eq.trans ?_ (traceClass_val_sum _ _).symm)
      exact Finset.sum_congr rfl fun i _ => Complex.coe_smul _ _
  obtain ⟨T, hT, hTlim⟩ := mem_closure_iff_seq_limit.1 hmem
  exact ⟨fun n => (T n).1, hT,
    (tendsto_ofOperator_iff (fun n => isTraceClass_coe (T n)) hρ.isTraceClass).1 hTlim⟩

end QuantumMechanics
