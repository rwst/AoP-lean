/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.BoundedForm
public import QuantumEnsembles.Observable

/-!
# The completion of the finite mixtures of states of a quantum vector space

Theorem 5 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`). The
book *Assumptions of Physics* proposes two definitions of the ensembles over a quantum vector space
`V`: a subset of the density operators on the Hilbert completion `H`, and the limits of finite
mixtures of states of `V` along which the expectation of every observable remains finite. The
theorem says that they agree for every quantum vector space. No count of states is needed.

Let `ρⱼ` be finite mixtures of states of `V` that converge to `ρ` in the trace norm.

1. `E[A | ρⱼ]` is bounded for every observable `A` on `V` iff `M_A(ρⱼ)` is bounded for every
  `A ∈ 𝒜`.
2. In that case `ρ` is an ensemble over `V`, and `E[A | ρⱼ] → E[A | ρ]` for every observable `A`.
3. Every ensemble over `V` is the limit of such a sequence.
4. Without the condition on the expectations, every density operator is a limit.

**The proof of 2.** Let `‖A v‖ ≤ ‖B v‖` with `B ∈ 𝒜`. The note cuts off with the spectral
projections of `T_B = B* B̄`. Here `B` is approximated by the bounded operators
`B_c = LinearPMap.approx B̄ c`, with `‖(B - B_c) v‖ ≤ c ‖B† B v‖` on `V`. With the contraction `C`
for which `A = C B`, the number `E[C B_c | σ] = tr (C B_c σ)` is continuous in `σ`, and
`|E[A | σ] - E[C B_c | σ]| ≤ c M_{B†B}(σ)^{1/2}`.

## Main results

* `forall_expectation_bounded_iff`: item 1, for any family of ensembles over `V`;
* `isEnsemble_of_tendsto`, `IsObservable.tendsto_expectation`: item 2;
  `IsObservable.tendsto_expectation_of_eventually`: the same with a bound that holds eventually;
* `IsEnsemble.exists_seq_tendsto`: item 3;
* `exists_seq_stateMixtures_tendsto`: item 4;
* `definitions_tfae`: **the two definitions of the book coincide**, for every quantum vector space.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces PhyslibAlpha.ProbabilisticTheory
open PhyslibAlpha.ProbabilisticTheory.TraceClass (ofOperator tracePairing tracePairing_apply
  isTraceClass_coe)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι β : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Finite mixtures of states of `V` -/

/-- The unit vectors of `H` that are in `V`. -/
def stateVectors (j : V →ₗ[ℂ] H) : Set H := {φ | ‖φ‖ = 1 ∧ ∃ v, j v = φ}

/-- The convex set `D(V)` of the finite mixtures of states of `V`. -/
def stateMixtures (j : V →ₗ[ℂ] H) : Set (H →L[ℂ] H) :=
  convexHull ℝ (Wigner.proj '' stateVectors j)

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- If `‖B v‖ ≤ ‖D v‖` on `V`, then `B = C D` with a contraction `C` on `H`. -/
lemma exists_contraction [CompleteSpace H] {B D : V →ₗ[ℂ] H} (hBD : ∀ v, ‖B v‖ ≤ ‖D v‖) :
    ∃ C : H →L[ℂ] H, (∀ x, ‖C x‖ ≤ ‖x‖) ∧ ∀ v, C (D v) = B v := by
  obtain ⟨C, hC, h⟩ := LinearMap.exists_continuousLinearMap_comp_eq (B := B) (D := D) zero_le_one
    fun v => by rw [one_mul]; exact hBD v
  exact ⟨C, fun x => by simpa using hC x, h⟩

variable [CompleteSpace H] {ρ σ : H →L[ℂ] H}

/-- The finite mixtures of states of `V` are ensembles over `V`. -/
theorem isEnsemble_of_mem_stateMixtures (h : IsStateSpace j X) (hρ : ρ ∈ stateMixtures j) :
    IsEnsemble j X ρ :=
  convexHull_min (s := Wigner.proj '' stateVectors j) (t := {ρ | IsEnsemble j X ρ})
    (by rintro _ ⟨φ, hφ, rfl⟩; exact (isEnsemble_proj_iff h hφ.1).2 hφ.2) (convex_isEnsemble h) hρ

/-! ### Item 1: bounded expectations -/

/-- **Theorem 5, item 1.** Along a family of ensembles over `V`, for instance a sequence in `D(V)`,
the expectation of every observable on `V` is bounded iff `M_A` is bounded for every `A ∈ 𝒜`. -/
theorem forall_expectation_bounded_iff (h : IsStateSpace j X) {ρ : β → H →L[ℂ] H}
    (hρ : ∀ a, IsEnsemble j X (ρ a)) :
    (∀ A, IsObservable j A → ∃ C : ℝ, ∀ a, ‖expectation j A (ρ a)‖ ≤ C) ↔
      ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ a, meanSq j (j ∘ₗ A) (ρ a) ≤ D := by
  refine ⟨fun hb A hA => ?_, fun hb A hA => ?_⟩
  · obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
    obtain ⟨C, hC⟩ := hb _ (isObservable_adjoint_mul hadj)
    refine ⟨C.toNNReal, fun a => ?_⟩
    have h1 := hC a
    rw [h.expectation_adjoint_mul (hρ a) hA hA' hadj, Complex.norm_of_nonneg
      ENNReal.toReal_nonneg] at h1
    rw [← ENNReal.ofReal_toReal ((hρ a).2 A hA)]
    exact ENNReal.ofReal_le_ofReal h1
  · obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
    obtain ⟨D, hD⟩ := hb B hB
    refine ⟨√D, fun a => (h.norm_expectation_le (hρ a) hB hAB).trans (Real.sqrt_le_sqrt ?_)⟩
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hD a)

/-! ### Item 2: the limit -/

/-- **Theorem 5, item 2, first part.** A limit in the trace norm of density operators along which
every `M_A` is bounded is an ensemble over `V`. -/
theorem isEnsemble_of_tendsto {l : Filter β} [l.NeBot] {ρ : β → H →L[ℂ] H}
    (hρ : ∀ a, IsDensityOperator (ρ a)) (hlim : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hM : ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ a, meanSq j (j ∘ₗ A) (ρ a) ≤ D) : IsEnsemble j X σ := by
  refine ⟨isDensityOperator_of_tendsto_traceENorm (.of_forall hρ) hlim, fun A hA => ?_⟩
  obtain ⟨D, hD⟩ := hM A hA
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (meanSq_le_of_tendsto hlim (.of_forall hD))

/-- `E[S | σ] = tr (S σ)` for a bounded operator `S`, and this is `ℂ`-linear in the operator on
`V`. -/
lemma expectation_sub_bounded (h : IsStateSpace j X) (hσ : IsEnsemble j X σ) {A : V →ₗ[ℂ] H}
    {B D : Module.End ℂ V} (hB : B ∈ algebra X) (hD : D ∈ algebra X)
    (hAB : ∀ v, ‖A v‖ ≤ ‖j (B v)‖) (S : H →L[ℂ] H)
    (hS : ∀ v, ‖A v - S (j v)‖ ≤ ‖j (D v)‖) :
    ‖expectation j A σ - tracePairing S (ofOperator σ hσ.1.isTraceClass)‖ ≤
      √(meanSq j (j ∘ₗ D) σ).toReal := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hσ
  have hp0 := fun i => (hp i).le
  set L : V →ₗ[ℂ] H := S.toLinearMap ∘ₗ j
  have hLB : ∀ v, ‖L v‖ ≤ ‖j ((((‖S‖ : ℝ) : ℂ) • (1 : Module.End ℂ V)) v)‖ := fun v => by
    rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, norm_smul, Complex.norm_real, norm_norm]
    exact S.le_opNorm _
  have h1A : (((‖S‖ : ℝ) : ℂ) • (1 : Module.End ℂ V)) ∈ algebra X :=
    Subalgebra.smul_mem _ (one_mem _) _
  have hprod : IsProduct j L σ (S * σ) := fun ψ => by
    obtain ⟨w, hw⟩ := hσ.exists_apply_eq h ψ
    refine ⟨w, hw, ?_⟩
    change S (j w) = S (σ ψ)
    rw [hw]
  have htr : tracePairing S (ofOperator σ hσ.1.isTraceClass) = expectation j L σ := by
    rw [tracePairing_apply]
    exact h.trace_eq_expectation h1A hLB _ hprod
  have h1 := h.hasSum_expectation hσ hB hAB hp0 hdec
  have h2 := h.hasSum_expectation hσ h1A hLB hp0 hdec
  have h3 := h.hasSum_expectation hσ hD (B := A - L) hS hp0 hdec
  have h4 : expectation j (A - L) σ = expectation j A σ - expectation j L σ := by
    refine h3.unique ((h1.sub h2).congr_fun fun i => ?_)
    rw [LinearMap.sub_apply, inner_sub_right, mul_sub]
  rw [htr, ← h4]
  exact h.norm_expectation_le hσ hD hS

/-- `M_{cA}(ρ) = |c|² M_A(ρ)`. -/
lemma meanSq_smul (h : IsStateSpace j X) (hσ : IsEnsemble j X σ) {A : Module.End ℂ V}
    (hA : A ∈ algebra X) (c : ℂ) :
    meanSq j (j ∘ₗ (c • A)) σ = ‖c‖ₑ ^ 2 * meanSq j (j ∘ₗ A) σ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hσ
  have hp0 := fun i => (hp i).le
  rw [h.meanSq_eq_tsum_of_mem hA hp0 hdec fun _ _ => rfl,
    h.meanSq_eq_tsum_of_mem (Subalgebra.smul_mem _ hA c) hp0 hdec fun _ _ => rfl,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [LinearMap.smul_apply, map_smul, eNorm_smul, mul_pow]
  ring

/-- The expectation of an observable is continuous along ensembles over `V` that converge in the
trace norm, if every `M_A` is eventually bounded. -/
theorem IsObservable.tendsto_expectation_of_eventually {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) {l : Filter β} {ρ : β → H →L[ℂ] H} (hρ : ∀ a, IsEnsemble j X (ρ a))
    (hσ : IsEnsemble j X σ) (hlim : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hM : ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ᶠ a in l, meanSq j (j ∘ₗ A) (ρ a) ≤ D) :
    Tendsto (fun a => expectation j A (ρ a)) l (𝓝 (expectation j A σ)) := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
  obtain ⟨B', hB', hadj⟩ := exists_adjoint h.inner_obs hB
  obtain ⟨C, hC, hCB⟩ := exists_contraction (D := j ∘ₗ B) hAB
  have hD : B' * B ∈ algebra X := mul_mem hB' hB
  -- a common bound for `M_{B†B}`
  obtain ⟨M₀, hM₀⟩ := hM _ hD
  set M : ℝ := max M₀ (meanSq j (j ∘ₗ (B' * B)) σ).toReal
  have hM1 : ∀ᶠ a in l, (meanSq j (j ∘ₗ (B' * B)) (ρ a)).toReal ≤ M := hM₀.mono fun a ha =>
    (ENNReal.toReal_mono ENNReal.coe_ne_top ha).trans (le_max_left _ _)
  have hM2 : (meanSq j (j ∘ₗ (B' * B)) σ).toReal ≤ M := le_max_right _ _
  -- the bounded approximations
  have hcl := isClosed_closureOp (B := j ∘ₗ B) (B' := j ∘ₗ B') h.denseRange hadj
  set S : ℝ → H →L[ℂ] H := fun c => C ∘L (closureOp j (j ∘ₗ B)).approx c
  have hS : ∀ c > 0, ∀ v, ‖A v - S c (j v)‖ ≤ ‖j (((c : ℂ) • (B' * B)) v)‖ := fun c hc v => by
    obtain ⟨hv, hv'⟩ := exists_mem_closureOp (B := j ∘ₗ B) (B' := j ∘ₗ B') h.denseRange hadj v
    have h1 := hcl.norm_map_sub_regularization_le hc ⟨j v, hv⟩ (w := j ((B' * B) v)) fun y => by
      obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff (B := j ∘ₗ B) (B' := j ∘ₗ B') h.denseRange hadj).1
        ⟨y.2, rfl⟩
      refine tendsto_nhds_unique (tendsto_const_nhds.inner hu')
        ((tendsto_const_nhds.inner hu).congr fun n => ?_)
      rw [hv', LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp,
        ← inner_conj_symm, ← hadj, inner_conj_symm]
    rw [hv'] at h1
    rw [LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_of_nonneg hc.le, ← hCB]
    change ‖C ((j ∘ₗ B) v) - C ((closureOp j (j ∘ₗ B)).approx c (j v))‖ ≤ _
    rw [← map_sub]
    exact (hC _).trans h1
  have herr : ∀ c > 0, ∀ τ : H →L[ℂ] H, ∀ hτ : IsEnsemble j X τ,
      (meanSq j (j ∘ₗ (B' * B)) τ).toReal ≤ M →
        ‖expectation j A τ - tracePairing (S c) (ofOperator τ hτ.1.isTraceClass)‖ ≤ c * √M := by
    intro c hc τ hτ hMτ
    refine (expectation_sub_bounded h hτ hB (Subalgebra.smul_mem _ hD _) hAB (S c)
      (hS c hc)).trans ?_
    rw [meanSq_smul h hτ hD, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
      Complex.norm_of_nonneg hc.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
    gcongr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hcε⟩ : ∃ c > 0, c * √M < ε / 3 := by
    refine ⟨ε / (3 * (√M + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sqrt_nonneg M]
  have ht := ((tracePairing (S c)).continuous.tendsto _).comp
    ((tendsto_ofOperator_iff (fun a => (hρ a).1.isTraceClass) hσ.1.isTraceClass).2 hlim)
  filter_upwards [Metric.tendsto_nhds.1 ht (ε / 3) (by positivity), hM1] with a ha hMa
  have e1 := herr c hc _ (hρ a) hMa
  have e2 := herr c hc _ hσ hM2
  rw [Function.comp_apply, dist_eq_norm] at ha
  rw [dist_eq_norm]
  calc _ = ‖(expectation j A (ρ a) -
          tracePairing (S c) (ofOperator (ρ a) (hρ a).1.isTraceClass)) +
        (tracePairing (S c) (ofOperator (ρ a) (hρ a).1.isTraceClass) -
          tracePairing (S c) (ofOperator σ hσ.1.isTraceClass)) -
        (expectation j A σ - tracePairing (S c) (ofOperator σ hσ.1.isTraceClass))‖ := by
        congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- The expectation of an observable is continuous along ensembles over `V` that converge in the
trace norm, if every `M_A` is bounded. -/
theorem IsObservable.tendsto_expectation {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) {l : Filter β} {ρ : β → H →L[ℂ] H} (hρ : ∀ a, IsEnsemble j X (ρ a))
    (hσ : IsEnsemble j X σ) (hlim : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hM : ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ a, meanSq j (j ∘ₗ A) (ρ a) ≤ D) :
    Tendsto (fun a => expectation j A (ρ a)) l (𝓝 (expectation j A σ)) :=
  hA.tendsto_expectation_of_eventually h hρ hσ hlim fun A hA' =>
    (hM A hA').imp fun _ hD => Filter.Eventually.of_forall hD

/-- **Theorem 5, item 2.** Let ensembles `ρₐ` over `V`, for instance a sequence in `D(V)`, converge
to `σ` in the trace norm, and let the expectation of every observable on `V` be bounded along `ρₐ`.
Then `σ` is an ensemble over `V`, and `E[A | ρₐ] → E[A | σ]` for every observable `A` on `V`. -/
theorem isEnsemble_and_tendsto_expectation (h : IsStateSpace j X) {l : Filter β} [l.NeBot]
    {ρ : β → H →L[ℂ] H} (hρ : ∀ a, IsEnsemble j X (ρ a))
    (hlim : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hb : ∀ A, IsObservable j A → ∃ C : ℝ, ∀ a, ‖expectation j A (ρ a)‖ ≤ C) :
    IsEnsemble j X σ ∧ ∀ A, IsObservable j A →
      Tendsto (fun a => expectation j A (ρ a)) l (𝓝 (expectation j A σ)) := by
  have hM := (forall_expectation_bounded_iff h hρ).1 hb
  have hσ := isEnsemble_of_tendsto (fun a => (hρ a).1) hlim hM
  exact ⟨hσ, fun A hA => hA.tendsto_expectation h hρ hσ hlim hM⟩

/-! ### Item 3: every ensemble over `V` is such a limit -/

/-- **Theorem 5, item 3.** Every ensemble over `V` is the limit in the trace norm of a sequence in
`D(V)` with `M_A(ρₙ) ≤ 2 M_A(ρ)` for every `A ∈ 𝒜`. The sequence is the truncated spectral
decomposition. -/
theorem IsEnsemble.exists_seq_tendsto (hρ : IsEnsemble j X ρ) (h : IsStateSpace j X) :
    ∃ σ : ℕ → H →L[ℂ] H, (∀ n, σ n ∈ stateMixtures j) ∧
      Tendsto (fun n => traceENorm (σ n - ρ)) atTop (𝓝 0) ∧
        ∀ A ∈ algebra X, ∀ n, meanSq j (j ∘ₗ A) (σ n) ≤ 2 * meanSq j (j ∘ₗ A) ρ := by
  obtain ⟨κ, ψ, p, s, hψ, hp0, hev, hsum, hs, hlim⟩ := hρ.1.exists_seq_finite_mixture
  have hc : ∀ n, 0 < ∑ i ∈ s n, p i := fun n => by linarith [hs n]
  have hq : ∀ n i, 0 ≤ p i / ∑ i ∈ s n, p i := fun n i => div_nonneg (hp0 i) (hc n).le
  refine ⟨_, fun n => ?_, hlim, fun A hA n => ?_⟩
  · -- only the eigenvectors with positive weight count, and they are in `V`
    have hne : ∃ i ∈ s n, p i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact (hc n).ne' (Finset.sum_eq_zero hall)
    have hfilt := Finset.sum_filter_ne_zero (s n) (f := fun i => p i / ∑ i ∈ s n, p i)
    classical
    have heq : ∑ i ∈ s n, ((p i / ∑ i ∈ s n, p i : ℝ) : ℂ) • Wigner.proj (ψ i) =
        ∑ i ∈ s n with p i ≠ 0, (p i / ∑ i ∈ s n, p i) • Wigner.proj (ψ i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : p i = 0
      · simp [hi]
      · rw [ite_eq_left (by exact hi), Complex.coe_smul]
    rw [heq]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hq n i) ?_ fun i hi =>
      subset_convexHull ℝ _ ⟨ψ i, ⟨hψ.1 i, hρ.exists_eq_of_apply_eq_smul h
        (Complex.ofReal_ne_zero.2 (Finset.mem_filter.1 hi).2) (hev i)⟩, rfl⟩
    rw [← Finset.sum_div, Finset.sum_filter_ne_zero, div_self (hc n).ne']
  · obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
    have h1 := meanSq_eq_tsum (κ := s n) (q := fun i => p i / ∑ i ∈ s n, p i) h.denseRange hB'
      (fun i => hq n i) (φ := fun i => ψ i)
      (ρ := ∑ i ∈ s n, ((p i / ∑ i ∈ s n, p i : ℝ) : ℂ) • Wigner.proj (ψ i)) (fun x => by
        have h0 := (s n).hasSum fun i =>
          (((p i / ∑ i ∈ s n, p i : ℝ) : ℂ) • Wigner.proj (ψ i)) x
        rwa [← _root_.sum_apply] at h0)
    have h2 := meanSq_eq_tsum h.denseRange hB' hp0 (φ := ψ) (ρ := ρ) (fun x =>
      hsum.mapL (ContinuousLinearMap.apply ℂ H x))
    rw [h1, h2, ← ENNReal.tsum_mul_left]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective (f := ((↑) : s n → κ))
      Subtype.val_injective _)
    refine tsum_le_tsum fun i => ?_
    rw [← mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (hc n)]
    nlinarith [hs n, hp0 i]

/-! ### Item 4: without the condition on the expectations -/

omit [CompleteSpace H] in
/-- The states of `V` of norm one are dense in the unit sphere. -/
lemma mem_closure_stateVectors (hj : DenseRange j) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ψ ∈ closure (stateVectors j) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hj ψ)
  have hn : Tendsto (fun n => ((‖u n‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 := hlim.norm.inv₀ (by rw [hψ]; exact one_ne_zero)
    rw [hψ, inv_one] at h1
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    rwa [Complex.ofReal_one] at h2
  have h3 := hn.smul hlim
  rw [one_smul] at h3
  refine mem_closure_of_tendsto h3 ?_
  filter_upwards [hlim.norm.eventually (lt_mem_nhds (by rw [hψ]; exact one_pos))] with n hpos
  obtain ⟨v, hv⟩ := hu n
  refine ⟨?_, ((‖u n‖⁻¹ : ℝ) : ℂ) • v, by rw [map_smul, hv]⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- **Theorem 5, item 4.** Every density operator on `H` is the limit in the trace norm of a
sequence in `D(V)`. -/
theorem exists_seq_stateMixtures_tendsto (hj : DenseRange j) (hρ : IsDensityOperator ρ) :
    ∃ σ : ℕ → H →L[ℂ] H, (∀ n, σ n ∈ stateMixtures j) ∧
      Tendsto (fun n => traceENorm (σ n - ρ)) atTop (𝓝 0) :=
  hρ.exists_seq_convexHull fun _ hψ => mem_closure_stateVectors hj hψ

/-! ### The two definitions coincide -/

/-- **The second definition of the book, the completion**: `ρ` is the limit, in the trace norm, of a
sequence of finite mixtures of states of `V` along which the expectation of every observable on `V`
remains bounded. -/
def IsLimit (j : V →ₗ[ℂ] H) (ρ : H →L[ℂ] H) : Prop :=
  ∃ σ : ℕ → H →L[ℂ] H, (∀ n, σ n ∈ stateMixtures j) ∧
    Tendsto (fun n => traceENorm (σ n - ρ)) atTop (𝓝 0) ∧
      ∀ A, IsObservable j A → ∃ C : ℝ, ∀ n, ‖expectation j A (σ n)‖ ≤ C

/-- **The completion gives exactly the ensembles over `V`.** -/
theorem isEnsemble_iff_isLimit (h : IsStateSpace j X) : IsEnsemble j X ρ ↔ IsLimit j ρ := by
  refine ⟨fun hρ => ?_, fun ⟨σ, hσ, hlim, hb⟩ => (isEnsemble_and_tendsto_expectation h
    (fun n => isEnsemble_of_mem_stateMixtures h (hσ n)) hlim hb).1⟩
  obtain ⟨σ, hσ, hlim, hM⟩ := hρ.exists_seq_tendsto h
  refine ⟨σ, hσ, hlim, (forall_expectation_bounded_iff h fun n =>
    isEnsemble_of_mem_stateMixtures h (hσ n)).2 fun A hA => ?_⟩
  have hfin : 2 * meanSq j (j ∘ₗ A) ρ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hρ.2 A hA)
  exact ⟨(2 * meanSq j (j ∘ₗ A) ρ).toNNReal, fun n => by
    rw [ENNReal.coe_toNNReal hfin]
    exact hM A hA n⟩

/-- **The two definitions of the book coincide, for every quantum vector space `V`.** For a bounded
operator `ρ` on the Hilbert completion the following are equivalent:
1. `ρ` is a density operator with `M_A(ρ) < ∞` for every `A` in the algebra of the observables;
2. the first definition: `ρ` is a density operator that maps `V` to itself, and for every `A` in the
  algebra `A ρ` on `V` extends to a trace class operator;
3. the second definition: `ρ` is a limit of finite mixtures of states of `V` along which the
  expectations of all observables on `V` remain bounded. -/
theorem definitions_tfae (h : IsStateSpace j X) (ρ : H →L[ℂ] H) :
    [IsEnsemble j X ρ,
      IsDensityOperator ρ ∧ (∀ v, ∃ w, j w = ρ (j v)) ∧ ∀ A ∈ algebra X, ∃ T : H →L[ℂ] H,
        IsTraceClass T ∧ ∀ v w, j w = ρ (j v) → T (j v) = j (A w),
      IsLimit j ρ].TFAE := by
  tfae_have 1 → 2 := fun hE => by
    obtain ⟨κ, _, p, φ, -, hp, -, hdec⟩ := hE.1.exists_spectral_decomposition
    exact ⟨hE.1, ((isEnsemble_tfae h hE.1 hp hdec).out 1 3).1 hE⟩
  tfae_have 2 → 1 := fun ⟨h1, h2, h3⟩ => h.isEnsemble_of_isTraceClass h1 h2 h3
  tfae_have 1 ↔ 3 := isEnsemble_iff_isLimit h
  tfae_finish

end QuantumEnsembles
