/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.FiniteMixtures
public import SchwartzEnsembles.QuantumVectorSpace.Basic

/-!
# The mean of `A† A` in a density operator

Section 2 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`).

Let `j : V → H` have dense range, and let `A : V → H` be an operator with an adjoint on `V`. The
mean of `A† A` in a density operator `ρ` is defined here as

`M_A(ρ) = sup_C tr (C ρ C†) ∈ [0, ∞]`,

over the bounded operators `C` with `‖C v‖ ≤ ‖A v‖` for `v ∈ V`. This definition does not refer to a
decomposition of `ρ`. The note uses the operators `C = T_A^{1/2} E_L`, for the spectral projections
`E_L` of `T_A = A* Ā`; the two definitions agree, by the formula in the first theorem below. In the
proofs the `T_A^{1/2} E_L` are replaced by `LinearPMap.approx Ā c`, which needs no spectral theorem.

## Main results

* `meanSq_eq_tsum`: if `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with `qᵢ ≥ 0`, then `M_A(ρ) = ∑ᵢ qᵢ ‖Ā φᵢ‖²`, with the
  value `∞` for `φᵢ ∉ D(Ā)`; so the sum is the same for every decomposition;
* `meanSq_eq_tsum_meanSq`: `M_A (∑ᵢ qᵢ ρᵢ) = ∑ᵢ qᵢ M_A(ρᵢ)`;
* `meanSq_le_of_tendsto`: `M_A` is lower semicontinuous in the trace norm.
-/

open Filter Topology QuantumMechanics
open ContinuousLinearMap (posTrace posTraceBasis re_inner_apply_nonneg)
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

/-- Monotone convergence for series in `[0, ∞]`. -/
lemma tsum_iSup_of_monotone {κ : Type*} {f : κ → ℕ → ℝ≥0∞} (hf : ∀ i, Monotone (f i)) :
    ∑' i, ⨆ n, f i n = ⨆ n, ∑' i, f i n := by
  simp_rw [tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun s => ENNReal.finsetSum_iSup_of_monotone hf

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {κ : Type*}

/-- The mean of `A† A` in `ρ`: `M_A(ρ) = sup_C tr (C ρ C†)` over the bounded operators `C` with
`‖C v‖ ≤ ‖A v‖` for all `v ∈ V`. -/
def meanSq (j A : V →ₗ[ℂ] H) (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (C : H →L[ℂ] H) (_ : ∀ v, ‖C (j v)‖ ≤ ‖A v‖), posTrace (C * ρ * star C)

lemma posTrace_conj_eq (C ρ : H →L[ℂ] H) : posTrace (C * ρ * star C) =
    ∑' k, ENNReal.ofReal (⟪star C (posTraceBasis H k), ρ (star C (posTraceBasis H k))⟫_ℂ).re := by
  refine tsum_congr fun k => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- `tr (C ρ C†) = ∑ᵢ qᵢ tr (C ρᵢ C†)` for a mixture `ρ = ∑ᵢ qᵢ ρᵢ`. -/
lemma posTrace_conj_eq_tsum_posTrace {ρ : H →L[ℂ] H} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i)
    {σ : κ → H →L[ℂ] H} (hσ : ∀ i, 0 ≤ σ i) (h : ∀ x, HasSum (fun i => (q i : ℂ) • σ i x) (ρ x))
    (C : H →L[ℂ] H) :
    posTrace (C * ρ * star C) = ∑' i, ENNReal.ofReal (q i) * posTrace (C * σ i * star C) := by
  simp_rw [posTrace_conj_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  set y := star C (posTraceBasis H k)
  have h1 : HasSum (fun i => q i * (⟪y, σ i y⟫_ℂ).re) (⟪y, ρ y⟫_ℂ).re := by
    refine (Complex.hasSum_re ((h y).mapL (innerSL ℂ y))).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul]
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (hq i) (re_inner_apply_nonneg (hσ i) y)) h1.summable]
  exact tsum_congr fun i => ENNReal.ofReal_mul (hq i)

/-- `tr (C |φ⟩⟨φ| C†) = ‖C φ‖²`. -/
lemma posTrace_conj_proj (C : H →L[ℂ] H) (φ : H) :
    posTrace (C * Wigner.proj φ * star C) = ‖C φ‖ₑ ^ 2 := by
  rw [posTrace_conj_eq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← (posTraceBasis H).tsum_ofReal_norm_inner_sq (C φ)]
  refine tsum_congr fun k => ?_
  rw [Wigner.inner_proj_apply, Complex.ofReal_re, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]

/-- `tr (C ρ C†) = ∑ᵢ qᵢ ‖C φᵢ‖²` if `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|`. -/
lemma posTrace_conj_eq_tsum {ρ : H →L[ℂ] H} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) {φ : κ → H}
    (h : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (ρ x)) (C : H →L[ℂ] H) :
    posTrace (C * ρ * star C) = ∑' i, ENNReal.ofReal (q i) * ‖C (φ i)‖ₑ ^ 2 := by
  rw [posTrace_conj_eq_tsum_posTrace hq (fun i => proj_nonneg (φ i)) h]
  simp_rw [posTrace_conj_proj]

variable {j A A' : V →ₗ[ℂ] H}

lemma meanSq_mono {D : V →ₗ[ℂ] H} (h : ∀ v, ‖A v‖ ≤ ‖D v‖) (ρ : H →L[ℂ] H) :
    meanSq j A ρ ≤ meanSq j D ρ :=
  iSup₂_le fun C hC => le_iSup₂_of_le C (fun v => (hC v).trans (h v)) le_rfl

/-- The sequence `1, 1/2, 1/3, …` of parameters for the bounded approximations of `Ā`. -/
def scale (n : ℕ) : ℝ := 1 / (n + 1)

lemma scale_pos (n : ℕ) : 0 < scale n := Nat.one_div_pos_of_nat

lemma antitone_scale : Antitone scale := fun _ _ h => Nat.one_div_le_one_div h

lemma tendsto_scale : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

section Decomposition

variable (hj : DenseRange j) (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ)

include hj hA

/-- The bounded approximations of `Ā` are among the operators `C` in the definition of `M_A`. -/
lemma norm_approx_closureOp_le (n : ℕ) (v : V) :
    ‖(closureOp j A).approx (scale n) (j v)‖ ≤ ‖A v‖ := by
  obtain ⟨h, h'⟩ := exists_mem_closureOp hj hA v
  exact h' ▸ (isClosed_closureOp hj hA).norm_approx_le (scale_pos n) ⟨j v, h⟩

omit [CompleteSpace H] in
/-- `‖C φ‖² ≤ ‖Ā φ‖²` for the operators `C` in the definition of `M_A`. -/
lemma enorm_sq_le_enormSq {C : H →L[ℂ] H} (hC : ∀ v, ‖C (j v)‖ ≤ ‖A v‖) (φ : H) :
    ‖C φ‖ₑ ^ 2 ≤ (closureOp j A).enormSq φ := by
  by_cases h : φ ∈ (closureOp j A).domain
  · rw [LinearPMap.enormSq_of_mem h]
    obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff hj hA).1 ⟨h, rfl⟩
    gcongr
    exact eNorm_le_iff_norm_le.2 (le_of_tendsto_of_tendsto' ((C.continuous.tendsto _).comp hu).norm
      hu'.norm fun n => hC _)
  · rw [LinearPMap.enormSq, dite_eq_right h]
    exact le_top

variable {ρ : H →L[ℂ] H} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) {φ : κ → H}
  (h : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (ρ x))

include hq h

/-- `tr (Cₙ ρ Cₙ†)` is increasing for the bounded approximations `Cₙ` of `Ā`. -/
lemma monotone_posTrace_approx : Monotone fun n => posTrace ((closureOp j A).approx (scale n) * ρ *
    star ((closureOp j A).approx (scale n))) := fun m n hmn => by
  simp only [posTrace_conj_eq_tsum hq h]
  refine tsum_le_tsum fun i => ?_
  gcongr
  exact eNorm_le_iff_norm_le.2
    ((isClosed_closureOp hj hA).norm_approx_anti (scale_pos n) (antitone_scale hmn) _)

lemma iSup_posTrace_approx : ⨆ n, posTrace ((closureOp j A).approx (scale n) * ρ *
    star ((closureOp j A).approx (scale n))) =
      ∑' i, ENNReal.ofReal (q i) * (closureOp j A).enormSq (φ i) := by
  have hc := isClosed_closureOp hj hA
  simp only [posTrace_conj_eq_tsum hq h]
  rw [← tsum_iSup_of_monotone fun i m n hmn => ?_]
  · refine tsum_congr fun i => ?_
    rw [← ENNReal.mul_iSup, hc.iSup_enorm_approx (dense_domain_closureOp hj hA) scale_pos
      antitone_scale tendsto_scale]
  · gcongr
    exact eNorm_le_iff_norm_le.2 (hc.norm_approx_anti (scale_pos n) (antitone_scale hmn) _)

/-- **`M_A` in a decomposition.** If `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with `qᵢ ≥ 0`, then
`M_A(ρ) = ∑ᵢ qᵢ ‖Ā φᵢ‖²`, where `‖Ā φᵢ‖² = ∞` if `φᵢ` is not in the domain of `Ā`. The `φᵢ` need not
be orthogonal, nor unit vectors. -/
theorem meanSq_eq_tsum :
    meanSq j A ρ = ∑' i, ENNReal.ofReal (q i) * (closureOp j A).enormSq (φ i) := by
  refine le_antisymm (iSup₂_le fun C hC => ?_) ?_
  · rw [posTrace_conj_eq_tsum hq h]
    exact tsum_le_tsum fun i => by gcongr; exact enorm_sq_le_enormSq hj hA hC _
  · rw [← iSup_posTrace_approx hj hA hq h]
    exact iSup_le fun n => le_iSup₂_of_le _ (norm_approx_closureOp_le hj hA n) le_rfl

/-- `M_A(ρ) = ∑ᵢ qᵢ ‖A vᵢ‖²` if `ρ = ∑ᵢ qᵢ |vᵢ⟩⟨vᵢ|` with `vᵢ ∈ V`. -/
theorem meanSq_eq_tsum_of_mem {v : κ → V} (hv : ∀ i, 0 < q i → j (v i) = φ i) :
    meanSq j A ρ = ∑' i, ENNReal.ofReal (q i) * ‖A (v i)‖ₑ ^ 2 := by
  rw [meanSq_eq_tsum hj hA hq h]
  refine tsum_congr fun i => ?_
  rcases (hq i).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [← hv i h0, enormSq_closureOp hj hA]

end Decomposition

/-- The mean of `A† A` in a pure state: `M_A(|φ⟩⟨φ|) = ‖Ā φ‖²`. -/
theorem meanSq_proj (hj : DenseRange j) (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ) (φ : H) :
    meanSq j A (Wigner.proj φ) = (closureOp j A).enormSq φ := by
  simpa using meanSq_eq_tsum (κ := Unit) (q := fun _ => 1) hj hA (fun _ => zero_le_one)
    (φ := fun _ => φ) (ρ := Wigner.proj φ) (fun x => by simp)

/-- **`M_A` respects mixing**: `M_A(∑ᵢ qᵢ ρᵢ) = ∑ᵢ qᵢ M_A(ρᵢ)` for density operators `ρᵢ`. -/
theorem meanSq_eq_tsum_meanSq (hj : DenseRange j) (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ)
    {ρ : H →L[ℂ] H} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) {σ : κ → H →L[ℂ] H}
    (hσ : ∀ i, IsDensityOperator (σ i)) (h : ∀ x, HasSum (fun i => (q i : ℂ) • σ i x) (ρ x)) :
    meanSq j A ρ = ∑' i, ENNReal.ofReal (q i) * meanSq j A (σ i) := by
  refine le_antisymm (iSup₂_le fun C hC => ?_) ?_
  · rw [posTrace_conj_eq_tsum_posTrace hq (fun i => (hσ i).nonneg) h]
    exact tsum_le_tsum fun i => by gcongr; exact le_iSup₂_of_le C hC le_rfl
  · choose κ' _ p ψ _ hp _ hdec using fun i => (hσ i).exists_spectral_decomposition
    have h1 := fun i => iSup_posTrace_approx hj hA (fun k => (hp i k).le) (hdec i)
    have h2 := fun i => meanSq_eq_tsum hj hA (fun k => (hp i k).le) (hdec i)
    simp_rw [h2, ← h1, ENNReal.mul_iSup]
    rw [tsum_iSup_of_monotone fun i m n hmn => by
      gcongr
      exact monotone_posTrace_approx hj hA (fun k => (hp i k).le) (hdec i) hmn]
    refine iSup_le fun n => ?_
    rw [← posTrace_conj_eq_tsum_posTrace hq (fun i => (hσ i).nonneg) h]
    exact le_iSup₂_of_le _ (norm_approx_closureOp_le hj hA n) le_rfl

/-- **Lower semicontinuity.** If `ρₐ → σ` in the trace norm and `M_A(ρₐ) ≤ M`, then `M_A(σ) ≤ M`. -/
theorem meanSq_le_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {ρ : β → H →L[ℂ] H}
    {σ : H →L[ℂ] H} (h : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0)) {M : ℝ≥0∞}
    (hM : ∀ᶠ a in l, meanSq j A (ρ a) ≤ M) : meanSq j A σ ≤ M := by
  have hρσ := tendsto_of_tendsto_traceENorm h
  refine iSup₂_le fun C hC => ?_
  rw [posTrace_conj_eq, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hk : ∀ y : H, Tendsto (fun a => ENNReal.ofReal (⟪y, ρ a y⟫_ℂ).re) l
      (𝓝 (ENNReal.ofReal (⟪y, σ y⟫_ℂ).re)) := fun y => by
    have hc : Continuous fun T : H →L[ℂ] H => ENNReal.ofReal (⟪y, T y⟫_ℂ).re :=
      ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
        ((innerSL ℂ y).continuous.comp (ContinuousLinearMap.apply ℂ H y).continuous))
    exact (hc.tendsto σ).comp hρσ
  refine le_of_tendsto (tendsto_finsetSum s fun k _ => hk _) ?_
  filter_upwards [hM] with a ha
  refine (sum_le_tsum s).trans (le_trans ?_ ha)
  rw [← posTrace_conj_eq]
  exact le_iSup₂_of_le C hC le_rfl

end QuantumEnsembles
