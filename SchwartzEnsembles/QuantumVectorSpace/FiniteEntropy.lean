/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Entropy

/-!
# Consequences of finite entropy

Corollary 10 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`).
Let every ensemble over the quantum vector space `V` have finite entropy.

1. If the Hilbert completion `H` has infinite dimension, the defining observables are not all
  bounded. In particular `V ≠ H`.
2. If `‖A vₙ‖` is bounded for every `A ∈ 𝒜`, then a subsequence of `vₙ` converges in `V`.
3. If ensembles `ρₘ` over `V` converge to `ρ` in the trace norm and `M_A(ρₘ)` is bounded for every
  `A ∈ 𝒜`, then `S(ρₘ) → S(ρ)`.

**The proofs.** Item 1 does not need Theorem 9: if all defining observables are bounded, every
density operator is an ensemble over `V`, and in infinite dimension some density operators have
infinite entropy. For item 3 the note compares the eigenvalues of `T_A` and of `T_B`, `B = A† A`,
with the min-max principle. Here `tr e^{-β T_B} ≤ e^{1/(4β)} tr e^{-T_A}` follows directly from
`‖A v‖² ≤ ‖B v‖` for unit vectors `v ∈ V`, because both traces are suprema over orthonormal families
in `V`.

## Main results

* `exists_not_bounded_of_forall_entropy_ne_top`, `not_surjective_of_forall_entropy_ne_top`: item 1;
* `exists_subseq_tendsto_of_forall_entropy_ne_top`: item 2;
* `tendsto_entropy_of_forall_entropy_ne_top`: item 3.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι β : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-! ### Item 1: not all observables are bounded -/

/-- If the defining observables are bounded, so is every `A ∈ 𝒜`. -/
lemma exists_bound_of_forall_bounded (hX : ∀ i, ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖)
    {A : Module.End ℂ V} (hA : A ∈ algebra X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖j (A v)‖ ≤ C * ‖j v‖ := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    obtain ⟨C, hC⟩ := hX i
    exact ⟨|C|, abs_nonneg _, fun v => (hC v).trans (by gcongr; exact le_abs_self C)⟩
  | algebraMap r =>
    refine ⟨‖r‖, norm_nonneg _, fun v => ?_⟩
    rw [Module.algebraMap_end_apply, map_smul, norm_smul]
  | add A B _ _ hA hB =>
    obtain ⟨C, hC0, hC⟩ := hA
    obtain ⟨D, hD0, hD⟩ := hB
    refine ⟨C + D, by positivity, fun v => ?_⟩
    rw [LinearMap.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC v) (hD v))
  | mul A B _ _ hA hB =>
    obtain ⟨C, hC0, hC⟩ := hA
    obtain ⟨D, hD0, hD⟩ := hB
    refine ⟨C * D, by positivity, fun v => ?_⟩
    rw [mul_apply_eq_comp, mul_assoc]
    exact (hC _).trans (by gcongr; exact hD v)

variable [CompleteSpace H] {ρ σ : H →L[ℂ] H}

/-- If the defining observables are bounded, every density operator is an ensemble over `V`. -/
theorem isEnsemble_of_forall_bounded (hj : DenseRange j)
    (hX : ∀ i, ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖) (hρ : IsDensityOperator ρ) :
    IsEnsemble j X ρ := by
  refine ⟨hρ, fun A hA => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_forall_bounded hX hA
  obtain ⟨κ, _, p, φ, hφ, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (iSup₂_le fun S hS => ?_)
  have hS' : ∀ x, ‖S x‖ ≤ C * ‖x‖ := fun x => by
    refine hj.induction_on (p := fun x => ‖S x‖ ≤ C * ‖x‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun v => (hS v).trans (hC v)
  rw [posTrace_conj_eq_tsum (fun i => (hp i).le) hdec]
  calc ∑' i, ENNReal.ofReal (p i) * ‖S (φ i)‖ₑ ^ 2
      ≤ ∑' i, ENNReal.ofReal (p i) * ENNReal.ofReal C ^ 2 := by
        refine tsum_le_tsum fun i => ?_
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hS' _).trans ?_)
        rw [hφ.1, mul_one]
    _ = ENNReal.ofReal C ^ 2 := by
        have h1 := tsum_weight_mul_enorm_sq hρ (fun i => (hp i).le) hdec
        have h2 : ∀ i, ‖φ i‖ₑ = 1 := fun i => by rw [← ofReal_norm, hφ.1, ENNReal.ofReal_one]
        simp only [h2, one_pow, mul_one] at h1
        rw [ENNReal.tsum_mul_right, h1, one_mul]

/-- **Corollary 10 (1).** If all ensembles over `V` have finite entropy and `H` has infinite
dimension, then some defining observable is unbounded. -/
theorem exists_not_bounded_of_forall_entropy_ne_top (h : IsStateSpace j X)
    (hH : ¬ FiniteDimensional ℂ H) (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) :
    ∃ i, ∀ C : ℝ, ∃ v, C * ‖j v‖ < ‖j (X i v)‖ := by
  by_contra! hX
  obtain ⟨ρ, hρ, hρS⟩ := exists_isDensityOperator_vonNeumannEntropy_eq_top hH
  exact hS ρ (isEnsemble_of_forall_bounded h.denseRange hX hρ) hρS

/-- If `V = H`, the defining observables are bounded, by the Hellinger–Toeplitz theorem. -/
lemma exists_bound_of_surjective (h : IsStateSpace j X) (hj : Function.Surjective j) (i : ι) :
    ∃ C : ℝ, ∀ v, ‖j (X i v)‖ ≤ C * ‖j v‖ := by
  obtain ⟨s, hs⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hj)
  have hs' : ∀ x, j (s x) = x := fun x => LinearMap.congr_fun hs x
  set T : H →ₗ[ℂ] H := j ∘ₗ X i ∘ₗ s
  have hT : T.IsSymmetric := fun x y => by
    have h1 := h.inner_obs i (s x) (s y)
    rw [hs', hs'] at h1
    exact h1
  have hjT : ∀ v, j (X i v) = T (j v) := fun v => by
    refine h.denseRange.eq_of_inner_left ℂ fun w => ?_
    change _ = ⟪j (X i (s (j v))), j w⟫_ℂ
    rw [h.inner_obs, h.inner_obs, hs']
  refine ⟨‖(⟨T, hT.continuous⟩ : H →L[ℂ] H)‖, fun v => ?_⟩
  rw [hjT]
  exact (⟨T, hT.continuous⟩ : H →L[ℂ] H).le_opNorm _

/-- **Corollary 10 (1), the last statement.** If all ensembles over `V` have finite entropy and `H`
has infinite dimension, then `V ≠ H`. -/
theorem not_surjective_of_forall_entropy_ne_top (h : IsStateSpace j X)
    (hH : ¬ FiniteDimensional ℂ H) (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) :
    ¬ Function.Surjective j := fun hj => by
  obtain ⟨i, hi⟩ := exists_not_bounded_of_forall_entropy_ne_top h hH hS
  obtain ⟨C, hC⟩ := exists_bound_of_surjective h hj i
  obtain ⟨v, hv⟩ := hi C
  exact absurd (hC v) (not_le.2 hv)

/-! ### Item 2: compactness -/

omit [CompleteSpace H] in
/-- Convergence in `V` is convergence of `A vₙ` in `H` for every `A ∈ 𝒜`. -/
lemma tendsto_topology_iff {l : Filter β} {w : β → V} {v : V} :
    Tendsto w l (@nhds V (topology (core j) X) v) ↔
      ∀ A ∈ algebra X, Tendsto (fun b => j (A (w b))) l (𝓝 (j (A v))) := by
  rw [topology_core_eq, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact ⟨fun h1 A hA => h1 ⟨A, hA⟩, fun h1 A => h1 A.1 A.2⟩

/-- **Corollary 10 (2).** Let all ensembles over `V` have finite entropy. If `‖A vₙ‖` is bounded for
every `A ∈ 𝒜`, then a subsequence of `vₙ` converges in `V`. -/
theorem exists_subseq_tendsto_of_forall_entropy_ne_top (h : IsStateSpace j X)
    (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) {v : ℕ → V}
    (hv : ∀ A ∈ algebra X, ∃ C : ℝ, ∀ n, ‖j (A (v n))‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : V), StrictMono φ ∧
      Tendsto (fun n => v (φ n)) atTop (@nhds V (topology (core j) X) w) := by
  obtain ⟨A, hA, hZ⟩ := ((forall_entropy_ne_top_tfae h).out 1 2).1 hS
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
  obtain ⟨_, b, ω, hb⟩ := exists_isGramEigenbasis_of_gibbsSum_ne_top h.denseRange hB' zero_le_one hZ
  rw [gibbsSum_eq_partitionFn h.denseRange hB' zero_le_one hb] at hZ
  -- a subsequence converges in `H`
  obtain ⟨C₁, hC₁⟩ := hv 1 (one_mem _)
  obtain ⟨C₂, hC₂⟩ := hv A hA
  set M := max C₁ C₂
  have hK := (hb.totallyBounded (finite_setOf_le zero_le_one hZ) M).closure
  have hKc : IsCompact (closure {x : H | ‖x‖ ≤ M ∧
      (closureOp j (j ∘ₗ A)).enormSq x ≤ ENNReal.ofReal (M ^ 2)}) :=
    hK.isCompact_of_isClosed isClosed_closure
  obtain ⟨y, -, φ, hφ, hy⟩ := hKc.tendsto_subseq (x := fun n => j (v n)) fun n =>
    subset_closure ⟨(hC₁ n).trans (le_max_left _ _), by
      rw [enormSq_closureOp h.denseRange hB', ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) ((hC₂ n).trans (le_max_right _ _)) 2)⟩
  -- it is a Cauchy sequence in `V`
  obtain ⟨w, hw⟩ := h.exists_tendsto (w := fun n => v (φ n)) (l := atTop) fun B hB => by
    obtain ⟨D, hD, hadj⟩ := exists_adjoint h.inner_obs hB
    obtain ⟨C, hC⟩ := hv _ (mul_mem hD hB)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hle : ∀ m n, ‖j (B (v m)) - j (B (v n))‖ ^ 2 ≤ ‖j (v m) - j (v n)‖ * (2 * C) :=
        fun m n => by
      have h1 : ((‖j (B (v m - v n))‖ ^ 2 : ℝ) : ℂ) =
          ⟪j (v m - v n), j ((D * B) (v m - v n))⟫_ℂ := by
        rw [mul_apply_eq_comp, ← hadj, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (j (v m - v n)) (j ((D * B) (v m - v n)))
      rw [← h1, Complex.norm_of_nonneg (sq_nonneg _)] at h2
      rw [← map_sub, ← map_sub, ← map_sub]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [map_sub, map_sub]
      refine (norm_sub_le _ _).trans ?_
      linarith [hC m, hC n]
    change CauchySeq _
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq (ε ^ 2 / (2 * C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm n hn
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, lt_div_iff₀ (by positivity)] at h1
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hle _ _).trans_lt (lt_of_le_of_lt ?_ h1))
    gcongr
    linarith
  exact ⟨φ, w, hφ, tendsto_topology_iff.2 hw⟩

/-! ### Item 3: continuity of the entropy -/

omit [CompleteSpace H] in
/-- `tr e^{-β T_B} ≤ e^{1/(4β)} tr e^{-T_A}` for `B = A† A`. -/
lemma gibbsSum_adjoint_mul_le {A A' : Module.End ℂ V}
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) {β : ℝ} (hβ : 0 < β) :
    gibbsSum j (j ∘ₗ (A' * A)) β ≤
      ENNReal.ofReal (Real.exp (1 / (4 * β))) * gibbsSum j (j ∘ₗ A) 1 := by
  refine iSup_le fun n => iSup₂_le fun v hv => ?_
  refine le_trans ?_ (mul_le_mul_right (sum_le_gibbsSum (j ∘ₗ A) 1 Finset.univ hv) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ((‖j (A (v i))‖ ^ 2 : ℝ) : ℂ) = ⟪j (v i), j ((A' * A) (v i))⟫_ℂ := by
    rw [mul_apply_eq_comp, ← hadj, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (j (v i)) (j ((A' * A) (v i)))
  rw [← h1, Complex.norm_of_nonneg (sq_nonneg _), hv.1 i, one_mul] at h2
  set x := ‖j ((A' * A) (v i))‖
  change -(β * x ^ 2) ≤ 1 / (4 * β) + -(1 * ‖j (A (v i))‖ ^ 2)
  have h3 : 1 / (4 * β) + β * x ^ 2 - x = (2 * β * x - 1) ^ 2 / (4 * β) := by
    field_simp
    ring
  have h4 : 0 ≤ (2 * β * x - 1) ^ 2 / (4 * β) := by positivity
  linarith

/-- **Corollary 10 (3), the entropy is continuous.** Let all ensembles over `V` have finite entropy.
If ensembles `ρₐ` over `V` converge to `σ` in the trace norm and `M_A(ρₐ)` is bounded for every
`A ∈ 𝒜`, then `S(ρₐ) → S(σ)`. -/
theorem tendsto_entropy_of_forall_entropy_ne_top (h : IsStateSpace j X)
    (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) {l : Filter β} {ρ : β → H →L[ℂ] H}
    (hρ : ∀ a, IsEnsemble j X (ρ a)) (hσ : IsDensityOperator σ)
    (hlim : Tendsto (fun a => traceENorm (ρ a - σ)) l (𝓝 0))
    (hM : ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ a, meanSq j (j ∘ₗ A) (ρ a) ≤ D) :
    Tendsto (fun a => vonNeumannEntropy (ρ a)) l (𝓝 (vonNeumannEntropy σ)) := by
  obtain ⟨A, hA, hZ⟩ := ((forall_entropy_ne_top_tfae h).out 1 2).1 hS
  obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
  have hB : A' * A ∈ algebra X := mul_mem hA' hA
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hB
  have hZB : ∀ t > 0, gibbsSum j (j ∘ₗ (A' * A)) t ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ)
      (gibbsSum_adjoint_mul_le hadj ht)
  obtain ⟨_, b, ω, hb⟩ := exists_isGramEigenbasis_of_gibbsSum_ne_top h.denseRange hB' zero_le_one
    (hZB 1 one_pos)
  obtain ⟨D, hD⟩ := hM _ hB
  refine tendsto_vonNeumannEntropy (b := b) (ω := ω) hb.nonneg (fun t ht => ?_)
    (fun a => (hρ a).1) hσ hlim (h₀ := D) (.of_forall fun a => ?_)
  · have h1 := hZB t ht
    rw [gibbsSum_eq_partitionFn h.denseRange hB' ht.le hb] at h1
    exact (summable_iff_tsum_ofReal_ne_top fun k => (Real.exp_pos _).le).2 h1
  · rw [energy_eq_meanSq h.denseRange hB' hb (hρ a).1]
    exact hD a

end QuantumEnsembles
