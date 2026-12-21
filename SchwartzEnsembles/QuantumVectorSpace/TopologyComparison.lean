/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Axioms

/-!
# The topologies on the ensembles over a quantum vector space, compared

The note "The ensemble space of a quantum vector space" (`book-problems/QM3/QM3-op3.tex`), Section
5, compares three topologies on the ensembles `D_S(V)` of finite entropy over a quantum vector space
`V`: `τ_S`, in which the trace distance and the entropy are continuous; `τ_V`, in which the trace
distance and all means `M_A` are continuous; and `τ_VS`, which contains both.

* **`τ_VS` is strictly finer than `τ_S`** as soon as some `A ∈ 𝒜` is unbounded. Let `‖ψₙ‖ = 1` and
  `qₙ = ‖A ψₙ‖⁻² → 0`. The mixtures `qₙ |ψₙ⟩⟨ψₙ| + (1 - qₙ) ρ` converge to `ρ` in `τ_S`, but their
  means `M_A` converge to `M_A(ρ) + 1`.
* **`τ_VS = τ_V` if and only if `V` satisfies the entropy condition.** One direction is Theorem 6
  (b). Let the condition fail. For `B₀, B₁, … ∈ 𝒜` as in Lemma 1 of `QM3-op1` there are ensembles
  `σₖ` with `S(σₖ) ≥ 4ᵏ (M_{B_k}(σₖ) + 1)`. The mixtures `qₖ σₖ + (1 - qₖ) ρ` with `qₖ = 1 / S(σₖ)`
  converge to `ρ` in `τ_V`, but their entropies converge to `S(ρ) + 1`. So the entropy is continuous
  for `τ_V` in no ensemble of `D_S(V)`.

## Main results

* `IsStateSpace.exists_tendsto_toDensity_tendsto_mean`: `τ_VS` is finer than `τ_S`;
* `IsStateSpace.lt_induced_toDensity`: strictly;
* `IsStateSpace.exists_finite_mixture_entropy_ge`, `IsStateSpace.exists_entropy_ge`: ensembles whose
  entropy is large compared to a mean;
* `IsStateSpace.exists_tendsto_toEnsembles_tendsto_entropy`: the entropy is not continuous for
  `τ_V`;
* `IsStateSpace.isEmbedding_toEnsembles_iff`: `τ_VS = τ_V` iff the entropy condition holds.
-/

open Convexity Filter Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace
open EnsembleSpace.Quantum (DensityOperator vnEntropy)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles.IsStateSpace

variable {V H ι β : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  (h : IsStateSpace j X)
include h

/-! ### Mixing in a small portion -/

/-- The mean `M_A(ρ)` as a real number. -/
def mean (A : Module.End ℂ V) (ρ : h.FiniteEntropyEnsembles) : ℝ :=
  (meanSq j (j ∘ₗ A) ρ.1).toReal

lemma mean_nonneg (A : Module.End ℂ V) (ρ : h.FiniteEntropyEnsembles) : 0 ≤ h.mean A ρ :=
  ENNReal.toReal_nonneg

lemma mean_mix {A : Module.End ℂ V} (hA : A ∈ algebra X) (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    h.mean A (mix p ρ τ) = p * h.mean A ρ + (1 - p) * h.mean A τ := by
  have h1 := ρ.2.1.2 A hA
  have h2 := τ.2.1.2 A hA
  rw [mean, h.coe_mix, ← Complex.coe_smul (p : ℝ), ← Complex.coe_smul (1 - p : ℝ),
    h.meanSq_mix hA ρ.2.1.1 τ.2.1.1 p.2.1 p.2.2,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) h1) (ENNReal.mul_ne_top (by simp) h2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2)]
  rfl

/-- If `‖A v‖ ≤ C ‖B v‖` on `V`, then `M_A ≤ C² M_B`. -/
lemma mean_le {A B : Module.End ℂ V} (hA : A ∈ algebra X) (hB : B ∈ algebra X) {C : ℝ}
    (hAB : ∀ v, ‖j (A v)‖ ≤ C * ‖j (B v)‖) (ρ : h.FiniteEntropyEnsembles) :
    h.mean A ρ ≤ C ^ 2 * h.mean B ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2.1
  refine hasSum_le (fun i => ?_) (h.hasSum_weight_mul_norm_sq ρ.2.1 hA (fun i => (hp i).le) hdec)
    ((h.hasSum_weight_mul_norm_sq ρ.2.1 hB (fun i => (hp i).le) hdec).mul_left (C ^ 2))
  calc p i * ‖j (A (v i))‖ ^ 2 ≤ p i * (C * ‖j (B (v i))‖) ^ 2 := by
        have := (hp i).le
        gcongr
        exact hAB _
    _ = _ := by ring

/-- Convergence in `τ_V` of ensembles of finite entropy, with real means. -/
lemma tendsto_toEnsembles_iff {l : Filter β} {u : β → h.FiniteEntropyEnsembles}
    {ρ : h.FiniteEntropyEnsembles} :
    Tendsto (fun a => h.toEnsembles (u a)) l (𝓝 (h.toEnsembles ρ)) ↔
      Tendsto (fun a => mixingDistance (h.toDensity (u a)) (h.toDensity ρ)) l (𝓝 0) ∧
        ∀ A ∈ algebra X, Tendsto (fun a => h.mean A (u a)) l (𝓝 (h.mean A ρ)) := by
  rw [Ensembles.tendsto_iff, ← h.tendsto_traceENorm_iff_mixingDistance]
  exact and_congr Iff.rfl (forall₂_congr fun A hA =>
    (ENNReal.tendsto_toReal_iff (fun a => (u a).2.1.2 A hA) (ρ.2.1.2 A hA)).symm)

variable {l : Filter β} {q : β → I} (hq : Tendsto (fun n => (q n : ℝ)) l (𝓝 0))
  (τ : β → h.FiniteEntropyEnsembles) (ρ : h.FiniteEntropyEnsembles)
include hq

/-- A small portion of other ensembles changes an ensemble little, for the mixing distance. -/
lemma tendsto_mixingDistance_mix :
    Tendsto (fun n => mixingDistance (h.toDensity (mix (q n) (τ n) ρ)) (h.toDensity ρ)) l
      (𝓝 0) := by
  refine squeeze_zero (fun _ => mixingDistance_nonneg _ _) (fun n => ?_) hq
  rw [toDensity_mix, mixingDistance_comm, mix_symm]
  simpa using mixingDistance_mix_self_le (σ (q n)) (h.toDensity ρ) (h.toDensity (τ n))

/-- The entropy of the mixtures converges to `S(ρ) + c`, if the entropy `qₙ S(τₙ)` of the portions
converges to `c`. -/
lemma tendsto_finiteEntropy_mix {c : ℝ}
    (hc : Tendsto (fun n => (q n : ℝ) * h.finiteEntropy (τ n)) l (𝓝 c)) :
    Tendsto (fun n => h.finiteEntropy (mix (q n) (τ n) ρ)) l (𝓝 (h.finiteEntropy ρ + c)) := by
  have h1 : Tendsto (fun n => (q n : ℝ) * h.finiteEntropy (τ n) + (1 - q n) * h.finiteEntropy ρ)
      l (𝓝 (h.finiteEntropy ρ + c)) := by
    have := hc.add ((hq.const_sub 1).mul_const (h.finiteEntropy ρ))
    rwa [sub_zero, one_mul, add_comm] at this
  have h2 : Tendsto (fun n => Real.binEntropy (q n) + ((q n : ℝ) * h.finiteEntropy (τ n) +
      (1 - q n) * h.finiteEntropy ρ)) l (𝓝 (h.finiteEntropy ρ + c)) := by
    have := ((Real.binEntropy_continuous.tendsto 0).comp hq).add h1
    rwa [Real.binEntropy_zero, zero_add] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) fun n => ?_
  · have := Quantum.vnEntropy_mix_ge (q n) (h.toDensity (τ n)) (h.toDensity ρ)
    rwa [← toDensity_mix, coe_symm_eq] at this
  · have := Quantum.vnEntropy_mix_le (q n) (h.toDensity (τ n)) (h.toDensity ρ)
    rwa [← toDensity_mix, coe_symm_eq, add_assoc] at this

omit hq in
/-- The mean of the mixtures converges to `M_A(ρ) + c`, if the part `qₙ M_A(τₙ)` of the portions
converges to `c`. -/
lemma tendsto_mean_mix (hq : Tendsto (fun n => (q n : ℝ)) l (𝓝 0)) {A : Module.End ℂ V}
    (hA : A ∈ algebra X) {c : ℝ}
    (hc : Tendsto (fun n => (q n : ℝ) * h.mean A (τ n)) l (𝓝 c)) :
    Tendsto (fun n => h.mean A (mix (q n) (τ n) ρ)) l (𝓝 (h.mean A ρ + c)) := by
  simp only [h.mean_mix hA]
  have := hc.add ((hq.const_sub 1).mul_const (h.mean A ρ))
  rwa [sub_zero, one_mul, add_comm] at this

omit hq τ ρ in
/-- **Small portions with small means.** Let `B₀, B₁, … ∈ 𝒜` be as in Lemma 1 of `QM3-op1`. If
`qₖ (M_{B_k}(τₖ) + 1) → 0`, then the mixtures `qₖ τₖ + (1 - qₖ) ρ` converge to `ρ` in `τ_V`. -/
lemma tendsto_toEnsembles_mix {B : ℕ → Module.End ℂ V} (hB : ∀ k, B k ∈ algebra X)
    (hmono : ∀ v, Monotone fun k => ‖j (B k v)‖)
    (hdom : ∀ A ∈ algebra X, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v, ‖j (A v)‖ ≤ C * ‖j (B k v)‖)
    {q : ℕ → I} {τ : ℕ → h.FiniteEntropyEnsembles}
    (hqB : Tendsto (fun k => (q k : ℝ) * (h.mean (B k) (τ k) + 1)) atTop (𝓝 0))
    (ρ : h.FiniteEntropyEnsembles) :
    Tendsto (fun k => h.toEnsembles (mix (q k) (τ k) ρ)) atTop (𝓝 (h.toEnsembles ρ)) := by
  have hq : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (q k).2.1) (fun k => le_mul_of_one_le_right (q k).2.1
      (by linarith [h.mean_nonneg (B k) (τ k)])) hqB
  refine h.tendsto_toEnsembles_iff.2 ⟨h.tendsto_mixingDistance_mix hq τ ρ, fun A hA => ?_⟩
  obtain ⟨k₀, C, hC, hAC⟩ := hdom A hA
  -- `M_A(τₖ) ≤ C² M_{B_k}(τₖ)` for `k ≥ k₀`
  have hle : ∀ k ≥ k₀, h.mean A (τ k) ≤ C ^ 2 * h.mean (B k) (τ k) := fun k hk =>
    h.mean_le hA (hB k) (fun v => (hAC v).trans (by gcongr; exact hmono v hk)) (τ k)
  rw [← add_zero (h.mean A ρ)]
  refine h.tendsto_mean_mix τ ρ hq hA (squeeze_zero'
    (.of_forall fun k => mul_nonneg (q k).2.1 (h.mean_nonneg _ _))
    ((eventually_ge_atTop k₀).mono fun k hk => ?_) (by simpa using hqB.const_mul (C ^ 2)))
  calc (q k : ℝ) * h.mean A (τ k) ≤ q k * (C ^ 2 * (h.mean (B k) (τ k) + 1)) := by
        refine mul_le_mul_of_nonneg_left ((hle k hk).trans ?_) (q k).2.1
        gcongr
        linarith
    _ = C ^ 2 * (q k * (h.mean (B k) (τ k) + 1)) := by ring

omit hq

/-- The mean of `A† A` in a pure ensemble is `‖A v‖²`. -/
lemma mean_pureEnsemble {A : Module.End ℂ V} (hA : A ∈ algebra X) (v : V) (hv : ‖j v‖ = 1) :
    h.mean A (h.pureEnsemble v hv) = ‖j (A v)‖ ^ 2 := by
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
  change (meanSq j (j ∘ₗ A) (Wigner.proj (j v))).toReal = _
  rw [meanSq_proj h.denseRange hB', enormSq_closureOp h.denseRange hB', ENNReal.toReal_pow,
    toReal_eNorm]
  rfl

/-- A pure ensemble has the entropy zero. -/
lemma finiteEntropy_pureEnsemble (v : V) (hv : ‖j v‖ = 1) :
    h.finiteEntropy (h.pureEnsemble v hv) = 0 := by
  change (vonNeumannEntropy (Wigner.proj (j v))).toReal = 0
  rw [vonNeumannEntropy_proj hv, ENNReal.toReal_zero]

omit [CompleteSpace H] in
/-- If `A ∈ 𝒜` is unbounded, there are unit vectors in `V` with `‖A v‖²` as large as desired. -/
lemma exists_le_norm_sq {A : Module.End ℂ V} (hA : A ∈ algebra X)
    (hAu : ∀ C : ℝ, ∃ v, C * ‖j v‖ < ‖j (A v)‖) (K : ℝ) :
    ∃ v, ‖j v‖ = 1 ∧ K ≤ ‖j (A v)‖ ^ 2 := by
  obtain ⟨v, hv⟩ := hAu (|K| + 1)
  have hv0 : 0 < ‖j v‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h0 => ?_
    have h1 : j (A v) = j (A 0) := h.apply_eq_apply hA (by rw [norm_eq_zero.1 h0, map_zero])
    rw [h0, h1] at hv
    simp at hv
  refine ⟨((‖j v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  · rw [map_smul, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    have h1 : |K| + 1 ≤ ‖j v‖⁻¹ * ‖j (A v)‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hv0]
      exact hv.le
    nlinarith [abs_nonneg K, le_abs_self K]

/-! ### `τ_VS` is strictly finer than `τ_S` -/

/-- **If `A ∈ 𝒜` is unbounded, `M_A` is not continuous for `τ_S`**: every `ρ ∈ D_S(V)` is the limit,
for the trace distance and the entropy, of ensembles whose means converge to `M_A(ρ) + 1`. -/
theorem exists_tendsto_toDensity_tendsto_mean {A : Module.End ℂ V} (hA : A ∈ algebra X)
    (hAu : ∀ C : ℝ, ∃ v, C * ‖j v‖ < ‖j (A v)‖) (ρ : h.FiniteEntropyEnsembles) :
    ∃ u : ℕ → h.FiniteEntropyEnsembles,
      Tendsto (fun n => h.toDensity (u n)) atTop (𝓝 (h.toDensity ρ)) ∧
        Tendsto (fun n => h.mean A (u n)) atTop (𝓝 (h.mean A ρ + 1)) := by
  -- unit vectors with `‖A vₙ‖² ≥ n + 1`
  choose v hv1 hvA using fun n : ℕ => h.exists_le_norm_sq hA hAu (n + 1)
  have hpos : ∀ n, 0 < ‖j (A (v n))‖ ^ 2 := fun n => lt_of_lt_of_le (by positivity) (hvA n)
  have hle : ∀ n : ℕ, (‖j (A (v n))‖ ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [one_div]
    exact inv_anti₀ (by positivity) (hvA n)
  let q : ℕ → I := fun n => ⟨(‖j (A (v n))‖ ^ 2)⁻¹, (inv_pos.2 (hpos n)).le,
    inv_le_one_of_one_le₀ ((by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1).trans (hvA n))⟩
  have hq : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (q n).2.1) hle tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => mix (q n) (h.pureEnsemble (v n) (hv1 n)) ρ,
    Quantum.tendsto_iff.2 ⟨h.tendsto_mixingDistance_mix hq _ ρ, ?_⟩, ?_⟩
  · simpa using! h.tendsto_finiteEntropy_mix hq (fun n => h.pureEnsemble (v n) (hv1 n)) ρ (c := 0)
      (by simp [h.finiteEntropy_pureEnsemble])
  · refine h.tendsto_mean_mix _ ρ hq hA (tendsto_const_nhds.congr fun n => ?_)
    rw [h.mean_pureEnsemble hA]
    exact (inv_mul_cancel₀ (hpos n).ne').symm

/-- **`τ_VS` is strictly finer than `τ_S`**, if some `A ∈ 𝒜` is unbounded. -/
theorem lt_induced_toDensity [Nontrivial H] {A : Module.End ℂ V} (hA : A ∈ algebra X)
    (hAu : ∀ C : ℝ, ∃ v, C * ‖j v‖ < ‖j (A v)‖) :
    instTopologicalSpaceFiniteEntropyEnsembles h < .induced h.toDensity inferInstance := by
  refine lt_of_le_of_ne (continuous_iff_le_induced.1 h.continuous_toDensity) fun he => ?_
  obtain ⟨ρ⟩ := (inferInstance : Nonempty h.FiniteEntropyEnsembles)
  obtain ⟨u, h1, h2⟩ := h.exists_tendsto_toDensity_tendsto_mean hA hAu ρ
  have hi : IsInducing h.toDensity := ⟨he⟩
  have h3 := (h.tendsto_toEnsembles_iff.1 (h.tendsto_finiteEntropyEnsembles_iff.1
    (hi.tendsto_nhds_iff.2 h1)).1).2 A hA
  linarith [tendsto_nhds_unique h3 h2]

/-! ### The entropy is not continuous for `τ_V` without the entropy condition -/

/-- If the entropy condition fails, there are finite mixtures of orthonormal states in `V` whose
entropy is larger than any given multiple of the mean `M_B`, plus any constant. -/
theorem exists_finite_mixture_entropy_ge (hc : ¬ EntropyCondition j X) {B : Module.End ℂ V}
    (hB : B ∈ algebra X) {c : ℝ} (hc0 : 0 ≤ c) (K : ℝ) :
    ∃ (n : ℕ) (v : Fin n → V) (p : Fin n → ℝ) (ρ : h.FiniteEntropyEnsembles),
      (∀ i, ‖j (v i)‖ = 1) ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
        ρ.1 = ∑ i, (p i : ℂ) • Wigner.proj (j (v i)) ∧
          h.mean B ρ = ∑ i, p i * ‖j (B (v i))‖ ^ 2 ∧ c * h.mean B ρ + K ≤ h.finiteEntropy ρ := by
  have hA : (((√c : ℝ) : ℂ) • B) ∈ algebra X := Subalgebra.smul_mem _ hB _
  obtain ⟨n, v, p, hv, hp, hp1, hS⟩ := exists_mixture_of_gibbsSum_eq_top
    (not_not.1 fun hZ => hc ⟨_, hA, hZ⟩) K
  have hps := hasSum_fintype p
  rw [hp1] at hps
  have hp1' : ∀ i, p i ≤ 1 := fun i => le_hasSum hps i fun l _ => (hp l).le
  have hρ := isDensityOperator_tsum_smul_proj hv (fun i => (hp i).le) hps
  have hSρ := vonNeumannEntropy_tsum_smul_proj hv (fun i => (hp i).le) hps
  rw [tsum_fintype] at hρ
  rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    Real.negMulLog_nonneg (hp i).le (hp1' i)] at hSρ
  set ρ := ∑ i, (p i : ℂ) • Wigner.proj (j (v i)) with hρdef
  have hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x) := fun x => by
    rw [hρdef, _root_.sum_apply]
    exact hasSum_fintype _
  have hM : ∀ A ∈ algebra X, meanSq j (j ∘ₗ A) ρ =
      ENNReal.ofReal (∑ i, p i * ‖j (A (v i))‖ ^ 2) := fun A hA => by
    rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hp i).le) hdec fun _ _ => rfl, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (hp i).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hMB : (meanSq j (j ∘ₗ B) ρ).toReal = ∑ i, p i * ‖j (B (v i))‖ ^ 2 := by
    rw [hM B hB, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i).le (sq_nonneg _))]
  refine ⟨n, v, p, ⟨ρ, ⟨hρ, fun A hA => by rw [hM A hA]; exact ENNReal.ofReal_ne_top⟩,
    by rw [hSρ]; exact ENNReal.ofReal_ne_top⟩, hv.1, hp, hp1, rfl, hMB, ?_⟩
  change c * (meanSq j (j ∘ₗ B) ρ).toReal + K ≤ (vonNeumannEntropy ρ).toReal
  rw [hMB, hSρ, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (hp i).le (hp1' i))]
  refine le_trans (le_of_eq ?_) hS
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc0]
  ring

/-- If the entropy condition fails, there are ensembles over `V` whose entropy is larger than any
given multiple of the mean `M_B`, plus any constant. -/
theorem exists_entropy_ge (hc : ¬ EntropyCondition j X) {B : Module.End ℂ V} (hB : B ∈ algebra X)
    {c : ℝ} (hc0 : 0 ≤ c) (K : ℝ) :
    ∃ ρ : h.FiniteEntropyEnsembles, c * h.mean B ρ + K ≤ h.finiteEntropy ρ := by
  obtain ⟨-, -, -, ρ, -, -, -, -, -, h1⟩ := h.exists_finite_mixture_entropy_ge hc hB hc0 K
  exact ⟨ρ, h1⟩

/-- **Without the entropy condition the entropy is not continuous for `τ_V`**: every `ρ ∈ D_S(V)` is
the limit in `τ_V` of ensembles whose entropies converge to `S(ρ) + 1`. -/
theorem exists_tendsto_toEnsembles_tendsto_entropy (hc : ¬ EntropyCondition j X)
    (ρ : h.FiniteEntropyEnsembles) : ∃ u : ℕ → h.FiniteEntropyEnsembles,
      Tendsto (fun n => h.toEnsembles (u n)) atTop (𝓝 (h.toEnsembles ρ)) ∧
        Tendsto (fun n => h.finiteEntropy (u n)) atTop (𝓝 (h.finiteEntropy ρ + 1)) := by
  obtain ⟨B, hB, -, hmono, hdom⟩ := h.exists_seq_dominating
  choose τ hτ using fun k : ℕ => h.exists_entropy_ge hc (hB k) (c := 4 ^ k) (by positivity) (4 ^ k)
  have hS : ∀ k, 4 ^ k * (h.mean (B k) (τ k) + 1) ≤ h.finiteEntropy (τ k) := fun k => by
    rw [mul_add, mul_one]
    exact hτ k
  have hS1 : ∀ k : ℕ, (4 : ℝ) ^ k ≤ h.finiteEntropy (τ k) := fun k =>
    (le_mul_of_one_le_right (by positivity) (by linarith [h.mean_nonneg (B k) (τ k)])).trans (hS k)
  have hS0 : ∀ k, 0 < h.finiteEntropy (τ k) := fun k => lt_of_lt_of_le (by positivity) (hS1 k)
  let q : ℕ → I := fun k => ⟨(h.finiteEntropy (τ k))⁻¹, (inv_pos.2 (hS0 k)).le,
    inv_le_one_of_one_le₀ ((one_le_pow₀ (by norm_num)).trans (hS1 k))⟩
  have hgeo : Tendsto (fun k : ℕ => ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hq : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (q k).2.1) (fun k => inv_anti₀ (by positivity) (hS1 k)) hgeo
  refine ⟨fun k => mix (q k) (τ k) ρ, h.tendsto_toEnsembles_mix hB hmono hdom
    (squeeze_zero (fun k => mul_nonneg (q k).2.1 (by linarith [h.mean_nonneg (B k) (τ k)]))
      (fun k => ?_) hgeo) ρ, ?_⟩
  · change (h.finiteEntropy (τ k))⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ (hS0 k), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hS k
  · refine h.tendsto_finiteEntropy_mix hq τ ρ (tendsto_const_nhds.congr fun k => ?_)
    exact (inv_mul_cancel₀ (hS0 k).ne').symm

/-- **`τ_VS = τ_V` on `D_S(V)` if and only if `V` satisfies the entropy condition.** -/
theorem isEmbedding_toEnsembles_iff [Nontrivial H] :
    IsEmbedding h.toEnsembles ↔ EntropyCondition j X := by
  refine ⟨fun he => by_contra fun hc => ?_, h.isEmbedding_toEnsembles⟩
  obtain ⟨ρ⟩ := (inferInstance : Nonempty h.FiniteEntropyEnsembles)
  obtain ⟨u, h1, h2⟩ := h.exists_tendsto_toEnsembles_tendsto_entropy hc ρ
  have h3 := (h.continuous_finiteEntropy.tendsto ρ).comp (he.tendsto_nhds_iff.2 h1)
  linarith [tendsto_nhds_unique h3 h2]

end QuantumEnsembles.IsStateSpace
