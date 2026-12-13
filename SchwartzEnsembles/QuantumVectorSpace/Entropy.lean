/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.EntropyOfMixing
public import ForPhyslib.QuantumMechanics.ThermalEntropy
public import SchwartzEnsembles.QuantumVectorSpace.Ensemble
public import SchwartzEnsembles.QuantumVectorSpace.GibbsSum

/-!
# When do all ensembles over a quantum vector space have finite entropy?

Theorem 9 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`). Let
`V` be a quantum vector space with the algebra `𝒜` of the defining observables. The following are
equivalent.

* (a) Every ensemble over `V` has finite entropy.
* (b) There is an `A ∈ 𝒜` with `Z = tr e^{-T_A} < ∞`, where `T_A = A* Ā`.

In this case `S(ρ) ≤ M_A(ρ) + log Z` for every ensemble `ρ` over `V`, and at most `e^E Z`
independent states have `A† A ≤ E`.

**The proof of (a) ⇒ (b).** If (b) fails, then for every `A ∈ 𝒜` and every `K` there are orthonormal
states `vₛ ∈ V` with `∑ₛ e^{-‖A vₛ‖²} ≥ e^K`. The mixture with the weights `pₛ ∝ e^{-‖A vₛ‖²}` has
entropy at least `M_A + K`. Let `B₀, B₁, …` be the operators of Lemma 1 (2), and choose such
mixtures `ρₖ` with `S(ρₖ) ≥ 4^k (M_{B_k}(ρₖ) + 1)`. Then `ρ ∝ ∑ₖ 2^k S(ρₖ)⁻¹ ρₖ` is an ensemble over
`V`, and `S(ρ) ≥ c 2^k` for every `k`.

The note takes the weights `∝ S(ρₖ)⁻¹`, so that every part contributes the same amount to the
entropy. With the additional factor `2^k` one part is enough, and only the concavity of the entropy
for two components is used.

## Main results

* `forall_entropy_ne_top_tfae`: **Theorem 9**;
* `IsEnsemble.toReal_entropy_le`: `S(ρ) ≤ β M_A(ρ) + log tr e^{-β T_A}`;
* `ncard_eigenvalue_le`: the number of states with `T_A ≤ E`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {ρ : H →L[ℂ] H} {β : ℝ}

/-! ### (b) ⇒ (a) -/

section Bound

variable [CompleteSpace H] {A A' : V →ₗ[ℂ] H}

/-- **The bound on the entropy**: `S(ρ) ≤ β M_A(ρ) + log tr e^{-β T_A}` for a density operator `ρ`
with `M_A(ρ) < ∞`. -/
theorem toReal_entropy_le (hj : DenseRange j) (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ)
    (hβ : 0 ≤ β) (hZ : gibbsSum j A β ≠ ⊤) (hρ : IsDensityOperator ρ) (hM : meanSq j A ρ ≠ ⊤) :
    vonNeumannEntropy ρ ≠ ⊤ ∧ (vonNeumannEntropy ρ).toReal ≤
      β * (meanSq j A ρ).toReal + Real.log (gibbsSum j A β).toReal := by
  obtain ⟨w, b, ω, h⟩ := exists_isGramEigenbasis_of_gibbsSum_ne_top hj hA hβ hZ
  have h0 : ∀ k, 0 ≤ Real.exp (-(β * ω k)) := fun k => (Real.exp_pos _).le
  rw [gibbsSum_eq_partitionFn hj hA hβ h] at hZ ⊢
  have hs : Summable fun k => Real.exp (-(β * ω k)) := (summable_iff_tsum_ofReal_ne_top h0).2 hZ
  rw [← energy_eq_meanSq hj hA h hρ] at hM ⊢
  rw [partitionFn, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  exact ⟨vonNeumannEntropy_ne_top hρ h.nonneg hβ hs hM,
    toReal_vonNeumannEntropy_le hρ h.nonneg hβ hs hM⟩

omit [CompleteSpace H] in
/-- **At most `e^{β E} Z` independent states have `A† A ≤ E`**, where `Z = tr e^{-β T_A}`: this many
eigenvalues `ωₖ` of `T_A` are at most `E`. -/
theorem ncard_eigenvalue_le {b : HilbertBasis κ ℂ H} {ω : κ → ℝ} (hj : DenseRange j)
    (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ) (h : (closureOp j A).IsGramEigenbasis b ω)
    (hβ : 0 ≤ β) (hZ : gibbsSum j A β ≠ ⊤) (E : ℝ) : {k | ω k ≤ E}.Finite ∧
      ({k | ω k ≤ E}.ncard : ℝ) ≤ Real.exp (β * E) * (gibbsSum j A β).toReal := by
  rw [gibbsSum_eq_partitionFn hj hA hβ h] at hZ ⊢
  have hfin := finite_setOf_le hβ hZ E
  refine ⟨hfin, ?_⟩
  set s := hfin.toFinset
  have h1 : s.card • ENNReal.ofReal (Real.exp (-(β * E))) ≤ partitionFn ω β := by
    refine le_trans (Finset.card_nsmul_le_sum s _ _ fun k hk => ?_)
      (sum_le_tsum s)
    have hk : ω k ≤ E := hfin.mem_toFinset.1 hk
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  have h2 := ENNReal.toReal_mono hZ h1
  rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h2
  rw [Set.ncard_eq_toFinset_card _ hfin]
  linarith

end Bound

/-! ### (a) ⇒ (b) -/

/-- **Step 1.** If `tr e^{-T_A} = ∞`, then for every `K` there is a mixture `∑ₛ pₛ |vₛ⟩⟨vₛ|` of
finitely many orthonormal states of `V` with entropy at least `M_A + K`. -/
lemma exists_mixture_of_gibbsSum_eq_top {A : V →ₗ[ℂ] H} (hZ : gibbsSum j A 1 = ⊤) (K : ℝ) :
    ∃ (n : ℕ) (v : Fin n → V) (p : Fin n → ℝ), (Orthonormal ℂ fun i => j (v i)) ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
        ∑ i, p i * ‖A (v i)‖ ^ 2 + K ≤ ∑ i, Real.negMulLog (p i) := by
  have h1 : ENNReal.ofReal (Real.exp K) < gibbsSum j A 1 := hZ ▸ ENNReal.ofReal_lt_top
  simp only [gibbsSum, lt_iSup_iff, one_mul] at h1
  obtain ⟨n, v, hv, h1⟩ := h1
  set Z := ∑ i, Real.exp (-‖A (v i)‖ ^ 2) with hZdef
  have h2 : Real.exp K < Z := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).1 h1
  have hZ0 : 0 < Z := (Real.exp_pos _).trans h2
  have hsum : ∑ i, Real.exp (-‖A (v i)‖ ^ 2) / Z = 1 := by
    rw [← Finset.sum_div, div_self hZ0.ne']
  refine ⟨n, v, fun i => Real.exp (-‖A (v i)‖ ^ 2) / Z, hv, fun i => by positivity, hsum, ?_⟩
  have h3 : ∀ i, Real.negMulLog (Real.exp (-‖A (v i)‖ ^ 2) / Z) =
      Real.exp (-‖A (v i)‖ ^ 2) / Z * ‖A (v i)‖ ^ 2 +
        Real.exp (-‖A (v i)‖ ^ 2) / Z * Real.log Z := fun i => by
    rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
    ring
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  have h4 : K < Real.log Z := (Real.lt_log_iff_exp_lt hZ0).2 h2
  linarith

variable [CompleteSpace H]

/-- **Step 2.** If `tr e^{-T_A} = ∞` for every `A ∈ 𝒜`, then some ensemble over `V` has infinite
entropy. -/
theorem exists_isEnsemble_entropy_eq_top (h : IsStateSpace j X)
    (hZ : ∀ A ∈ algebra X, gibbsSum j (j ∘ₗ A) 1 = ⊤) :
    ∃ ρ, IsEnsemble j X ρ ∧ vonNeumannEntropy ρ = ⊤ := by
  obtain ⟨B, hB, -, hmono, hdom⟩ := h.exists_seq_dominating
  -- the mixtures `ρₖ`, with entropy `S k` and `M_{B_k}(ρₖ) = M k`
  choose n v p hv hp hp1 hS using fun k : ℕ => exists_mixture_of_gibbsSum_eq_top
    (hZ _ (Subalgebra.smul_mem _ (hB k) ((2 : ℂ) ^ k))) ((4 : ℝ) ^ k)
  set S : ℕ → ℝ := fun k => ∑ i, Real.negMulLog (p k i) with hSdef
  set M : ℕ → ℝ := fun k => ∑ i, p k i * ‖j (B k (v k i))‖ ^ 2 with hMdef
  have hM0 : ∀ k, 0 ≤ M k := fun k => Finset.sum_nonneg fun i _ => by have := hp k i; positivity
  have hSM : ∀ k, 4 ^ k * (M k + 1) ≤ S k := fun k => by
    refine le_trans (le_of_eq ?_) (hS k)
    rw [mul_add, mul_one, hMdef, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, norm_smul, norm_pow, mul_pow,
      ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
    ring
  have hS0 : ∀ k, 0 < S k := fun k => lt_of_lt_of_le (by have := hM0 k; positivity) (hSM k)
  -- the weights `q k = 2^k / S k`
  set q : ℕ → ℝ := fun k => 2 ^ k / S k with hq
  have hq0 : ∀ k, 0 < q k := fun k => div_pos (by positivity) (hS0 k)
  have hqM : ∀ k, q k * (M k + 1) ≤ (1 / 2) ^ k := fun k => by
    rw [hq, div_mul_eq_mul_div, div_le_iff₀ (hS0 k), one_div, inv_pow, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    calc _ = 4 ^ k * (M k + 1) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          ring
      _ ≤ _ := hSM k
  have hgeo : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_two
  have hqs : Summable q := hgeo.of_nonneg_of_le (fun k => (hq0 k).le) fun k =>
    le_trans (by nlinarith [hq0 k, hM0 k]) (hqM k)
  set Q := ∑' k, q k with hQ
  have hQ0 : 0 < Q := hqs.tsum_pos (fun k => (hq0 k).le) 0 (hq0 0)
  -- the mixture
  set r : (Σ k, Fin (n k)) → ℝ := fun a => q a.1 / Q * p a.1 a.2 with hr
  have hr0 : ∀ a, 0 ≤ r a := fun a =>
    mul_nonneg (div_nonneg (hq0 _).le hQ0.le) (hp _ _).le
  have hrs : HasSum r 1 := by
    have h1 : HasSum (fun k => q k / Q) 1 := by
      rw [← div_self hQ0.ne']
      exact hqs.hasSum.div_const Q
    have h2 : ∀ k, HasSum (fun i => r ⟨k, i⟩) (q k / Q) := fun k => by
      have := (hasSum_fintype (p k)).mul_left (q k / Q)
      rwa [hp1, mul_one] at this
    have h3 : Summable r := (summable_sigma_of_nonneg hr0).2
      ⟨fun k => (h2 k).summable, h1.summable.congr fun k => (h2 k).tsum_eq.symm⟩
    have h4 := h3.hasSum.sigma h2
    exact h4.unique h1 ▸ h3.hasSum
  obtain ⟨ρ, hρ, hdec⟩ := exists_isDensityOperator_hasSum
    (φ := fun a : Σ k, Fin (n k) => j (v a.1 a.2)) (fun a => (hv a.1).1 a.2) hr0 hrs
  refine ⟨ρ, ⟨hρ, fun A hA => ?_⟩, ?_⟩
  · -- `M_A(ρ) < ∞`
    rw [h.meanSq_eq_tsum_of_mem hA hr0 hdec fun _ _ => rfl]
    obtain ⟨k₀, C, hC, hAC⟩ := hdom A hA
    have h0 : ∀ a, 0 ≤ r a * ‖j (A (v a.1 a.2))‖ ^ 2 := fun a =>
      mul_nonneg (hr0 a) (sq_nonneg _)
    have hsum : Summable fun a => r a * ‖j (A (v a.1 a.2))‖ ^ 2 := by
      refine (summable_sigma_of_nonneg h0).2 ⟨fun k => (hasSum_fintype _).summable, ?_⟩
      refine Summable.of_norm_bounded_eventually_nat (hgeo.mul_left (C ^ 2 / Q)) ?_
      filter_upwards [eventually_ge_atTop k₀] with k hk
      rw [tsum_fintype, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => h0 ⟨k, i⟩)]
      calc ∑ i, r ⟨k, i⟩ * ‖j (A (v k i))‖ ^ 2
          ≤ ∑ i, q k / Q * C ^ 2 * (p k i * ‖j (B k (v k i))‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ‖j (A (v k i))‖ ≤ C * ‖j (B k (v k i))‖ :=
              (hAC _).trans (mul_le_mul_of_nonneg_left (hmono _ hk) hC)
            have h2 := hr0 ⟨k, i⟩
            calc _ ≤ r ⟨k, i⟩ * (C * ‖j (B k (v k i))‖) ^ 2 := by gcongr
              _ = _ := by rw [hr]; ring
        _ = C ^ 2 / Q * (q k * M k) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ C ^ 2 / Q * (1 / 2) ^ k := by
            gcongr
            exact le_trans (by nlinarith [hq0 k]) (hqM k)
    refine ne_of_eq_of_ne (tsum_congr fun a => ?_) ((summable_iff_tsum_ofReal_ne_top h0).1 hsum)
    rw [ENNReal.ofReal_mul (hr0 a), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · -- `S(ρ) ≥ 2^k / (2 Q)` for every `k`
    have key : ∀ k : ℕ, ENNReal.ofReal (2 ^ k / (2 * Q)) ≤ vonNeumannEntropy ρ := fun k => by
      have hpk := hasSum_fintype (p k)
      rw [hp1] at hpk
      have hp1' : ∀ i, p k i ≤ 1 := fun i => le_hasSum hpk i fun l _ => (hp k l).le
      have hρk := isDensityOperator_tsum_smul_proj (hv k) (fun i => (hp k i).le) hpk
      have hSk := vonNeumannEntropy_tsum_smul_proj (hv k) (fun i => (hp k i).le) hpk
      rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        Real.negMulLog_nonneg (hp k i).le (hp1' i)] at hSk
      rw [tsum_fintype] at hρk
      have hqQ : q k / Q ≤ 1 := by
        rw [div_le_one₀ hQ0]
        exact hqs.le_tsum k fun l _ => (hq0 l).le
      have ht0 : 0 ≤ q k / Q / 2 := by have := hq0 k; positivity
      have h1 := hρk.mul_vonNeumannEntropy_le hρ ht0 (by linarith) fun x => ?_
      · rw [hSk, ← ENNReal.ofReal_mul ht0] at h1
        refine le_trans (le_of_eq ?_) h1
        congr 1
        rw [hq]
        have := (hS0 k).ne'
        field_simp
        rfl
      · -- the quadratic forms
        have h2 : HasSum (fun a => r a * ‖⟪j (v a.1 a.2), x⟫_ℂ‖ ^ 2) (⟪x, ρ x⟫_ℂ).re := by
          refine (Complex.hasSum_re ((hdec x).mapL (innerSL ℂ x))).congr_fun fun a => ?_
          rw [innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul,
            Wigner.inner_proj_apply, Complex.ofReal_re]
        have h3 : (⟪x, (∑ i, (p k i : ℂ) • Wigner.proj (j (v k i))) x⟫_ℂ).re =
            ∑ i, p k i * ‖⟪j (v k i), x⟫_ℂ‖ ^ 2 := by
          rw [_root_.sum_apply, inner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [_root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul, Wigner.inner_proj_apply,
            Complex.ofReal_re]
        have h4 := sum_le_hasSum (Finset.univ.map (Function.Embedding.sigmaMk k))
          (fun a _ => mul_nonneg (hr0 a) (sq_nonneg _)) h2
        rw [Finset.sum_map] at h4
        rw [h3]
        refine le_trans ?_ h4
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        change q k / Q / 2 * (p k i * ‖⟪j (v k i), x⟫_ℂ‖ ^ 2) ≤
          q k / Q * p k i * ‖⟪j (v k i), x⟫_ℂ‖ ^ 2
        have h5 : 0 ≤ p k i * ‖⟪j (v k i), x⟫_ℂ‖ ^ 2 := mul_nonneg (hp k i).le (sq_nonneg _)
        have h6 : 0 ≤ q k / Q := div_nonneg (hq0 k).le hQ0.le
        have h7 := mul_nonneg h6 h5
        rw [mul_assoc, div_mul_eq_mul_div]
        linarith
    refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c * (2 * Q)) one_lt_two
    refine le_trans ?_ (key k)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    exact hk.le

/-- **Theorem 9.** For a quantum vector space `V` the following are equivalent.
1. (a) Every ensemble over `V` has finite entropy;
2. (b) there is an `A ∈ 𝒜` with `tr e^{-T_A} < ∞`, where the trace is the supremum `gibbsSum`;
3. (b), with the eigenvalues of `T_A`: there is an `A ∈ 𝒜` such that `T_A = A* Ā` has a Hilbert
  basis of eigenvectors, with eigenvalues `ωₖ` for which `∑ₖ e^{-ωₖ} < ∞`. -/
theorem forall_entropy_ne_top_tfae (h : IsStateSpace j X) :
    [∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤,
      ∃ A ∈ algebra X, gibbsSum j (j ∘ₗ A) 1 ≠ ⊤,
      ∃ A ∈ algebra X, ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (ω : κ → ℝ),
        (closureOp j (j ∘ₗ A)).IsGramEigenbasis b ω ∧ Summable fun k => Real.exp (-ω k)].TFAE := by
  tfae_have 1 → 2 := fun h1 => by
    by_contra! h2
    obtain ⟨ρ, hρ, hS⟩ := exists_isEnsemble_entropy_eq_top h h2
    exact h1 ρ hρ hS
  tfae_have 2 → 3 := fun ⟨A, hA, hZ⟩ => by
    obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
    obtain ⟨w, b, ω, hb⟩ :=
      exists_isGramEigenbasis_of_gibbsSum_ne_top h.denseRange hB' zero_le_one hZ
    rw [gibbsSum_eq_partitionFn h.denseRange hB' zero_le_one hb] at hZ
    refine ⟨A, hA, w, b, ω, hb, (summable_iff_tsum_ofReal_ne_top fun k =>
      (Real.exp_pos _).le).2 ?_⟩
    simpa only [partitionFn, one_mul] using hZ
  tfae_have 3 → 2 := fun ⟨A, hA, κ, b, ω, hb, hs⟩ => by
    obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
    refine ⟨A, hA, ?_⟩
    rw [gibbsSum_eq_partitionFn h.denseRange hB' zero_le_one hb]
    simpa only [partitionFn, one_mul] using
      (summable_iff_tsum_ofReal_ne_top fun k => (Real.exp_pos _).le).1 hs
  tfae_have 2 → 1 := fun ⟨A, hA, hZ⟩ ρ hρ => by
    obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
    exact (toReal_entropy_le h.denseRange hB' zero_le_one hZ hρ.1 (hρ.2 A hA)).1
  tfae_finish

/-- **Theorem 9, the bound**: `S(ρ) ≤ M_A(ρ) + log Z` for every ensemble `ρ` over `V`, if
`Z = tr e^{-T_A} < ∞`. -/
theorem IsEnsemble.toReal_entropy_le (hρ : IsEnsemble j X ρ) (h : IsStateSpace j X)
    {A : Module.End ℂ V} (hA : A ∈ algebra X) (hZ : gibbsSum j (j ∘ₗ A) 1 ≠ ⊤) :
    (vonNeumannEntropy ρ).toReal ≤
      (meanSq j (j ∘ₗ A) ρ).toReal + Real.log (gibbsSum j (j ∘ₗ A) 1).toReal := by
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
  simpa using (QuantumEnsembles.toReal_entropy_le h.denseRange hB' zero_le_one hZ hρ.1
    (hρ.2 A hA)).2

end QuantumEnsembles
