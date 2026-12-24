/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteOrigin
public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction
public import SchwartzEnsembles.QuantumVectorSpace.FormComparison
public import SchwartzEnsembles.QuantumVectorSpace.InfiniteTrace
public import SchwartzEnsembles.QuantumVectorSpace.PowerLaw
public import SchwartzEnsembles.Thermal

/-!
# The hydrogen atom: the space of all powers of the energy and the distance

The abstract parts of Chapter 3 of the document "The hydrogen atom as an ensemble space"
(`QFT/hydrogen.tex`). The Hamiltonian of the atom as an operator in `L²(ℝ³)` is not in Lean. What
the analysis has to supply is collected in two structures, and this file proves what follows from
them.

**The space** (`IsConfined`). `N` is a closed symmetric operator with a Hilbert basis of
eigenvectors, and it lies above the oscillator `N₀ = a²P²/4ħ² + r²/a²`, as in Lemma 3.3. In the
document `N = H/E_h + (r/a)² e^(-a²/r²) + 2`. The space `V` of the states consists of the states in
the domain of all powers of `N`. That it is the space of the atom is Theorem 3.4, which is not in
Lean. The observables `Y i` are symmetric and continuous on `V`, and `N` is a polynomial in them. In
the document they are `H`, the positions `X̃ᵢ` that are blind at the nucleus, and their iterated
commutators.

**The time evolution** (`IsConfinedEvolution`). `U(t)` is a unitary group that maps `V` to `V` and
has the derivative `(iħ)⁻¹ H` at `t = 0`, in the norm of the Hilbert space, and every
`‖Nᵏ U(t) v‖` is bounded by some `f(t) ‖B v‖`, where `B` is a polynomial in the observables and `f`
is continuous. For the atom these bounds are Hunziker's theorem.

## Main results

* `IsConfined.isStateSpace`: `V` with the observables `Y` is a quantum vector space, from
  **Theorem 3.5 (1)**;
* `IsConfined.summable_inv_pow`, `IsConfined.not_summable_inv_pow`, `IsConfined.partitionFn_le`:
  **Theorem 3.7 (2)**. `tr N^{-p}` is finite exactly for `p > 3`, and
  `tr e^{-βN} ≤ (2 sinh (β/2))⁻³`;
* `toReal_entropy_le_of_energy_le`: **Theorem 3.7 (1)**, the bound on the entropy from the mean of
  `N₀`. This holds for all density operators;
* `IsConfined.isEnsemble_iff`, `IsConfined.exists_antitone_weight_le`: **Theorem 3.7 (3)**;
* `IsConfined.ensembleSpace`, `IsConfined.continuous_entropy`: **Corollary 3.8**, the ensembles over
  `V` form an ensemble space, on which the entropy is continuous;
* `isConfined_oscillator`: the assumptions of `IsConfined` can be satisfied;
* `exists_entropy_eq_top_of_bounded`: **Proposition 3.10**, the energy alone does not bound the
  entropy;
* `IsConfinedEvolution.hasDerivAt_orbit`, `IsConfinedEvolution.isSelfAdjoint`,
  `IsConfinedEvolution.unique`: **Theorem 3.13 (2) and (3)**;
* `IsConfinedEvolution.continuous_act`, `IsConfinedEvolution.act_mix`,
  `IsConfinedEvolution.entropy_act`: **Theorem 3.13 (4)**.

Proposition 3.12, on the size of the atom, is in
`SchwartzEnsembles.QuantumVectorSpace.WeightPropagation`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces SchwartzMap Convexity EnsembleSpace
open SchwartzEnsembles
open scoped InnerProductSpace ENNReal unitInterval

@[expose] public noncomputable section

namespace QuantumEnsembles.Hydrogen

universe u

/-! ### The entropy bound -/

section Entropy

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
  [Nonempty ι] {b₀ : HilbertBasis (ι → ℕ) ℂ H} {ρ : H →L[ℂ] H}

omit [Nonempty ι] in
/-- An oscillator with `d` degrees of freedom has the lowest value `d / 2`. -/
lemma card_div_two_le_oscillatorEigenvalue (α : ι → ℕ) :
    (Fintype.card ι : ℝ) / 2 ≤ oscillatorEigenvalue ι α := by
  have : (0 : ℝ) ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rw [oscillatorEigenvalue]
  linarith

omit [Nonempty ι] in
/-- The mean of an oscillator with `d` degrees of freedom is at least `d / 2`. -/
lemma card_div_two_le_energy (hρ : IsDensityOperator ρ) :
    ENNReal.ofReal (Fintype.card ι / 2) ≤ energy b₀ (oscillatorEigenvalue ι) ρ := by
  have h1 := hρ.posTrace_eq_one
  rw [ContinuousLinearMap.posTrace_eq_tsum hρ.nonneg b₀] at h1
  rw [← mul_one (ENNReal.ofReal _), ← h1, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  gcongr
  exact card_div_two_le_oscillatorEigenvalue α

/-- **Theorem 3.7 (1)**, for `d` degrees of freedom. Let `M` be a bound on the mean of an oscillator
`N₀` in the density operator `ρ`. Then the entropy of `ρ` is finite, and at most that of `d`
oscillators with the mean value `M / d` each. In the document `d = 3`, and
`M = E[H|ρ] / E_h + E[r²|ρ] / a² + 1`; with `ν = M / d - 1/2` the bound is
`d ((ν + 1) log (ν + 1) - ν log ν)`. -/
theorem toReal_entropy_le_of_energy_le (hρ : IsDensityOperator ρ) {M : ℝ}
    (hM : energy b₀ (oscillatorEigenvalue ι) ρ ≤ ENNReal.ofReal M) :
    vonNeumannEntropy ρ ≠ ⊤ ∧ (vonNeumannEntropy ρ).toReal ≤
      Fintype.card ι * modeEntropy (M / Fintype.card ι) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hE : energy b₀ (oscillatorEigenvalue ι) ρ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hZ : ∀ β > 0, Summable fun α : ι → ℕ => Real.exp (-(β * oscillatorEigenvalue ι α)) :=
    fun β hβ => (hasSum_exp_neg_mul_oscillatorEigenvalue hβ).summable
  have h0 := oscillatorEigenvalue_nonneg (ι := ι)
  refine ⟨vonNeumannEntropy_ne_top hρ h0 zero_le_one (hZ 1 one_pos) hE, ?_⟩
  have hM0 : (Fintype.card ι : ℝ) / 2 ≤ M := by
    have h1 := (card_div_two_le_energy (b₀ := b₀) hρ).trans hM
    by_contra! hlt
    exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt))
  have hM1 : 1 / 2 ≤ M / Fintype.card ι := by
    rw [le_div_iff₀ hd]
    linarith
  have hc : Tendsto (fun m => Fintype.card ι * modeEntropy m) (𝓝[>] (M / Fintype.card ι))
      (𝓝 (Fintype.card ι * modeEntropy (M / Fintype.card ι))) :=
    ((continuous_modeEntropy.tendsto _).mono_left nhdsWithin_le_nhds).const_mul _
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm1 : 1 / 2 < m := hM1.trans_lt hm
  have hm2 : (energy b₀ (oscillatorEigenvalue ι) ρ).toReal ≤ Fintype.card ι * m := by
    refine (ENNReal.toReal_le_of_le_ofReal (by linarith [hd]) hM).trans ?_
    rw [← div_le_iff₀' hd]
    exact (Set.mem_Ioi.1 hm).le
  have hβ := modeBeta_pos hm1
  rw [← modeBeta_mul_add_log hm1, ← tsum_exp_neg_mul_oscillatorEigenvalue hβ]
  refine (toReal_vonNeumannEntropy_le hρ h0 hβ.le (hZ _ hβ) hE).trans ?_
  gcongr

end Entropy

/-! ### The count of the oscillator in three dimensions -/

/-- The oscillator has finitely many states with `N₀ ≤ E`. -/
lemma finite_oscillatorEigenvalue_le (E : ℝ) :
    {α : Fin 3 → ℕ | oscillatorEigenvalue (Fin 3) α ≤ E}.Finite :=
  finite_setOf_le zero_le_one
    (partitionFn_ne_top (hasSum_exp_neg_mul_oscillatorEigenvalue one_pos).summable) E

/-- `tr (√2 N₀ + 2)^{-p}` is infinite for `p ≤ 3`. The operator is the upper one of the two
oscillators in Lemma 3.3. -/
lemma not_summable_oscillatorEigenvalue {p : ℕ} (hp : p ≤ 3) :
    ¬ Summable fun α : Fin 3 → ℕ => ((√2 * oscillatorEigenvalue (Fin 3) α + 2) ^ p)⁻¹ := by
  classical
  intro h
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 h (1 / 1331) (by norm_num)
  -- a cube of `n³` states, far away from the finite set `s`
  obtain ⟨n, hn, hns⟩ : ∃ n : ℕ, 1 ≤ n ∧ ∀ α ∈ s, α 0 < n := by
    refine ⟨s.sup (fun α => α 0) + 1, by omega, fun α hα => ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun α : Fin 3 → ℕ => α 0) hα)
  let t : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.Ico n (2 * n)
  have ht : Disjoint t s := Finset.disjoint_left.2 fun α hα hα' => by
    have := (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hα 0)).1
    have := hns α hα'
    omega
  have hcard : t.card = n ^ 3 := by
    simp [t, Fintype.card_piFinset, two_mul]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : ∀ α ∈ t, ((11 * n : ℝ) ^ 3)⁻¹ ≤
      ((√2 * oscillatorEigenvalue (Fin 3) α + 2) ^ p)⁻¹ := by
    intro α hα
    have h3 : ∀ i, (α i : ℝ) + 1 ≤ 2 * n := fun i => by
      exact_mod_cast (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hα i)).2
    have h4 : oscillatorEigenvalue (Fin 3) α ≤ 6 * n := by
      rw [oscillatorEigenvalue, Fin.sum_univ_three, Fintype.card_fin]
      push_cast
      linarith [h3 0, h3 1, h3 2]
    have h0 := oscillatorEigenvalue_nonneg α
    have h5 : √2 * oscillatorEigenvalue (Fin 3) α + 2 ≤ 11 * n := by
      nlinarith [mul_le_mul_of_nonneg_right h2 h0]
    have h6 : 1 ≤ √2 * oscillatorEigenvalue (Fin 3) α + 2 := by
      have : 0 ≤ √2 * oscillatorEigenvalue (Fin 3) α := by positivity
      linarith
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h6 hp).trans
      (pow_le_pow_left₀ (by positivity) h5 3))
  have h7 := Finset.sum_le_sum h1
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h7
  have h8 : ((n ^ 3 : ℕ) : ℝ) * ((11 * n : ℝ) ^ 3)⁻¹ = 1 / 1331 := by
    push_cast
    field_simp
    norm_num
  exact absurd (hs t ht) (not_lt.2 ((h8 ▸ h7).trans (le_abs_self _)))

/-! ### The space -/

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {κ : Type u} {ι : Type*}

/-- What the analysis of the atom supplies for the space of the states. -/
structure IsConfined (N : H →ₗ.[ℂ] H) (b : HilbertBasis κ ℂ H) (ν : κ → ℝ)
    (b₀ : HilbertBasis (Fin 3 → ℕ) ℂ H) (Y : ι → Module.End ℂ (powerSpace N)) : Prop where
  /-- `N` is closed. -/
  isClosed : N.IsClosed
  /-- `N` is symmetric. -/
  symm : N.IsFormalAdjoint N
  /-- `N` has a Hilbert basis of eigenvectors. -/
  isEigenbasis : N.IsEigenbasis b ν
  /-- `N₀ ≤ N`, where `N₀` is an oscillator in three dimensions (Lemma 3.3). -/
  oscillator_le (v : powerSpace N) :
    formValue b₀ (oscillatorEigenvalue (Fin 3)) (powerInclusion N v) ≤
      ENNReal.ofReal (⟪powerInclusion N v, powerInclusion N (powerShift N v)⟫_ℂ).re
  /-- The observables are symmetric. -/
  inner_obs (i : ι) (v w : powerSpace N) : ⟪powerInclusion N (Y i v), powerInclusion N w⟫_ℂ =
    ⟪powerInclusion N v, powerInclusion N (Y i w)⟫_ℂ
  /-- The observables are continuous on the space. -/
  continuous_obs (i : ι) :
    Continuous[topology (core (powerInclusion N)) fun _ : Unit => powerShift N,
      topology (core (powerInclusion N)) fun _ : Unit => powerShift N] (Y i)
  /-- `N` is a polynomial in the observables. -/
  mem_algebra : powerShift N ∈ algebra Y

namespace IsConfined

variable {N : H →ₗ.[ℂ] H} {b : HilbertBasis κ ℂ H} {ν : κ → ℝ} {b₀ : HilbertBasis (Fin 3 → ℕ) ℂ H}
  {Y : ι → Module.End ℂ (powerSpace N)} (h : IsConfined N b ν b₀ Y)
include h

/-- The values of `N` are at least `3/2`. -/
theorem three_halves_le (i : κ) : 3 / 2 ≤ ν i := by
  obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector h.isEigenbasis i
  have h1 := h.oscillator_le x
  have h2 := hxk 1
  rw [pow_one, pow_one] at h2
  rw [h2, hx, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
  have h3 : ENNReal.ofReal (3 / 2) ≤ formValue b₀ (oscillatorEigenvalue (Fin 3)) (b i) := by
    have h4 := tsum_enorm_inner_sq b₀ (b i)
    rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one, one_pow] at h4
    rw [← mul_one (ENNReal.ofReal _), ← h4, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun α => ?_
    gcongr
    simpa using card_div_two_le_oscillatorEigenvalue α
  have h5 := h3.trans h1
  by_contra! hlt
  refine absurd h5 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_))
  simpa using hlt

/-- `N₀ ≤ N` in the sense of quadratic forms, in all states. -/
theorem formLE : FormLE b₀ (oscillatorEigenvalue (Fin 3)) b ν := by
  choose v hv hvk using exists_powerInclusion_eq_eigenvector h.isEigenbasis
  refine formLE_of_forall (fun i => by linarith [h.three_halves_le i]) hv (fun i => ?_)
    h.oscillator_le
  simpa using hvk i 1

/-- `V` contains the eigenvectors of `N`, so it is dense. -/
lemma denseRange : DenseRange (powerInclusion N) := denseRange_powerInclusion h.isEigenbasis

/-- **Theorem 3.7 (2)**: `tr N^{-p}` is finite for `p > 3`. -/
theorem summable_inv_pow {p : ℕ} (hp : 3 < p) : Summable fun i => (ν i ^ p)⁻¹ :=
  h.formLE.summable_inv_pow oscillatorEigenvalue_pos (fun i => by linarith [h.three_halves_le i])
    finite_oscillatorEigenvalue_le (summable_inv_oscillatorEigenvalue_pow (by simpa using hp))

/-- **Theorem 3.7 (2)**: `tr N^{-p}` is infinite for `p ≤ 3`, if `N` lies below the oscillator
`√2 N₁ + 2`, as in Lemma 3.3. -/
theorem not_summable_inv_pow {b₁ : HilbertBasis (Fin 3 → ℕ) ℂ H}
    (h₁ : FormLE b ν b₁ fun α => √2 * oscillatorEigenvalue (Fin 3) α + 2) {p : ℕ} (hp : p ≤ 3) :
    ¬ Summable fun i => (ν i ^ p)⁻¹ := fun hs => by
  have hfin : ∀ E, {i | ν i ≤ E}.Finite := fun E =>
    (h.formLE.ncard_le (fun i => by linarith [h.three_halves_le i])
      finite_oscillatorEigenvalue_le E).1
  refine not_summable_oscillatorEigenvalue hp (h₁.summable_inv_pow
    (fun i => by linarith [h.three_halves_le i]) (fun α => ?_) hfin hs)
  have := oscillatorEigenvalue_nonneg α
  positivity

/-- **Theorem 3.7 (2)**: `tr e^{-βN} ≤ (2 sinh (β/2))⁻³`. -/
theorem partitionFn_le {β : ℝ} (hβ : 0 < β) :
    partitionFn ν β ≤ ENNReal.ofReal ((2 * Real.sinh (β / 2))⁻¹ ^ 3) := by
  have h1 := hasSum_exp_neg_mul_oscillatorEigenvalue (ι := Fin 3) hβ
  refine (h.formLE.partitionFn_le (fun i => by linarith [h.three_halves_le i])
    finite_oscillatorEigenvalue_le hβ.le).trans (le_of_eq ?_)
  rw [partitionFn, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) h1.summable,
    h1.tsum_eq, Fintype.card_fin]

lemma topology_eq : topology (core (powerInclusion N)) Y =
    topology (core (powerInclusion N)) fun _ : Unit => powerShift N :=
  topology_eq_of_continuous (fun _ => h.mem_algebra) h.continuous_obs

variable [CompleteSpace H] [SecondCountableTopology H]

lemma isStateSpace_unit : IsStateSpace (powerInclusion N) fun _ : Unit => powerShift N :=
  isStateSpace_powerSpace h.isClosed h.symm h.denseRange

/-- **Theorem 3.5 (1)**: `V` with the observables `Y` is a quantum vector space. -/
theorem isStateSpace : IsStateSpace (powerInclusion N) Y :=
  h.isStateSpace_unit.of_continuous h.inner_obs (fun _ => h.mem_algebra) h.continuous_obs

/-- `N` counts the states. -/
theorem isCountOperator :
    IsCountOperator (powerInclusion N) Y (powerShift N) b ν 4 where
  mem_algebra := h.mem_algebra
  symm := h.isStateSpace_unit.inner_obs ()
  pos i := by linarith [h.three_halves_le i]
  isEigenbasis i := by
    obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector h.isEigenbasis i
    have h1 := mem_graph_closureOp h.isStateSpace h.mem_algebra x
    have h2 := hxk 1
    rw [pow_one, pow_one] at h2
    rwa [hx, h2] at h1
  summable := h.summable_inv_pow (by norm_num)

theorem countCondition : CountCondition (powerInclusion N) Y :=
  ⟨powerShift N, κ, b, ν, 4, h.isCountOperator⟩

/-- All ensembles over `V` have finite entropy. -/
theorem entropyCondition : EntropyCondition (powerInclusion N) Y :=
  h.isStateSpace.entropyCondition_iff.2 fun _ hρ =>
    forall_entropy_ne_top_of_countCondition h.isStateSpace h.countCondition hρ

/-- The mean square of `c Nᵏ`. -/
lemma isGramEigenbasis (c : ℝ) (k : ℕ) : (closureOp (powerInclusion N) (powerInclusion N ∘ₗ
    ((c : ℂ) • powerShift N ^ k))).IsGramEigenbasis b fun i => (c * ν i ^ k) ^ 2 := by
  have hS := h.isStateSpace_unit
  have hsymm : ∀ v w, ⟪(powerInclusion N ∘ₗ ((c : ℂ) • powerShift N ^ k)) v, powerInclusion N w⟫_ℂ
      = ⟪powerInclusion N v, (powerInclusion N ∘ₗ ((c : ℂ) • powerShift N ^ k)) w⟫_ℂ := by
    intro v w
    have h1 : ∀ k v w, ⟪powerInclusion N ((powerShift N ^ k) v), powerInclusion N w⟫_ℂ =
        ⟪powerInclusion N v, powerInclusion N ((powerShift N ^ k) w)⟫_ℂ := by
      intro k
      induction k with
      | zero => intro v w; simp
      | succ k ih =>
        intro v w
        rw [pow_succ', mul_apply_eq_comp, hS.inner_obs (), ih, ← mul_apply_eq_comp, ← pow_succ,
          pow_succ']
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, h1]
  choose v hv hvk using exists_powerInclusion_eq_eigenvector h.isEigenbasis
  have hT := fun i => exists_mem_closureOp hS.denseRange hsymm (v i)
  refine (isClosed_closureOp hS.denseRange hsymm).isGramEigenbasis
    (v := fun i => ⟨powerInclusion N (v i), (hT i).1⟩) hv fun i y => ?_
  obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff hS.denseRange hsymm).1 ⟨y.2, rfl⟩
  have h2 : (powerInclusion N ∘ₗ ((c : ℂ) • powerShift N ^ k)) (v i) =
      ((c * ν i ^ k : ℝ) : ℂ) • b i := by
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hvk, smul_smul]
    push_cast
    rfl
  rw [(hT i).2, h2]
  refine tendsto_nhds_unique (tendsto_const_nhds.inner hu') ?_
  have h3 : ∀ n, ⟪((c * ν i ^ k : ℝ) : ℂ) • b i, (powerInclusion N ∘ₗ
      ((c : ℂ) • powerShift N ^ k)) (u n)⟫_ℂ =
        (((c * ν i ^ k) ^ 2 : ℝ) : ℂ) * ⟪b i, powerInclusion N (u n)⟫_ℂ := fun n => by
    rw [inner_smul_left, ← hv i, ← hsymm, h2, inner_smul_left, hv i, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [h3]
  exact (tendsto_const_nhds.inner hu).const_mul _

/-- The mean square of `c Nᵏ` in a density operator. -/
lemma meanSq_eq_energy (c : ℝ) (k : ℕ) {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    meanSq (powerInclusion N) (powerInclusion N ∘ₗ ((c : ℂ) • powerShift N ^ k)) ρ =
      energy b (fun i => (c * ν i ^ k) ^ 2) ρ := by
  obtain ⟨B', hB'⟩ := h.isStateSpace_unit.exists_formal_adjoint
    (Subalgebra.smul_mem _ (pow_mem_algebra (powerShift N) k) (c : ℂ))
  exact (energy_eq_meanSq h.denseRange hB' (h.isGramEigenbasis c k) hρ).symm

/-- The norms `‖Nᵏ v‖` increase with `k`, since `N ≥ 1`. -/
lemma monotone_norm_pow (v : powerSpace N) :
    Monotone fun k : ℕ => ‖powerInclusion N ((powerShift N ^ k) v)‖ := by
  have h1 : ∀ k : ℕ, ‖powerInclusion N ((powerShift N ^ k) v)‖ₑ ^ 2 =
      ∑' i, ENNReal.ofReal ((1 * ν i ^ k) ^ 2) * ‖⟪b i, powerInclusion N v⟫_ℂ‖ₑ ^ 2 := fun k => by
    obtain ⟨B', hB'⟩ := h.isStateSpace_unit.exists_formal_adjoint
      (Subalgebra.smul_mem _ (pow_mem_algebra (powerShift N) k) ((1 : ℝ) : ℂ))
    rw [← (h.isGramEigenbasis 1 k).enormSq_eq, enormSq_closureOp h.denseRange hB']
    simp
  intro k l hkl
  have h2 : ‖powerInclusion N ((powerShift N ^ k) v)‖ₑ ^ 2 ≤
      ‖powerInclusion N ((powerShift N ^ l) v)‖ₑ ^ 2 := by
    rw [h1, h1]
    refine tsum_le_tsum fun i => ?_
    have := h.three_halves_le i
    gcongr
    linarith
  exact eNorm_le_iff_norm_le.1 ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2)

/-- **Theorem 3.7 (3)**: the ensembles over `V` are the density operators in which every `Nᵏ` has a
finite mean. -/
theorem isEnsemble_iff {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    IsEnsemble (powerInclusion N) Y ρ ↔ ∀ k : ℕ, energy b (fun i => ν i ^ k) ρ ≠ ⊤ := by
  rw [isEnsemble_iff_of_topology_eq h.isStateSpace_unit h.isStateSpace h.topology_eq]
  constructor
  · intro hE k
    have h1 := hE.2 _ (pow_mem_algebra (powerShift N) k)
    have h2 := h.meanSq_eq_energy 1 k hρ
    rw [Complex.ofReal_one, one_smul] at h2
    rw [h2] at h1
    refine ne_top_of_le_ne_top h1 (tsum_le_tsum fun i => ?_)
    gcongr
    beta_reduce
    rw [one_mul]
    exact le_self_pow₀ (one_le_pow₀ (by linarith [h.three_halves_le i])) two_ne_zero
  · refine fun hE => ⟨hρ, fun A hA => ?_⟩
    obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hA
    set c : ℝ := ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖
    refine ne_top_of_le_ne_top ?_ (meanSq_mono (D := powerInclusion N ∘ₗ
      ((c : ℂ) • powerShift N ^ q.natDegree)) (fun v => ?_) ρ)
    · rw [h.meanSq_eq_energy c _ hρ]
      have h3 : energy b (fun i => (c * ν i ^ q.natDegree) ^ 2) ρ =
          ENNReal.ofReal (c ^ 2) * energy b (fun i => ν i ^ (q.natDegree * 2)) ρ := by
        rw [energy, energy, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [mul_pow, ← pow_mul, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      rw [h3]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE _)
    · refine (norm_aeval_le (j := powerInclusion N) q v).trans ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (h.monotone_norm_pow v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (norm_nonneg _)

/-- **Theorem 3.7 (3)**: the weights `p₀ ≥ p₁ ≥ …` of an ensemble over `V` decrease faster than any
power. -/
theorem exists_antitone_weight_le {ρ : H →L[ℂ] H} (hρ : IsEnsemble (powerInclusion N) Y ρ)
    (k : ℕ) : ∃ C : ℝ, ∀ (e : ℕ → H) (r : ℕ → ℝ), Orthonormal ℂ e →
      (∀ i, ρ (e i) = (r i : ℂ) • e i) → Antitone r → ∀ i, r i ≤ C / ((i : ℝ) + 1) ^ k :=
  h.isCountOperator.exists_antitone_weight_le h.isStateSpace hρ k

/-- **Corollary 3.8**: the ensembles over `V`, with the topology in which the means of the
observables are continuous, form an ensemble space in the sense of the book. -/
@[instance_reducible]
def ensembleSpace [Nontrivial H] :
    letI := h.isStateSpace.convexSpaceEnsembles
    EnsembleSpace (Ensembles (powerInclusion N) Y) :=
  h.isStateSpace.ensembleSpaceEnsembles h.entropyCondition

/-- **Corollary 3.8**: the entropy is continuous on the ensembles over `V`. -/
theorem continuous_entropy :
    Continuous fun ρ : Ensembles (powerInclusion N) Y => (vonNeumannEntropy ρ.1).toReal :=
  h.isStateSpace.continuous_entropy_ensembles h.entropyCondition

omit [SecondCountableTopology H] in
/-- **Theorem 3.7 (1)** for the ensembles over `V`: the entropy is bounded by the mean of `N`. -/
theorem toReal_entropy_le {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) {M : ℝ}
    (hM : energy b ν ρ ≤ ENNReal.ofReal M) : vonNeumannEntropy ρ ≠ ⊤ ∧
      (vonNeumannEntropy ρ).toReal ≤ 3 * modeEntropy (M / 3) := by
  simpa using toReal_entropy_le_of_energy_le (b₀ := b₀) hρ ((h.formLE.energy_le hρ).trans hM)

end IsConfined

/-- The assumptions can be satisfied: an oscillator `N₀` in three dimensions, with `N₀` as the only
observable, is an example. -/
theorem isConfined_oscillator {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {N : K →ₗ.[ℂ] K} (hN : N.IsClosed) (hsymm : N.IsFormalAdjoint N)
    {b₀ : HilbertBasis (Fin 3 → ℕ) ℂ K} (hb : N.IsEigenbasis b₀ (oscillatorEigenvalue (Fin 3))) :
    IsConfined N b₀ (oscillatorEigenvalue (Fin 3)) b₀ fun _ : Unit => powerShift N := by
  have hs : ∀ v w : powerSpace N, ⟪powerInclusion N (powerShift N v), powerInclusion N w⟫_ℂ =
      ⟪powerInclusion N v, powerInclusion N (powerShift N w)⟫_ℂ := fun v w => by
    obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph v)
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph w)
    simp only at hx hx' hy hy'
    rw [← hx, ← hx', ← hy, ← hy']
    exact hsymm x y
  refine ⟨hN, hsymm, hb, fun v => ?_, fun _ => hs, fun _ => ?_, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  · have h1 : ∀ α, ⟪b₀ α, powerInclusion N (powerShift N v)⟫_ℂ =
        (oscillatorEigenvalue (Fin 3) α : ℂ) * ⟪b₀ α, powerInclusion N v⟫_ℂ := fun α => by
      obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector hb α
      have h2 := hxk 1
      rw [pow_one, pow_one] at h2
      rw [← hx, ← hs, h2, inner_smul_left, Complex.conj_ofReal, hx]
    have h3 := Complex.hasSum_re (b₀.hasSum_inner_mul_inner (powerInclusion N v)
      (powerInclusion N (powerShift N v)))
    have h4 : ∀ α, (⟪powerInclusion N v, b₀ α⟫_ℂ *
        ⟪b₀ α, powerInclusion N (powerShift N v)⟫_ℂ).re =
          oscillatorEigenvalue (Fin 3) α * ‖⟪b₀ α, powerInclusion N v⟫_ℂ‖ ^ 2 := fun α => by
      rw [h1, mul_left_comm, ← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [h4] at h3
    rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun α => mul_nonneg (oscillatorEigenvalue_nonneg α) (sq_nonneg _)) h3.summable]
    refine le_of_eq (tsum_congr fun α => ?_)
    rw [ENNReal.ofReal_mul (oscillatorEigenvalue_nonneg α), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  · exact continuous_of_mem_algebra (Algebra.subset_adjoin ⟨(), rfl⟩)

/-! ### The energy alone -/

/-- **Proposition 3.10.** Let `T` (the Hamiltonian) have infinitely many orthonormal eigenvectors
`φᵢ` with energies in a bounded interval, as the bound states of the atom. Then there is a density
operator in which all powers of `T` have a finite mean square, and whose entropy is infinite. The
mean of every oscillator `N₀` in it is infinite; so the mean of `r²` is infinite as well. -/
theorem exists_entropy_eq_top_of_bounded [CompleteSpace H] [SecondCountableTopology H]
    {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) (hsymm : T.IsFormalAdjoint T)
    (hd : DenseRange (powerInclusion T)) {κ' : Type*} [Infinite κ'] {φ : κ' → H}
    (hφ : Orthonormal ℂ φ) {ε : κ' → ℝ} (hε : ∀ i, (φ i, (ε i : ℂ) • φ i) ∈ T.graph) {L : ℝ}
    (hL : ∀ i, |ε i| ≤ L) :
    ∃ ρ : H →L[ℂ] H, IsDensityOperator ρ ∧
      (∀ k : ℕ, meanSq (powerInclusion T) (powerInclusion T ∘ₗ powerShift T ^ k) ρ ≠ ⊤) ∧
      vonNeumannEntropy ρ = ⊤ ∧
      ∀ b₀ : HilbertBasis (Fin 3 → ℕ) ℂ H, energy b₀ (oscillatorEigenvalue (Fin 3)) ρ = ⊤ := by
  have hS := isStateSpace_powerSpace hT hsymm hd
  -- the eigenvectors as elements of the space
  let v : κ' → powerSpace T := fun i => ⟨fun k => (ε i : ℂ) ^ k • φ i, fun k => by
    have := T.graph.smul_mem ((ε i : ℂ) ^ k) (hε i)
    rwa [Prod.smul_mk, smul_smul, ← pow_succ] at this⟩
  have hv : ∀ i k, powerInclusion T ((powerShift T ^ k) (v i)) = (ε i : ℂ) ^ k • φ i :=
    fun i k => powerInclusion_pow k (v i)
  have hv0 : ∀ i, powerInclusion T (v i) = φ i := fun i => by simpa using hv i 0
  have hnot : ¬ EntropyCondition (powerInclusion T) fun _ : Unit => powerShift T := by
    rintro ⟨A, hA, hne⟩
    obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hA
    refine hne (gibbsSum_eq_top_of_orthonormal (v := v) zero_le_one (by simpa only [hv0] using hφ)
      (L := (∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ * L ^ k) ^ 2) fun i => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_aeval_le (j := powerInclusion T)
      (N := powerShift T) q (v i)).trans (Finset.sum_le_sum fun k _ => ?_)) 2
    rw [hv, norm_smul, hφ.1 i, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hL i) k) (norm_nonneg _)
  rw [hS.entropyCondition_iff] at hnot
  push Not at hnot
  obtain ⟨ρ, hρ, htop⟩ := hnot
  refine ⟨ρ, hρ.1, fun k => hρ.2 _ (pow_mem_algebra _ k), htop, fun b₀ => ?_⟩
  by_contra hE
  exact (toReal_entropy_le_of_energy_le (b₀ := b₀) hρ.1 (ENNReal.ofReal_toReal hE).ge).1 htop

/-! ### The time evolution -/

variable [CompleteSpace H]

/-- What the analysis of the atom supplies for the time evolution. -/
structure IsConfinedEvolution (ħ : ℝ) (N : H →ₗ.[ℂ] H) (Y : ι → Module.End ℂ (powerSpace N))
    (A : Module.End ℂ (powerSpace N)) (U : StronglyContinuousUnitaryGroup H) : Prop where
  /-- `U(t)` maps `V` to `V`, and `A` is its generator, in the norm of the Hilbert space. -/
  isGeneratedOn : IsGeneratedOn ħ (powerInclusion N) A U
  /-- The bounds of Theorem 3.13 (1), which are Hunziker's theorem. -/
  exists_norm_le (k : ℕ) : ∃ B ∈ algebra Y, ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t v w,
    powerInclusion N w = U t (powerInclusion N v) →
      ‖powerInclusion N ((powerShift N ^ k) w)‖ ≤ f t * ‖powerInclusion N (B v)‖

/-- **Theorem 3.13 (1)**, the step from `k = 0` to all `k`: since `Hᵏ` commutes with `U(t)`, a bound
for `U(t) v` gives a bound for `Hᵏ U(t) v`. -/
theorem apply_pow_le {V : Type*} [AddCommGroup V] [Module ℂ V] {j : V →ₗ[ℂ] H} {ħ : ℝ} (hħ : ħ ≠ 0)
    {A : Module.End ℂ V} {U : StronglyContinuousUnitaryGroup H} (hU : IsGeneratedOn ħ j A U)
    {t : ℝ} {F G : V → ℝ} (hFG : ∀ v w, j w = U t (j v) → F w ≤ G v) (k : ℕ) {v w : V}
    (hw : j w = U t (j v)) : F ((A ^ k) w) ≤ G ((A ^ k) v) := by
  refine hFG _ _ ?_
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hU.apply_apply hħ ih]

namespace IsConfinedEvolution

variable [SecondCountableTopology H] {N : H →ₗ.[ℂ] H} {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}
  {b₀ : HilbertBasis (Fin 3 → ℕ) ℂ H} {Y : ι → Module.End ℂ (powerSpace N)} {ħ : ℝ}
  {A : Module.End ℂ (powerSpace N)} {U : StronglyContinuousUnitaryGroup H}
  (hU : IsConfinedEvolution ħ N Y A U) (h : IsConfined N b ν b₀ Y)
include hU h

/-- The bounds for all polynomials in the observables. -/
theorem isControlledAction : IsControlledAction (powerInclusion N) Y (groupEquiv U) := by
  refine .of_continuous_bound (fun v => continuous_iff_continuousAt.2 fun t =>
    (hU.isGeneratedOn.hasDerivAt t v).continuousAt) hU.isGeneratedOn.exists_eq
    fun A' hA' => ?_
  obtain ⟨B, hB, hle⟩ := h.isStateSpace_unit.exists_norm_le_of_topology_eq h.topology_eq hA'
  obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hB
  choose C hC f hf hfC using hU.exists_norm_le
  obtain ⟨D, hD, hCD⟩ := h.isStateSpace.exists_dominating (Finset.range (q.natDegree + 1))
    fun k _ => hC k
  refine ⟨D, hD, fun t => ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ * |f k t|,
    continuous_finsetSum _ fun k _ => continuous_const.mul (hf k).abs, fun t v w hw => ?_⟩
  refine (hle w).trans ((norm_aeval_le (j := powerInclusion N) q w).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hfC k t v w hw).trans ?_) (norm_nonneg _)
  exact mul_le_mul (le_abs_self _) ((hCD v).2 k hk) (norm_nonneg _) (abs_nonneg _)

/-- **Theorem 3.13 (2)**: the orbits are differentiable in the topology of `V`, with the derivative
`(iħ)⁻¹ H U(t) v`. -/
theorem hasDerivAt_orbit (hħ : ħ ≠ 0) {v : powerSpace N} {w : ℝ → powerSpace N}
    (hw : ∀ t, powerInclusion N (w t) = U t (powerInclusion N v)) (t : ℝ)
    {D : Module.End ℂ (powerSpace N)} (hD : D ∈ algebra Y) :
    HasDerivAt (fun s => powerInclusion N (D (w s)))
      ((Complex.I * ħ)⁻¹ • powerInclusion N (D (A (w t)))) t :=
  hU.isGeneratedOn.hasDerivAt_orbit hħ (hU.isControlledAction h) h.isStateSpace hw t hD

omit [SecondCountableTopology H] in
/-- **Theorem 3.13 (3)**: the Hamiltonian on `V` is essentially self-adjoint. -/
theorem isSelfAdjoint (hħ : ħ ≠ 0) :
    IsSelfAdjoint (closureOp (powerInclusion N) (powerInclusion N ∘ₗ A)) :=
  hU.isGeneratedOn.isSelfAdjoint hħ h.denseRange

omit [SecondCountableTopology H] in
/-- **Theorem 3.13 (3)**: no other time evolution of `V` has the same generator. -/
theorem unique (hħ : ħ ≠ 0) {W : StronglyContinuousUnitaryGroup H}
    (hW : IsGeneratedOn ħ (powerInclusion N) A W) (t : ℝ) : U t = W t :=
  hU.isGeneratedOn.unique hħ h.denseRange hW t

/-- The evolution `ρ ↦ U(t) ρ U(t)†` of the ensembles over `V`. -/
def act (t : ℝ) (ρ : Ensembles (powerInclusion N) Y) : Ensembles (powerInclusion N) Y :=
  (hU.isControlledAction h).act h.isStateSpace t ρ

/-- **Theorem 3.13 (4)**: the evolution is continuous in `t` and `ρ`. -/
theorem continuous_act :
    Continuous fun q : ℝ × Ensembles (powerInclusion N) Y => hU.act h q.1 q.2 :=
  (hU.isControlledAction h).continuous_act h.isStateSpace

/-- **Theorem 3.13 (4)**: the evolution respects mixing. -/
theorem act_mix (t : ℝ) (p : I) (ρ τ : Ensembles (powerInclusion N) Y) :
    letI := h.isStateSpace.convexSpaceEnsembles
    hU.act h t (mix p ρ τ) = mix p (hU.act h t ρ) (hU.act h t τ) :=
  (hU.isControlledAction h).act_mix h.isStateSpace t p ρ τ

/-- **Theorem 3.13 (4)**: the evolution leaves the entropy unchanged. -/
theorem entropy_act (t : ℝ) (ρ : Ensembles (powerInclusion N) Y) :
    vonNeumannEntropy (hU.act h t ρ).1 = vonNeumannEntropy ρ.1 :=
  (hU.isControlledAction h).entropy_act h.isStateSpace t ρ

end IsConfinedEvolution

end QuantumEnsembles.Hydrogen
