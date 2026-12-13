/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Entropy
public import SchwartzEnsembles.QuantumVectorSpace.PowerSpace

/-!
# How fast may the number of states grow?

Corollary 11 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`).
Let `N` be a positive generator in the algebra `𝒜` of a quantum vector space `V`, whose powers
generate the topology, such that every vector in the domain of all `N̄ᵏ` is in `V`. Let `n(E)` be
the number of independent states with `N ≤ E`. Every ensemble over `V` has finite entropy if and
only if there are `C` and `k` with

`log n(E) ≤ C Eᵏ` for all `E ≥ 1`.

"Generator" means that the closure `N̄` is self-adjoint. `n(E)` is the number of eigenvalues `≤ E`
in a Hilbert basis of eigenvectors of `N̄`. If `n(E)` is finite for every `E`, such a basis exists,
so its existence is a part of the condition. If all entropies are finite, the basis exists and the
bound holds in every such basis.

**The proof.** The note uses the spectral theorem for `N̄` and the min-max principle. Here the
eigenbasis is found as follows. The operator `R = (1 + N̄²)⁻¹` is bounded, commutes with `N̄`, and
maps `V` to itself. If `tr e^{-T_A} < ∞`, then `R^m` is compact for some `m`, because
`‖A R^m v‖ ≤ C ‖v‖`. So `R` is compact.

## Main results

* `exists_eigenbasis_of_forall_entropy_ne_top`: finite entropy gives an eigenbasis of `N̄`;
* `log_ncard_le_of_forall_entropy_ne_top`: finite entropy gives the bound;
* `forall_entropy_ne_top_of_log_ncard_le`: the bound gives finite entropy;
* `forall_entropy_ne_top_iff_log_ncard_le`: **Corollary 11**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {N : Module.End ℂ V}

/-! ### The bound gives finite entropy -/

/-- `e^{-β ν^{2k}}` is summable if the number of the `ν ≤ E` is at most `e^{C Eᵏ}`, `k ≥ 1`, and
`β = C 2ᵏ + 1`. -/
lemma partitionFn_ne_top_of_log_ncard_le {ν : κ → ℝ} (hν : ∀ i, 0 ≤ ν i) {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hk : k ≠ 0)
    (h : ∀ E : ℝ, 1 ≤ E → {i | ν i ≤ E}.Finite ∧ Real.log ({i | ν i ≤ E}.ncard) ≤ C * E ^ k) :
    partitionFn (fun i => (ν i ^ k) ^ 2) (C * 2 ^ k + 1) ≠ ⊤ := by
  set β := C * 2 ^ k + 1 with hβ
  have hβ0 : 0 ≤ β := by positivity
  -- sort the eigenvalues into the intervals `[n, n + 1)`
  let f : κ → ℕ := fun i => ⌊ν i⌋₊
  have hshell : ∀ n : ℕ, ∑' i : {i // f i = n}, ENNReal.ofReal (Real.exp (-(β * (ν i ^ k) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (C * 2 ^ k) * Real.exp (-(n : ℝ))) := by
    intro n
    have hE : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨hfin, hlog⟩ := h (n + 1) hE
    set s := hfin.toFinset
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsub : ∀ i : {i // f i = n}, i.1 ∈ s := fun i => by
      refine hfin.mem_toFinset.2 ?_
      have h1 := Nat.lt_floor_add_one (ν i)
      have h2 : ⌊ν i⌋₊ = n := i.2
      rw [h2] at h1
      exact h1.le
    have hterm : ∀ i : {i // f i = n}, ENNReal.ofReal (Real.exp (-(β * (ν i ^ k) ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))) := fun i => by
      have h1 : (n : ℝ) ≤ ν i := by
        have h2 : ⌊ν i⌋₊ = n := i.2
        exact (Nat.cast_le.2 h2.ge).trans (Nat.floor_le (hν i))
      gcongr
    have hcard : (s.card : ℝ) ≤ Real.exp (C * ((n : ℝ) + 1) ^ k) := by
      rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · rw [h0]
        simp [Real.exp_nonneg]
      · have h1 : (0 : ℝ) < s.card := by exact_mod_cast h0
        rw [← Real.log_le_iff_le_exp h1]
        rwa [Set.ncard_eq_toFinset_card _ hfin] at hlog
    calc _ ≤ ∑' i : {i // f i = n}, ENNReal.ofReal (Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))) :=
          tsum_le_tsum hterm
      _ ≤ ∑' i : s, ENNReal.ofReal (Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))) :=
          tsum_comp_le_tsum_of_injective (f := fun i : {i // f i = n} => (⟨i.1, hsub i⟩ : s))
            (fun a b hab => Subtype.ext (congrArg (fun x : s => x.1) hab))
            (fun _ => ENNReal.ofReal (Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))))
      _ = s.card * ENNReal.ofReal (Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ENNReal.ofReal (s.card * Real.exp (-(β * ((n : ℝ) ^ k) ^ 2))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
            simp only [Nat.cast_zero, zero_add, one_pow, mul_one, neg_zero, add_zero, hk, ne_eq,
              not_false_eq_true, zero_pow, two_ne_zero, mul_zero]
            nlinarith
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have h2 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * n ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by linarith) k
            have h3 : (n : ℝ) ≤ n ^ k := le_self_pow₀ hn1 hk
            have h4 : (n : ℝ) ^ k ≤ (n ^ k) ^ 2 := le_self_pow₀ (hn1.trans h3) two_ne_zero
            have h5 : C * ((n : ℝ) + 1) ^ k ≤ C * 2 ^ k * n ^ k := by
              rw [mul_assoc]
              gcongr
            have h6 : 0 ≤ C * 2 ^ k := by positivity
            have h7 := mul_le_mul_of_nonneg_left h4 h6
            rw [hβ]
            nlinarith
  have h1 : partitionFn (fun i => (ν i ^ k) ^ 2) β =
      ∑' n, ∑' i : {i // f i = n}, ENNReal.ofReal (Real.exp (-(β * (ν i ^ k) ^ 2))) := by
    rw [partitionFn, ← (Equiv.sigmaFiberEquiv f).tsum_eq, tsum_sigma']
    rfl
  rw [h1]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hshell)
  exact (summable_iff_tsum_ofReal_ne_top fun n => by positivity).1
    (Real.summable_exp_neg_nat.mul_left _)

/-- `⟨bᵢ, Nᵏ v⟩ = νᵢᵏ ⟨bᵢ, v⟩` for an eigenbasis of `N̄`. -/
lemma inner_eigenbasis_pow (h : IsStateSpace j X) (hN : N ∈ algebra X)
    (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ) {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}
    (hb : (closureOp j (j ∘ₗ N)).IsEigenbasis b ν) (i : κ) (k : ℕ) (v : V) :
    ⟪b i, j ((N ^ k) v)⟫_ℂ = (ν i : ℂ) ^ k * ⟪b i, j v⟫_ℂ := by
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hN
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (hb i)
  obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff h.denseRange hB').1 ⟨y.2, rfl⟩
  simp only at hy hy'
  rw [hy'] at hu'
  rw [hy] at hu
  have h1 : ∀ w, ⟪b i, j (N w)⟫_ℂ = (ν i : ℂ) * ⟪b i, j w⟫_ℂ := fun w => by
    have h2 := hu'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j w))
    have h3 := hu.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j (N w)))
    have h4 := tendsto_nhds_unique h3 (h2.congr fun n => hsymm _ _)
    rw [h4, inner_smul_left]
    simp
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, h1, ih, pow_succ']; ring

variable [CompleteSpace H]

/-- **Corollary 11, the growth condition is sufficient.** If `N̄` has a Hilbert basis of
eigenvectors with eigenvalues `νᵢ ≥ 0`, and `log n(E) ≤ C Eᵏ` for `E ≥ 1`, where `n(E)` is the
number of the `νᵢ ≤ E`, then every ensemble over `V` has finite entropy. This direction needs
neither that the powers of `N` generate the topology, nor that `V` contains the domain of all powers
of `N̄`. -/
theorem forall_entropy_ne_top_of_log_ncard_le (h : IsStateSpace j X) (hN : N ∈ algebra X)
    (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ) {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hb : (closureOp j (j ∘ₗ N)).IsEigenbasis b ν) {C : ℝ} {k : ℕ}
    (hC : ∀ E : ℝ, 1 ≤ E → {i | ν i ≤ E}.Finite ∧ Real.log ({i | ν i ≤ E}.ncard) ≤ C * E ^ k)
    {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) : vonNeumannEntropy ρ ≠ ⊤ := by
  -- replace `C`, `k` by `|C|`, `k + 1`
  have hC' : ∀ E : ℝ, 1 ≤ E → {i | ν i ≤ E}.Finite ∧
      Real.log ({i | ν i ≤ E}.ncard) ≤ |C| * E ^ (k + 1) := fun E hE => by
    refine ⟨(hC E hE).1, (hC E hE).2.trans ?_⟩
    have h1 : E ^ k ≤ E ^ (k + 1) := pow_le_pow_right₀ hE k.le_succ
    have h2 : 0 ≤ E ^ k := by positivity
    exact mul_le_mul (le_abs_self C) h1 h2 (abs_nonneg C)
  have hZ := partitionFn_ne_top_of_log_ncard_le hν (abs_nonneg C) k.succ_ne_zero hC'
  set β := |C| * 2 ^ (k + 1) + 1
  have hβ : 0 ≤ β := by positivity
  have hle : gibbsSum j (j ∘ₗ N ^ (k + 1)) β ≤ partitionFn (fun i => (ν i ^ (k + 1)) ^ 2) β := by
    refine gibbsSum_le_partitionFn (b := b) hβ (fun i => sq_nonneg _) fun v => le_of_eq ?_
    rw [LinearMap.comp_apply, ← tsum_enorm_inner_sq b]
    refine tsum_congr fun i => ?_
    have h1 : ‖(ν i : ℂ)‖ₑ = ENNReal.ofReal (ν i) := by
      rw [← ofReal_norm, Complex.norm_of_nonneg (hν i)]
    rw [inner_eigenbasis_pow h hN hsymm hb, eNorm_mul, eNorm_pow, h1, mul_pow,
      ENNReal.ofReal_pow (pow_nonneg (hν i) _), ENNReal.ofReal_pow (hν i)]
  have hmem := pow_mem hN (k + 1)
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hmem
  exact (toReal_entropy_le h.denseRange hB' hβ (ne_top_of_le_ne_top hZ hle) hρ.1
    (hρ.2 _ hmem)).1

/-! ### Finite entropy gives the bound -/

section Necessary

/-- The powers of `N` generate the topology of `V`. -/
def PowersGenerate (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (N : Module.End ℂ V) : Prop :=
  topology (core j) X = topology (core j) fun _ : Unit => N

omit [CompleteSpace H] in
/-- If the powers of `N` generate the topology, then `V` is a quantum vector space with the single
defining observable `N`. -/
lemma IsStateSpace.singleton (h : IsStateSpace j X)
    (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ) (hgen : PowersGenerate j X N) :
    IsStateSpace j fun _ : Unit => N where
  denseRange := h.denseRange
  inner_obs _ := hsymm
  completeSpace := by
    have h1 := h.completeSpace
    have h2 : uniformSpace (core j) X = uniformSpace (core j) fun _ : Unit => N := by
      let u := uniformSpace (core j) fun _ : Unit => N
      have : IsUniformAddGroup V := by
        rw [show u = _ from uniformSpace_core_eq]
        exact .comap (evalAlgebra j _)
      exact uniformSpace_eq _ _ hgen
    rwa [h2] at h1
  secondCountableTopology := by
    have h1 := h.secondCountableTopology
    rwa [show topology (core j) X = _ from hgen] at h1

omit [CompleteSpace H] in
/-- If the powers of `N` generate the topology, every `A ∈ 𝒜` is bounded by a polynomial of `N`. -/
lemma exists_polynomial_bound (h : IsStateSpace j X)
    (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ) (hgen : PowersGenerate j X N)
    {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ q : Polynomial ℂ, ∀ v, ‖j (A v)‖ ≤ ‖j (Polynomial.aeval N q v)‖ := by
  obtain ⟨B, hB, hAB⟩ := (h.singleton hsymm hgen).exists_norm_bound
    (seminormFamily (core j) X ⟨A, hA⟩) (by
      rw [← show topology (core j) X = _ from hgen]
      let := topology (core j) X
      exact (withSeminorms (core j) X).continuous_seminorm _)
  obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hB
  exact ⟨q, fun v => by simpa only [seminormFamily_core_apply] using hAB v⟩

variable (h : IsStateSpace j X) (hN : N ∈ algebra X)
  (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ)
  (hsa : IsSelfAdjoint (closureOp j (j ∘ₗ N)))
  (hdom : ∀ x : powerSpace (closureOp j (j ∘ₗ N)), ∃ v, j v = powerInclusion _ x)

include h hN

omit [CompleteSpace H] in
lemma mem_graph_closureOp (v : V) : (j v, j (N v)) ∈ (closureOp j (j ∘ₗ N)).graph := by
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hN
  obtain ⟨h1, h2⟩ := exists_mem_closureOp h.denseRange hB' v
  exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, h1⟩, rfl, h2⟩

omit [CompleteSpace H] in
/-- The vector `v ∈ V` that belongs to a sequence `x, N̄ x, N̄² x, …` has `Nᵏ v = N̄ᵏ x`. -/
lemma pow_eq_of_powerSpace (x : powerSpace (closureOp j (j ∘ₗ N))) {v : V}
    (hv : j v = powerInclusion _ x) (k : ℕ) : j ((N ^ k) v) = x.1 k := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := mem_graph_closureOp h hN ((N ^ k) v)
    rw [ih] at h1
    exact LinearPMap.mem_graph_snd_inj' _ h1 (x.2 k) rfl

include hsa hdom

/-- **`(1 + N̄²)⁻¹` maps `V` to itself**, and commutes with `N`. -/
lemma exists_regularization_eq (v : V) : ∃ u, ∀ k, j ((N ^ k) u) =
    (closureOp j (j ∘ₗ N)).regularization 1 (j ((N ^ k) v)) := by
  set R := (closureOp j (j ∘ₗ N)).regularization 1
  let x : powerSpace (closureOp j (j ∘ₗ N)) := ⟨fun k => R (j ((N ^ k) v)), fun k => by
    refine hsa.regularization_mem_graph one_pos ?_
    rw [pow_succ', mul_apply_eq_comp]
    exact mem_graph_closureOp h hN _⟩
  obtain ⟨u, hu⟩ := hdom x
  exact ⟨u, pow_eq_of_powerSpace h hN x hu⟩

/-- `‖Nᵏ Rᵐ v‖ ≤ ‖v‖` for `k ≤ m` and `R = (1 + N̄²)⁻¹`. -/
lemma exists_regularization_pow_eq (m : ℕ) (v : V) :
    ∃ u, j u = ((closureOp j (j ∘ₗ N)).regularization 1 ^ m) (j v) ∧
      ∀ k ≤ m, ‖j ((N ^ k) u)‖ ≤ ‖j v‖ := by
  set T := closureOp j (j ∘ₗ N)
  set R := T.regularization 1
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hN
  have hcl : T.IsClosed := isClosed_closureOp h.denseRange hB'
  have hR1 : ∀ z, ‖R z‖ ≤ ‖z‖ := hcl.norm_regularization_apply_le one_pos
  have hS1 : ∀ z, ‖T.approx 1 z‖ ≤ ‖z‖ := fun z => by
    have h1 := hcl.norm_regularization_sq_add one_pos z
    have h2 := (RCLike.re_le_norm ⟪z, T.regularization 1 z⟫_ℂ).trans (norm_inner_le_norm _ _)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [one_pow, one_mul] at h1
    nlinarith [sq_nonneg ‖T.regularization 1 z‖, hR1 z, norm_nonneg z, norm_nonneg (R z)]
  -- `uₘ` with `Nᵏ uₘ = Rᵐ Nᵏ v`
  have h1 : ∃ u, ∀ k, j ((N ^ k) u) = (R ^ m) (j ((N ^ k) v)) := by
    induction m with
    | zero => exact ⟨v, fun k => rfl⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨w, hw⟩ := exists_regularization_eq h hN hsa hdom u
      exact ⟨w, fun k => by rw [hw, hu, pow_succ', mul_apply_eq_comp]⟩
  obtain ⟨u, hu⟩ := h1
  refine ⟨u, hu 0, fun k hk => ?_⟩
  -- `R Nᵏ⁺¹ v = S Nᵏ v` with `S = N̄ R`, and `S` commutes with `R`
  have hstep : ∀ k, R (j ((N ^ (k + 1)) v)) = T.approx 1 (j ((N ^ k) v)) := fun k => by
    refine (hsa.approx_eq_regularization one_pos ?_).symm
    rw [pow_succ', mul_apply_eq_comp]
    exact mem_graph_closureOp h hN _
  have hcomm : ∀ z, R (T.approx 1 z) = T.approx 1 (R z) := fun z =>
    (hsa.approx_eq_regularization one_pos (LinearPMap.regularization_approx_mem_graph hsa one_pos
      z)).symm
  have hcommk : ∀ k z, (R ^ k) (T.approx 1 z) = T.approx 1 ((R ^ k) z) := fun k => by
    induction k with
    | zero => exact fun z => rfl
    | succ k ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp, ih, hcomm, mul_apply_eq_comp]
  have hkey : ∀ k, ‖(R ^ k) (j ((N ^ k) v))‖ ≤ ‖j v‖ := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [pow_succ R, mul_apply_eq_comp, hstep, hcommk]
      exact (hS1 _).trans ih
  have hRk : ∀ k z, ‖(R ^ k) z‖ ≤ ‖z‖ := fun k => by
    induction k with
    | zero => exact fun z => le_rfl
    | succ k ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp]
      exact (hR1 _).trans (ih z)
  rw [hu, ← Nat.sub_add_cancel hk, pow_add, mul_apply_eq_comp]
  exact (hRk _ _).trans (hkey k)

include hsymm

/-- **Finite entropy gives an eigenbasis of `N̄`.** -/
theorem exists_eigenbasis_of_forall_entropy_ne_top (hgen : PowersGenerate j X N)
    (hpos : ∀ v, 0 ≤ (⟪j v, j (N v)⟫_ℂ).re)
    (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (ν : w → ℝ), (∀ k, 0 ≤ ν k) ∧
      (closureOp j (j ∘ₗ N)).IsEigenbasis b ν := by
  set T := closureOp j (j ∘ₗ N)
  obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hN
  refine hsa.exists_isEigenbasis one_pos (fun x => ?_) ?_
  · -- `N̄ ≥ 0`
    obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff h.denseRange hB').1 ⟨x.2, rfl⟩
    exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hu.inner hu')) fun n => hpos _
  obtain ⟨A, hA, hZ⟩ := ((forall_entropy_ne_top_tfae h).out 1 2).1 hS
  obtain ⟨A', hA'⟩ := h.exists_formal_adjoint hA
  obtain ⟨_, b, ω, hb⟩ := exists_isGramEigenbasis_of_gibbsSum_ne_top h.denseRange hA' zero_le_one hZ
  rw [gibbsSum_eq_partitionFn h.denseRange hA' zero_le_one hb] at hZ
  obtain ⟨q, hq⟩ := exists_polynomial_bound h hsymm hgen hA
  set m := q.natDegree
  set C := ∑ k ∈ Finset.range (m + 1), ‖q.coeff k‖
  refine ContinuousLinearMap.isCompactOperator_of_pow (n := m)
    ((isClosed_closureOp h.denseRange hB').isSymmetric_regularization one_pos) ?_
  -- `Rᵐ` maps the unit ball to a set of bounded `‖x‖` and `‖Ā x‖`
  set R := T.regularization 1
  set M := max 1 C
  have hK := (hb.totallyBounded (finite_setOf_le zero_le_one hZ) M).closure.isCompact_of_isClosed
    isClosed_closure
  refine (isCompactOperator_iff_image_ball_subset_compact ((R ^ m : H →L[ℂ] H) : H →ₗ[ℂ] H)
    one_pos).2 ⟨_, hK, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ closure (Metric.ball (0 : H) 1 ∩ Set.range j) :=
    h.denseRange.open_subset_closure_inter Metric.isOpen_ball hz
  refine map_mem_closure (R ^ m).continuous hz' ?_
  rintro _ ⟨hv, v, rfl⟩
  have hv1 : ‖j v‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hv).le
  obtain ⟨u, hu, huk⟩ := exists_regularization_pow_eq h hN hsa hdom m v
  change (R ^ m) (j v) ∈ _
  rw [← hu]
  refine ⟨((huk 0 (Nat.zero_le _)).trans hv1).trans (le_max_left _ _), ?_⟩
  rw [enormSq_closureOp h.denseRange hA', ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  refine (hq u).trans ((norm_aeval_le q u).trans (le_trans ?_ (le_max_right _ _)))
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact mul_le_of_le_one_right (norm_nonneg _) ((huk k hk').trans hv1)

omit hsa in
/-- **Corollary 11, the growth condition is necessary.** If every ensemble over `V` has finite
entropy, then `log n(E) ≤ C Eᵏ` for `E ≥ 1`, where `n(E)` is the number of eigenvalues `≤ E` in any
Hilbert basis of eigenvectors of `N̄`. -/
theorem log_ncard_le_of_forall_entropy_ne_top (hgen : PowersGenerate j X N)
    (hS : ∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}
    (hν : ∀ i, 0 ≤ ν i) (hb : (closureOp j (j ∘ₗ N)).IsEigenbasis b ν) :
    ∃ (C : ℝ) (k : ℕ), ∀ E : ℝ, 1 ≤ E →
      {i | ν i ≤ E}.Finite ∧ Real.log ({i | ν i ≤ E}.ncard) ≤ C * E ^ k := by
  obtain ⟨A, hA, hZ⟩ := ((forall_entropy_ne_top_tfae h).out 1 2).1 hS
  obtain ⟨q, hq⟩ := exists_polynomial_bound h hsymm hgen hA
  set m := q.natDegree
  set C := ∑ k ∈ Finset.range (m + 1), ‖q.coeff k‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the eigenvectors are in `V`, with `Nᵏ vᵢ = νᵢᵏ vᵢ`
  have hV : ∀ i, ∃ v, j v = b i ∧ ∀ k, j ((N ^ k) v) = (ν i : ℂ) ^ k • b i := fun i => by
    let x : powerSpace (closureOp j (j ∘ₗ N)) := ⟨fun k => (ν i : ℂ) ^ k • b i, fun k => by
      have := (closureOp j (j ∘ₗ N)).graph.smul_mem ((ν i : ℂ) ^ k) (hb i)
      rw [Prod.smul_mk, smul_smul] at this
      change (_, (ν i : ℂ) ^ (k + 1) • b i) ∈ _
      rw [pow_succ]
      exact this⟩
    obtain ⟨v, hv⟩ := hdom x
    refine ⟨v, hv.trans ?_, pow_eq_of_powerSpace h hN x hv⟩
    change (ν i : ℂ) ^ 0 • b i = b i
    rw [pow_zero, one_smul]
  choose v hv hvk using hV
  have hbound : ∀ E : ℝ, 1 ≤ E → ∀ i, ν i ≤ E → ‖(j ∘ₗ A) (v i)‖ ^ 2 ≤ C ^ 2 * E ^ (2 * m) := by
    intro E hE i hi
    have h1 : ‖j (A (v i))‖ ≤ C * E ^ m := by
      refine (hq _).trans ((norm_aeval_le q _).trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [hvk, norm_smul, b.orthonormal.1 i, mul_one, norm_pow, Complex.norm_of_nonneg (hν i)]
      gcongr
      exact (pow_le_pow_left₀ (hν i) hi k).trans (pow_le_pow_right₀ hE hk')
    calc _ ≤ (C * E ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  have hon : Orthonormal ℂ fun i => j (v i) := by
    simpa only [hv] using b.orthonormal
  set Z := gibbsSum j (j ∘ₗ A) 1
  have hcard : ∀ E : ℝ, 1 ≤ E → ∀ s : Finset κ, (∀ i ∈ s, ν i ≤ E) →
      (s.card : ℝ) ≤ Real.exp (C ^ 2 * E ^ (2 * m)) * Z.toReal := fun E hE s hs => by
    have h1 := ENNReal.toReal_mono hZ (card_mul_exp_le_gibbsSum (A := j ∘ₗ A) zero_le_one s hon
      fun i hi => hbound E hE i (hs i hi))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    linarith
  refine ⟨C ^ 2 + |Real.log Z.toReal|, 2 * m, fun E hE => ?_⟩
  have hfin : {i | ν i ≤ E}.Finite := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (C ^ 2 * E ^ (2 * m)) * Z.toReal)
    by_contra hinf
    obtain ⟨s, hs, hsn⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq n
    have h1 := hcard E hE s fun i hi => hs hi
    rw [hsn] at h1
    exact absurd hn (not_lt.2 h1)
  refine ⟨hfin, ?_⟩
  have h1 := hcard E hE hfin.toFinset fun i hi => hfin.mem_toFinset.1 hi
  rw [← Set.ncard_eq_toFinset_card _ hfin] at h1
  have hE1 : 1 ≤ E ^ (2 * m) := one_le_pow₀ hE
  rcases Nat.eq_zero_or_pos {i | ν i ≤ E}.ncard with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have h2 : (0 : ℝ) < {i | ν i ≤ E}.ncard := by exact_mod_cast h0
    have hZ0 : 0 < Z.toReal := by
      by_contra hle
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (C ^ 2 * E ^ (2 * m))).le (not_lt.1 hle)
      linarith
    have h3 := Real.log_le_log h2 h1
    rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at h3
    have h4 : Real.log Z.toReal ≤ |Real.log Z.toReal| * E ^ (2 * m) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hE1)
    linarith

/-- **Corollary 11.** Let `N ∈ 𝒜` be a positive generator: `⟨v, N v⟩ ≥ 0` on `V`, and the closure
`N̄` is self-adjoint. Let the powers of `N` generate the topology of `V`, and let `V` contain every
vector in the domain of all `N̄ᵏ`. Then all ensembles over `V` have finite entropy iff `N̄` has a
Hilbert basis of eigenvectors, with eigenvalues `νᵢ ≥ 0`, and the number `n(E)` of the `νᵢ ≤ E` is
finite with `log n(E) ≤ C Eᵏ` for `E ≥ 1`, for some `C` and `k`. -/
theorem forall_entropy_ne_top_iff_log_ncard_le (hgen : PowersGenerate j X N)
    (hpos : ∀ v, 0 ≤ (⟪j v, j (N v)⟫_ℂ).re) :
    (∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) ↔
      ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (ν : κ → ℝ), (∀ i, 0 ≤ ν i) ∧
        (closureOp j (j ∘ₗ N)).IsEigenbasis b ν ∧ ∃ (C : ℝ) (k : ℕ), ∀ E : ℝ, 1 ≤ E →
          {i | ν i ≤ E}.Finite ∧ Real.log ({i | ν i ≤ E}.ncard) ≤ C * E ^ k := by
  constructor
  · intro hS
    obtain ⟨w, b, ν, hν, hb⟩ :=
      exists_eigenbasis_of_forall_entropy_ne_top h hN hsymm hsa hdom hgen hpos hS
    exact ⟨w, b, ν, hν, hb,
      log_ncard_le_of_forall_entropy_ne_top h hN hsymm hdom hgen hS hν hb⟩
  · rintro ⟨κ, b, ν, hν, hb, C, k, hC⟩ ρ hρ
    exact forall_entropy_ne_top_of_log_ncard_le h hN hsymm hν hb hC hρ

end Necessary

end QuantumEnsembles
