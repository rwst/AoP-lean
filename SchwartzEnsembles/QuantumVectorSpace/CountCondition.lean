/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Growth
public import SchwartzEnsembles.QuantumVectorSpace.Observable

/-!
# What the count condition adds

Proposition 6 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`).
The *count condition* says that there are a positive generator `N` in the algebra `𝒜` of the
defining observables and an integer `p` with `tr N̄^{-p} < ∞`: the number of independent states with
`N ≤ E` grows at most like a power of `E`. If `V` satisfies it, then

1. a density operator `ρ` is an ensemble over `V` iff `ρ(H) ⊆ V`;
2. the weights `p₀ ≥ p₁ ≥ …` of an ensemble over `V` satisfy `pᵢ ≤ C_k (i+1)^{-k}` for every `k`.

It is not assumed that the powers of `N` generate the topology of `V`.

Here `tr N̄^{-p} < ∞` is stated with the eigenvalues: `N̄` has a Hilbert basis of eigenvectors, with
eigenvalues `νᵢ > 0` for which `∑ᵢ νᵢ^{-p} < ∞` (`IsCountOperator`).

**The proofs.** For item 1 the note uses that `N^p A ρ` is bounded, by the closed graph theorem, and
so does the proof here. For item 2 the note compares the eigenvalues of `ρ` with those of `N̄`. The
proof here is the one of `QuantumMechanics.exists_weight_le_of_summable`, without an ordering of the
eigenvalues.

## Main results

* `IsCountOperator.isEnsemble_iff`: item 1;
* `IsCountOperator.exists_weight_le`, `IsCountOperator.exists_antitone_weight_le`: item 2;
* `exists_summable_of_countCondition`: if `V` has the single defining observable `N`, and `N̄` has
  the eigenvalues `νᵢ`, then the count condition implies `∑ᵢ (1 + νᵢ)^{-q} < ∞` for some `q`. -/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `N ∈ 𝒜` is a positive generator with `tr N̄^{-p} < ∞`: it is symmetric, and its closure has the
Hilbert basis `bᵢ` of eigenvectors, with eigenvalues `νᵢ > 0` and `∑ᵢ νᵢ^{-p} < ∞`. -/
structure IsCountOperator (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (N : Module.End ℂ V)
    (b : HilbertBasis κ ℂ H) (ν : κ → ℝ) (p : ℕ) : Prop where
  mem_algebra : N ∈ algebra X
  symm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ
  pos : ∀ i, 0 < ν i
  isEigenbasis : (closureOp j (j ∘ₗ N)).IsEigenbasis b ν
  summable : Summable fun i => (ν i ^ p)⁻¹

/-- **The count condition**: some `N ∈ 𝒜` is a positive generator with `tr N̄^{-p} < ∞`, for some
`p`. -/
def CountCondition (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : Prop :=
  ∃ (N : Module.End ℂ V) (κ : Type u) (b : HilbertBasis κ ℂ H) (ν : κ → ℝ) (p : ℕ),
    IsCountOperator j X N b ν p

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {N : Module.End ℂ V} {b : HilbertBasis κ ℂ H}
  {ν : κ → ℝ} {p : ℕ} [CompleteSpace H] {ρ : H →L[ℂ] H}

/-- If `ρ(H) ⊆ V` and `G ∈ 𝒜`, then `G ρ` is a bounded operator on `H`, by the closed graph
theorem. -/
lemma exists_isProduct_of_forall_exists (h : IsStateSpace j X) (hV : ∀ ψ, ∃ v, j v = ρ ψ)
    {G : Module.End ℂ V} (hG : G ∈ algebra X) :
    ∃ S : H →L[ℂ] H, ∀ ψ w, j w = ρ ψ → S ψ = j (G w) := by
  obtain ⟨G', -, hadj⟩ := exists_adjoint h.inner_obs hG
  choose w hw using hV
  -- `j u = j u'` implies `j (G u) = j (G u')`
  have huniq : ∀ u u', j u = j u' → j (G u) = j (G u') := fun u u' huu =>
    h.denseRange.eq_of_inner_left ℂ fun x => by rw [hadj, hadj, huu]
  let S₀ : H →ₗ[ℂ] H :=
    { toFun := fun ψ => j (G (w ψ))
      map_add' := fun x y => by
        rw [← map_add, ← map_add]
        exact huniq _ _ (by rw [map_add, hw, hw, hw, map_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul, ← map_smul]
        exact huniq _ _ (by rw [map_smul, hw, hw, map_smul]) }
  have hcl : ∀ (x : ℕ → H) (ψ φ : H), Tendsto x atTop (𝓝 ψ) →
      Tendsto (S₀ ∘ x) atTop (𝓝 φ) → φ = S₀ ψ := fun x ψ φ hx hφ => by
    refine h.denseRange.eq_of_inner_left ℂ fun u => ?_
    have h1 := hφ.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j u))
    have h2 := ((ρ.continuous.tendsto _).comp hx).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := j (G' u)))
    have h3 : ∀ ψ, ⟪S₀ ψ, j u⟫_ℂ = ⟪ρ ψ, j (G' u)⟫_ℂ := fun ψ => by
      change ⟪j (G (w ψ)), j u⟫_ℂ = _
      rw [hadj, hw]
    rw [h3]
    exact tendsto_nhds_unique h1 (h2.congr fun n => (h3 _).symm)
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph hcl, fun ψ u hu => ?_⟩
  exact huniq _ _ (by rw [hw, hu])

namespace IsCountOperator

/-- **Proposition 6 (1).** If `V` satisfies the count condition, a density operator `ρ` is an
ensemble over `V` iff `ρ(H) ⊆ V`. -/
theorem isEnsemble_iff (hN : IsCountOperator j X N b ν p) (h : IsStateSpace j X)
    (hρ : IsDensityOperator ρ) : IsEnsemble j X ρ ↔ ∀ ψ, ∃ v, j v = ρ ψ := by
  refine ⟨fun hE => hE.exists_apply_eq h, fun hV => ?_⟩
  refine h.isEnsemble_of_isTraceClass hρ (fun v => hV (j v)) fun A hA => ?_
  -- `A ρ = N̄^{-p} (N^p A ρ)`
  obtain ⟨S, hS⟩ := exists_isProduct_of_forall_exists h hV
    (mul_mem (pow_mem hN.mem_algebra p) hA)
  have hs : Summable fun i => ‖(((ν i ^ p)⁻¹ : ℝ) : ℂ) • b i‖ * ‖b i‖ := by
    refine hN.summable.congr fun i => ?_
    have := (hN.pos i).le
    rw [norm_smul, b.orthonormal.1 i, mul_one, mul_one, Complex.norm_of_nonneg (by positivity)]
  obtain ⟨K, hK, hKψ, -, -⟩ := exists_hasSum_rankOne hs
  refine ⟨K * S, ?_, fun v w hw => ?_⟩
  · have h1 := isTraceClass_mul_mul (A := 1) (B := S) hK
    rwa [one_mul] at h1
  · refine b.ext_inner fun i => ?_
    have h1 : ⟪b i, K (S (j v))⟫_ℂ = (((ν i ^ p)⁻¹ : ℝ) : ℂ) * ⟪b i, S (j v)⟫_ℂ := by
      classical
      refine ((hKψ (S (j v))).mapL (innerSL ℂ (b i))).unique ?_
      refine (hasSum_ite_eq i ((((ν i ^ p)⁻¹ : ℝ) : ℂ) * ⟪b i, S (j v)⟫_ℂ)).congr_fun fun l => ?_
      rw [innerSL_apply_apply, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.1 b.orthonormal]
      by_cases hl : l = i
      · subst hl
        simp
        ring
      · simp [hl, Ne.symm hl]
    rw [mul_apply_eq_comp, h1, hS _ w hw, mul_apply_eq_comp,
      inner_eigenbasis_pow h hN.mem_algebra hN.symm hN.isEigenbasis, ← mul_assoc]
    have h2 : (ν i : ℂ) ^ p ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hN.pos i).ne')
    push_cast
    rw [inv_mul_cancel₀ h2, one_mul]

/-- **Proposition 6 (2).** The weights of an ensemble over `V` fall off faster than every power: for
every `k` there is a `C` such that `n ≥ 1` orthonormal eigenvectors have weights at least `q` only
if `q ≤ C n^{-k}`. -/
theorem exists_weight_le (hN : IsCountOperator j X N b ν p) (h : IsStateSpace j X)
    (hρ : IsEnsemble j X ρ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ' : Type*} (s : Finset κ') (e : κ' → H) (r : κ' → ℝ) (q : ℝ),
      s.Nonempty → Orthonormal ℂ e → (∀ i ∈ s, ρ (e i) = (r i : ℂ) • e i) → (∀ i ∈ s, q ≤ r i) →
        q * (s.card : ℝ) ^ k ≤ C := by
  refine exists_weight_le_of_summable b hρ.1.nonneg (u := fun i => ν i ^ p)
    (fun i => pow_pos (hN.pos i) p) hN.summable k ?_
  set m := p * k
  have hw0 : ∀ i, 0 ≤ (⟪b i, ρ (b i)⟫_ℂ).re := fun i =>
    ContinuousLinearMap.re_inner_apply_nonneg hρ.1.nonneg _
  obtain ⟨κ', _, r, v, -, hr, -, hdec⟩ := h.exists_decomposition hρ
  -- `∑ᵢ νᵢ^{2m} ⟨bᵢ, ρ bᵢ⟩ = M_{N^m}(ρ)`
  have h1 : energy b (fun i => (ν i ^ m) ^ 2) ρ = meanSq j (j ∘ₗ N ^ m) ρ := by
    rw [energy_eq_tsum (fun i => (hr i).le) hdec,
      h.meanSq_eq_tsum_of_mem (pow_mem hN.mem_algebra m) (fun i => (hr i).le) hdec fun _ _ => rfl]
    refine tsum_congr fun a => ?_
    rw [← tsum_enorm_inner_sq b]
    congr 1
    refine tsum_congr fun i => ?_
    have h2 : ‖(ν i : ℂ)‖ₑ = ENNReal.ofReal (ν i) := by
      rw [← ofReal_norm, Complex.norm_of_nonneg (hN.pos i).le]
    rw [inner_eigenbasis_pow h hN.mem_algebra hN.symm hN.isEigenbasis, eNorm_mul, eNorm_pow, h2,
      mul_pow, ENNReal.ofReal_pow (pow_nonneg (hN.pos i).le _), ENNReal.ofReal_pow (hN.pos i).le]
  have h2 : energy b (fun _ => 1) ρ ≠ ⊤ := by
    have h3 : energy b (fun _ => 1) ρ = 1 := by
      rw [← hρ.1.posTrace_eq_one, ContinuousLinearMap.posTrace_eq_tsum hρ.1.nonneg b]
      exact tsum_congr fun i => by rw [ENNReal.ofReal_one, one_mul]
    rw [h3]
    exact ENNReal.one_ne_top
  have hs1 := ENNReal.summable_toReal (h1 ▸ hρ.2 _ (pow_mem hN.mem_algebra m))
  have hs2 := ENNReal.summable_toReal h2
  refine (hs2.add hs1).of_nonneg_of_le (fun i => ?_) fun i => ?_
  · have := (hN.pos i).le
    exact mul_nonneg (by positivity) (hw0 i)
  · have h3 := sq_nonneg (ν i ^ m)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (hw0 i), ENNReal.toReal_ofReal h3, ← add_mul, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ν i ^ m - 1)]) (hw0 i)

/-- **Proposition 6 (2)**, for a sequence: if `e₀, e₁, …` are orthonormal eigenvectors of an
ensemble over `V` with weights `r₀ ≥ r₁ ≥ …`, then `rᵢ ≤ C (i+1)^{-k}`, with a `C` that depends only
on the ensemble and on `k`. -/
theorem exists_antitone_weight_le (hN : IsCountOperator j X N b ν p) (h : IsStateSpace j X)
    (hρ : IsEnsemble j X ρ) (k : ℕ) : ∃ C : ℝ, ∀ (e : ℕ → H) (r : ℕ → ℝ), Orthonormal ℂ e →
      (∀ i, ρ (e i) = (r i : ℂ) • e i) → Antitone r → ∀ i, r i ≤ C / ((i : ℝ) + 1) ^ k := by
  obtain ⟨C, -, hC⟩ := hN.exists_weight_le h hρ k
  refine ⟨C, fun e r he hev hr i => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have := hC (Finset.range (i + 1)) e r (r i) ⟨0, by simp⟩ he (fun l _ => hev l) fun l hl =>
    hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  simpa using this

end IsCountOperator

omit [CompleteSpace H] in
/-- **The count condition for a single defining observable** `N`. If `N̄` has the eigenbasis `bᵢ`
with the eigenvalues `νᵢ ≥ 0`, the count condition for any element of `𝒜` gives
`∑ᵢ (1 + νᵢ)^{-q} < ∞` for some `q`: every element of `𝒜` is a polynomial of `N`. -/
theorem exists_summable_of_countCondition (h : IsStateSpace j fun _ : Unit => N)
    (hν : ∀ i, 0 ≤ ν i) {v : κ → V} (hv : ∀ i, j (v i) = b i)
    (hev : ∀ i k, j ((N ^ k) (v i)) = (ν i : ℂ) ^ k • b i)
    (hc : CountCondition j fun _ : Unit => N) : ∃ q : ℕ, Summable fun i => ((1 + ν i) ^ q)⁻¹ := by
  obtain ⟨N', κ', b', ν', p, hN'⟩ := hc
  obtain ⟨P, rfl⟩ := mem_algebra_singleton.1 hN'.mem_algebra
  set d := P.natDegree
  set C := ∑ k ∈ Finset.range (d + 1), ‖P.coeff k‖ + 1
  have hC : 0 < C := by positivity
  -- `P(N) bᵢ = P(νᵢ) bᵢ`, with `|P(νᵢ)| ≤ C (1 + νᵢ)^d`
  have h1 : ∀ i, j (Polynomial.aeval N P (v i)) = P.eval (ν i : ℂ) • b i := fun i => by
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, Polynomial.eval_eq_sum_range,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, map_smul, hev, smul_smul]
  have h2 : ∀ i, ‖P.eval (ν i : ℂ)‖ ≤ C * (1 + ν i) ^ d := fun i => by
    have hi := hν i
    have h3 := norm_aeval_le (j := j) (N := N) P (v i)
    rw [h1, norm_smul, b.orthonormal.1 i, mul_one] at h3
    refine h3.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [hev, norm_smul, b.orthonormal.1 i, mul_one, norm_pow, Complex.norm_of_nonneg hi]
    gcongr
    exact (pow_le_pow_left₀ hi (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk')
  -- `ν'ₖ = P(νᵢ)` if `⟨b'ₖ, bᵢ⟩ ≠ 0`
  have h3 : ∀ i k, ⟪b' k, b i⟫_ℂ ≠ 0 → ν' k ≤ C * (1 + ν i) ^ d := fun i k hne => by
    have h4 := inner_eigenbasis_pow h hN'.mem_algebra hN'.symm hN'.isEigenbasis k 1 (v i)
    rw [pow_one, pow_one, h1, inner_smul_right, hv] at h4
    have h5 := mul_right_cancel₀ hne h4
    have h6 := h2 i
    rwa [h5, Complex.norm_of_nonneg (hN'.pos k).le] at h6
  refine ⟨d * p, ?_⟩
  have h0 : ∀ i, 0 ≤ ((1 + ν i) ^ (d * p))⁻¹ := fun i => by have := hν i; positivity
  have h0' : ∀ k, 0 ≤ (ν' k ^ p)⁻¹ := fun k => by have := (hN'.pos k).le; positivity
  rw [summable_iff_tsum_ofReal_ne_top h0]
  have hfin := (summable_iff_tsum_ofReal_ne_top h0').1 hN'.summable
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C ^ p)) hfin) ?_
  calc ∑' i, ENNReal.ofReal ((1 + ν i) ^ (d * p))⁻¹
      = ∑' i, ∑' k, ENNReal.ofReal ((1 + ν i) ^ (d * p))⁻¹ * ‖⟪b' k, b i⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_congr fun i => ?_
        rw [ENNReal.tsum_mul_left, tsum_enorm_inner_sq b', ← ofReal_norm, b.orthonormal.1 i]
        simp
    _ ≤ ∑' i, ∑' k, ENNReal.ofReal (C ^ p) * ENNReal.ofReal (ν' k ^ p)⁻¹ *
          ‖⟪b' k, b i⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_le_tsum fun i => tsum_le_tsum fun k => ?_
        by_cases hne : ⟪b' k, b i⟫_ℂ = 0
        · simp [hne]
        gcongr
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hi := hν i
        have h4 := pow_le_pow_left₀ (hN'.pos k).le (h3 i k hne) p
        have h5 : 0 < ν' k ^ p := pow_pos (hN'.pos k) p
        rw [mul_pow, ← pow_mul] at h4
        rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
          div_le_iff₀ (by positivity)]
        linarith
    _ = ENNReal.ofReal (C ^ p) * ∑' k, ENNReal.ofReal (ν' k ^ p)⁻¹ := by
        rw [tsum_comm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [ENNReal.tsum_mul_left]
        have h4 : ∑' i, ‖⟪b' k, b i⟫_ℂ‖ₑ ^ 2 = 1 := by
          have h5 : ∀ i, ‖⟪b' k, b i⟫_ℂ‖ₑ = ‖⟪b i, b' k⟫_ℂ‖ₑ := fun i => by
            rw [← ofReal_norm, norm_inner_symm, ofReal_norm]
          simp_rw [h5]
          rw [tsum_enorm_inner_sq b, ← ofReal_norm, b'.orthonormal.1 k]
          simp
        rw [h4, mul_one]

end QuantumEnsembles
