/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.LocallyConvex.Nuclear
public import ForMathlib.Analysis.SpecificLimits.CountPow
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalSpace

/-!
# The power law for the number of states

Lemma 15 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Let `V` be a quantum vector space with a full generator `K`, and let
`n_K(E)` be the number of independent states with `K ≤ E`. If `V`, *or any larger quantum vector
space* with the same inner product and the same Hilbert completion, satisfies the count condition,
then `n_K(E)` is bounded by a power of `E`. Conversely, if `n_K(E)` is bounded in this way, `V`
satisfies the count condition.

For the space `diagonalSpace a` of a diagonal observable, the count condition is equivalent to
`∑ᵢ (1 + aᵢ)⁻ᵖ < ∞` for some `p`, and so is nuclearity.

**The proof.** The note uses the closed graph theorem for the inclusion of `V` in the larger space
`V'`, and the min-max principle. Here a power of the count operator `Q` of `V'` is seen as an
observable on `V`, with values in the Hilbert space. Such an observable is bounded by an element of
the algebra of `V`, because `V` is barrelled. The completeness of `V'` is not used.

## Main results

* `IsFullGenerator.exists_summable_of_countCondition`, `IsFullGenerator.exists_ncard_le`:
  **Lemma 15**, the count condition for a larger space;
* `IsFullGenerator.countCondition_of_summable`, `IsFullGenerator.countCondition_of_ncard_le`:
  **Lemma 15**, the converse;
* `countCondition_diagonal_iff`: the count condition for `diagonalSpace a`;
* `isNuclearSpace_diagonal_iff`: nuclearity of `diagonalSpace a`;
* `forall_entropy_ne_top_of_countCondition`: the count condition gives finite entropy.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V V' : Type*} {H : Type u} {ι ι' : Type*} {κ : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {j' : V' →ₗ[ℂ] H} {X' : ι' → Module.End ℂ V'}
  {Δ : Module.End ℂ V} {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}

/-- Under the count condition all ensembles have finite entropy. -/
theorem forall_entropy_ne_top_of_countCondition (h : IsStateSpace j X) (hc : CountCondition j X)
    {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) : vonNeumannEntropy ρ ≠ ⊤ := by
  obtain ⟨N, κ', b', ν', p, hN⟩ := hc
  obtain ⟨C, hC⟩ := IsFullGenerator.exists_log_ncard_le hN
  exact forall_entropy_ne_top_of_log_ncard_le h hN.mem_algebra hN.symm (fun l => (hN.pos l).le)
    hN.isEigenbasis hC hρ

namespace IsFullGenerator

/-- **Lemma 15.** Let `Δ` be a full generator of `V` with the eigenvalues `νᵢ`. Let `V'` be a
quantum vector space with the same inner product and Hilbert completion that contains `V`; the
inclusion is `i`. If `V'` satisfies the count condition, then `∑ᵢ νᵢ⁻ᵏ < ∞` for some `k`. -/
theorem exists_summable_of_countCondition (hΔ : IsFullGenerator j X Δ) (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) (h' : IsStateSpace j' X') (i : V →ₗ[ℂ] V')
    (hi : ∀ v, j' (i v) = j v) (hc : CountCondition j' X') :
    ∃ k : ℕ, Summable fun l => (ν l ^ k)⁻¹ := by
  obtain ⟨Q, κ', b', ν', p, hQ⟩ := hc
  -- `Qᵖ`, as an observable on `V`
  have hsymm : ∀ (p : ℕ) v w, ⟪j' ((Q ^ p) v), j' w⟫_ℂ = ⟪j' v, j' ((Q ^ p) w)⟫_ℂ := fun p => by
    induction p with
    | zero => exact fun v w => rfl
    | succ p ih =>
      intro v w
      rw [pow_succ', mul_apply_eq_comp, hQ.symm, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
  have hobs : IsObservable j (j' ∘ₗ (Q ^ p) ∘ₗ i) := fun v w => by
    simp only [LinearMap.comp_apply]
    rw [← hi v, ← hi w, hsymm]
  obtain ⟨B, hB, hQB⟩ := hobs.exists_norm_le h
  obtain ⟨k, C, hC, hBC⟩ := hΔ.exists_norm_le_pow h hB
  choose v hv hvk using hΔ.exists_eigenvector h hb
  have hν : ∀ l, 0 < ν l := fun l => zero_lt_one.trans_le (hΔ.one_le_eigenvalue h hb l)
  have h1 := hQ.tsum_inv_pow_le h' hν (v := fun l => i (v l)) (fun l => (hi _).trans (hv l)) hC
    (k := k) fun l => by
      refine ((hQB (v l)).trans (hBC (v l))).trans (le_of_eq ?_)
      rw [hvk, norm_smul, b.orthonormal.1 l, mul_one, norm_pow, Complex.norm_of_nonneg (hν l).le]
  refine ⟨k, (summable_iff_tsum_ofReal_ne_top fun l => (inv_pos.2 (pow_pos (hν l) k)).le).2 ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h1
  exact (summable_iff_tsum_ofReal_ne_top
    fun l => (inv_pos.2 (pow_pos (hQ.pos l) p)).le).1 hQ.summable

/-- **Lemma 15**, with the number of states: if `V' ⊇ V` satisfies the count condition, the number
of independent states with `Δ ≤ E` is bounded by a power of `E`. -/
theorem exists_ncard_le (hΔ : IsFullGenerator j X Δ) (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) (h' : IsStateSpace j' X') (i : V →ₗ[ℂ] V')
    (hi : ∀ v, j' (i v) = j v) (hc : CountCondition j' X') :
    ∃ (C : ℝ) (p : ℕ), ∀ E : ℝ, 1 ≤ E →
      {l | ν l ≤ E}.Finite ∧ ({l | ν l ≤ E}.ncard : ℝ) ≤ C * E ^ p :=
  (exists_summable_inv_pow_iff (hΔ.one_le_eigenvalue h hb)).1
    (hΔ.exists_summable_of_countCondition h hb h' i hi hc)

/-- **Lemma 15, the converse**: `V` satisfies the count condition if `∑ᵢ νᵢ⁻ᵖ < ∞`. -/
theorem countCondition_of_summable (hΔ : IsFullGenerator j X Δ) (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) {p : ℕ} (hs : Summable fun l => (ν l ^ p)⁻¹) :
    CountCondition j X :=
  ⟨Δ, κ, b, ν, p, hΔ.mem_algebra, hΔ.symm,
    fun l => zero_lt_one.trans_le (hΔ.one_le_eigenvalue h hb l), hb, hs⟩

/-- **Lemma 15, the converse**, with the number of states. -/
theorem countCondition_of_ncard_le (hΔ : IsFullGenerator j X Δ) (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) {C : ℝ} {p : ℕ} (hC : ∀ E : ℝ, 1 ≤ E →
      {l | ν l ≤ E}.Finite ∧ ({l | ν l ≤ E}.ncard : ℝ) ≤ C * E ^ p) : CountCondition j X :=
  hΔ.countCondition_of_summable h hb
    (summable_inv_pow_of_ncard_setOf_le_le (hΔ.one_le_eigenvalue h hb) hC)

end IsFullGenerator

/-! ### Diagonal observables -/

open diagonalSpace

variable {a : κ → ℝ} [Countable κ] {Y : ι → Module.End ℂ (diagonalSpace a)}

/-- **The count condition for a diagonal observable** `K` with the values `aᵢ ≥ 0`: it holds if and
only if `∑ᵢ (1 + aᵢ)⁻ᵖ < ∞` for some `p`. Other defining observables are allowed, if they define the
same topology. -/
theorem countCondition_diagonal_iff (ha : ∀ i, 0 ≤ a i) (hY : IsStateSpace (diagonalInclusion a) Y)
    (hK : diagonalOp a ∈ algebra Y) (ht : topology (core (diagonalInclusion a)) Y =
      topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a) :
    CountCondition (diagonalInclusion a) Y ↔ ∃ p : ℕ, Summable fun i => ((1 + a i) ^ p)⁻¹ := by
  have hΔ := (isFullGenerator_diagonal ha).of_topology_eq (add_mem (one_mem _) hK) ht
  exact ⟨hΔ.exists_summable_of_countCondition hY isEigenbasis_closureOp_one_add hY LinearMap.id
    fun _ => rfl, fun ⟨_, hs⟩ => hΔ.countCondition_of_summable hY isEigenbasis_closureOp_one_add hs⟩

omit [Countable κ] in
/-- The norm of `(1 + K)ᵏ |i⟩`. -/
lemma norm_one_add_pow_basisState (ha : ∀ i, 0 ≤ a i) (k : ℕ) (i : κ) :
    ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) (basisState a i))‖ = (1 + a i) ^ k := by
  classical
  have h1 : diagonalInclusion a (((1 + diagonalOp a) ^ k) (basisState a i)) =
      (((1 + a i : ℝ) : ℂ) ^ k) • diagonalBasis κ i := by
    refine lp.ext (funext fun l => ?_)
    change coeff _ l = _
    rw [coeff_one_add_pow, coeff_basisState, diagonalBasis_apply, ← lp.single_smul, lp.single_apply,
      Pi.single_apply]
    split_ifs with h
    · rw [h]
      simp
    · simp
  rw [h1, norm_smul, (diagonalBasis κ).orthonormal.1 i, mul_one, norm_pow,
    Complex.norm_of_nonneg (by linarith [ha i])]

omit [Countable κ] in
/-- `‖x‖ ≤ ∑ᵢ |xᵢ|` in `ℓ²`, if the sum converges. -/
lemma norm_le_tsum_norm_apply {x : ℓ²(κ, ℂ)} (hx : Summable fun i => ‖x i‖) :
    ‖x‖ ≤ ∑' i, ‖x i‖ := by
  classical
  have h1 := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
  have h2 : ∀ i, ‖(lp.single 2 i (x i) : ℓ²(κ, ℂ))‖ = ‖x i‖ := fun i =>
    lp.norm_single (E := fun _ : κ => ℂ) (p := 2) (by norm_num) i (x i)
  calc ‖x‖ = ‖∑' i, (lp.single 2 i (x i) : ℓ²(κ, ℂ))‖ := by rw [h1.tsum_eq]
    _ ≤ ∑' i, ‖(lp.single 2 i (x i) : ℓ²(κ, ℂ))‖ :=
        norm_tsum_le_tsum_norm (by simpa only [h2] using hx)
    _ = _ := tsum_congr h2

/-- **Nuclearity of the space of a diagonal observable**: the space `V` of the states on which all
powers of `K` are finite is nuclear if and only if `∑ᵢ (1 + aᵢ)⁻ᵖ < ∞` for some `p`. -/
theorem isNuclearSpace_diagonal_iff (ha : ∀ i, 0 ≤ a i) :
    @IsNuclearSpace ℂ (diagonalSpace a) _ _ _
      (topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a) ↔
        ∃ p : ℕ, Summable fun i => ((1 + a i) ^ p)⁻¹ := by
  let t := topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
  have h1 : ∀ i, 0 < 1 + a i := fun i => by linarith [ha i]
  have hV := isStateSpace_diagonal (a := a)
  have hΔ := isFullGenerator_diagonal ha
  -- the semi-norms `C ‖(1 + K)ᵏ x‖`
  let P : ℕ → Seminorm ℂ (diagonalSpace a) := fun k =>
    (normSeminorm ℂ ℓ²(κ, ℂ)).comp (diagonalInclusion a ∘ₗ (1 + diagonalOp a) ^ k)
  have hP : ∀ k x, P k x = ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) x)‖ := fun _ _ => rfl
  have hPc : ∀ k, Continuous (P k) := fun k => by
    have h2 := (withSeminorms (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a)
      |>.continuous_seminorm ⟨_, pow_mem one_add_mem_algebra k⟩
    refine h2.congr fun x => ?_
    rw [seminormFamily_core_apply, hP]
  have hbound : ∀ q : Seminorm ℂ (diagonalSpace a), Continuous q →
      ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ x, q x ≤ C * P k x := fun q hq => by
    obtain ⟨B, hB, hqB⟩ := hV.exists_norm_bound q hq
    obtain ⟨k, C, hC, hBC⟩ := hΔ.exists_norm_le_pow hV hB
    exact ⟨k, C, hC, fun x => (hqB x).trans (hBC x)⟩
  constructor
  · intro hnuc
    obtain ⟨q, f, c, hq, hf, hc0, hc, hpx⟩ := hnuc (P 0) (hPc 0)
    obtain ⟨m, C, hC, hqC⟩ := hbound q hq
    refine ⟨2 * m, ?_⟩
    set S := ∑' n, c n
    have hS : 0 ≤ S := tsum_nonneg hc0
    let d : κ → ℝ := fun i => ((1 + a i) ^ m)⁻¹
    have hd : ∀ i, 0 < d i := fun i => inv_pos.2 (pow_pos (h1 i) m)
    -- Bessel's inequality for the functional `fₙ`, bounded by `C ‖(1 + K)ᵐ x‖`
    have hbessel : ∀ (s : Finset κ) n, ∑ i ∈ s, (d i * ‖f n (basisState a i)‖) ^ 2 ≤ C ^ 2 := by
      intro s n
      set A := ∑ i ∈ s, (d i * ‖f n (basisState a i)‖) ^ 2
      have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      let x : diagonalSpace a :=
        ∑ i ∈ s, (((d i ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (f n (basisState a i))) • basisState a i
      have hfx : f n x = (A : ℂ) := by
        simp only [x, map_sum, map_smul, smul_eq_mul, A]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Complex.conj_mul']
        ring
      have hPx : P m x ^ 2 = A := by
        have h2 : diagonalInclusion a (((1 + diagonalOp a) ^ m) x) =
            ∑ i ∈ s, ((d i : ℂ) * (starRingEnd ℂ) (f n (basisState a i))) • diagonalBasis κ i := by
          classical
          refine lp.ext (funext fun l => ?_)
          change coeff _ l = _
          rw [coeff_one_add_pow, coeff_sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_smul, coeff_basisState, diagonalBasis_apply, ← lp.single_smul, lp.single_apply,
            Pi.single_apply]
          split_ifs with h
          · subst h
            have h3 : ((1 + a l : ℝ) : ℂ) ^ m ≠ 0 :=
              pow_ne_zero _ (Complex.ofReal_ne_zero.2 (h1 l).ne')
            simp only [d, smul_eq_mul, mul_one]
            push_cast at h3 ⊢
            field_simp
          · simp
        have h3 := (diagonalBasis κ).orthonormal.inner_sum
          (fun i => (d i : ℂ) * (starRingEnd ℂ) (f n (basisState a i)))
            (fun i => (d i : ℂ) * (starRingEnd ℂ) (f n (basisState a i))) s
        rw [inner_self_eq_norm_sq_to_K] at h3
        rw [hP, h2]
        have h4 : ∀ i, (starRingEnd ℂ) ((d i : ℂ) * (starRingEnd ℂ) (f n (basisState a i))) *
            ((d i : ℂ) * (starRingEnd ℂ) (f n (basisState a i))) =
              (((d i * ‖f n (basisState a i)‖) ^ 2 : ℝ) : ℂ) := fun i => by
          rw [Complex.conj_mul', norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (hd i).le]
          push_cast
          rfl
        simp only [h4] at h3
        refine Complex.ofReal_injective ?_
        rw [Complex.ofReal_pow, Complex.ofReal_sum]
        exact h3
      have h2 : A ≤ C * P m x := by
        have h3 := (hf n x).trans (hqC x)
        rwa [hfx, Complex.norm_of_nonneg hA] at h3
      have h3 : 0 ≤ P m x := apply_nonneg _ _
      have h4 : P m x ≤ C := by
        by_contra! h5
        nlinarith
      rw [← hPx]
      exact pow_le_pow_left₀ h3 h4 2
    -- `∑ᵢ dᵢ² ≤ S² C²`
    refine summable_of_sum_le (c := S ^ 2 * C ^ 2) (fun i => by have := h1 i; positivity)
      fun s => ?_
    have h2 : ∀ i, ((1 + a i) ^ (2 * m))⁻¹ = d i ^ 2 := fun i => by
      simp only [d]
      rw [inv_pow, ← pow_mul, mul_comm m 2]
    simp only [h2]
    set D := ∑ i ∈ s, d i ^ 2
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∀ i, Summable fun n => c n * ‖f n (basisState a i)‖ := fun i =>
      (hc.mul_right (q (basisState a i))).of_nonneg_of_le
        (fun n => mul_nonneg (hc0 n) (norm_nonneg _))
          fun n => mul_le_mul_of_nonneg_left (hf n _) (hc0 n)
    have h3 : ∀ i, 1 ≤ ∑' n, c n * ‖f n (basisState a i)‖ := fun i => by
      have h4 := hpx (basisState a i)
      rwa [hP, norm_one_add_pow_basisState ha, pow_zero] at h4
    have h4 : D ≤ S * (√D * C) := by
      calc D ≤ ∑ i ∈ s, ∑' n, d i ^ 2 * (c n * ‖f n (basisState a i)‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [tsum_mul_left]
            exact le_mul_of_one_le_right (sq_nonneg _) (h3 i)
        _ = ∑' n, ∑ i ∈ s, d i ^ 2 * (c n * ‖f n (basisState a i)‖) :=
            (Summable.tsum_finsetSum fun i _ => (hsum i).mul_left _).symm
        _ ≤ ∑' n, c n * (√D * C) := by
            refine Summable.tsum_le_tsum (fun n => ?_)
              (summable_sum fun i _ => (hsum i).mul_left _) (hc.mul_right _)
            have h5 := Real.sum_mul_le_sqrt_mul_sqrt s d fun i => d i * ‖f n (basisState a i)‖
            have h6 : √(∑ i ∈ s, (d i * ‖f n (basisState a i)‖) ^ 2) ≤ C :=
              (Real.sqrt_le_sqrt (hbessel s n)).trans (Real.sqrt_sq hC.le).le
            calc ∑ i ∈ s, d i ^ 2 * (c n * ‖f n (basisState a i)‖)
                = c n * ∑ i ∈ s, d i * (d i * ‖f n (basisState a i)‖) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ c n * (√D * C) := mul_le_mul_of_nonneg_left
                  (h5.trans (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _))) (hc0 n)
        _ = S * (√D * C) := tsum_mul_right
    have h5 : √D ≤ S * C := by
      rcases (Real.sqrt_nonneg D).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · refine le_of_mul_le_mul_right ?_ h0
        calc √D * √D = D := Real.mul_self_sqrt hD
          _ ≤ S * (√D * C) := h4
          _ = S * C * √D := by ring
    calc D = √D ^ 2 := (Real.sq_sqrt hD).symm
      _ ≤ (S * C) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      _ = S ^ 2 * C ^ 2 := by ring
  · rintro ⟨p, hs⟩
    have hcoord : ∀ i (y : ℓ²(κ, ℂ)), ‖(innerSL ℂ (diagonalBasis κ i)).toLinearMap y‖ ≤ ‖y‖ :=
      fun i y => by
        have h2 := norm_inner_le_norm (𝕜 := ℂ) (diagonalBasis κ i) y
        rwa [(diagonalBasis κ).orthonormal.1 i, one_mul] at h2
    refine .of_countable (κ := κ) fun q hq => ?_
    obtain ⟨k, C, hC, hqC⟩ := hbound q hq
    refine ⟨P (k + p), fun i => (innerSL ℂ (diagonalBasis κ i)).toLinearMap ∘ₗ
      diagonalInclusion a ∘ₗ (1 + diagonalOp a) ^ (k + p), fun i => C * ((1 + a i) ^ p)⁻¹,
        hPc _, fun i x => ?_, fun i => by have := h1 i; positivity, hs.mul_left C, fun x => ?_⟩
    · exact hcoord i _
    · -- `‖(1 + K)ᵏ x‖ ≤ ∑ᵢ (1 + aᵢ)⁻ᵖ |((1 + K)ᵏ⁺ᵖ x)ᵢ|`
      have h2 : ∀ i, (innerSL ℂ (diagonalBasis κ i)).toLinearMap
          (diagonalInclusion a (((1 + diagonalOp a) ^ (k + p)) x)) =
            ((1 + a i : ℝ) : ℂ) ^ (k + p) * coeff x i := fun i => by
        rw [← coeff_one_add_pow]
        exact inner_diagonalBasis i _
      have h3 : ∀ i, ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) x) i‖ = ((1 + a i) ^ p)⁻¹ *
          ‖(innerSL ℂ (diagonalBasis κ i)).toLinearMap
            (diagonalInclusion a (((1 + diagonalOp a) ^ (k + p)) x))‖ := fun i => by
        change ‖coeff _ i‖ = _
        have h4 := (h1 i).le
        rw [h2, coeff_one_add_pow, norm_mul, norm_mul, norm_pow, norm_pow,
          Complex.norm_of_nonneg h4, pow_add]
        have := (h1 i).ne'
        field_simp
      have h4 : Summable fun i => ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) x) i‖ := by
        simp only [h3]
        refine (hs.mul_right (P (k + p) x)).of_nonneg_of_le (fun i => by have := h1 i; positivity)
          fun i => mul_le_mul_of_nonneg_left ?_ (by have := h1 i; positivity)
        exact hcoord i _
      refine (hqC x).trans ?_
      refine (mul_le_mul_of_nonneg_left (norm_le_tsum_norm_apply h4) hC.le).trans (le_of_eq ?_)
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [h3, mul_assoc]
      rfl

end QuantumEnsembles
