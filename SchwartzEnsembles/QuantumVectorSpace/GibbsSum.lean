/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.LinearPMapEigenbasis
public import ForPhyslib.QuantumMechanics.EntropyContinuity
public import ForPhyslib.QuantumMechanics.WeightDecay
public import SchwartzEnsembles.QuantumVectorSpace.MeanSquare

/-!
# The partition function `tr e^{-β A†A}` of an operator on `V`

Section 4 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`) uses
the numbers `tr e^{-T_A}`, where `T_A = A* Ā` is the positive self-adjoint operator that belongs to
`A† A`. Here the number is defined without the operator `T_A`:

`gibbsSum j A β = sup ∑ₛ e^{-β ‖A vₛ‖²} ∈ [0, ∞]`,

over the finite orthonormal families of states `vₛ ∈ V`. This file shows that it is the trace.

* If `T_A` has a Hilbert basis of eigenvectors with the eigenvalues `ωₖ`, then
  `gibbsSum j A β = ∑ₖ e^{-β ωₖ}` (`gibbsSum_eq_partitionFn`).
* If `gibbsSum j A β < ∞` for some `β > 0`, then `T_A` has such a basis, and finitely many `ωₖ` lie
  below every bound (`exists_isGramEigenbasis_of_gibbsSum_ne_top`, `finite_setOf_le`).

So `gibbsSum j A β < ∞` says exactly that `e^{-β T_A}` is trace class, and its trace is the sum. No
spectral theorem for unbounded operators is used, only the one for compact operators.

## Main results

* `gibbsSum_eq_partitionFn`, `exists_isGramEigenbasis_of_gibbsSum_ne_top`: see above;
* `energy_eq_meanSq`: `M_A(ρ) = ∑ₖ ωₖ ⟨bₖ, ρ bₖ⟩`;
* `card_mul_exp_le_gibbsSum`: at most `e^{β E} Z` orthonormal states have `‖A v‖² ≤ E`.
-/

open Filter Topology QuantumMechanics
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {κ : Type*}

/-- The partition function `tr e^{-β A†A} ∈ [0, ∞]`, as the supremum of `∑ₛ e^{-β ‖A vₛ‖²}` over the
finite orthonormal families of states `vₛ ∈ V`. -/
def gibbsSum (j A : V →ₗ[ℂ] H) (β : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → V) (_ : Orthonormal ℂ fun i => j (v i)),
    ∑ i, ENNReal.ofReal (Real.exp (-(β * ‖A (v i)‖ ^ 2)))

variable {j A B D : V →ₗ[ℂ] H} {β : ℝ}

lemma sum_le_gibbsSum (A : V →ₗ[ℂ] H) (β : ℝ) (s : Finset κ) {v : κ → V}
    (hv : Orthonormal ℂ fun i => j (v i)) :
    ∑ i ∈ s, ENNReal.ofReal (Real.exp (-(β * ‖A (v i)‖ ^ 2))) ≤ gibbsSum j A β := by
  have h1 : ∑ i ∈ s, ENNReal.ofReal (Real.exp (-(β * ‖A (v i)‖ ^ 2))) =
      ∑ i : Fin s.card, ENNReal.ofReal (Real.exp (-(β * ‖A (v (s.equivFin.symm i))‖ ^ 2))) := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp s.equivFin.symm fun i : s =>
      ENNReal.ofReal (Real.exp (-(β * ‖A (v i)‖ ^ 2)))).symm
  rw [h1]
  exact le_iSup_of_le s.card (le_iSup₂_of_le (fun i => v (s.equivFin.symm i))
    (hv.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)) le_rfl)

/-- **At most `e^{β E} Z` orthonormal states have `‖A v‖² ≤ E`**, where `Z = tr e^{-β A†A}`. -/
theorem card_mul_exp_le_gibbsSum (hβ : 0 ≤ β) (s : Finset κ) {v : κ → V}
    (hv : Orthonormal ℂ fun i => j (v i)) {E : ℝ} (hE : ∀ i ∈ s, ‖A (v i)‖ ^ 2 ≤ E) :
    s.card * ENNReal.ofReal (Real.exp (-(β * E))) ≤ gibbsSum j A β := by
  refine le_trans ?_ (sum_le_gibbsSum A β s hv)
  rw [← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact hE i hi

lemma gibbsSum_anti (hβ : 0 ≤ β) (h : ∀ v, ‖A v‖ ≤ ‖D v‖) : gibbsSum j D β ≤ gibbsSum j A β :=
  iSup_mono fun n => iSup₂_mono fun v _ => Finset.sum_le_sum fun i _ => by
    gcongr
    exact h _

/-- `tr e^{-β (cA)†(cA)} = tr e^{-β |c|² A†A}`. -/
lemma gibbsSum_smul (c : ℂ) (A : V →ₗ[ℂ] H) (β : ℝ) :
    gibbsSum j (c • A) β = gibbsSum j A (β * ‖c‖ ^ 2) := by
  simp only [gibbsSum, LinearMap.smul_apply, norm_smul, mul_pow, mul_assoc]

/-! ### Orthonormal families in `V` -/

/-- `u - ∑ᵢ ⟨fᵢ, u⟩ fᵢ`, the part of `u` that is orthogonal to the `fᵢ`. -/
def orthogonalPart (j : V →ₗ[ℂ] H) {n : ℕ} (f : Fin n → V) (u : V) : V :=
  u - ∑ i, ⟪j (f i), j u⟫_ℂ • f i

lemma inner_orthogonalPart {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ fun i => j (f i)) (u : V)
    (i : Fin n) : ⟪j (f i), j (orthogonalPart j f u)⟫_ℂ = 0 := by
  simp only [orthogonalPart, map_sub, map_sum, map_smul]
  rw [inner_sub_right, hf.inner_right_fintype, sub_self]

/-- An orthonormal family in `V` is extended by a vector of `V` orthogonal to it. -/
lemma orthonormal_cons {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ fun i => j (f i)) {w : V}
    (hw : ‖j w‖ = 1) (hfw : ∀ i, ⟪j (f i), j w⟫_ℂ = 0) :
    Orthonormal ℂ fun i => j (Fin.cons (α := fun _ => V) w f i) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hw
    | succ i => simpa using hf.1 i
  · intro i k hik
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact (hik rfl).elim
      | succ k => simpa using inner_eq_zero_symm.1 (hfw k)
    | succ i =>
      cases k using Fin.cases with
      | zero => simpa using hfw i
      | succ k => simpa using hf.2 fun h => hik (congrArg _ h)

lemma norm_smul_inv {w : V} (hw : j w ≠ 0) : ‖j (((‖j w‖⁻¹ : ℝ) : ℂ) • w)‖ = 1 := by
  rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

lemma tendsto_orthogonalPart {n : ℕ} {f : ℕ → Fin n → V} {e φ : Fin n → H} {u : ℕ → V} {x y : H}
    (hf : ∀ i, Tendsto (fun m => j (f m i)) atTop (𝓝 (e i)))
    (hf' : ∀ i, Tendsto (fun m => A (f m i)) atTop (𝓝 (φ i)))
    (hu : Tendsto (fun m => j (u m)) atTop (𝓝 x)) (hu' : Tendsto (fun m => A (u m)) atTop (𝓝 y))
    (hx : ∀ i, ⟪e i, x⟫_ℂ = 0) :
    Tendsto (fun m => j (orthogonalPart j (f m) (u m))) atTop (𝓝 x) ∧
      Tendsto (fun m => A (orthogonalPart j (f m) (u m))) atTop (𝓝 y) := by
  have hc : ∀ i, Tendsto (fun m => ⟪j (f m i), j (u m)⟫_ℂ) atTop (𝓝 0) := fun i => by
    rw [← hx i]
    exact (hf i).inner hu
  have hs : Tendsto (fun m => ∑ i, ⟪j (f m i), j (u m)⟫_ℂ • j (f m i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (hc i).smul (hf i)
  have hs' : Tendsto (fun m => ∑ i, ⟪j (f m i), j (u m)⟫_ℂ • A (f m i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (hc i).smul (hf' i)
  constructor
  · simpa [orthogonalPart] using hu.sub hs
  · simpa [orthogonalPart] using hu'.sub hs'

/-- **Orthonormal families in the domain of `Ā` are limits of orthonormal families in `V`**, for the
norm `‖x‖ + ‖Ā x‖`. -/
lemma exists_seq_orthonormal {n : ℕ} {e φ : Fin n → H} (he : Orthonormal ℂ e)
    (h : ∀ i, ∃ u : ℕ → V, Tendsto (fun m => j (u m)) atTop (𝓝 (e i)) ∧
      Tendsto (fun m => A (u m)) atTop (𝓝 (φ i))) :
    ∃ f : ℕ → Fin n → V, (∀ m, Orthonormal ℂ fun i => j (f m i)) ∧
      (∀ i, Tendsto (fun m => j (f m i)) atTop (𝓝 (e i))) ∧
        ∀ i, Tendsto (fun m => A (f m i)) atTop (𝓝 (φ i)) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f, hf, hfe, hfφ⟩ := ih (e := fun i => e i.succ) (φ := fun i => φ i.succ)
      (he.comp _ (Fin.succ_injective n)) fun i => h i.succ
    obtain ⟨u, hu, hu'⟩ := h 0
    obtain ⟨hw, hw'⟩ := tendsto_orthogonalPart hfe hfφ hu hu'
      fun i => he.2 (Fin.succ_ne_zero i)
    set w := fun m => orthogonalPart j (f m) (u m)
    have hn := hw.norm
    rw [he.1 0] at hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hn.eventually (lt_mem_nhds one_pos))
    have hc : Tendsto (fun m => ((‖j (w m)‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h1 := hn.inv₀ one_ne_zero
      rw [inv_one] at h1
      have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
      rwa [Complex.ofReal_one] at h2
    have hshift := tendsto_add_atTop_nat N
    refine ⟨fun m => Fin.cons (α := fun _ => V) (((‖j (w (m + N))‖⁻¹ : ℝ) : ℂ) • w (m + N))
      (f (m + N)), fun m => ?_, fun i => ?_, fun i => ?_⟩
    · refine orthonormal_cons (hf _) (norm_smul_inv (norm_pos_iff.1 (hN _ (by omega)))) fun i => ?_
      rw [map_smul, inner_smul_right, inner_orthogonalPart (hf _), mul_zero]
    · cases i using Fin.cases with
      | zero => simpa [Function.comp_def] using (hc.smul hw).comp hshift
      | succ i => simpa [Function.comp_def] using (hfe i).comp hshift
    · cases i using Fin.cases with
      | zero => simpa [Function.comp_def] using (hc.smul hw').comp hshift
      | succ i => simpa [Function.comp_def] using (hfφ i).comp hshift

/-! ### The sum over the eigenvalues -/

lemma tsum_enorm_inner_sq (b : HilbertBasis κ ℂ H) (x : H) :
    ∑' k, ‖⟪b k, x⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := tsum_ofReal_norm_inner_sq b x
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

section Eigenbasis

variable {b : HilbertBasis κ ℂ H} {ω : κ → ℝ}

/-- Jensen's inequality `e^{-β E} ≤ ∑ₖ |⟨bₖ, x⟩|² e^{-β ωₖ}` for a unit vector `x` with
`E = ∑ₖ ωₖ |⟨bₖ, x⟩|²`. -/
lemma exp_neg_le_tsum (b : HilbertBasis κ ℂ H) {x : H} (hx : ‖x‖ = 1) {E : ℝ}
    (hE : HasSum (fun k => ω k * ‖⟪b k, x⟫_ℂ‖ ^ 2) E) (β : ℝ) :
    ENNReal.ofReal (Real.exp (-(β * E))) ≤
      ∑' k, ‖⟪b k, x⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(β * ω k))) := by
  have hterm : ∀ k, ‖⟪b k, x⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(β * ω k))) =
      ENNReal.ofReal (‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.exp (-(β * ω k))) := fun k => by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  by_cases hs : Summable fun k => ‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.exp (-(β * ω k))
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the tangent of `exp` at `-β E`
    have h1 := hasSum_norm_inner_basis_sq b x
    rw [hx, one_pow] at h1
    have h2 := ((h1.mul_left (1 + β * E)).sub (hE.mul_left β)).mul_left (Real.exp (-(β * E)))
    have h3 : Real.exp (-(β * E)) * ((1 + β * E) * 1 - β * E) = Real.exp (-(β * E)) := by ring
    rw [h3] at h2
    refine hasSum_le (fun k => ?_) h2 hs.hasSum
    have h4 := Real.add_one_le_exp (β * E - β * ω k)
    have h5 : Real.exp (-(β * ω k)) = Real.exp (-(β * E)) * Real.exp (β * E - β * ω k) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h5]
    calc _ = ‖⟪b k, x⟫_ℂ‖ ^ 2 * (Real.exp (-(β * E)) * (β * E - β * ω k + 1)) := by ring
      _ ≤ _ := by gcongr
  · rw [show ∑' k, ENNReal.ofReal (‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.exp (-(β * ω k))) = ⊤ from ?_]
    · exact le_top
    · by_contra hne
      exact hs (((ENNReal.summable_toReal hne)).congr fun k =>
        ENNReal.toReal_ofReal (by positivity))

/-- `gibbsSum j A β ≤ ∑ₖ e^{-β ωₖ}`, if `∑ₖ ωₖ |⟨bₖ, v⟩|² ≤ ‖A v‖²` on `V`. -/
theorem gibbsSum_le_partitionFn (hβ : 0 ≤ β) (hω : ∀ k, 0 ≤ ω k)
    (h : ∀ v, ∑' k, ENNReal.ofReal (ω k) * ‖⟪b k, j v⟫_ℂ‖ₑ ^ 2 ≤ ‖A v‖ₑ ^ 2) :
    gibbsSum j A β ≤ partitionFn ω β := by
  refine iSup_le fun n => iSup₂_le fun v hv => ?_
  have hterm : ∀ i k, ENNReal.ofReal (ω k) * ‖⟪b k, j (v i)⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (ω k * ‖⟪b k, j (v i)⟫_ℂ‖ ^ 2) := fun i k => by
    rw [ENNReal.ofReal_mul (hω k), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h0 : ∀ i k, 0 ≤ ω k * ‖⟪b k, j (v i)⟫_ℂ‖ ^ 2 := fun i k =>
    mul_nonneg (hω k) (sq_nonneg _)
  have h1 : ∀ i, ENNReal.ofReal (Real.exp (-(β * ‖A (v i)‖ ^ 2))) ≤
      ∑' k, ‖⟪b k, j (v i)⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(β * ω k))) := fun i => by
    have h2 := h (v i)
    simp_rw [hterm] at h2
    have hs := (summable_iff_tsum_ofReal_ne_top (h0 i)).2
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top eNorm_ne_top) h2)
    refine le_trans ?_ (exp_neg_le_tsum b (hv.1 i) hs.hasSum β)
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    rw [← ENNReal.ofReal_tsum_of_nonneg (h0 i) hs, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
    exact h2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun k => ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left zero_le ?_
  have h3 := hv.sum_inner_products_le (s := Finset.univ) (b k)
  rw [b.orthonormal.1 k, one_pow] at h3
  calc ∑ i, ‖⟪b k, j (v i)⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (∑ i, ‖⟪j (v i), b k⟫_ℂ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), norm_inner_symm, ofReal_norm]
    _ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h3

lemma mem_domain_of_isGramEigenbasis (h : (closureOp j A).IsGramEigenbasis b ω) (k : κ) :
    ∃ hk : b k ∈ (closureOp j A).domain, ‖closureOp j A ⟨b k, hk⟩‖ ^ 2 = ω k := by
  have h1 : (closureOp j A).enormSq (b k) = ENNReal.ofReal (ω k) := by
    classical
    rw [h.enormSq_eq, tsum_eq_single k fun l hl => by rw [b.orthonormal.2 hl]; simp,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp
  have hk := LinearPMap.enormSq_ne_top_iff.1 (h1 ▸ ENNReal.ofReal_ne_top)
  refine ⟨hk, ?_⟩
  rw [LinearPMap.enormSq_of_mem hk, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (h.nonneg k)] at h1
  exact h1

variable {A' : V →ₗ[ℂ] H} (hj : DenseRange j) (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A' w⟫_ℂ)

include hj hA

/-- **The supremum over orthonormal families is the trace**: `gibbsSum j A β = ∑ₖ e^{-β ωₖ}` if
`T_A = ∑ₖ ωₖ |bₖ⟩⟨bₖ|`. Both sides can be infinite. -/
theorem gibbsSum_eq_partitionFn (hβ : 0 ≤ β) (h : (closureOp j A).IsGramEigenbasis b ω) :
    gibbsSum j A β = partitionFn ω β := by
  refine le_antisymm (gibbsSum_le_partitionFn (b := b) hβ h.nonneg fun v => ?_) ?_
  · rw [← h.enormSq_eq, enormSq_closureOp hj hA]
  rw [partitionFn, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  choose hk hkω using mem_domain_of_isGramEigenbasis h
  set e : Fin s.card → κ := fun i => s.equivFin.symm i
  obtain ⟨f, hf, -, hfA⟩ := exists_seq_orthonormal (j := j) (A := A) (e := fun i => b (e i))
    (φ := fun i => closureOp j A ⟨_, hk (e i)⟩)
    (b.orthonormal.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    fun i => (closureOp_eq_iff hj hA).1 ⟨hk _, rfl⟩
  have h1 : ∑ k ∈ s, ENNReal.ofReal (Real.exp (-(β * ω k))) =
      ∑ i, ENNReal.ofReal (Real.exp (-(β * ω (e i)))) := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp s.equivFin.symm fun i : s =>
      ENNReal.ofReal (Real.exp (-(β * ω i)))).symm
  rw [h1]
  refine le_of_tendsto' (x := atTop) (tendsto_finsetSum Finset.univ fun i _ => ?_) fun m =>
    sum_le_gibbsSum A β Finset.univ (hf m)
  rw [← hkω]
  exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
    (((hfA i).norm.pow 2).const_mul β).neg)

/-- If `tr e^{-β A†A} < ∞`, then for every `L` there is a finite-dimensional space such that
`L ‖x‖² ≤ ‖Ā x‖²` on its orthogonal complement. -/
lemma exists_finiteDimensional_of_gibbsSum_ne_top (hβ : 0 ≤ β) (hZ : gibbsSum j A β ≠ ⊤) (L : ℝ) :
    ∃ K : Submodule ℂ H, FiniteDimensional ℂ K ∧ ∀ x : (closureOp j A).domain,
      (∀ y ∈ K, ⟪(x : H), y⟫_ℂ = 0) → L * ‖(x : H)‖ ^ 2 ≤ ‖closureOp j A x‖ ^ 2 := by
  by_contra! hcon
  -- orthonormal families of every length with `‖A v‖² ≤ L`
  have key : ∀ n : ℕ, ∃ f : Fin n → V, (Orthonormal ℂ fun i => j (f i)) ∧
      ∀ i, ‖A (f i)‖ ^ 2 ≤ L := by
    intro n
    induction n with
    | zero => exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨f, hf, hfL⟩ := ih
      obtain ⟨x, hx, hxL⟩ := hcon (Submodule.span ℂ (Set.range fun i => j (f i)))
        (FiniteDimensional.span_of_finite ℂ (Set.finite_range _))
      obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff hj hA).1 ⟨x.2, rfl⟩
      obtain ⟨hw, hw'⟩ := tendsto_orthogonalPart (j := j) (A := A) (f := fun _ => f)
        (fun i => tendsto_const_nhds) (fun i => tendsto_const_nhds) hu hu'
        fun i => inner_eq_zero_symm.1 (hx _ (Submodule.subset_span ⟨i, rfl⟩))
      have h1 := (hw'.norm.pow 2).eventually_lt ((hw.norm.pow 2).const_mul L) hxL
      obtain ⟨m, hm⟩ := h1.exists
      set w := orthogonalPart j f (u m)
      have hw0 : j w ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hm
        nlinarith [sq_nonneg ‖A w‖]
      refine ⟨Fin.cons (α := fun _ => V) (((‖j w‖⁻¹ : ℝ) : ℂ) • w) f,
        orthonormal_cons hf (norm_smul_inv hw0) fun i => ?_, fun i => ?_⟩
      · rw [map_smul, inner_smul_right, inner_orthogonalPart hf, mul_zero]
      · cases i using Fin.cases with
        | zero =>
          have h2 : 0 < ‖j w‖ := norm_pos_iff.2 hw0
          rw [Fin.cons_zero, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, mul_pow,
            inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
          exact hm.le
        | succ i => simpa using hfL i
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal (Real.exp (-(β * L))))
    (by simpa using Real.exp_pos _) hZ
  obtain ⟨f, hf, hfL⟩ := key n
  have h1 := card_mul_exp_le_gibbsSum (A := A) hβ Finset.univ hf fun i _ => hfL i
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact absurd hn (not_lt.2 h1)

variable [CompleteSpace H]

/-- **The eigenbasis.** If `tr e^{-β A†A} < ∞` for some `β ≥ 0`, then `T_A` has a Hilbert basis of
eigenvectors. The eigenvectors are in the domain of `Ā`, and `⟨Ā bₖ, Ā y⟩ = ωₖ ⟨bₖ, y⟩`. -/
theorem exists_isGramEigenbasis_of_gibbsSum_ne_top (hβ : 0 ≤ β) (hZ : gibbsSum j A β ≠ ⊤) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (ω : w → ℝ),
      (closureOp j A).IsGramEigenbasis b ω := by
  have hc := isClosed_closureOp hj hA
  obtain ⟨w, b, ω, -, h, -⟩ := hc.exists_isGramEigenbasis (dense_domain_closureOp hj hA) one_pos
    (hc.isCompactOperator_regularization one_pos
      (exists_finiteDimensional_of_gibbsSum_ne_top hj hA hβ hZ))
  exact ⟨w, b, ω, h⟩

omit hj hA [CompleteSpace H] in
/-- If `∑ₖ e^{-β ωₖ} < ∞`, then finitely many `ωₖ` lie below every bound. -/
lemma finite_setOf_le (hβ : 0 ≤ β) (hZ : partitionFn ω β ≠ ⊤) (L : ℝ) : {k | ω k ≤ L}.Finite := by
  have h1 := ENNReal.finite_const_le_of_tsum_ne_top hZ
    (ε := ENNReal.ofReal (Real.exp (-(β * L)))) (by simpa using Real.exp_pos _)
  refine h1.subset fun k hk => ENNReal.ofReal_le_ofReal ?_
  have hk : ω k ≤ L := hk
  gcongr

omit hj hA [CompleteSpace H] in
/-- The energy `∑ₖ ωₖ ⟨bₖ, ρ bₖ⟩` in a decomposition `ρ = ∑ᵢ pᵢ |φᵢ⟩⟨φᵢ|`. -/
lemma energy_eq_tsum {κ' : Type*} {ρ : H →L[ℂ] H} {p : κ' → ℝ} (hp : ∀ i, 0 ≤ p i) {φ : κ' → H}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (φ i) x) (ρ x)) :
    energy b ω ρ =
      ∑' i, ENNReal.ofReal (p i) * ∑' k, ENNReal.ofReal (ω k) * ‖⟪b k, φ i⟫_ℂ‖ₑ ^ 2 := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  have h1 : HasSum (fun i => p i * ‖⟪b k, φ i⟫_ℂ‖ ^ 2) (⟪b k, ρ (b k)⟫_ℂ).re := by
    refine (Complex.hasSum_re ((hdec (b k)).mapL (innerSL ℂ (b k)))).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul, Wigner.inner_proj_apply,
      Complex.ofReal_re, norm_inner_symm]
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
    h1.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_mul (hp i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  ring

/-- **The mean of `A†A` is the energy of `T_A`**: `M_A(ρ) = ∑ₖ ωₖ ⟨bₖ, ρ bₖ⟩`. -/
theorem energy_eq_meanSq (h : (closureOp j A).IsGramEigenbasis b ω) {ρ : H →L[ℂ] H}
    (hρ : IsDensityOperator ρ) : energy b ω ρ = meanSq j A ρ := by
  obtain ⟨κ', _, p, φ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  rw [meanSq_eq_tsum hj hA (fun i => (hp i).le) hdec, energy_eq_tsum (fun i => (hp i).le) hdec]
  simp_rw [h.enormSq_eq]

end Eigenbasis

end QuantumEnsembles
