/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.CountCondition

/-!
# Generators that determine the quantum vector space

The note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`) shows in
Proposition 14 that a quantum vector space `V` with a transformation group has an observable `Δ ≥ 1`
with three properties: it is a generator, its powers generate the topology of `V`, and `V` contains
every state in the domain of all powers of `Δ̄`. We call such a `Δ` a *full generator*. This file
proves **Remark 15** for every quantum vector space with a full generator.

## Main results

* `exists_eq_of_powerSpace`: if the powers of `N` generate the topology and `N̄` has an eigenbasis
  with vectors in `V`, then `V` contains every state in the domain of all powers of `N̄`;
* `IsFullGenerator.exists_norm_le_pow`: every `A ∈ 𝒜` is bounded by a power of `Δ`;
* `IsFullGenerator.isEnsemble_iff_energy_ne_top`: `ρ` is an ensemble over `V` iff
  `E[Δᵏ|ρ] < ∞` for every `k`;
* `IsCountOperator.tsum_inv_pow_le`, `IsFullGenerator.exists_tsum_inv_pow_le`:
  `tr Δ̄^{-k} ≤ C tr N̄^{-p}`;
* `IsFullGenerator.countCondition_iff`: if the count condition holds for some `N ∈ 𝒜`, it holds for
  `Δ`;
* `IsFullGenerator.forall_entropy_ne_top_iff`: the entropy is finite on all ensembles iff the
  logarithm of the number of states with `Δ ≤ E` is bounded by a power of `E`.

The note takes `tr Δ̄^{-k} ≤ C tr N̄^{-p}` from the min-max principle. Here it follows from the
inequality `1/s ≤ ∑ₗ aₗ/yₗ`, for weights `aₗ ≥ 0` with sum `1` and `∑ₗ aₗ yₗ² ≤ s²`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ κ' : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  {N Δ : Module.End ℂ V} {b : HilbertBasis κ ℂ H} {ν : κ → ℝ}

/-! ### The states in the domain of all powers -/

/-- **When `V` contains the domain of all powers of `N̄`.** Let the powers of `N` generate the
topology of `V`, and let `N̄` have a Hilbert basis of eigenvectors that are in `V`. Then every state
in the domain of all powers of `N̄` is in `V`. -/
theorem exists_eq_of_powerSpace (h : IsStateSpace j X) (hN : N ∈ algebra X)
    (hsymm : ∀ v w, ⟪j (N v), j w⟫_ℂ = ⟪j v, j (N w)⟫_ℂ) (hgen : PowersGenerate j X N)
    (hb : (closureOp j (j ∘ₗ N)).IsEigenbasis b ν) (hV : ∀ i, ∃ v, j v = b i)
    (x : powerSpace (closureOp j (j ∘ₗ N))) : ∃ v, j v = powerInclusion _ x := by
  choose v hv using hV
  -- the coefficients of `N̄ᵏ x`
  have hstep : ∀ i k, ⟪b i, x.1 (k + 1)⟫_ℂ = (ν i : ℂ) * ⟪b i, x.1 k⟫_ℂ := fun i k => by
    obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hN
    obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (x.2 k)
    simp only at hy hy'
    obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff h.denseRange hB').1 ⟨y.2, rfl⟩
    rw [hy'] at hu'
    rw [hy] at hu
    have h1 := (tendsto_const_nhds (x := b i)).inner (𝕜 := ℂ) hu'
    have h2 := ((tendsto_const_nhds (x := b i)).inner (𝕜 := ℂ) hu).const_mul (ν i : ℂ)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    have h3 := inner_eigenbasis_pow h hN hsymm hb i 1 (u n)
    rw [pow_one, pow_one] at h3
    exact h3.symm
  have hcoef : ∀ i k, ⟪b i, x.1 k⟫_ℂ = (ν i : ℂ) ^ k * ⟪b i, x.1 0⟫_ℂ := fun i k => by
    induction k with
    | zero => simp
    | succ k ih => rw [hstep, ih, pow_succ']; ring
  -- the partial sums of the expansion of `x` are in `V` and converge with all powers of `N`
  have hjN : ∀ i k, j ((N ^ k) (v i)) = (ν i : ℂ) ^ k • b i := fun i k => by
    refine b.repr.injective (lp.ext (funext fun l => ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_eigenbasis_pow h hN hsymm hb, hv,
      inner_smul_right]
    classical
    rw [orthonormal_iff_ite.1 b.orthonormal]
    split_ifs with hl
    · rw [hl]
    · simp
  let w : Finset κ → V := fun s => ∑ i ∈ s, ⟪b i, x.1 0⟫_ℂ • v i
  have hw : ∀ k, Tendsto (fun s => j ((N ^ k) (w s))) atTop (𝓝 (x.1 k)) := fun k => by
    have h1 := b.hasSum_repr (x.1 k)
    have h2 : (fun i => b.repr (x.1 k) i • b i) =
        fun i => j ((N ^ k) (⟪b i, x.1 0⟫_ℂ • v i)) := funext fun i => by
      rw [map_smul, map_smul, hjN, smul_smul, b.repr_apply_apply, hcoef, mul_comm]
    rw [h2] at h1
    refine Tendsto.congr (fun s => ?_) (h1 : Tendsto _ _ _)
    rw [map_sum, map_sum]
  have hw' : ∀ A ∈ algebra (fun _ : Unit => N), Cauchy (map (fun s => j (A (w s))) atTop) := by
    intro A hA
    obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hA
    refine Tendsto.cauchy_map (a := ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • x.1 k) ?_
    refine (tendsto_finsetSum _ fun k _ => (hw k).const_smul (q.coeff k)).congr fun s => ?_
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, map_smul]
  obtain ⟨y, hy⟩ := (h.singleton hsymm hgen).exists_tendsto hw'
  exact ⟨y, tendsto_nhds_unique (hy 1 (one_mem _)) (hw 0)⟩

/-- If `∑ₗ νₗ²ᵏ |⟨bₗ, φ⟩|² < ∞` for every `k`, then `φ` is in the domain of all powers of a closed
operator with the eigenvectors `bₗ` and the eigenvalues `νₗ ≥ 0`. -/
lemma exists_powerInclusion_eq_of_tsum_ne_top {T : H →ₗ.[ℂ] H} (hT : T.IsClosed)
    (hb : T.IsEigenbasis b ν) (hν : ∀ l, 0 ≤ ν l) {φ : H}
    (hφ : ∀ k : ℕ, ∑' l, ENNReal.ofReal (ν l ^ (2 * k)) * ‖⟪b l, φ⟫_ℂ‖ₑ ^ 2 ≠ ⊤) :
    ∃ x, powerInclusion T x = φ := by
  have hsum : ∀ k : ℕ, ∃ y : H, HasSum (fun l => ((ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ) • b l) y := by
    intro k
    have h1 : Memℓp (fun l => (ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ) 2 := by
      refine memℓp_gen ?_
      have h2 : ∀ l, ‖(ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ‖ ^ (2 : ℝ≥0∞).toReal =
          ν l ^ (2 * k) * ‖⟪b l, φ⟫_ℂ‖ ^ 2 := fun l => by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg (hν l), ENNReal.toReal_ofNat,
          Real.rpow_ofNat, mul_pow, ← pow_mul, mul_comm k 2]
      simp only [h2]
      refine (summable_iff_tsum_ofReal_ne_top fun l =>
        mul_nonneg (pow_nonneg (hν l) _) (sq_nonneg _)).2 ?_
      convert hφ k using 3 with l
      rw [ENNReal.ofReal_mul (pow_nonneg (hν l) _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact ⟨_, b.hasSum_repr_symm ⟨_, h1⟩⟩
  choose y hy using hsum
  have h0 : y 0 = φ := by
    refine (hy 0).unique ?_
    simpa [b.repr_apply_apply] using b.hasSum_repr φ
  refine ⟨⟨y, fun k => ?_⟩, h0⟩
  have hp : HasSum (fun l => (((ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ) • b l,
      ((ν l : ℂ) ^ (k + 1) * ⟪b l, φ⟫_ℂ) • b l)) (y k, y (k + 1)) := (hy k).prodMk (hy (k + 1))
  refine (hT : IsClosed (T.graph : Set (H × H))).mem_of_tendsto hp (.of_forall fun t => ?_)
  refine T.graph.sum_mem fun l _ => ?_
  have h3 := T.graph.smul_mem ((ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ) (hb l)
  rw [Prod.smul_mk, smul_smul] at h3
  have h4 : (ν l : ℂ) ^ (k + 1) * ⟪b l, φ⟫_ℂ = (ν l : ℂ) ^ k * ⟪b l, φ⟫_ℂ * (ν l : ℂ) := by
    rw [pow_succ]
    exact mul_right_comm _ _ _
  simp only [h4]
  exact h3

/-! ### Comparison of traces -/

/-- For weights `aₗ ≥ 0` with sum `1`, and `yₗ > 0` with `∑ₗ aₗ yₗ² ≤ s²`: `1/s ≤ ∑ₗ aₗ/yₗ`. -/
lemma inv_le_tsum_div {a y : κ → ℝ} (ha : ∀ l, 0 ≤ a l) (hy : ∀ l, 0 < y l) (h1 : HasSum a 1)
    {M s : ℝ} (hs : 0 < s) (hM : HasSum (fun l => y l ^ 2 * a l) M) (hMs : M ≤ s ^ 2)
    (hsum : Summable fun l => a l * (y l)⁻¹) : s⁻¹ ≤ ∑' l, a l * (y l)⁻¹ := by
  have key : ∀ l, a l * (3 / (2 * s)) ≤ a l * (y l)⁻¹ + y l ^ 2 * a l * (2 * s ^ 3)⁻¹ := fun l => by
    have h2 : 3 / (2 * s) ≤ (y l)⁻¹ + y l ^ 2 * (2 * s ^ 3)⁻¹ := by
      have hyl := hy l
      rw [← sub_nonneg]
      have h3 : (y l)⁻¹ + y l ^ 2 * (2 * s ^ 3)⁻¹ - 3 / (2 * s) =
          (y l - s) ^ 2 * (y l + 2 * s) / (2 * s ^ 3 * y l) := by
        field_simp
        ring
      rw [h3]
      positivity
    calc a l * (3 / (2 * s)) ≤ a l * ((y l)⁻¹ + y l ^ 2 * (2 * s ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (ha l)
      _ = _ := by ring
  have h2 := hasSum_le key (h1.mul_right _) (hsum.hasSum.add (hM.mul_right _))
  have h3 : M * (2 * s ^ 3)⁻¹ ≤ (2 * s)⁻¹ := by
    calc M * (2 * s ^ 3)⁻¹ ≤ s ^ 2 * (2 * s ^ 3)⁻¹ := by gcongr
      _ = _ := by field_simp
  have h4 : 1 * (3 / (2 * s)) = s⁻¹ + (2 * s)⁻¹ := by field_simp; ring
  linarith

/-- **Comparison of traces.** Let `N` satisfy the count condition with `tr N̄^{-p} < ∞`, and let
`‖Nᵖ vᵢ‖ ≤ C νᵢᵏ` for states `vᵢ` that form a Hilbert basis. Then
`∑ᵢ νᵢ⁻ᵏ ≤ C tr N̄^{-p}`. -/
theorem IsCountOperator.tsum_inv_pow_le {b' : HilbertBasis κ' ℂ H} {ν' : κ' → ℝ} {p : ℕ}
    (hN : IsCountOperator j X N b' ν' p) (h : IsStateSpace j X) (hν : ∀ i, 0 < ν i) {v : κ → V}
    (hv : ∀ i, j (v i) = b i) {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hNC : ∀ i, ‖j ((N ^ p) (v i))‖ ≤ C * ν i ^ k) :
    ∑' i, ENNReal.ofReal (ν i ^ k)⁻¹ ≤
      ENNReal.ofReal C * ∑' l, ENNReal.ofReal (ν' l ^ p)⁻¹ := by
  have hy : ∀ l, 0 < ν' l ^ p := fun l => pow_pos (hN.pos l) p
  -- the inequality for each `vᵢ`
  have h1 : ∀ i, (C * ν i ^ k)⁻¹ ≤ ∑' l, ‖⟪b' l, b i⟫_ℂ‖ ^ 2 * (ν' l ^ p)⁻¹ ∧
      Summable fun l => ‖⟪b' l, b i⟫_ℂ‖ ^ 2 * (ν' l ^ p)⁻¹ := fun i => by
    have h2 : HasSum (fun l => ‖⟪b' l, b i⟫_ℂ‖ ^ 2) 1 := by
      simpa [b.orthonormal.1 i] using b'.hasSum_norm_inner_sq (b i)
    have h3 : Summable fun l => ‖⟪b' l, b i⟫_ℂ‖ ^ 2 * (ν' l ^ p)⁻¹ := by
      refine hN.summable.of_nonneg_of_le
        (fun l => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hy l).le)) fun l => ?_
      refine mul_le_of_le_one_left (inv_nonneg.2 (hy l).le) ?_
      exact le_hasSum h2 l fun _ _ => sq_nonneg _
    have h4 : HasSum (fun l => (ν' l ^ p) ^ 2 * ‖⟪b' l, b i⟫_ℂ‖ ^ 2) (‖j ((N ^ p) (v i))‖ ^ 2) := by
      convert b'.hasSum_norm_inner_sq (j ((N ^ p) (v i))) using 2 with l
      rw [inner_eigenbasis_pow h hN.mem_algebra hN.symm hN.isEigenbasis, hv, norm_mul, norm_pow,
        Complex.norm_of_nonneg (hN.pos l).le, mul_pow]
    have h5 := hNC i
    exact ⟨inv_le_tsum_div (fun _ => sq_nonneg _) hy h2 (mul_pos hC (pow_pos (hν i) k)) h4
      (pow_le_pow_left₀ (norm_nonneg _) h5 2) h3, h3⟩
  calc ∑' i, ENNReal.ofReal (ν i ^ k)⁻¹
      = ENNReal.ofReal C * ∑' i, ENNReal.ofReal (C * ν i ^ k)⁻¹ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [← ENNReal.ofReal_mul hC.le]
        congr 1
        have := (pow_pos (hν i) k).ne'
        field_simp
    _ ≤ ENNReal.ofReal C * ∑' i, ∑' l, ‖⟪b' l, b i⟫_ℂ‖ₑ ^ 2 * ENNReal.ofReal (ν' l ^ p)⁻¹ := by
        gcongr with i
        refine (ENNReal.ofReal_le_ofReal (h1 i).1).trans ?_
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun l => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hy l).le)) (h1 i).2]
        refine tsum_le_tsum fun l => ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal C * ∑' l, ENNReal.ofReal (ν' l ^ p)⁻¹ := by
        rw [tsum_comm]
        congr 1
        refine tsum_congr fun l => ?_
        rw [ENNReal.tsum_mul_right]
        have h2 : ∑' i, ‖⟪b' l, b i⟫_ℂ‖ₑ ^ 2 = 1 := by
          have h3 := tsum_enorm_inner_sq b (b' l)
          rw [← ofReal_norm, b'.orthonormal.1 l] at h3
          simpa [← ofReal_norm, norm_inner_symm] using h3
        rw [h2, one_mul]

/-! ### Full generators -/

variable [CompleteSpace H]

/-- `Δ ∈ 𝒜` is a *full generator* of `V`: it is symmetric with `Δ ≥ 1` and has a self-adjoint
closure, its powers generate the topology of `V`, and `V` contains every state in the domain of all
powers of `Δ̄`. -/
structure IsFullGenerator (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (Δ : Module.End ℂ V) : Prop where
  mem_algebra : Δ ∈ algebra X
  symm : ∀ v w, ⟪j (Δ v), j w⟫_ℂ = ⟪j v, j (Δ w)⟫_ℂ
  sq_norm_le : ∀ v, ‖j v‖ ^ 2 ≤ (⟪j v, j (Δ v)⟫_ℂ).re
  isSelfAdjoint : IsSelfAdjoint (closureOp j (j ∘ₗ Δ))
  powersGenerate : PowersGenerate j X Δ
  exists_eq : ∀ x : powerSpace (closureOp j (j ∘ₗ Δ)), ∃ v, j v = powerInclusion _ x

namespace IsFullGenerator

variable (hΔ : IsFullGenerator j X Δ)

include hΔ

lemma norm_le_norm_pow {i k : ℕ} (hik : i ≤ k) (v : V) : ‖j ((Δ ^ i) v)‖ ≤ ‖j ((Δ ^ k) v)‖ := by
  have h1 : ∀ v, ‖j v‖ ≤ ‖j (Δ v)‖ := fun v => by
    rcases (norm_nonneg (j v)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · have h2 := (hΔ.sq_norm_le v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      rw [sq] at h2
      exact le_of_mul_le_mul_left h2 h0
  have h2 : Monotone fun k => ‖j ((Δ ^ k) v)‖ := monotone_nat_of_le_succ fun k => by
    rw [pow_succ', mul_apply_eq_comp]
    exact h1 _
  exact h2 hik

/-- **Remark 15, the bound.** Every `A ∈ 𝒜` is bounded by a power of `Δ`. -/
theorem exists_norm_le_pow (h : IsStateSpace j X) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ v, ‖j (A v)‖ ≤ C * ‖j ((Δ ^ k) v)‖ := by
  obtain ⟨q, hq⟩ := exists_polynomial_bound h hΔ.symm hΔ.powersGenerate hA
  refine ⟨q.natDegree, ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ + 1, by positivity,
    fun v => (hq v).trans ((norm_aeval_le q v).trans ?_)⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k hk => ?_) (norm_nonneg _)
  gcongr
  exact hΔ.norm_le_norm_pow (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) v

/-- The eigenvectors of `Δ̄` are in `V`. -/
lemma exists_eigenvector (h : IsStateSpace j X) (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν)
    (i : κ) : ∃ v, j v = b i ∧ ∀ k, j ((Δ ^ k) v) = (ν i : ℂ) ^ k • b i := by
  obtain ⟨x, hx, hk⟩ := exists_powerInclusion_eq_eigenvector hb i
  obtain ⟨v, hv⟩ := hΔ.exists_eq x
  refine ⟨v, hv.trans hx, fun k => ?_⟩
  rw [pow_eq_of_powerSpace h hΔ.mem_algebra x hv, ← powerInclusion_pow, hk]

/-- The eigenvalues of `Δ̄` are at least `1`. -/
lemma one_le_eigenvalue (h : IsStateSpace j X) (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν)
    (i : κ) : 1 ≤ ν i := by
  obtain ⟨v, hv, hk⟩ := hΔ.exists_eigenvector h hb i
  have h1 := hΔ.sq_norm_le v
  have h2 := hk 1
  rw [pow_one, pow_one] at h2
  rw [h2, hv, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
  simpa using h1

/-- **Remark 15, the moments.** A density operator `ρ` is an ensemble over `V` iff all the moments
`E[Δᵏ|ρ] = ∑ₗ νₗᵏ ⟨bₗ, ρ bₗ⟩` of the distribution of `Δ̄` are finite. -/
theorem isEnsemble_iff_energy_ne_top (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    IsEnsemble j X ρ ↔ ∀ k : ℕ, energy b (fun l => ν l ^ k) ρ ≠ ⊤ := by
  have hν1 := hΔ.one_le_eigenvalue h hb
  have hν : ∀ l, 0 ≤ ν l := fun l => zero_le_one.trans (hν1 l)
  obtain ⟨κ', _, p, φ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  have hp0 := fun i => (hp i).le
  have hpow : ∀ (k : ℕ) v, ‖j ((Δ ^ k) v)‖ₑ ^ 2 =
      ∑' l, ENNReal.ofReal (ν l ^ (2 * k)) * ‖⟪b l, j v⟫_ℂ‖ₑ ^ 2 := fun k v => by
    rw [← tsum_enorm_inner_sq b]
    refine tsum_congr fun l => ?_
    have h1 : ‖(ν l : ℂ)‖ₑ = ENNReal.ofReal (ν l) := by
      rw [← ofReal_norm, Complex.norm_of_nonneg (hν l)]
    rw [inner_eigenbasis_pow h hΔ.mem_algebra hΔ.symm hb, eNorm_mul, eNorm_pow, h1, mul_pow,
      ENNReal.ofReal_pow (hν l), ← pow_mul, mul_comm k 2]
  constructor
  · intro hE k
    choose v hv using fun i => h.exists_eq_of_meanSq_ne_top hE.2 hp0 hdec (hp i)
    have hmem := pow_mem hΔ.mem_algebra k
    have h1 := hE.2 _ hmem
    rw [h.meanSq_eq_tsum_of_mem hmem hp0 hdec fun i _ => hv i] at h1
    refine ne_top_of_le_ne_top h1 ?_
    rw [energy_eq_tsum hp0 hdec]
    refine tsum_le_tsum fun i => ?_
    simp only [hpow, hv]
    gcongr with l
    · exact hν1 l
    · omega
  · intro hE
    have hE' : ∀ k : ℕ, ∑' i, ENNReal.ofReal (p i) *
        ∑' l, ENNReal.ofReal (ν l ^ (2 * k)) * ‖⟪b l, φ i⟫_ℂ‖ₑ ^ 2 ≠ ⊤ := fun k => by
      rw [← energy_eq_tsum hp0 hdec]
      exact hE (2 * k)
    obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hΔ.mem_algebra
    have hV : ∀ i, ∃ v, j v = φ i := fun i => by
      obtain ⟨x, hx⟩ := exists_powerInclusion_eq_of_tsum_ne_top
        (isClosed_closureOp h.denseRange hB') hb hν (φ := φ i) fun k htop =>
          hE' k (tsum_eq_top_of_eq_top ⟨i, by
            rw [htop, ENNReal.mul_top (by simpa using hp i)]⟩)
      obtain ⟨v, hv⟩ := hΔ.exists_eq x
      exact ⟨v, hv.trans hx⟩
    choose v hv using hV
    refine ⟨hρ, fun A hA => ?_⟩
    obtain ⟨k, C, hC, hAC⟩ := hΔ.exists_norm_le_pow h hA
    rw [h.meanSq_eq_tsum_of_mem hA hp0 hdec fun i _ => hv i]
    have h1 : ∀ i, ‖j (A (v i))‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) *
        ∑' l, ENNReal.ofReal (ν l ^ (2 * k)) * ‖⟪b l, φ i⟫_ℂ‖ₑ ^ 2 := fun i => by
      have h2 := ENNReal.ofReal_le_ofReal (hAC (v i))
      rw [ENNReal.ofReal_mul hC.le, ofReal_norm, ofReal_norm] at h2
      rw [← hv i, ← hpow, ENNReal.ofReal_pow hC.le, ← mul_pow]
      gcongr
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE' k))
      (b := ENNReal.ofReal (C ^ 2) * _) ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    calc _ ≤ ENNReal.ofReal (p i) * (ENNReal.ofReal (C ^ 2) *
          ∑' l, ENNReal.ofReal (ν l ^ (2 * k)) * ‖⟪b l, φ i⟫_ℂ‖ₑ ^ 2) := by gcongr; exact h1 i
      _ = _ := by ring

/-- **Remark 15, the traces.** If `N ∈ 𝒜` satisfies the count condition with `tr N̄^{-p} < ∞`, then
`tr Δ̄^{-k} ≤ C tr N̄^{-p}` for some `k` and `C`. -/
theorem exists_tsum_inv_pow_le (h : IsStateSpace j X)
    (hb : (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν) {b' : HilbertBasis κ' ℂ H} {ν' : κ' → ℝ} {p : ℕ}
    (hN : IsCountOperator j X N b' ν' p) : ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∑' i, ENNReal.ofReal (ν i ^ k)⁻¹ ≤
        ENNReal.ofReal C * ∑' l, ENNReal.ofReal (ν' l ^ p)⁻¹ := by
  obtain ⟨k, C, hC, hNC⟩ := hΔ.exists_norm_le_pow h (pow_mem hN.mem_algebra p)
  choose v hv hvk using hΔ.exists_eigenvector h hb
  have hν : ∀ i, 0 < ν i := fun i => zero_lt_one.trans_le (hΔ.one_le_eigenvalue h hb i)
  refine ⟨k, C, hC, hN.tsum_inv_pow_le h hν hv hC fun i => (hNC (v i)).trans (le_of_eq ?_)⟩
  rw [hvk, norm_smul, b.orthonormal.1 i, mul_one, norm_pow, Complex.norm_of_nonneg (hν i).le]

omit hΔ [CompleteSpace H] in
/-- The count condition bounds the number of states: `#{i | νᵢ ≤ E} ≤ S Eᵖ`, so its logarithm is at
most `C E` for `E ≥ 1`. -/
lemma exists_log_ncard_le {b' : HilbertBasis κ' ℂ H} {ν' : κ' → ℝ} {p : ℕ}
    (hN : IsCountOperator j X N b' ν' p) : ∃ C : ℝ, ∀ E : ℝ, 1 ≤ E →
      {l | ν' l ≤ E}.Finite ∧ Real.log ({l | ν' l ≤ E}.ncard) ≤ C * E ^ 1 := by
  set S := ∑' l, (ν' l ^ p)⁻¹
  have hpos : ∀ l, 0 ≤ (ν' l ^ p)⁻¹ := fun l => (inv_pos.2 (pow_pos (hN.pos l) p)).le
  have hcard : ∀ E : ℝ, 1 ≤ E → ∀ s : Finset κ', (∀ l ∈ s, ν' l ≤ E) →
      (s.card : ℝ) ≤ S * E ^ p := by
    intro E hE s hs
    have hE0 : 0 < E ^ p := by positivity
    rw [← div_le_iff₀ hE0]
    refine le_trans ?_ (hN.summable.sum_le_tsum s fun l _ => hpos l)
    rw [div_eq_mul_inv, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun l hl => ?_
    exact inv_anti₀ (pow_pos (hN.pos l) p) (pow_le_pow_left₀ (hN.pos l).le (hs l hl) p)
  refine ⟨|Real.log S| + p, fun E hE => ?_⟩
  have hfin : {l | ν' l ≤ E}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊S * E ^ p⌋₊ + 1)
    have h1 := hcard E hE s fun l hl => hs hl
    rw [hc] at h1
    exact absurd h1 (not_le.2 (by exact_mod_cast Nat.lt_floor_add_one (S * E ^ p)))
  refine ⟨hfin, ?_⟩
  have h1 := hcard E hE hfin.toFinset fun l hl => hfin.mem_toFinset.1 hl
  rw [← Set.ncard_eq_toFinset_card _ hfin] at h1
  have hE0 : (0 : ℝ) < E := by linarith
  have h5 : Real.log E ≤ E := (Real.log_le_sub_one_of_pos hE0).trans (by linarith)
  have h6 : 0 ≤ |Real.log S| := abs_nonneg _
  rcases Nat.eq_zero_or_pos {l | ν' l ≤ E}.ncard with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have h2 : (0 : ℝ) < ({l | ν' l ≤ E}.ncard : ℝ) := by exact_mod_cast h0
    have hS : 0 < S := pos_of_mul_pos_left (h2.trans_le h1) (by positivity)
    calc Real.log ({l | ν' l ≤ E}.ncard) ≤ Real.log (S * E ^ p) := Real.log_le_log h2 h1
      _ = Real.log S + p * Real.log E := by
          rw [Real.log_mul hS.ne' (by positivity), Real.log_pow]
      _ ≤ |Real.log S| * E + p * E := by
          refine add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right h6 hE)) ?_
          exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg p)
      _ = _ := by ring

/-- **Remark 15, the count condition.** If the count condition holds for some `N ∈ 𝒜`, it holds for
`Δ`. -/
theorem countCondition_iff (h : IsStateSpace j X) : CountCondition j X ↔
    ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (ν : κ → ℝ) (p : ℕ), IsCountOperator j X Δ b ν p := by
  refine ⟨?_, fun ⟨κ, b, ν, p, hp⟩ => ⟨Δ, κ, b, ν, p, hp⟩⟩
  rintro ⟨N, κ', b', ν', p, hN⟩
  obtain ⟨C, hC⟩ := exists_log_ncard_le hN
  obtain ⟨w, b, ν, -, hb⟩ := exists_eigenbasis_of_forall_entropy_ne_top h hΔ.mem_algebra hΔ.symm
    hΔ.isSelfAdjoint hΔ.exists_eq hΔ.powersGenerate
    (fun v => (sq_nonneg _).trans (hΔ.sq_norm_le v))
    fun ρ hρ => forall_entropy_ne_top_of_log_ncard_le h hN.mem_algebra hN.symm
      (fun l => (hN.pos l).le) hN.isEigenbasis hC hρ
  obtain ⟨k, D, -, hk⟩ := hΔ.exists_tsum_inv_pow_le h hb hN
  have hν : ∀ i, 0 < ν i := fun i => zero_lt_one.trans_le (hΔ.one_le_eigenvalue h hb i)
  refine ⟨w, b, ν, k, hΔ.mem_algebra, hΔ.symm, hν, hb, ?_⟩
  refine (summable_iff_tsum_ofReal_ne_top fun i => (inv_pos.2 (pow_pos (hν i) k)).le).2 ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hk
  exact (summable_iff_tsum_ofReal_ne_top
    fun l => (inv_pos.2 (pow_pos (hN.pos l) p)).le).1 hN.summable

/-- **Remark 15, the entropy.** The entropy is finite on all ensembles over `V` iff `Δ̄` has a
Hilbert basis of eigenvectors and the logarithm of the number of states with `Δ ≤ E` is bounded by a
power of `E`. -/
theorem forall_entropy_ne_top_iff (h : IsStateSpace j X) :
    (∀ ρ, IsEnsemble j X ρ → vonNeumannEntropy ρ ≠ ⊤) ↔
      ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (ν : κ → ℝ), (∀ i, 0 ≤ ν i) ∧
        (closureOp j (j ∘ₗ Δ)).IsEigenbasis b ν ∧ ∃ (C : ℝ) (k : ℕ), ∀ E : ℝ, 1 ≤ E →
          {i | ν i ≤ E}.Finite ∧ Real.log ({i | ν i ≤ E}.ncard) ≤ C * E ^ k :=
  forall_entropy_ne_top_iff_log_ncard_le h hΔ.mem_algebra hΔ.symm hΔ.isSelfAdjoint hΔ.exists_eq
    hΔ.powersGenerate fun v => (sq_nonneg _).trans (hΔ.sq_norm_le v)

end IsFullGenerator

end QuantumEnsembles
