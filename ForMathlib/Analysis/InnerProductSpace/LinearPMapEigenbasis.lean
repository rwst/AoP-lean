/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.LinearPMap
public import ForMathlib.Analysis.InnerProductSpace.LinearPMapApprox
public import ForMathlib.Analysis.InnerProductSpace.Spectrum

/-!
# An eigenbasis of `T†T` for a closed operator `T`

Let `T` be a closed, densely defined operator between Hilbert spaces. The positive self-adjoint
operator `T†T` has the Hilbert basis `bₖ` of eigenvectors with the eigenvalues `ωₖ` if and only if
its quadratic form is

`‖T x‖² = ∑ₖ ωₖ |⟨bₖ, x⟩|²` for all `x`, with the value `∞` on both sides for `x ∉ D(T)`.

This file takes the formula as the definition (`LinearPMap.IsGramEigenbasis`), so that `T†T`, its
domain and its self-adjointness are not needed. Such a basis exists if `(1 + c² T†T)⁻¹` is compact.
That is the case if for every `L` the vectors `x ∈ D(T)` with `‖T x‖² < L ‖x‖²` avoid the
orthogonal complement of a finite-dimensional space.

## Main definitions

* `LinearPMap.IsGramEigenbasis T b ω`: `T†T = ∑ₖ ωₖ |bₖ⟩⟨bₖ|`;
* `LinearPMap.IsEigenbasis T b ν`: `T bₖ = νₖ bₖ`.

## Main results

* `LinearPMap.IsClosed.isGramEigenbasis`: the formula follows from `⟨T bₖ, T y⟩ = ωₖ ⟨bₖ, y⟩`;
* `LinearPMap.IsClosed.isCompactOperator_regularization`: the criterion for compactness;
* `LinearPMap.IsClosed.exists_isGramEigenbasis`: existence of the eigenbasis;
* `LinearPMap.IsGramEigenbasis.totallyBounded`: if every interval contains finitely many `ωₖ`, then
  `{x | ‖x‖ ≤ M, ‖T x‖ ≤ M}` is totally bounded;
* `IsSelfAdjoint.regularization_mem_graph`: `(1 + c² T²)⁻¹` commutes with a self-adjoint `T`;
* `IsSelfAdjoint.exists_isEigenbasis`: a positive self-adjoint operator `T` with a compact
  `(1 + c² T²)⁻¹` has a Hilbert basis of eigenvectors;
* `ContinuousLinearMap.isCompactOperator_of_pow`: a symmetric bounded operator is compact if one of
  its powers is.
-/

open scoped InnerProductSpace ENNReal
open Filter Topology

@[expose] public section

namespace LinearPMap

variable {𝕜 E F κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `T†T = ∑ₖ ωₖ |bₖ⟩⟨bₖ|` for a Hilbert basis `bₖ` and numbers `ωₖ ≥ 0`, in the sense of quadratic
forms: `‖T x‖² = ∑ₖ ωₖ |⟨bₖ, x⟩|²`, where both sides are `∞` for `x ∉ D(T)`. -/
structure IsGramEigenbasis (T : E →ₗ.[𝕜] F) (b : HilbertBasis κ 𝕜 E) (ω : κ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ ω k
  enormSq_eq : ∀ x, T.enormSq x = ∑' k, ENNReal.ofReal (ω k) * ‖⟪b k, x⟫_𝕜‖ₑ ^ 2

section Eigenvectors

variable {T : E →ₗ.[𝕜] F} {b : HilbertBasis κ 𝕜 E} {ω : κ → ℝ} {v : κ → T.domain}
  (hv : ∀ k, (v k : E) = b k) (h : ∀ k (y : T.domain), ⟪T (v k), T y⟫_𝕜 = (ω k : 𝕜) * ⟪b k, y⟫_𝕜)

include hv h

private lemma inner_apply_apply [DecidableEq κ] (k l : κ) :
    ⟪T (v k), T (v l)⟫_𝕜 = if k = l then (ω k : 𝕜) else 0 := by
  rw [h, hv, orthonormal_iff_ite.1 b.orthonormal]
  split_ifs <;> simp

private lemma eigenvalue_nonneg (k : κ) : 0 ≤ ω k := by
  classical
  have h1 := inner_apply_apply hv h k k
  rw [ite_eq_left (by rfl), inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖T (v k)‖ ^ 2 = ω k := by exact_mod_cast h1
  exact h2 ▸ sq_nonneg _

/-- `‖∑ₖ cₖ T bₖ‖² = ∑ₖ ωₖ |cₖ|²`. -/
private lemma norm_sum_sq (s : Finset κ) (c : κ → 𝕜) :
    ‖∑ k ∈ s, c k • T (v k)‖ ^ 2 = ∑ k ∈ s, ω k * ‖c k‖ ^ 2 := by
  classical
  have h1 : (‖∑ k ∈ s, c k • T (v k)‖ ^ 2 : 𝕜) = ((∑ k ∈ s, ω k * ‖c k‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← inner_self_eq_norm_sq_to_K, sum_inner, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, inner_apply_apply hv h, ite_eq_left (by rfl)]
      push_cast
      rw [← RCLike.conj_mul]
      ring
    · intro l _ hl
      rw [inner_smul_left, inner_smul_right, inner_apply_apply hv h, ite_eq_right (Ne.symm hl)]
      simp
    · exact fun hn => (hn hk).elim
  exact_mod_cast h1

/-- Bessel's inequality `∑_{k ∈ s} ωₖ |⟨bₖ, x⟩|² ≤ ‖T x‖²`. -/
private lemma sum_le_norm_sq (s : Finset κ) (x : T.domain) :
    ∑ k ∈ s, ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  set S := ∑ k ∈ s, ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2
  set y := ∑ k ∈ s, ⟪b k, x⟫_𝕜 • T (v k)
  have h1 : ‖y‖ ^ 2 = S := norm_sum_sq hv h s _
  have h2 : ⟪y, T x⟫_𝕜 = (S : 𝕜) := by
    rw [sum_inner, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, h]
    push_cast
    rw [← RCLike.conj_mul]
    ring
  have h3 := norm_inner_le_norm (𝕜 := 𝕜) y (T x)
  have hS : 0 ≤ S := h1 ▸ sq_nonneg _
  rw [h2, RCLike.norm_ofReal, abs_of_nonneg hS] at h3
  nlinarith [sq_nonneg (‖y‖ - ‖T x‖)]

end Eigenvectors

/-- **The quadratic form in an eigenbasis.** If `bₖ ∈ D(T)` and `⟨T bₖ, T y⟩ = ωₖ ⟨bₖ, y⟩` for
`y ∈ D(T)`, that is `T†T bₖ = ωₖ bₖ`, then `‖T x‖² = ∑ₖ ωₖ |⟨bₖ, x⟩|²`. -/
theorem IsClosed.isGramEigenbasis [CompleteSpace F] {T : E →ₗ.[𝕜] F} (hT : T.IsClosed)
    {b : HilbertBasis κ 𝕜 E} {ω : κ → ℝ} {v : κ → T.domain} (hv : ∀ k, (v k : E) = b k)
    (h : ∀ k (y : T.domain), ⟪T (v k), T y⟫_𝕜 = (ω k : 𝕜) * ⟪b k, y⟫_𝕜) :
    T.IsGramEigenbasis b ω := by
  have hω := eigenvalue_nonneg hv h
  refine ⟨hω, fun x => ?_⟩
  have hterm : ∀ k, ENNReal.ofReal (ω k) * ‖⟪b k, x⟫_𝕜‖ₑ ^ 2 =
      ENNReal.ofReal (ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2) := fun k => by
    rw [ENNReal.ofReal_mul (hω k), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h0 : ∀ k, 0 ≤ ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2 := fun k => mul_nonneg (hω k) (sq_nonneg _)
  simp_rw [hterm]
  by_cases hs : Summable fun k => ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2
  · -- the series for `T x` converges
    have hcau : CauchySeq fun s : Finset κ => ∑ k ∈ s, ⟪b k, x⟫_𝕜 • T (v k) := by
      rw [cauchySeq_finset_iff_vanishing_norm]
      intro ε hε
      obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.1 hs (ε ^ 2) (by positivity)
      refine ⟨s, fun t ht => ?_⟩
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [norm_sum_sq hv h]
      exact (Real.le_norm_self _).trans_lt (hs' t ht)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
    obtain ⟨hx, hTx⟩ := hT.exists_mem_domain_of_hasSum (x := fun k => ⟪b k, x⟫_𝕜 • v k) (y := x)
      (z := z) (by simpa only [Submodule.coe_smul, hv, b.repr_apply_apply] using b.hasSum_repr x)
      (by simp only [LinearPMap.map_smul]; exact hz)
    have h1 : HasSum (fun k => ω k * ‖⟪b k, x⟫_𝕜‖ ^ 2) (‖z‖ ^ 2) :=
      ((hz.norm.pow 2).congr fun s => norm_sum_sq hv h s _)
    rw [enormSq_of_mem hx, hTx, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, h1.tsum_eq,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · have hx : x ∉ T.domain := fun hx => hs (summable_of_sum_le h0 fun s =>
      sum_le_norm_sq hv h s ⟨x, hx⟩)
    rw [enormSq, dite_eq_right hx]
    by_contra hne
    exact hs (((ENNReal.summable_toReal (Ne.symm hne))).congr fun k => ENNReal.toReal_ofReal (h0 k))

variable [CompleteSpace E] [CompleteSpace F] {T : E →ₗ.[𝕜] F} {c : ℝ}

/-- `(1 + c² T†T)⁻¹` is symmetric. -/
theorem IsClosed.isSymmetric_regularization (hT : T.IsClosed) (hc : 0 < c) :
    (T.regularization c : E →ₗ[𝕜] E).IsSymmetric := by
  have key : ∀ z w, ⟪z, T.regularization c w⟫_𝕜 =
      ⟪T.regularization c z, T.regularization c w⟫_𝕜 +
        (c : 𝕜) ^ 2 * ⟪T.approx c z, T.approx c w⟫_𝕜 := fun z w => by
    obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc w
    have h := hT.inner_sub_regularization hc z ⟨_, hx⟩
    rw [hTx, inner_sub_left] at h
    linear_combination h
  intro z w
  change ⟪T.regularization c z, w⟫_𝕜 = ⟪z, T.regularization c w⟫_𝕜
  rw [← inner_conj_symm, key w z, key z w]
  simp only [_root_.map_add, map_mul, map_pow, RCLike.conj_ofReal, inner_conj_symm]

/-- `‖x‖² + c² ‖T x‖² = Re ⟨z, x⟩` for `x = (1 + c² T†T)⁻¹ z`. -/
theorem IsClosed.norm_regularization_sq_add (hT : T.IsClosed) (hc : 0 < c) (z : E) :
    ‖T.regularization c z‖ ^ 2 + c ^ 2 * ‖T.approx c z‖ ^ 2 =
      RCLike.re ⟪z, T.regularization c z⟫_𝕜 := by
  obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc z
  have h := congrArg RCLike.re (hT.inner_sub_regularization hc z ⟨_, hx⟩)
  rw [hTx, inner_sub_left, _root_.map_sub, inner_self_eq_norm_sq, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at h
  linarith

/-- **A criterion for compactness.** If for every `L` there is a finite-dimensional space `K` such
that `L ‖x‖² ≤ ‖T x‖²` for all `x ∈ D(T)` orthogonal to `K`, then `(1 + c² T†T)⁻¹` is compact. -/
theorem IsClosed.isCompactOperator_regularization (hT : T.IsClosed) (hc : 0 < c)
    (h : ∀ L : ℝ, ∃ K : Submodule 𝕜 E, FiniteDimensional 𝕜 K ∧
      ∀ x : T.domain, (∀ y ∈ K, ⟪(x : E), y⟫_𝕜 = 0) → L * ‖(x : E)‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    IsCompactOperator (T.regularization c) := by
  set R := T.regularization c with hR
  have hmem : R ∈ _root_.closure {S : E →L[𝕜] E | IsCompactOperator S} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hK, hL⟩ := h (2 / (ε * c ^ 2))
    -- cut off with the projection on `R K`
    set G : Submodule 𝕜 E := K.map (R : E →ₗ[𝕜] E)
    have hG : FiniteDimensional 𝕜 G := inferInstance
    refine ⟨R ∘L G.starProjection, ?_, ?_⟩
    · have h1 : IsCompactOperator (G.subtypeL : G → E) :=
        (isCompactOperator_id_iff_finiteDimensional.2 hG).clm_comp G.subtypeL
      exact (h1.comp_clm G.orthogonalProjectionOnto).clm_comp R
    · refine lt_of_le_of_lt ?_ (half_lt_self hε)
      rw [dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      set w := z - G.starProjection z with hw
      have hwn : ‖w‖ ≤ ‖z‖ := by
        rw [hw, ← Submodule.starProjection_orthogonal_val]
        exact Submodule.norm_starProjection_apply_le _ _
      have hRw : (R - R ∘L G.starProjection) z = R w := by
        rw [hw, _root_.map_sub]
        rfl
      rw [hRw]
      obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc w
      have h1 := hL ⟨_, hx⟩ fun y hy => by
        have h2 := hT.isSymmetric_regularization hc w y
        exact h2.trans (Submodule.starProjection_inner_eq_zero (K := G) z _ ⟨y, hy, rfl⟩)
      rw [hTx] at h1
      have h2 := hT.norm_regularization_sq_add hc w
      have h3 := (RCLike.re_le_norm ⟪w, R w⟫_𝕜).trans (norm_inner_le_norm _ _)
      change _ * ‖R w‖ ^ 2 ≤ _ at h1
      rw [← hR] at h2
      have h4 : 2 / ε * ‖R w‖ ^ 2 ≤ ‖w‖ * ‖R w‖ := by
        have h5 : c ^ 2 * (2 / (ε * c ^ 2) * ‖R w‖ ^ 2) = 2 / ε * ‖R w‖ ^ 2 := by field_simp
        rw [← h5]
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        have h6 := sq_nonneg ‖R w‖
        linarith
      rcases (norm_nonneg (R w)).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · have h5 : 2 / ε * ‖R w‖ ≤ ‖w‖ := by
          refine le_of_mul_le_mul_right ?_ h0
          calc _ = 2 / ε * ‖R w‖ ^ 2 := by ring
            _ ≤ _ := h4
        calc ‖R w‖ = ε / 2 * (2 / ε * ‖R w‖) := by field_simp
          _ ≤ ε / 2 * ‖z‖ := by gcongr; exact h5.trans hwn
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hmem

/-- **An eigenbasis of `T†T` exists** if `(1 + c² T†T)⁻¹` is compact for some `c > 0`. The basis
vectors are in `D(T)`, with `⟨T bₖ, T y⟩ = ωₖ ⟨bₖ, y⟩` for `y ∈ D(T)`, and they are eigenvectors of
`(1 + c² T†T)⁻¹` with non-zero eigenvalues. -/
theorem IsClosed.exists_isGramEigenbasis (hT : T.IsClosed) (hd : Dense (T.domain : Set E))
    (hc : 0 < c) (hR : IsCompactOperator (T.regularization c)) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (ω : w → ℝ) (v : w → T.domain),
      T.IsGramEigenbasis b ω ∧ (∀ k, (v k : E) = b k) ∧
        (∀ k (y : T.domain), ⟪T (v k), T y⟫_𝕜 = (ω k : 𝕜) * ⟪b k, y⟫_𝕜) ∧
          ∀ k, ∃ μ : 𝕜, μ ≠ 0 ∧ T.regularization c (b k) = μ • b k := by
  obtain ⟨w, b, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_eigenvectors hR
    (hT.isSymmetric_regularization hc)
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  choose! μ hμ using hev
  have hμ' : ∀ k : w, T.regularization c (b k) = μ k • b k := fun k => by
    rw [hb]
    exact hμ k k.2
  have hne : ∀ k : w, μ k ≠ 0 := fun k h0 => by
    have h1 : b k = 0 := by
      refine hd.eq_zero_of_mem_orthogonal (𝕜 := 𝕜) ?_
      refine (Submodule.mem_orthogonal' _ _).2 fun y hy => ?_
      have h2 := hT.inner_sub_regularization hc (b k) ⟨y, hy⟩
      obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc (b k)
      have h3 : (⟨_, hx⟩ : T.domain) = 0 :=
        Subtype.ext ((hμ' k).trans (by rw [h0, zero_smul]; rfl))
      rwa [← hTx, h3, LinearPMap.map_zero, inner_zero_left, mul_zero, hμ', h0, zero_smul,
        sub_zero] at h2
    exact b.orthonormal.ne_zero k h1
  have hdom : ∀ k : w, b k ∈ T.domain := fun k => by
    obtain ⟨hx, -⟩ := hT.exists_mem_domain hc (b k)
    rw [hμ'] at hx
    simpa [smul_smul, inv_mul_cancel₀ (hne k)] using T.domain.smul_mem (μ k)⁻¹ hx
  set v : w → T.domain := fun k => ⟨b k, hdom k⟩ with hv
  have happ : ∀ k : w, T.approx c (b k) = μ k • T (v k) := fun k => by
    obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc (b k)
    rw [← hTx, ← LinearPMap.map_smul]
    congr 1
    exact Subtype.ext (hμ' k)
  -- `T†T bₖ = λ bₖ` with a number `λ`, which is `‖T bₖ‖²`
  have h1 : ∀ k (y : T.domain), ⟪T (v k), T y⟫_𝕜 =
      (1 - starRingEnd 𝕜 (μ k)) / ((c : 𝕜) ^ 2 * starRingEnd 𝕜 (μ k)) * ⟪b k, y⟫_𝕜 :=
      fun k y => by
    have h2 := hT.inner_sub_regularization hc (b k) y
    have h3 : starRingEnd 𝕜 (μ k) ≠ 0 := (map_ne_zero _).2 (hne k)
    rw [happ, hμ', inner_sub_left, inner_smul_left, inner_smul_left] at h2
    field_simp
    linear_combination -h2
  have h2 : ∀ k (y : T.domain), ⟪T (v k), T y⟫_𝕜 = ((‖T (v k)‖ ^ 2 : ℝ) : 𝕜) * ⟪b k, y⟫_𝕜 :=
      fun k y => by
    have h3 := h1 k (v k)
    rw [inner_self_eq_norm_sq_to_K, hv, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h3
    rw [h1 k y]
    push_cast
    rw [h3]
    simp
  exact ⟨w, b, _, v, hT.isGramEigenbasis (fun _ => rfl) h2, fun _ => rfl, h2,
    fun k => ⟨μ k, hne k, hμ' k⟩⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Compactness of the sets of bounded `‖x‖` and `‖T x‖`**, if `T†T` has an eigenbasis with
finitely many eigenvalues `ωₖ ≤ L` for every `L`. -/
theorem IsGramEigenbasis.totallyBounded {b : HilbertBasis κ 𝕜 E} {ω : κ → ℝ}
    (h : T.IsGramEigenbasis b ω) (hfin : ∀ L : ℝ, {k | ω k ≤ L}.Finite) (M : ℝ) :
    TotallyBounded {x : E | ‖x‖ ≤ M ∧ T.enormSq x ≤ ENNReal.ofReal (M ^ 2)} := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set L := (2 * (|M| + 1) / ε) ^ 2 with hL
  have hL0 : 0 < L := by positivity
  set s := (hfin L).toFinset
  -- the cut-off `P x = ∑_{ωₖ ≤ L} ⟨bₖ, x⟩ bₖ` has finite rank
  set P : E →L[𝕜] E := ∑ k ∈ s, (innerSL 𝕜 (b k)).smulRight (b k) with hP
  have hPx : ∀ x, P x = ∑ k ∈ s, ⟪b k, x⟫_𝕜 • b k := fun x => by
    rw [hP, _root_.sum_apply]
    rfl
  have hPc : IsCompactOperator P := by
    rw [hP]
    refine Finset.sum_induction _ (fun S : E →L[𝕜] E => IsCompactOperator S)
      (fun _ _ => IsCompactOperator.add) isCompactOperator_zero fun k _ => ?_
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b k))).clm_comp
      (ContinuousLinearMap.toSpanSingleton 𝕜 (b k))
  have hPt : TotallyBounded (P '' Metric.closedBall 0 M) :=
    (hPc.isCompact_closure_image_closedBall M).totallyBounded.subset subset_closure
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hPt (ε / 2) (by positivity)
  refine ⟨t, ht, fun x ⟨hx, hTx⟩ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov ⟨x, by simpa using hx, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  -- `‖x - P x‖² ≤ L⁻¹ ‖T x‖²`
  have h1 : ‖x - P x‖ₑ ^ 2 * ENNReal.ofReal L ≤ ENNReal.ofReal (M ^ 2) := by
    refine le_trans ?_ hTx
    classical
    have hc : ∀ k, ⟪b k, x - P x⟫_𝕜 = if k ∈ s then 0 else ⟪b k, x⟫_𝕜 := fun k => by
      rw [inner_sub_right, hPx, inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
      by_cases hk : k ∈ s <;> simp [hk]
    have hpars : ‖x - P x‖ₑ ^ 2 = ∑' k, ‖⟪b k, x - P x⟫_𝕜‖ₑ ^ 2 := by
      have h2 := lp.hasSum_norm (p := 2) (by norm_num) (b.repr (x - P x))
      simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map,
        ENNReal.toReal_ofNat, Real.rpow_two] at h2
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← h2.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h2.summable]
      exact tsum_congr fun k => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hpars, h.enormSq_eq, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k => ?_
    rw [hc]
    split_ifs with hk
    · simp
    · rw [mul_comm]
      gcongr
      have : ¬ ω k ≤ L := fun hle => hk ((hfin L).mem_toFinset.2 hle)
      linarith
  have h2 : ‖x - P x‖ ^ 2 * L ≤ M ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1
  have h3 : ‖x - P x‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    refine lt_of_le_of_lt ((le_div_iff₀ hL0).2 h2) ?_
    rw [div_lt_iff₀ hL0, hL, ← mul_pow, ← sq_abs M]
    have : ε / 2 * (2 * (|M| + 1) / ε) = |M| + 1 := by field_simp
    rw [this]
    exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  rw [Metric.mem_ball] at hxy ⊢
  calc dist x y ≤ dist x (P x) + dist (P x) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) hxy
    _ = ε := by ring

/-! ### Self-adjoint operators -/

/-- The vectors of the Hilbert basis `b` are eigenvectors of `T`, with the real eigenvalues `ν`. -/
def IsEigenbasis (T : E →ₗ.[𝕜] E) (b : HilbertBasis κ 𝕜 E) (ν : κ → ℝ) : Prop :=
  ∀ k, (b k, (ν k : 𝕜) • b k) ∈ T.graph

variable {S : E →ₗ.[𝕜] E}

/-- If `⟨x, S y⟩ = ⟨w, y⟩` for all `y ∈ D(S)` and `S` is self-adjoint, then `S x = w`. -/
lemma _root_.IsSelfAdjoint.mem_graph_of_inner_eq (hS : IsSelfAdjoint S) {x w : E}
    (h : ∀ y : S.domain, ⟪x, S y⟫_𝕜 = ⟪w, y⟫_𝕜) : (x, w) ∈ S.graph := by
  have hd : Dense (S.domain : Set E) := hS.dense_domain
  have h1 : x ∈ S†.domain := mem_adjoint_domain_of_exists x ⟨w, fun y => (h y).symm⟩
  have h2 : S† ⟨x, h1⟩ = w := adjoint_apply_eq hd ⟨x, h1⟩ fun y => (h y).symm
  have h3 : (x, w) ∈ S†.graph := (mem_graph_iff _).2 ⟨⟨x, h1⟩, rfl, h2⟩
  rwa [isSelfAdjoint_def.1 hS] at h3

/-- `⟨x, S y⟩ = ⟨S x, y⟩` for a self-adjoint `S`, in terms of the graph. -/
lemma _root_.IsSelfAdjoint.inner_eq_of_mem_graph (hS : IsSelfAdjoint S) {x x' y y' : E}
    (hx : (x, x') ∈ S.graph) (hy : (y, y') ∈ S.graph) : ⟪x, y'⟫_𝕜 = ⟪x', y⟫_𝕜 := by
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 hx
  obtain ⟨v, rfl, rfl⟩ := (mem_graph_iff _).1 hy
  exact (hS.isFormalAdjoint u v).symm

section SelfAdjoint

variable (hS : IsSelfAdjoint S) (hc : 0 < c)

include hS hc

/-- `S (1 + c² S²)⁻¹ z = approx c z`. -/
lemma regularization_approx_mem_graph (z : E) :
    (S.regularization c z, S.approx c z) ∈ S.graph := by
  obtain ⟨hx, hx'⟩ := (hS.isClosed).exists_mem_domain hc z
  exact (mem_graph_iff _).2 ⟨⟨_, hx⟩, rfl, hx'⟩

/-- `c² S² (1 + c² S²)⁻¹ z = z - (1 + c² S²)⁻¹ z`. -/
lemma approx_mem_graph (z : E) :
    (S.approx c z, ((c : 𝕜) ^ 2)⁻¹ • (z - S.regularization c z)) ∈ S.graph := by
  have hc' : (c : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc.ne')
  refine hS.mem_graph_of_inner_eq fun y => ?_
  rw [inner_smul_left, hS.isClosed.inner_sub_regularization hc, map_inv₀, map_pow,
    RCLike.conj_ofReal, inv_mul_cancel_left₀ hc']

/-- **`(1 + c² S²)⁻¹` commutes with `S`**: if `S a = b`, then `S (1 + c² S²)⁻¹ a` is
`(1 + c² S²)⁻¹ b`. -/
theorem _root_.IsSelfAdjoint.approx_eq_regularization {a b : E} (h : (a, b) ∈ S.graph) :
    S.approx c a = S.regularization c b := by
  have hc' : (c : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc.ne')
  -- `d = S x - y` with `x = R a`, `y = R b` satisfies `d + c² S² d = 0`
  set d := S.approx c a - S.regularization c b with hd
  have h1 : (c : 𝕜) ^ 2 ≠ 0 := hc'
  -- `S (S x) = c⁻² (a - x)`, and `S` of this is `c⁻² (b - S x)`
  have h2 := approx_mem_graph hS hc a
  have h3 : (((c : 𝕜) ^ 2)⁻¹ • (a - S.regularization c a),
      ((c : 𝕜) ^ 2)⁻¹ • (b - S.approx c a)) ∈ S.graph := by
    have := S.graph.smul_mem ((c : 𝕜) ^ 2)⁻¹
      (S.graph.sub_mem h (regularization_approx_mem_graph hS hc a))
    simpa using this
  set e := ((c : 𝕜) ^ 2)⁻¹ • (a - S.regularization c a) - S.approx c b with he
  have h4 : (d, e) ∈ S.graph := by
    simpa using S.graph.sub_mem h2 (regularization_approx_mem_graph hS hc b)
  have h5 : (e, -((c : 𝕜) ^ 2)⁻¹ • d) ∈ S.graph := by
    have := S.graph.sub_mem h3 (approx_mem_graph hS hc b)
    convert this using 1
    simp only [Prod.mk_sub_mk, he, Prod.mk.injEq, true_and, hd, ← smul_sub, neg_smul, ← smul_neg]
    congr 1
    abel
  have h6 := hS.inner_eq_of_mem_graph h4 h5
  rw [inner_smul_right] at h6
  have h7 : ‖e‖ ^ 2 + (c ^ 2)⁻¹ * ‖d‖ ^ 2 = 0 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h6
    have h8 : (((c ^ 2)⁻¹ * ‖d‖ ^ 2 + ‖e‖ ^ 2 : ℝ) : 𝕜) = 0 := by
      push_cast
      linear_combination -h6
    have h9 : (c ^ 2)⁻¹ * ‖d‖ ^ 2 + ‖e‖ ^ 2 = 0 := by exact_mod_cast h8
    linarith
  have h8 : ‖d‖ ^ 2 = 0 := by
    have h9 : 0 < (c ^ 2)⁻¹ := by positivity
    nlinarith [sq_nonneg ‖e‖, sq_nonneg ‖d‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8))

/-- `S` maps `(1 + c² S²)⁻¹ a` to `(1 + c² S²)⁻¹ b` if `S a = b`. -/
theorem _root_.IsSelfAdjoint.regularization_mem_graph {a b : E} (h : (a, b) ∈ S.graph) :
    (S.regularization c a, S.regularization c b) ∈ S.graph :=
  hS.approx_eq_regularization hc h ▸ regularization_approx_mem_graph hS hc a

/-- **A positive self-adjoint operator with compact `(1 + c² S²)⁻¹` has an eigenbasis.** -/
theorem _root_.IsSelfAdjoint.exists_isEigenbasis
    (hpos : ∀ x : S.domain, 0 ≤ RCLike.re ⟪(x : E), S x⟫_𝕜)
    (hR : IsCompactOperator (S.regularization c)) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (ν : w → ℝ), (∀ k, 0 ≤ ν k) ∧ S.IsEigenbasis b ν := by
  obtain ⟨w, b, ω, v, hb, hv, hev, -⟩ :=
    hS.isClosed.exists_isGramEigenbasis hS.dense_domain hc hR
  refine ⟨w, b, fun k => √(ω k), fun k => Real.sqrt_nonneg _, fun k => ?_⟩
  -- `y = S b - √ω b` satisfies `S y = -√ω y`
  set r := √(ω k)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : (r : 𝕜) * r = (ω k : 𝕜) := by exact_mod_cast Real.mul_self_sqrt (hb.nonneg k)
  have h1 : (b k, S (v k)) ∈ S.graph := (mem_graph_iff _).2 ⟨v k, hv k, rfl⟩
  have h2 : (S (v k), (ω k : 𝕜) • b k) ∈ S.graph := hS.mem_graph_of_inner_eq fun y => by
    rw [hev, inner_smul_left, RCLike.conj_ofReal]
  have h3 : (S (v k) - (r : 𝕜) • b k, -(r : 𝕜) • (S (v k) - (r : 𝕜) • b k)) ∈ S.graph := by
    have := S.graph.sub_mem h2 (S.graph.smul_mem (r : 𝕜) h1)
    convert this using 1
    simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk.injEq, true_and]
    rw [smul_sub, smul_smul, neg_mul, hr2, neg_smul, neg_smul]
    abel
  suffices h0 : S (v k) - (r : 𝕜) • b k = 0 by rwa [sub_eq_zero.1 h0] at h1
  rcases hr.eq_or_lt with h0 | h0
  · have h4 := hev k (v k)
    have h5 : ω k = 0 := by
      have := Real.sqrt_eq_zero (hb.nonneg k)
      exact this.1 h0.symm
    rw [h5, RCLike.ofReal_zero, zero_mul, inner_self_eq_zero] at h4
    rw [h4, ← h0]
    simp
  · obtain ⟨y, hy, hy'⟩ := (mem_graph_iff _).1 h3
    have h4 := hpos y
    simp only at hy hy'
    rw [hy', hy, inner_smul_right, inner_self_eq_norm_sq_to_K, neg_mul, _root_.map_neg,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h4
    have h5 : ‖S (v k) - (r : 𝕜) • b k‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖S (v k) - (r : 𝕜) • b k‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

end SelfAdjoint

end LinearPMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {R : E →L[𝕜] E}

/-- A symmetric operator is compact if its square is: `‖R x‖² ≤ ‖R² x‖ ‖x‖`. -/
lemma isCompactOperator_of_mul_self (hR : (R : E →ₗ[𝕜] E).IsSymmetric)
    (h : IsCompactOperator (R * R : E →L[𝕜] E)) : IsCompactOperator R := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (R : E →ₗ[𝕜] E) one_pos).2 ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  have h1 : TotallyBounded ((R * R : E →L[𝕜] E) '' Metric.closedBall 0 1) :=
    (IsCompactOperator.isCompact_closure_image_closedBall (f := ((R * R : E →L[𝕜] E) : E →ₗ[𝕜] E))
      h 1).totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, ht, htf, hcov⟩ := h1.exists_subset
    (Metric.dist_mem_uniformity (show 0 < ε ^ 2 / 2 by positivity))
  choose! g hg hg' using fun y (hy : y ∈ t) => ht hy
  refine ⟨(fun y => R (g y)) '' t, htf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  have h2 : ‖x - g y‖ ≤ 2 := by
    have h3 : ‖x‖ ≤ 1 := by simpa using hx
    have h4 : ‖g y‖ ≤ 1 := by simpa using hg y hy
    linarith [norm_sub_le x (g y)]
  have h3 : ‖(R * R) (x - g y)‖ < ε ^ 2 / 2 := by
    have h4 : dist ((R * R) x) y < ε ^ 2 / 2 := hxy
    rwa [← hg' y hy, dist_eq_norm, ← map_sub] at h4
  have h4 : ‖R (x - g y)‖ ^ 2 ≤ ‖(R * R) (x - g y)‖ * ‖x - g y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    have h5 : ⟪R (x - g y), R (x - g y)⟫_𝕜 = ⟪(R * R) (x - g y), x - g y⟫_𝕜 :=
      (hR (R (x - g y)) (x - g y)).symm
    rw [h5]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖R x - R (g y)‖ < ε
  rw [← map_sub]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h4.trans_lt ?_)
  have h6 := norm_nonneg ((R * R) (x - g y))
  nlinarith

/-- **A symmetric bounded operator is compact if one of its powers is compact.** -/
theorem isCompactOperator_of_pow (hR : (R : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ}
    (h : IsCompactOperator (R ^ n : E →L[𝕜] E)) : IsCompactOperator R := by
  have hpow : ∀ m, ((R ^ m : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric := fun m => by
    induction m with
    | zero => exact fun x y => rfl
    | succ m ih =>
      intro x y
      have h1 : ⟪(R ^ (m + 1)) x, y⟫_𝕜 = ⟪(R ^ m) (R x), y⟫_𝕜 := by rw [pow_succ]; rfl
      have h2 : ⟪x, (R ^ (m + 1)) y⟫_𝕜 = ⟪x, R ((R ^ m) y)⟫_𝕜 := by rw [pow_succ']; rfl
      exact h1.trans ((ih _ _).trans ((hR _ _).trans h2.symm))
  have key : ∀ r, IsCompactOperator (R ^ 2 ^ r : E →L[𝕜] E) → IsCompactOperator R := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      intro h1
      refine ih (isCompactOperator_of_mul_self (hpow _) ?_)
      rwa [pow_succ, mul_two, pow_add] at h1
  refine key n ?_
  have h1 : R ^ 2 ^ n = R ^ (2 ^ n - n) * R ^ n := by
    rw [← pow_add, Nat.sub_add_cancel Nat.lt_two_pow_self.le]
  rw [h1]
  exact h.clm_comp (R ^ (2 ^ n - n))

end ContinuousLinearMap
