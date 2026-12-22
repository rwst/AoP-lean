/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.CFCEigenvector
public import ForMathlib.Analysis.InnerProductSpace.LinearPMapEigenbasis
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The spectral subspace `T†T ≤ L` of a closed operator

Let `T` be a closed operator on a complex Hilbert space. This file defines the space of the states
with `T†T ≤ L`, the range of the spectral projection of `T†T` for the interval `[0, L]`, without the
spectral theorem for unbounded operators. With the bounded operator `R = (1 + T†T)⁻¹`
(`LinearPMap.regularization`) the condition is `(1 + L) R ≥ 1`. So the space is the kernel of `f(R)`
for the continuous function `f(t) = max (1 - (1 + L) t) 0`.

A unitary that commutes with `T` commutes with `R`, and so it maps the space to itself.

## Main definitions

* `LinearPMap.gramSpectralSubspace T L`;
* `LinearPMap.IsInvariantUnder T U`: `U` maps the domain of `T` to itself, and `T U = U T` there.

## Main results

* `LinearPMap.IsClosed.norm_sq_le_of_mem_gramSpectralSubspace`: a state `x` in the space is in the
  domain of `T`, with `‖T x‖² ≤ L ‖x‖²`;
* `LinearPMap.IsClosed.mem_gramSpectralSubspace_iff`: if `T†T = ∑ₖ ωₖ |bₖ⟩⟨bₖ|`, the space consists
  of the combinations of the `bₖ` with `ωₖ ≤ L`;
* `LinearPMap.IsClosed.finiteDimensional_gramSpectralSubspace`: it has finite dimension if finitely
  many `ωₖ` are at most `L`;
* `LinearPMap.IsInvariantUnder.map_mem_gramSpectralSubspace`: the action of a symmetry.
-/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {L : ℝ}

/-- The function `t ↦ max (1 - (1 + L) t) 0`. It vanishes at `t = 1 / (1 + ω)` iff `ω ≤ L`. -/
def lowCut (L t : ℝ) : ℝ := max (1 - (1 + L) * t) 0

lemma continuous_lowCut (L : ℝ) : Continuous (lowCut L) := by
  unfold lowCut
  fun_prop

lemma lowCut_inv_eq_zero_iff {ω : ℝ} (hω : 0 ≤ ω) : lowCut L (1 + ω)⁻¹ = 0 ↔ ω ≤ L := by
  rw [lowCut, max_eq_right_iff, sub_nonpos, ← div_eq_mul_inv, one_le_div (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The states with `T†T ≤ L`**, the spectral subspace of `T†T` for the interval `[0, L]`. -/
def gramSpectralSubspace (T : E →ₗ.[ℂ] E) (L : ℝ) : Submodule ℂ E :=
  LinearMap.ker (cfc (lowCut L) (T.regularization 1) : E →L[ℂ] E).toLinearMap

lemma mem_gramSpectralSubspace {x : E} :
    x ∈ T.gramSpectralSubspace L ↔ cfc (lowCut L) (T.regularization 1) x = 0 := Iff.rfl

lemma IsClosed.isSelfAdjoint_regularization (hT : T.IsClosed) :
    IsSelfAdjoint (T.regularization 1) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (hT.isSymmetric_regularization one_pos)

/-- **`T†T ≤ L` on the space**: its elements are in the domain of `T`, and `‖T x‖² ≤ L ‖x‖²`. -/
theorem IsClosed.norm_sq_le_of_mem_gramSpectralSubspace (hT : T.IsClosed) (hL : 0 ≤ L) {x : E}
    (hx : x ∈ T.gramSpectralSubspace L) :
    ∃ h : x ∈ T.domain, ‖T ⟨x, h⟩‖ ^ 2 ≤ L * ‖x‖ ^ 2 := by
  set R := T.regularization 1 with hR
  have hRs : IsSelfAdjoint R := hT.isSelfAdjoint_regularization
  have hL1 : 0 < (1 + L)⁻¹ := by positivity
  -- `k(t) = 1 / max(t, 1 / (1 + L))` satisfies `t k(t) = 1 - f(t)`
  set k : ℝ → ℝ := fun t => (max t (1 + L)⁻¹)⁻¹ with hk
  have hkc : Continuous k := (continuous_id.max continuous_const).inv₀ fun t =>
    (hL1.trans_le (le_max_right _ _)).ne'
  have hkt : ∀ t, t * k t = 1 - lowCut L t := fun t => by
    rcases le_total (1 + L)⁻¹ t with h | h
    · have h1 : 1 ≤ (1 + L) * t := by rwa [inv_le_iff_one_le_mul₀' (by positivity)] at h
      rw [hk, lowCut, max_eq_right (by linarith)]
      simp only [max_eq_left h, sub_zero]
      exact mul_inv_cancel₀ (hL1.trans_le h).ne'
    · have h1 : (1 + L) * t ≤ 1 := by
        rw [← le_div_iff₀' (by positivity), one_div]
        exact h
      rw [hk, lowCut, max_eq_left (by linarith)]
      simp only [max_eq_right h, inv_inv]
      ring
  set y := cfc k R x with hy
  have hRy : R y = x := by
    have h1 : R * cfc k R = 1 - cfc (lowCut L) R := by
      calc R * cfc k R = cfc (fun t => t) R * cfc k R := by rw [cfc_id' ℝ R]
        _ = cfc (fun t => 1 - lowCut L t) R := by
          rw [← cfc_mul (fun t => t) k R continuousOn_id hkc.continuousOn]
          exact cfc_congr fun t _ => hkt t
        _ = 1 - cfc (lowCut L) R := by
          rw [cfc_sub (fun _ => 1) (lowCut L) R continuousOn_const
            (continuous_lowCut L).continuousOn, cfc_const_one ℝ R]
    have h2 := congrArg (fun S : E →L[ℂ] E => S x) h1
    have h3 : cfc (lowCut L) R x = 0 := hx
    simpa [h3] using h2
  obtain ⟨hdom, hTx⟩ := hT.exists_mem_domain one_pos y
  have hnorm := hT.norm_regularization_sq_add one_pos y
  change R y ∈ T.domain at hdom
  have hxd : x ∈ T.domain := hRy ▸ hdom
  have hTx' : T ⟨x, hxd⟩ = T.approx 1 y := by
    rw [← hTx]
    congr 1
    exact Subtype.ext hRy.symm
  refine ⟨hxd, ?_⟩
  rw [hTx']
  change ‖R y‖ ^ 2 + _ = RCLike.re ⟪y, R y⟫_ℂ at hnorm
  rw [hRy, one_pow, one_mul] at hnorm
  -- `k ≤ 1 + L`
  have hle : RCLike.re ⟪y, x⟫_ℂ ≤ (1 + L) * ‖x‖ ^ 2 := by
    have h1 : cfc k R ≤ algebraMap ℝ (E →L[ℂ] E) (1 + L) := by
      rw [← cfc_const (1 + L) R]
      refine cfc_mono (fun t _ => ?_) hkc.continuousOn continuousOn_const
      exact inv_le_of_inv_le₀ (by positivity) (le_max_right _ _)
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr h1)).re_inner_nonneg_left x
    rw [_root_.sub_apply, inner_sub_left, _root_.map_sub, sub_nonneg,
      Algebra.algebraMap_eq_smul_one,
      _root_.smul_apply, one_apply_eq_self, ← Complex.coe_smul, inner_smul_left,
      inner_self_eq_norm_sq_to_K, Complex.conj_ofReal] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  linarith

/-- `(1 + T†T)⁻¹ x = (1 + ω)⁻¹ x` if `T†T x = ω x`. -/
lemma IsClosed.regularization_apply_eq_smul (hT : T.IsClosed) {x : T.domain} {ω : ℝ} (hω : 0 ≤ ω)
    (h : ∀ y : T.domain, ⟪T x, T y⟫_ℂ = (ω : ℂ) * ⟪(x : E), y⟫_ℂ) :
    T.regularization 1 (x : E) = (((1 + ω)⁻¹ : ℝ) : ℂ) • (x : E) := by
  obtain ⟨hd, hTd⟩ := hT.exists_mem_domain one_pos (x : E)
  set d : T.domain := ⟨_, hd⟩ - (((1 + ω)⁻¹ : ℝ) : ℂ) • x with hdd
  have hω1 : (((1 + ω : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  -- `d` satisfies `-⟨d, y⟩ = ⟨T d, T y⟩`
  have h1 : ∀ y : T.domain, -⟪(d : E), y⟫_ℂ = ⟪T d, T y⟫_ℂ := fun y => by
    have h2 := hT.inner_sub_regularization one_pos (x : E) y
    rw [← hTd, inner_sub_left] at h2
    have h3 : (d : E) = T.regularization 1 (x : E) - (((1 + ω)⁻¹ : ℝ) : ℂ) • (x : E) := rfl
    rw [h3, inner_sub_left, hdd, LinearPMap.map_sub, inner_sub_left, LinearPMap.map_smul,
      inner_smul_left, inner_smul_left, h, Complex.conj_ofReal]
    push_cast at h2 hω1 ⊢
    field_simp
    linear_combination (1 + (ω : ℂ)) * h2
  have h2 := congrArg RCLike.re (h1 d)
  rw [_root_.map_neg, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
  have h3 : ‖(d : E)‖ = 0 := by nlinarith [sq_nonneg ‖(d : E)‖, sq_nonneg ‖T d‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

section Eigenbasis

variable {κ : Type*} {b : HilbertBasis κ ℂ E} {ω : κ → ℝ} {v : κ → T.domain}

/-- **The space in an eigenbasis.** If `T†T bₖ = ωₖ bₖ`, then `x` is in the space iff its components
`⟨bₖ, x⟩` vanish for `ωₖ > L`. -/
theorem IsClosed.mem_gramSpectralSubspace_iff (hT : T.IsClosed) (hω : ∀ k, 0 ≤ ω k)
    (hv : ∀ k, (v k : E) = b k)
    (h : ∀ k (y : T.domain), ⟪T (v k), T y⟫_ℂ = (ω k : ℂ) * ⟪b k, y⟫_ℂ) {x : E} :
    x ∈ T.gramSpectralSubspace L ↔ ∀ k, L < ω k → ⟪b k, x⟫_ℂ = 0 := by
  have hRs := hT.isSelfAdjoint_regularization
  have h1 : ∀ k, cfc (lowCut L) (T.regularization 1) (b k) =
      (lowCut L (1 + ω k)⁻¹ : ℂ) • b k := fun k =>
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hRs
      (continuous_lowCut L).continuousOn (by
      rw [← hv]
      exact hT.regularization_apply_eq_smul (hω k) fun y => by rw [h, hv])
  have h2 : ∀ k, ⟪b k, cfc (lowCut L) (T.regularization 1) x⟫_ℂ =
      (lowCut L (1 + ω k)⁻¹ : ℂ) * ⟪b k, x⟫_ℂ := fun k => by
    have h3 : IsSelfAdjoint (cfc (lowCut L) (T.regularization 1)) := cfc_predicate _ _
    have h4 : ⟪cfc (lowCut L) (T.regularization 1) (b k), x⟫_ℂ =
      ⟪b k, cfc (lowCut L) (T.regularization 1) x⟫_ℂ := h3.isSymmetric (b k) x
    rw [← h4, h1, inner_smul_left, Complex.conj_ofReal]
  rw [mem_gramSpectralSubspace]
  constructor
  · intro hx k hk
    have h3 := h2 k
    rw [hx, inner_zero_right] at h3
    refine (mul_eq_zero.1 h3.symm).resolve_left fun h0 => ?_
    exact hk.not_ge ((lowCut_inv_eq_zero_iff (hω k)).1 (Complex.ofReal_eq_zero.1 h0))
  · intro hx
    refine b.repr.injective (lp.ext (funext fun k => ?_))
    rw [b.repr_apply_apply, h2, _root_.map_zero]
    change _ = (0 : ℂ)
    rcases le_or_gt (ω k) L with hk | hk
    · rw [(lowCut_inv_eq_zero_iff (hω k)).2 hk, Complex.ofReal_zero, zero_mul]
    · rw [hx k hk, mul_zero]

/-- The space has finite dimension if finitely many eigenvalues `ωₖ` are at most `L`. -/
theorem IsClosed.finiteDimensional_gramSpectralSubspace (hT : T.IsClosed) (hω : ∀ k, 0 ≤ ω k)
    (hv : ∀ k, (v k : E) = b k)
    (h : ∀ k (y : T.domain), ⟪T (v k), T y⟫_ℂ = (ω k : ℂ) * ⟪b k, y⟫_ℂ)
    (hfin : {k | ω k ≤ L}.Finite) : FiniteDimensional ℂ (T.gramSpectralSubspace L) := by
  have h1 : T.gramSpectralSubspace L ≤ Submodule.span ℂ (b '' {k | ω k ≤ L}) := fun x hx => by
    have h2 := (hT.mem_gramSpectralSubspace_iff hω hv h).1 hx
    have h3 : x = ∑ k ∈ hfin.toFinset, ⟪b k, x⟫_ℂ • b k := by
      refine (b.hasSum_repr x).unique ?_
      simp only [b.repr_apply_apply]
      refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
      rw [h2 k (not_le.1 fun h => hk (hfin.mem_toFinset.2 h)), zero_smul]
    rw [h3]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hfin.mem_toFinset.1 hk, rfl⟩)
  have := FiniteDimensional.span_of_finite ℂ (hfin.image b)
  exact Submodule.finiteDimensional_of_le h1

end Eigenbasis

/-! ### Symmetries -/

/-- `U` maps the domain of `T` to itself, and `T U = U T` there. -/
def IsInvariantUnder (T : E →ₗ.[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) : Prop :=
  ∀ x : T.domain, ∃ h : U x ∈ T.domain, T ⟨U x, h⟩ = U (T x)

/-- If `T` commutes with the unitary `U` and with its inverse, then so does `(1 + T†T)⁻¹`. -/
theorem IsInvariantUnder.regularization_apply {U : E ≃ₗᵢ[ℂ] E} (hU : T.IsInvariantUnder U)
    (hU' : T.IsInvariantUnder U.symm) (hT : T.IsClosed) (z : E) :
    T.regularization 1 (U z) = U (T.regularization 1 z) := by
  obtain ⟨hd, hTd⟩ := hT.exists_mem_domain one_pos z
  obtain ⟨hd', hTd'⟩ := hT.exists_mem_domain one_pos (U z)
  obtain ⟨hUd, hTUd⟩ := hU ⟨_, hd⟩
  set d : T.domain := ⟨_, hd'⟩ - ⟨_, hUd⟩ with hdd
  have hdE : (d : E) = T.regularization 1 (U z) - U (T.regularization 1 z) := rfl
  have h1 : ∀ y : T.domain, -⟪(d : E), y⟫_ℂ = ⟪T d, T y⟫_ℂ := fun y => by
    obtain ⟨hy, hTy⟩ := hU' y
    have h2 := hT.inner_sub_regularization one_pos (U z) y
    have h3 := hT.inner_sub_regularization one_pos z ⟨_, hy⟩
    rw [hTy] at h3
    have h4 : ⟪z - T.regularization 1 z, U.symm y⟫_ℂ = ⟪U z - U (T.regularization 1 z), y⟫_ℂ := by
      rw [← U.inner_map_map, U.apply_symm_apply, _root_.map_sub]
    have h5 : ⟪T.approx 1 z, U.symm (T y)⟫_ℂ = ⟪U (T.approx 1 z), T y⟫_ℂ := by
      rw [← U.inner_map_map, U.apply_symm_apply]
    change ⟪z - T.regularization 1 z, U.symm y⟫_ℂ = _ at h3
    rw [h4, h5] at h3
    rw [hdE, hdd, LinearPMap.map_sub, inner_sub_left, inner_sub_left, hTUd, hTd, hTd']
    rw [inner_sub_left] at h2 h3
    push_cast at h2 h3
    linear_combination h2 - h3
  have h2 := congrArg RCLike.re (h1 d)
  rw [_root_.map_neg, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
  have h3 : ‖(d : E)‖ = 0 := by nlinarith [sq_nonneg ‖(d : E)‖, sq_nonneg ‖T d‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- **A unitary that commutes with `T` maps the states with `T†T ≤ L` to such states.** -/
theorem IsInvariantUnder.map_mem_gramSpectralSubspace {U : E ≃ₗᵢ[ℂ] E} (hU : T.IsInvariantUnder U)
    (hU' : T.IsInvariantUnder U.symm) (hT : T.IsClosed) {x : E}
    (hx : x ∈ T.gramSpectralSubspace L) : U x ∈ T.gramSpectralSubspace L := by
  set u : E →L[ℂ] E := U.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : Commute (T.regularization 1) u :=
    ContinuousLinearMap.ext fun z => hU.regularization_apply hU' hT z
  have h2 := h1.cfc_real (lowCut L)
  rw [mem_gramSpectralSubspace] at hx ⊢
  have h3 := congrArg (fun S : E →L[ℂ] E => S x) h2.eq
  change cfc (lowCut L) (T.regularization 1) (U x) =
    U (cfc (lowCut L) (T.regularization 1) x) at h3
  rw [h3, hx, _root_.map_zero]

end LinearPMap
