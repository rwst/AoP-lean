/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Sesquilinear forms bounded by an operator

Let `V` be a complex vector space, `D : V → H` a linear map into a Hilbert space, and `b` a
sesquilinear form on `V` with `|b(v, v)| ≤ K ‖D v‖²`. Then `b(v, w) = ⟨D v, G (D w)⟩` with a bounded
operator `G` on `H`. If `b(v, v)` is real for all `v`, then `G` can be chosen self-adjoint.

No topology on `V` is used, and the range of `D` need not be dense.

## Main results

* `LinearMap.norm_apply_le_of_norm_apply_self_le`: `|b(v, w)| ≤ 2 K ‖D v‖ ‖D w‖`;
* `LinearMap.exists_continuousLinearMap_comp_eq`: if `‖B v‖ ≤ c ‖D v‖`, then `B = T D` with a
  bounded `T`;
* `LinearMap.exists_inner_eq_of_norm_apply_self_le`: the operator `G`;
* `LinearMap.exists_isSelfAdjoint_inner_eq`: a self-adjoint `G`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace LinearMap

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {D : V →ₗ[ℂ] H} {K : ℝ}

/-- The polarization identity for a sesquilinear form. -/
lemma four_mul_apply_eq (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    4 * b v w = b (v + w) (v + w) - b (v - w) (v - w) -
      Complex.I * b (v + Complex.I • w) (v + Complex.I • w) +
        Complex.I * b (v - Complex.I • w) (v - Complex.I • w) := by
  simp only [map_add₂, map_sub₂, map_smulₛₗ₂]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.conj_I]
  linear_combination (2 * b v w - 2 * b w v) * Complex.I_sq

/-- Two sesquilinear forms with the same quadratic form are equal. -/
lemma ext_of_apply_self {b b' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (h : ∀ v, b v v = b' v v) : b = b' := by
  ext v w
  have h1 := four_mul_apply_eq b v w
  simp only [h] at h1
  rw [← four_mul_apply_eq b' v w] at h1
  exact mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) h1

/-- A sesquilinear form with a real quadratic form is Hermitian. -/
lemma apply_eq_conj_apply (h : ∀ v, conj (b v v) = b v v) (v w : V) : b v w = conj (b w v) := by
  have h1 := h (v + w)
  have h2 := h (v + Complex.I • w)
  simp only [map_add₂, map_smulₛₗ₂] at h1 h2
  simp only [map_add, map_smul, smul_eq_mul, map_mul, h, Complex.conj_I, map_neg, neg_neg] at h1 h2
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  linear_combination -h1 + Complex.I * h2 +
    (b v w - b w v + conj (b v w) - conj (b w v)) * Complex.I_sq

/-- `|b(v, w)| ≤ 2 K ‖D v‖ ‖D w‖` if `|b(v, v)| ≤ K ‖D v‖²`. -/
theorem norm_apply_le_of_norm_apply_self_le (hK : 0 ≤ K) (hb : ∀ v, ‖b v v‖ ≤ K * ‖D v‖ ^ 2)
    (v w : V) : ‖b v w‖ ≤ 2 * K * ‖D v‖ * ‖D w‖ := by
  -- first the sum of the squares
  have h1 : ∀ v w, ‖b v w‖ ≤ K * (‖D v‖ ^ 2 + ‖D w‖ ^ 2) := fun v w => by
    have hp := congrArg norm (four_mul_apply_eq b v w)
    have e1 := parallelogram_law_with_norm ℂ (D v) (D w)
    have e2 := parallelogram_law_with_norm ℂ (D v) (Complex.I • D w)
    rw [norm_smul, Complex.norm_I, one_mul] at e2
    have t1 := hb (v + w)
    have t2 := hb (v - w)
    have t3 := hb (v + Complex.I • w)
    have t4 := hb (v - Complex.I • w)
    simp only [map_add, map_sub, map_smul] at t1 t2 t3 t4
    rw [norm_mul, Complex.norm_ofNat] at hp
    have hle : 4 * ‖b v w‖ ≤ ‖b (v + w) (v + w)‖ + ‖b (v - w) (v - w)‖ +
        ‖b (v + Complex.I • w) (v + Complex.I • w)‖ +
          ‖b (v - Complex.I • w) (v - Complex.I • w)‖ := by
      rw [hp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      gcongr
      exact norm_sub_le _ _
    simp only [map_add, map_sub, map_smul] at hle
    nlinarith
  -- scaling
  have h2 : ∀ ε : ℝ, 0 < ε → ‖b v w‖ ≤ 2 * K * (‖D v‖ + ε) * (‖D w‖ + ε) := fun ε hε => by
    set x := ‖D v‖ + ε
    set y := ‖D w‖ + ε
    have hx : 0 < x := by positivity
    have hy : 0 < y := by positivity
    set t := √(y / x)
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = y / x := Real.sq_sqrt (by positivity)
    have h3 := h1 ((t : ℂ) • v) ((t⁻¹ : ℂ) • w)
    have h4 : b ((t : ℂ) • v) ((t⁻¹ : ℂ) • w) = b v w := by
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, Complex.conj_ofReal]
      field_simp
    rw [h4, map_smul, map_smul, norm_smul, norm_smul, norm_inv, Complex.norm_of_nonneg ht.le,
      mul_pow, mul_pow, inv_pow, ht2] at h3
    refine h3.trans ?_
    have h5 : y / x * ‖D v‖ ^ 2 ≤ y * x := by
      have : ‖D v‖ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simp [x, hε.le]) 2
      calc y / x * ‖D v‖ ^ 2 ≤ y / x * x ^ 2 := by gcongr
        _ = y * x := by field_simp
    have h6 : (y / x)⁻¹ * ‖D w‖ ^ 2 ≤ y * x := by
      have : ‖D w‖ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simp [y, hε.le]) 2
      calc (y / x)⁻¹ * ‖D w‖ ^ 2 ≤ (y / x)⁻¹ * y ^ 2 := by gcongr
        _ = y * x := by field_simp
    nlinarith
  have hc : Filter.Tendsto (fun ε : ℝ => 2 * K * (‖D v‖ + ε) * (‖D w‖ + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * K * ‖D v‖ * ‖D w‖)) := by
    have : Continuous fun ε : ℝ => 2 * K * (‖D v‖ + ε) * (‖D w‖ + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h2 ε hε)

/-- If `‖B v‖ ≤ c ‖D v‖` on `V`, then `B = T D` with a bounded operator `T` with `‖T x‖ ≤ c ‖x‖`. -/
lemma exists_continuousLinearMap_comp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [CompleteSpace H] {B : V →ₗ[ℂ] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖B v‖ ≤ c * ‖D v‖) :
    ∃ T : H →L[ℂ] F, (∀ x, ‖T x‖ ≤ c * ‖x‖) ∧ ∀ v, T (D v) = B v := by
  set M := (range D).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure (range D)).completeSpace_coe
  let e : V →ₗ[ℂ] M := D.codRestrict M fun v => Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  have he : DenseRange e := fun x => by
    rw [closure_subtype, show ((↑) '' Set.range e : Set H) = range D by ext y; simp [e]]
    exact x.2
  refine ⟨B.extendOfNorm e ∘L M.orthogonalProjectionOnto, fun x => ?_, fun v => ?_⟩
  · exact (norm_extendOfNorm_apply_le he c h _).trans
      (mul_le_mul_of_nonneg_left (M.norm_orthogonalProjectionOnto_apply_le x) hc)
  · have h1 : M.orthogonalProjectionOnto (D v) = e v :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := M) (e v)
    rw [ContinuousLinearMap.comp_apply, h1, extendOfNorm_eq he ⟨c, h⟩]

variable [CompleteSpace H]

/-- **A sesquilinear form with `|b(v, v)| ≤ K ‖D v‖²` is `⟨D v, G (D w)⟩` with a bounded `G`.** -/
theorem exists_inner_eq_of_norm_apply_self_le (hb : ∀ v, ‖b v v‖ ≤ K * ‖D v‖ ^ 2) :
    ∃ G : H →L[ℂ] H, ∀ v w, b v w = ⟪D v, G (D w)⟫_ℂ := by
  wlog hK : 0 ≤ K generalizing K
  · exact this (K := 0) (fun v => (hb v).trans (by gcongr; exact (not_le.1 hK).le)) le_rfl
  have hle := norm_apply_le_of_norm_apply_self_le hK hb
  set M := (range D).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure (range D)).completeSpace_coe
  -- the vector `S w` in the closure of the range of `D` with `b(v, w) = ⟨D v, S w⟩`
  have hex : ∀ w, ∃ y : M, ∀ v, b v w = ⟪D v, (y : H)⟫_ℂ := fun w => by
    let B : V →ₗ[ℂ] ℂ :=
      { toFun v := conj (b v w)
        map_add' u v := by simp
        map_smul' c v := by simp }
    obtain ⟨T, -, hT⟩ := exists_continuousLinearMap_comp_eq (B := B) (D := D)
      (c := 2 * K * ‖D w‖) (by positivity) fun v => by
        rw [show B v = conj (b v w) from rfl, RCLike.norm_conj]
        linarith [hle v w]
    refine ⟨M.orthogonalProjectionOnto ((InnerProductSpace.toDual ℂ H).symm T), fun v => ?_⟩
    have hm : D v ∈ M := Submodule.le_topologicalClosure _ ⟨v, rfl⟩
    have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := M) ⟨D v, hm⟩
      ((InnerProductSpace.toDual ℂ H).symm T)
    rw [Submodule.coe_inner] at h1
    rw [h1, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply, hT]
    exact (Complex.conj_conj _).symm
  choose y hy using hex
  have huniq : ∀ z z' : M, (∀ v, ⟪D v, (z : H)⟫_ℂ = ⟪D v, (z' : H)⟫_ℂ) → z = z' := fun z z' h => by
    have h1 : ((z - z' : M) : H) ∈ (range D)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩
      rw [Submodule.coe_sub, inner_sub_right, h, sub_self]
    rw [← Submodule.orthogonal_closure] at h1
    have h2 := Submodule.inner_right_of_mem_orthogonal (z - z').2 h1
    rw [inner_self_eq_zero] at h2
    exact sub_eq_zero.1 (Subtype.ext h2)
  let S : V →ₗ[ℂ] H :=
    { toFun w := y w
      map_add' u w := by
        rw [← Submodule.coe_add]
        congr 1
        exact huniq _ _ fun v => by
          rw [← hy, Submodule.coe_add, inner_add_right, ← hy, ← hy, map_add]
      map_smul' c w := by
        rw [RingHom.id_apply, ← Submodule.coe_smul]
        congr 1
        exact huniq _ _ fun v => by
          rw [← hy, Submodule.coe_smul, inner_smul_right, ← hy, map_smul, smul_eq_mul] }
  have hS : ∀ w, ‖S w‖ ≤ 2 * K * ‖D w‖ := fun w => by
    -- `‖⟨x, S w⟩‖ ≤ 2 K ‖D w‖ ‖x‖` on the closure of the range of `D`
    have h1 : ∀ x ∈ M, ‖⟪x, S w⟫_ℂ‖ ≤ 2 * K * ‖D w‖ * ‖x‖ := fun x hx => by
      refine closure_minimal (s := (range D : Set H))
        (t := {x | ‖⟪x, S w⟫_ℂ‖ ≤ 2 * K * ‖D w‖ * ‖x‖}) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) hx
      rintro _ ⟨v, rfl⟩
      change ‖⟪D v, (y w : H)⟫_ℂ‖ ≤ _
      rw [← hy]
      linarith [hle v w]
    have h2 := h1 (S w) (y w).2
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
    rcases (norm_nonneg (S w)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h2 h0
  obtain ⟨G, -, hG⟩ := exists_continuousLinearMap_comp_eq (by positivity) hS
  exact ⟨G, fun v w => by rw [hG]; exact hy w v⟩

/-- **A Hermitian form with `|b(v, v)| ≤ K ‖D v‖²` is `⟨D v, G (D w)⟩` with a bounded self-adjoint
`G`.** -/
theorem exists_isSelfAdjoint_inner_eq (hb : ∀ v, ‖b v v‖ ≤ K * ‖D v‖ ^ 2)
    (hr : ∀ v, conj (b v v) = b v v) :
    ∃ G : H →L[ℂ] H, IsSelfAdjoint G ∧ ∀ v w, b v w = ⟪D v, G (D w)⟫_ℂ := by
  obtain ⟨G, hG⟩ := exists_inner_eq_of_norm_apply_self_le hb
  refine ⟨(2⁻¹ : ℂ) • (G + star G), ?_, fun v w => ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
    simp
  · have h1 : ⟪D v, (star G) (D w)⟫_ℂ = b v w := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, ← hG, ← apply_eq_conj_apply hr]
    rw [_root_.smul_apply, _root_.add_apply, inner_smul_right,
      inner_add_right, h1, ← hG]
    ring

end LinearMap
