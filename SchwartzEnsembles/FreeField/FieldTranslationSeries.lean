/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.HilbertBasisDeriv
public import SchwartzEnsembles.FreeField.FieldTranslationBounds
public import SchwartzEnsembles.FreeField.SmearedFields
public import SchwartzEnsembles.QuantumVectorSpace.EntireVectors

/-!
# The free scalar field: field translations as exponentials

Theorem 10 (1) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`): the operator `W(f)` of `FieldTranslation` is the exponential of
`Y = a†(f) - a(f)`. The `W(t f)`, `t ∈ ℝ`, are a unitary group with `d/dt W(t f) ψ = Y ψ` at
`t = 0`, on `V` and on `V_G`. For the states `ψ ∈ V` with a bounded number of particles the
exponential series

`W(f) ψ = ∑ₖ (a†(f) - a(f))ᵏ ψ / k!`

converges in the topology of `V`.

**The proof.** The amplitudes of the images of the product states are polynomials in `t`, times a
Gaussian function, and their derivatives can be computed. The vectors of the derivatives are
`W(t f) Y ψ`, which depends continuously on `t`. So the states are differentiable in the norm. The
series follows from Taylor's formula and

`‖(1 + D)ʳ a†(f) ψ‖ ≤ √(M + 1) ‖(1 + h)ʳ f‖ ‖(1 + D)ʳ ψ‖` for at most `M` particles.

## Main definitions

* `weylGen f = a†(f) - a(f)`;
* `weylGroup f`: the unitary group `t ↦ W(t f)`.

## Main results

* `isGeneratedOn_weylGroup`, `isGeneratedOn_weylGroupG`: `iħ (a†(f) - a(f))` generates it;
* `hasSum_weylV`: **Theorem 10 (1)**, the exponential series.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {ħ : ℝ}

/-! ### The derivatives of the amplitudes -/

section Generator

variable {h : ι → ℝ} [IsBoundedBelow h]

/-- The operator `Y = a†(f) - a(f)`. -/
def weylGen (f : OneParticle h) : Module.End ℂ (FockSpace h) := creation f - annihilation f

lemma weylGen_apply (f : OneParticle h) (ψ : FockSpace h) :
    weylGen f ψ = creation f ψ - annihilation f ψ := rfl

/-- `Y a†(g) = a†(g) Y - ⟨f, g⟩`. -/
lemma weylGen_creation (f g : OneParticle h) (ψ : FockSpace h) :
    weylGen f (creation g ψ) = creation g (weylGen f ψ) -
      ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ • ψ := by
  have h1 := LinearMap.congr_fun (annihilation_mul_creation f g) ψ
  have h2 := LinearMap.congr_fun (creation_mul_creation f g) ψ
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at h1 h2
  rw [weylGen_apply, weylGen_apply, eq_add_of_sub_eq h1, h2, map_sub]
  abel

end Generator

/-- The derivative of the amplitudes of the coherent state of `t f`. -/
lemma hasDerivAt_coherentAmp (f : ℓ²(ι, ℂ)) (n : ι →₀ ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coherentAmp ((s : ℂ) • f) n)
      (coeff (weylGen (toOne f) (coherentN ((t : ℂ) • f))) n) t := by
  classical
  set P : (ι →₀ ℕ) → ℂ := fun n => n.prod fun j k => f j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ)
  -- the amplitudes as functions of `s`
  have h1 : ∀ (s : ℝ) (n : ι →₀ ℕ), coherentAmp ((s : ℂ) • f) n =
      ((Real.exp (-(s ^ 2 * ‖f‖ ^ 2) / 2) : ℝ) : ℂ) * ((s ^ n.degree : ℝ) * P n) := fun s n => by
    have h2 : ((s : ℂ) • f : ℓ²(ι, ℂ)) = ((s : ℂ) • f : ℓ²(ι, ℂ)) := rfl
    rw [coherentAmp_eq, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    simp only [P, Finsupp.prod]
    rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Complex.ofReal_pow]
    ring
  -- `√nⱼ fⱼ P(n - δⱼ) = nⱼ P(n)`
  have h2 : ∀ j ∈ n.support, f j * (√(n j : ℝ) * P (n - single j 1)) = (n j : ℂ) * P n :=
    fun j hj => by
      have h3 := sub_single_add (mem_support_iff.1 hj)
      have h4 := sqrt_mul_coherentAmp f (n - single j 1) j
      have h5 : ((n - single j 1 : ι →₀ ℕ) j : ℝ) + 1 = n j := by
        have h6 := DFunLike.congr_fun h3 j
        rw [Finsupp.add_apply, single_eq_same] at h6
        exact_mod_cast h6
      rw [h3, h5, coherentAmp_eq, coherentAmp_eq] at h4
      have h6 : ((Real.exp (-‖f‖ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      have h7 : (√(n j : ℝ) : ℂ) * P n = f j * P (n - single j 1) := by
        refine mul_left_cancel₀ h6 ?_
        linear_combination h4
      have h8 : ((√(n j : ℝ) : ℝ) : ℂ) * ((√(n j : ℝ) : ℝ) : ℂ) = (n j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [← h8]
      linear_combination -((√(n j : ℝ) : ℝ) : ℂ) * h7
  have hdeg : ∀ j ∈ n.support, (n - single j 1 : ι →₀ ℕ).degree = n.degree - 1 := fun j hj => by
    have h3 := congrArg degree (sub_single_add (mem_support_iff.1 hj))
    rw [map_add, degree_single] at h3
    omega
  -- the derivative
  simp only [h1]
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 * ‖f‖ ^ 2) / 2))
      (Real.exp (-(t ^ 2 * ‖f‖ ^ 2) / 2) * -(t * ‖f‖ ^ 2)) t := by
    have h4 : HasDerivAt (fun s : ℝ => -(s ^ 2 * ‖f‖ ^ 2) / 2) (-(t * ‖f‖ ^ 2)) t := by
      refine ((((hasDerivAt_pow 2 t).mul_const (‖f‖ ^ 2)).neg).div_const 2).congr_deriv ?_
      push_cast
      ring
    exact h4.exp
  have h4 := h3.ofReal_comp.mul (((hasDerivAt_pow n.degree t).ofReal_comp).mul_const (P n))
  refine h4.congr_deriv ?_
  -- the other side
  have h5 : ⟪diagonalInclusion _ (toOne f), (t : ℂ) • f⟫_ℂ = ((t * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonalInclusion_toOne, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [weylGen_apply, coeff_sub, annihilation_coherentN, coeff_smul, h5, coeff_creation_eq,
    coeff_coherentN, h1]
  have h6 : ∑ j ∈ n.support, coeff (toOne f) j *
      (√(n j : ℝ) * coherentAmp ((t : ℂ) • f) (n - single j 1)) =
        ((Real.exp (-(t ^ 2 * ‖f‖ ^ 2) / 2) : ℝ) : ℂ) * ((t ^ (n.degree - 1) : ℝ) : ℂ) *
          ((n.degree : ℂ) * P n) := by
    have h7 : (n.degree : ℂ) * P n = ∑ j ∈ n.support, (n j : ℂ) * P n := by
      rw [← Finset.sum_mul, degree_apply, Nat.cast_sum]
    rw [h7, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← h2 j hj, h1, hdeg j hj, coeff_toOne]
    ring
  rw [h6]
  push_cast
  ring

/-- The derivative of the amplitudes of the images of the product states. -/
lemma hasDerivAt_coeff_shiftedState (f : ℓ²(ι, ℂ)) (l : List (OneState ι)) (n : ι →₀ ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coeff (shiftedState ((s : ℂ) • f) l) n)
      (coeff (weylGen (toOne f) (shiftedState ((t : ℂ) • f) l)) n) t := by
  induction l generalizing n with
  | nil =>
    simp only [shiftedState, coeff_coherentN]
    exact hasDerivAt_coherentAmp f n t
  | cons g l ih =>
    simp only [shiftedState, coeff_sub, coeff_smul, coeff_creation_eq]
    have h1 := HasDerivAt.fun_sum (u := n.support) fun j _ =>
      ((ih (n - single j 1)).const_mul ((√(n j : ℝ) : ℝ) : ℂ)).const_mul (coeff g j)
    have h2 : HasDerivAt (fun s : ℝ => ⟪(s : ℂ) • f, diagonalInclusion _ g⟫_ℂ)
        ⟪f, diagonalInclusion _ g⟫_ℂ t := by
      have h3 : (fun s : ℝ => ⟪(s : ℂ) • f, diagonalInclusion _ g⟫_ℂ) =
          fun s : ℝ => (s : ℂ) * ⟪f, diagonalInclusion _ g⟫_ℂ := funext fun s => by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [h3]
      exact ((hasDerivAt_id t).ofReal_comp.mul_const _).congr_deriv
        (by rw [Complex.ofReal_one, one_mul])
    refine (h1.sub (h2.mul (ih n))).congr_deriv ?_
    rw [map_sub, map_smul, weylGen_creation, diagonalInclusion_toOne]
    simp only [coeff_sub, coeff_smul, coeff_creation_eq]
    ring

/-! ### The unitary group -/

variable [Countable ι]

/-- `Y` commutes with `W(t f)`. -/
lemma weylN_weylGen (f : ℓ²(ι, ℂ)) (t : ℝ) (ψ : NumberSpace ι) :
    weylN ((t : ℂ) • f) (weylGen (toOne f) ψ) = weylGen (toOne f) (weylN ((t : ℂ) • f) ψ) := by
  rw [weylGen_apply, weylGen_apply, map_sub, weylN_creation, weylN_annihilation,
    diagonalInclusion_toOne, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  abel

lemma continuous_weylIso_smul (f : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    Continuous fun t : ℝ => weylIso ((t : ℂ) • f) x :=
  (continuous_weylIso x).comp (Complex.continuous_ofReal.smul continuous_const)

/-- `d/dt W(t f) ψ = W(t f) Y ψ` in the norm, for the product states. -/
lemma hasDerivAt_weylIso_prodState (f : ℓ²(ι, ℂ)) (l : List (OneState ι)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => weylIso ((s : ℂ) • f) (inclN ι (prodState _ l)))
      (weylIso ((t : ℂ) • f) (inclN ι (weylGen (toOne f) (prodState _ l)))) t := by
  refine (diagonalBasis (ι →₀ ℕ)).hasDerivAt_of_forall_inner (fun n s => ?_)
    (y := fun t : ℝ => weylIso ((t : ℂ) • f) (inclN ι (weylGen (toOne f) (prodState _ l))))
    (continuous_weylIso_smul f _) t
  simp only [inner_diagonalBasis, weylIso_prodState]
  refine (hasDerivAt_coeff_shiftedState f l n s).congr_deriv ?_
  rw [← weylN_prodState, ← weylN_weylGen, ← inclN_weylN]
  rfl

/-- **The unitary group `t ↦ W(t f)`.** -/
def weylGroup (f : ℓ²(ι, ℂ)) : StronglyContinuousUnitaryGroup ℓ²(ι →₀ ℕ, ℂ) where
  toFun t := (weyl ((t : ℂ) • f)).toContinuousLinearEquiv
  mem_unitary t := (Unitary.linearIsometryEquiv.symm (weyl ((t : ℂ) • f))).2
  map_zero := ContinuousLinearMap.ext fun x => by
    change weylIso (((0 : ℝ) : ℂ) • f) x = x
    rw [Complex.ofReal_zero, zero_smul, weylIso_zero]
  map_add s t := ContinuousLinearMap.ext fun x => by
    change weylIso (((s + t : ℝ) : ℂ) • f) x = weylIso ((s : ℂ) • f) (weylIso ((t : ℂ) • f) x)
    have h1 : (⟪(s : ℂ) • f, (t : ℂ) • f⟫_ℂ).im = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      change ((s : ℂ) * ((t : ℂ) * ((‖f‖ : ℝ) : ℂ) ^ 2)).im = 0
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [weylIso_mul_weylIso, h1, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      one_smul, ← add_smul, Complex.ofReal_add]
  continuous_apply x := continuous_weylIso_smul f x

lemma weylGroup_apply (f : ℓ²(ι, ℂ)) (t : ℝ) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    weylGroup f t x = weylIso ((t : ℂ) • f) x := rfl

section Fock

variable {h : ι → ℝ} [IsBoundedBelow h]

omit [Countable ι] in
lemma toNumber_weylGen (f : OneParticle h) (ψ : FockSpace h) :
    toNumber h (weylGen f ψ) = weylGen (toOne (diagonalInclusion h f)) (toNumber h ψ) := by
  rw [weylGen_apply, weylGen_apply, map_sub, toNumber_creation, toNumber_annihilation]

lemma I_mul_inv_smul (hħ : ħ ≠ 0) {W : Type*} [AddCommGroup W] [Module ℂ W] (x : W) :
    (Complex.I * ħ : ℂ)⁻¹ • (Complex.I * ħ : ℂ) • x = x :=
  inv_smul_smul₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)) x

/-- **Theorem 10 (1) of the note, for `V`**: `W(t f)` is the unitary group of `a†(f) - a(f)`. The
generator, in the sense of `U(t) = e^{A t / (iħ)}`, is `A = iħ (a†(f) - a(f))`. -/
theorem isGeneratedOn_weylGroup (hħ : ħ ≠ 0) (f : OneParticle h) :
    IsGeneratedOn ħ (incl h) ((Complex.I * ħ : ℂ) • weylGen f)
      (weylGroup (diagonalInclusion h f)) := by
  have hj : ∀ ψ : FockSpace h, inclN ι (toNumber h ψ) = incl h ψ := fun ψ =>
    diagonalInclusion_diagonalMap _ ψ
  refine .of_dense (l := (atTop : Filter (Finset (ι →₀ ℕ))))
    (S := (Submodule.span ℂ (Set.range (prodState h)) : Set (FockSpace h)))
    (fun t ψ => ?_) (fun ψ hψ => ?_) fun ψ => ?_
  · obtain ⟨φ, hφ⟩ := exists_fock_weylIso ((t : ℂ) • f) ψ
    exact ⟨φ, by rw [hφ, map_smul, weylGroup_apply]⟩
  · simp only [LinearMap.smul_apply, map_smul, I_mul_inv_smul hħ]
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨l, rfl⟩ := hψ
      have h1 := hasDerivAt_weylIso_prodState (diagonalInclusion h f)
        (l.map fun g => toOne (diagonalInclusion h g)) 0
      have h2 : toNumber h (prodState h l) =
          prodState _ (l.map fun g => toOne (diagonalInclusion h g)) :=
        injective_diagonalInclusion _ ((hj _).trans (inclN_prodState l).symm)
      rw [← h2, ← toNumber_weylGen, hj, hj, Complex.ofReal_zero, zero_smul, weylIso_zero] at h1
      exact h1
    | zero =>
      simp only [map_zero]
      exact hasDerivAt_const _ _
    | add ψ φ _ _ h1 h2 =>
      simp only [map_add]
      exact h1.add h2
    | smul c ψ _ h1 =>
      simp only [map_smul]
      exact h1.const_smul c
  · have h1 := tendsto_sum_basisState (a := fockValue h) fockValue_nonneg ψ
    have h2 := tendsto_topology_iff.1 ((@Continuous.tendsto _ _ (_) (_) _
      (continuous_creation f) ψ).comp h1) 1 (one_mem _)
    have h3 := tendsto_topology_iff.1 ((@Continuous.tendsto _ _ (_) (_) _
      (continuous_annihilation f) ψ).comp h1) 1 (one_mem _)
    refine ⟨fun s => ∑ n ∈ s, coeff ψ n • occ h n, fun s => ?_,
      tendsto_topology_iff.1 h1 1 (one_mem _), ?_⟩
    · refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
      obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · have h4 := (h2.sub h3).const_smul (Complex.I * ħ : ℂ)
      simp only [Function.comp_apply, one_apply_eq_self, ← map_sub, ← map_smul] at h4
      exact h4

/-! ### The exponential series -/

omit [Countable ι] in
/-- `‖(1 + D)ʳ Y ψ‖ ≤ 2 ‖(1 + h)ʳ f‖ √(M + 1) ‖(1 + D)ʳ ψ‖` for at most `M` particles. -/
lemma weylGen_degreeLE (f : OneParticle h) (r : ℕ) {M : ℕ} {ψ : FockSpace h}
    (hψ : ψ ∈ degreeLE h M) : weylGen f ψ ∈ degreeLE h (M + 1) ∧
      ‖incl h (((1 + fockOp h) ^ r) (weylGen f ψ))‖ ≤
        2 * ‖diagonalInclusion h (((1 + diagonalOp h) ^ r) f)‖ * √((M : ℝ) + 1) *
          ‖incl h (((1 + fockOp h) ^ r) ψ)‖ := by
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have h0 := isFieldBound_fockValue (h := h)
  set w : (ι →₀ ℕ) → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + fockValue h n) ^ (2 * r))
  set q := ‖incl h (((1 + fockOp h) ^ r) ψ)‖
  set p := ‖diagonalInclusion h (((1 + diagonalOp h) ^ r) f)‖
  -- the bound that both operators satisfy gives a bound for the norm
  have key : ∀ χ : FockSpace h, ‖incl h (((1 + fockOp h) ^ r) χ)‖ₑ ^ 2 ≤
      powerSum h r (coeff f) * (((M : ℝ≥0∞) + 1) * powerSum (fockValue h) r (coeff ψ)) →
        ‖incl h (((1 + fockOp h) ^ r) χ)‖ ≤ p * √((M : ℝ) + 1) * q := fun χ hχ => by
    have h1 : ((M : ℝ≥0∞) + 1) = ENNReal.ofReal ((M : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [← enorm_sq_one_add_pow hh, ← enorm_sq_one_add_pow fockValue_nonneg, enorm_sq_eq_ofReal,
      enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, h1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hχ
    refine le_of_sq_le_sq (hχ.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hdeg : ∀ n, ((n.degree : ℝ≥0∞) + 1) * ‖coeff ψ n‖ₑ ^ 2 ≤
      ((M : ℝ≥0∞) + 1) * ‖coeff ψ n‖ₑ ^ 2 := fun n => by
    by_cases hn : coeff ψ n = 0
    · simp [hn]
    · gcongr
      exact hψ n hn
  -- creation
  have hc := key (creation f ψ) (by
    rw [enorm_sq_one_add_pow fockValue_nonneg]
    have h1 := tsum_create_le w (fun j => ENNReal.ofReal ((1 + h j) ^ (2 * r))) (fun n j => by
      rw [← ENNReal.ofReal_mul (by have := hh j; positivity), ← mul_pow]
      have h2 := hh j
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ (h0.add_single_le n j) _)
      linarith [h0.nonneg (n + single j 1)]) (coeff f) (coeff ψ)
    have h2 : powerSum (fockValue h) r (coeff (creation f ψ)) =
        ∑' n, w n * ‖create (coeff f) (coeff ψ) n‖ₑ ^ 2 :=
      tsum_congr fun n => by rw [coeff_creation]
    rw [h2]
    refine h1.trans (mul_le_mul_right ?_ _)
    rw [powerSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => (mul_le_mul_right (hdeg n) _).trans (le_of_eq ?_)
    ring)
  -- annihilation
  have ha := key (annihilation f ψ) (by
    rw [enorm_sq_one_add_pow fockValue_nonneg]
    have h1 := tsum_annihilate_le (g := fun _ : ι => (1 : ℝ)) (fun _ => one_pos) w (fun n j => by
      have h2 := h0.nonneg n
      have h3 := h0.le_add_single n j
      simp only [w]
      gcongr) (coeff f) (coeff ψ)
    have h2 : powerSum (fockValue h) r (coeff (annihilation f ψ)) =
        ∑' n, w n * ‖annihilate (coeff f) (coeff ψ) n‖ₑ ^ 2 :=
      tsum_congr fun n => by rw [coeff_annihilation]
    have h3 : ∀ n : ι →₀ ℕ, weight (fun _ : ι => (1 : ℝ)) n = n.degree := fun n => by
      rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
      simp
    rw [h2]
    refine h1.trans (mul_le_mul' (tsum_le_tsum fun j => ?_) ?_)
    · rw [inv_one]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [hh j]))) _
    · rw [powerSum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      rw [h3, ENNReal.ofReal_natCast]
      refine (mul_le_mul_right ((mul_le_mul_left le_self_add _).trans (hdeg n)) _).trans
        (le_of_eq ?_)
      ring)
  have h1 : weylGen f ψ = creation f ψ + (-1 : ℂ) • annihilation f ψ := by
    rw [weylGen_apply]
    module
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact degreeLE_add (creation_degreeLE f hψ).1 (degreeLE_smul _ (annihilation_degreeLE f hψ).1)
  · rw [weylGen_apply, map_sub, map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add hc ha).trans (le_of_eq ?_))
    ring

/-- **Theorem 10 (1) of the note, the exponential series**: for a state `ψ ∈ V` with a bounded
number of particles, `W(f) ψ = ∑ₖ (a†(f) - a(f))ᵏ ψ / k!` in the topology of `V`: the series
converges in the norm after the application of every polynomial `A` of the defining
observables. -/
theorem hasSum_weylV (f : OneParticle h) {M : ℕ} {ψ : FockSpace h} (hψ : ψ ∈ degreeLE h M)
    {A : Module.End ℂ (FockSpace h)} (hA : A ∈ algebra (fieldObs h ħ)) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ) : ℂ)⁻¹ • incl h (A ((weylGen f ^ k) ψ)))
      (incl h (A (weylV f ψ))) := by
  set y : ℕ → FockSpace h := fun k => ((k.factorial : ℝ) : ℂ)⁻¹ • (weylGen f ^ k) ψ with hy
  -- the series converges absolutely for the powers of `1 + D`
  have hs : ∀ r : ℕ, Summable fun k => ‖incl h (((1 + fockOp h) ^ r) (y k))‖ := fun r => by
    have h1 := summable_of_norm_apply_le (j := incl h ∘ₗ ((1 + fockOp h) ^ r)) (T := weylGen f)
      (S := degreeLE h) (K := 2 * ‖diagonalInclusion h (((1 + diagonalOp h) ^ r) f)‖)
      (by positivity) (fun M ψ hψ => weylGen_degreeLE f r hψ) hψ zero_le_one
    refine h1.congr fun k => ?_
    simp only [hy, map_smul, norm_smul, one_pow, one_div, norm_inv, Complex.norm_real,
      Real.norm_natCast]
    rfl
  -- the sum in the norm, by Taylor's formula
  have h0 : HasSum (fun k => incl h (y k)) (incl h (weylV f ψ)) := by
    have h1 : Summable fun k => ‖incl h (y k)‖ := by simpa using hs 0
    have h2 := (isGeneratedOn_weylGroup one_ne_zero f).norm_sub_sum_le
    have h3 : ((Complex.I * (1 : ℝ) : ℂ)⁻¹ • ((Complex.I * (1 : ℝ) : ℂ) • weylGen f)) = weylGen f :=
      LinearMap.ext fun x => I_mul_inv_smul one_ne_zero (weylGen f x)
    simp only [h3] at h2
    refine (h1.of_norm.hasSum_iff_tendsto_nat).2 ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_)
      h1.tendsto_atTop_zero)
    have h4 := h2 K ψ zero_le_one
    rw [weylGroup_apply, Complex.ofReal_one, one_smul, ← incl_weylV] at h4
    rw [norm_sub_rev]
    simp only [one_pow, one_div, Complex.ofReal_inv] at h4
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
    · simp only [hy, map_smul]
    · simp only [hy, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
  -- the sum for the powers of `1 + D`, amplitude by amplitude
  have h1 : ∀ r : ℕ, HasSum (fun k => incl h (((1 + fockOp h) ^ r) (y k)))
      (incl h (((1 + fockOp h) ^ r) (weylV f ψ))) := fun r => by
    have h2 := (hs r).of_norm.hasSum
    have h3 : ∑' k, incl h (((1 + fockOp h) ^ r) (y k)) =
        incl h (((1 + fockOp h) ^ r) (weylV f ψ)) := by
      refine lp.ext (funext fun n => ?_)
      have hev : ∀ {F : ℕ → ℓ²(ι →₀ ℕ, ℂ)} {x : ℓ²(ι →₀ ℕ, ℂ)}, HasSum F x →
          HasSum (fun k => F k n) (x n) := fun {F x} hF => by
        have h4 := hF.mapL (innerSL ℂ (diagonalBasis (ι →₀ ℕ) n))
        simpa only [innerSL_apply_apply, inner_diagonalBasis] using h4
      have h4 := hev h2
      have h5 := (hev h0).mul_left (((1 + fockValue h n : ℝ) : ℂ) ^ r)
      refine h4.unique ?_
      have h6 : incl h (((1 + fockOp h) ^ r) (weylV f ψ)) n =
          ((1 + fockValue h n : ℝ) : ℂ) ^ r * incl h (weylV f ψ) n :=
        coeff_one_add_pow (weylV f ψ) r n
      rw [h6]
      exact h5.congr_fun fun k => coeff_one_add_pow (y k) r n
    rwa [h3] at h2
  -- a polynomial is bounded by a power of `1 + D`
  obtain ⟨r, C, hC, hle⟩ := isFullGenerator_fock.exists_norm_le_pow isStateSpace_fock hA
  have h2 : HasSum (fun k => incl h (A (y k))) (incl h (A (weylV f ψ))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (h1 r)).const_mul C))
    have h3 := hle (∑ k ∈ s, y k - weylV f ψ)
    simpa only [map_sub, map_sum] using h3
  refine h2.congr_fun fun k => ?_
  simp only [hy, map_smul]

end Fock

/-! ### The white noise space -/

section WhiteNoise

variable {h : ι → ℝ} [IsBoundedBelowOne h]

/-- The operator `Y = a†(f) - a(f)` on `V_G`. -/
def weylGenG (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  creationG f - annihilationG f

/-- **Theorem 10 (1) of the note, for `V_G`**: `W(t f)` is the unitary group of `a†(f) - a(f)`. -/
theorem isGeneratedOn_weylGroupG (hħ : ħ ≠ 0) (f : OneParticle h) :
    IsGeneratedOn ħ (inclG h) ((Complex.I * ħ : ℂ) • weylGenG f)
      (weylGroup (diagonalInclusion h f)) where
  exists_eq t ψ := by
    obtain ⟨φ, hφ⟩ := exists_whiteNoise_weylIso ((t : ℂ) • f) ψ
    exact ⟨φ, by rw [hφ, map_smul, weylGroup_apply]⟩
  hasDerivAt_zero ψ := by
    have h1 := (isGeneratedOn_weylGroup hħ f).hasDerivAt_zero (toFock h ψ)
    have h2 : ((Complex.I * ħ : ℂ) • weylGen f) (toFock h ψ) =
        toFock h (((Complex.I * ħ : ℂ) • weylGenG f) ψ) := by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, weylGenG, LinearMap.sub_apply,
        map_sub, toFock_creationG, toFock_annihilationG, weylGen_apply]
    rwa [h2, diagonalInclusion_diagonalMap, diagonalInclusion_diagonalMap] at h1

end WhiteNoise

end QuantumEnsembles.FreeField
