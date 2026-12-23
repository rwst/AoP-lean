/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Occupation
public import SchwartzEnsembles.QuantumVectorSpace.DensityAtPoint
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalSpace

/-!
# Continuous linear functionals on the space of a diagonal observable

Let `V` be the space of the states on which all powers of the diagonal observable `K` with the
values `a i ≥ 0` are finite (`diagonalSpace a`). A continuous linear functional `e` on `V` is
determined by the numbers `c i = e(|i⟩)`, and `e(ψ) = ∑ᵢ cᵢ ψᵢ`. Numbers `c i` belong to a
continuous functional if and only if `∑ᵢ (1 + aᵢ)^{-2k} |cᵢ|² < ∞` for some `k`.

## Main definitions

* `coeffFunctional c hc`: the functional `ψ ↦ ∑ᵢ cᵢ ψᵢ`.

## Main results

* `continuous_functional_of_le`, `exists_enorm_sq_le`: a functional is continuous if and only if it
  is bounded by one of the sums `powerSum a k`;
* `continuous_coeffFunctional`: `ψ ↦ ∑ᵢ cᵢ ψᵢ` is continuous;
* `enorm_coeffFunctional_sq_le`: the bound of Cauchy and Schwarz, for arbitrary weights;
* `exists_dualSum_ne_top`: the converse;
* `exists_continuous_functional_iff`: both together;
* `eq_of_apply_basisState`: a continuous functional is determined by the numbers `e(|i⟩)`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

open diagonalSpace

universe u

variable {κ : Type u} {a : κ → ℝ}

variable (a) in
/-- The topology of `V`, defined by the powers of `K`. -/
abbrev diagonalTopology : TopologicalSpace (diagonalSpace a) :=
  topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a

/-- `∑ᵢ (1 + aᵢ)^{-2k} |cᵢ|²`. -/
def dualSum (a : κ → ℝ) (k : ℕ) (c : κ → ℂ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((1 + a i) ^ (2 * k))⁻¹ * ‖c i‖ₑ ^ 2

/-- The Cauchy–Schwarz inequality with a weight `w > 0`. -/
lemma sq_tsum_enorm_mul_le {w : κ → ℝ} (hw : ∀ i, 0 < w i) (c x : κ → ℂ) :
    (∑' i, ‖c i * x i‖ₑ) ^ 2 ≤ (∑' i, ENNReal.ofReal (w i)⁻¹ * ‖c i‖ₑ ^ 2) *
      ∑' i, ENNReal.ofReal (w i) * ‖x i‖ₑ ^ 2 := by
  have h1 : ∀ i, ‖c i * x i‖ₑ = (‖((√(w i)⁻¹ : ℝ) : ℂ)‖ₑ * ‖c i‖ₑ) *
      (‖((√(w i) : ℝ) : ℂ)‖ₑ * ‖x i‖ₑ) := fun i => by
    have h2 : ((√(w i)⁻¹ : ℝ) : ℂ) * ((√(w i) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (inv_nonneg.2 (hw i).le),
        inv_mul_cancel₀ (hw i).ne', Real.sqrt_one, Complex.ofReal_one]
    rw [mul_mul_mul_comm, ← eNorm_mul, h2, eNorm_one, one_mul, eNorm_mul]
  simp only [h1]
  refine (Occupation.sq_tsum_mul_le _ _).trans (le_of_eq ?_)
  simp only [mul_pow, Occupation.enorm_sqrt_sq (hw _).le,
    Occupation.enorm_sqrt_sq (inv_nonneg.2 (hw _).le)]

lemma summable_mul_coeff_of_weight {w : κ → ℝ} (hw : ∀ i, 0 < w i) {c x : κ → ℂ}
    (hc : ∑' i, ENNReal.ofReal (w i)⁻¹ * ‖c i‖ₑ ^ 2 ≠ ⊤)
    (hx : ∑' i, ENNReal.ofReal (w i) * ‖x i‖ₑ ^ 2 ≠ ⊤) : Summable fun i => c i * x i := by
  refine Occupation.summable_of_tsum_enorm_ne_top fun htop => ENNReal.mul_ne_top hc hx ?_
  have h := sq_tsum_enorm_mul_le hw c x
  rw [htop, ENNReal.top_pow two_ne_zero] at h
  exact top_le_iff.1 h

lemma one_add_pow_pos (ha : ∀ i, 0 ≤ a i) (k : ℕ) (i : κ) : 0 < (1 + a i) ^ (2 * k) :=
  pow_pos (by linarith [ha i]) _

lemma summable_mul_coeff (ha : ∀ i, 0 ≤ a i) {c : κ → ℂ} (hc : ∃ k, dualSum a k c ≠ ⊤)
    (x : diagonalSpace a) : Summable fun i => c i * coeff x i := by
  obtain ⟨k, hk⟩ := hc
  exact summable_mul_coeff_of_weight (one_add_pow_pos ha k) hk (powerSum_ne_top ha x k)

/-- **The functional `ψ ↦ ∑ᵢ cᵢ ψᵢ`**, if `∑ᵢ (1 + aᵢ)^{-2k} |cᵢ|² < ∞` for some `k`. -/
def coeffFunctional (ha : ∀ i, 0 ≤ a i) (c : κ → ℂ) (hc : ∃ k, dualSum a k c ≠ ⊤) :
    diagonalSpace a →ₗ[ℂ] ℂ where
  toFun x := ∑' i, c i * coeff x i
  map_add' x y := by
    rw [← (summable_mul_coeff ha hc x).tsum_add (summable_mul_coeff ha hc y)]
    exact tsum_congr fun i => by rw [coeff_add, mul_add]
  map_smul' z x := by
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun i => by rw [coeff_smul]; ring

variable {c : κ → ℂ} (ha : ∀ i, 0 ≤ a i) (hc : ∃ k, dualSum a k c ≠ ⊤)

lemma coeffFunctional_apply (x : diagonalSpace a) :
    coeffFunctional ha c hc x = ∑' i, c i * coeff x i := rfl

@[simp] lemma coeffFunctional_basisState (i : κ) :
    coeffFunctional ha c hc (basisState a i) = c i := by
  classical
  rw [coeffFunctional_apply, tsum_eq_single i fun l hl => by
    rw [coeff_basisState, ite_eq_right hl, mul_zero], coeff_basisState, ite_eq_left rfl, mul_one]

/-- `|e(ψ)|² ≤ (∑ᵢ |cᵢ|² / wᵢ) ∑ᵢ wᵢ |ψᵢ|²`, for arbitrary weights `wᵢ > 0`. -/
theorem enorm_coeffFunctional_sq_le {w : κ → ℝ} (hw : ∀ i, 0 < w i) (x : diagonalSpace a) :
    ‖coeffFunctional ha c hc x‖ₑ ^ 2 ≤ (∑' i, ENNReal.ofReal (w i)⁻¹ * ‖c i‖ₑ ^ 2) *
      ∑' i, ENNReal.ofReal (w i) * ‖coeff x i‖ₑ ^ 2 :=
  (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans (sq_tsum_enorm_mul_le hw c _)

include ha in
/-- **A criterion for continuity**: a linear functional is continuous if `|e(ψ)|²` is bounded by a
multiple of `∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²` for some `k`. -/
theorem continuous_functional_of_le {e : diagonalSpace a →ₗ[ℂ] ℂ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (k : ℕ)
    (h : ∀ x, ‖e x‖ₑ ^ 2 ≤ C * powerSum a k (coeff x)) :
    letI := diagonalTopology a; Continuous e := by
  let := diagonalTopology a
  have hp := withSeminorms (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
  refine WithSeminorms.continuous_of_isBounded hp (norm_withSeminorms ℂ ℂ) _ fun _ => ?_
  refine ⟨{⟨_, pow_mem one_add_mem_algebra k⟩}, NNReal.sqrt C.toNNReal, fun x => ?_⟩
  rw [Finset.sup_singleton, Seminorm.comp_apply, _root_.smul_apply, seminormFamily_core_apply,
    NNReal.smul_def, smul_eq_mul, Real.coe_sqrt, ENNReal.coe_toNNReal_eq_toReal]
  change ‖e x‖ ≤ √C.toReal * ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) x)‖
  have h1 := h x
  rw [← enorm_sq_one_add_pow ha, ← ENNReal.ofReal_toReal hC, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- **The functional is continuous.** -/
theorem continuous_coeffFunctional :
    letI := diagonalTopology a; Continuous (coeffFunctional ha c hc) := by
  have ⟨k, hk⟩ := hc
  exact continuous_functional_of_le ha hk k fun x =>
    enorm_coeffFunctional_sq_le ha ⟨k, hk⟩ (one_add_pow_pos ha k) x

variable [Countable κ] {e e' : diagonalSpace a →ₗ[ℂ] ℂ}
include ha

/-- A continuous functional is determined by its values on the basis states:
`e(ψ) = ∑ᵢ e(|i⟩) ψᵢ`. -/
theorem hasSum_apply_basisState
    (he : letI := diagonalTopology a; Continuous e) (x : diagonalSpace a) :
    HasSum (fun i => e (basisState a i) * coeff x i) (e x) := by
  have h1 := (@Continuous.tendsto _ _ (_) (_) _ he x).comp (tendsto_sum_basisState ha x)
  refine h1.congr fun s => ?_
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eq_of_apply_basisState
    (he : letI := diagonalTopology a; Continuous e)
    (he' : letI := diagonalTopology a; Continuous e')
    (h : ∀ i, e (basisState a i) = e' (basisState a i)) : e = e' :=
  LinearMap.ext fun x => (hasSum_apply_basisState ha he x).unique
    ((hasSum_apply_basisState ha he' x).congr_fun fun i => by rw [h])

/-- **The converse**: for a continuous functional, `∑ᵢ (1 + aᵢ)^{-2k} |e(|i⟩)|² < ∞` for some `k`.
-/
theorem exists_dualSum_ne_top
    (he : letI := diagonalTopology a; Continuous e) :
    ∃ k, dualSum a k (fun i => e (basisState a i)) ≠ ⊤ := by
  classical
  obtain ⟨B, hB, u, hu, -⟩ := isStateSpace_diagonal.exists_inner_of_continuous he
  obtain ⟨k, D, hD, hk⟩ := (isFullGenerator_diagonal ha).exists_norm_le_pow
    isStateSpace_diagonal hB
  obtain ⟨y, hy⟩ := exists_inner_eq_of_norm_le (f := e)
    (D := diagonalInclusion a ∘ₗ (1 + diagonalOp a) ^ k) hD.le fun v => (hu v).trans (hk v)
  refine ⟨k, ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) (eNorm_ne_top (x := y))) ?_⟩
  rw [enorm_sq_eq_tsum]
  refine tsum_le_tsum fun i => ?_
  have h0 : 0 < 1 + a i := by linarith [ha i]
  have h1 : diagonalInclusion a (((1 + diagonalOp a) ^ k) (basisState a i)) =
      (((1 + a i) ^ k : ℝ) : ℂ) • diagonalBasis κ i := by
    refine lp.ext (funext fun l => ?_)
    change coeff _ l = _
    rw [coeff_one_add_pow, coeff_basisState, diagonalBasis_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h; push_cast; rfl
    · simp
  have h2 : ‖e (basisState a i)‖ₑ = ENNReal.ofReal ((1 + a i) ^ k) * ‖y i‖ₑ := by
    rw [hy, LinearMap.comp_apply, h1, inner_smul_right, ← inner_conj_symm, inner_diagonalBasis,
      eNorm_mul, RCLike.eNorm_conj, ← ofReal_norm, Complex.norm_of_nonneg (by positivity)]
  rw [h2, mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 2,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (one_add_pow_pos ha k i).ne',
    ENNReal.ofReal_one, one_mul]

/-- **The bound of a continuous functional**: `|e(ψ)|² ≤ C ∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²` for some `k`
and `C`. -/
theorem exists_enorm_sq_le (he : letI := diagonalTopology a; Continuous e) :
    ∃ (k : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ x, ‖e x‖ₑ ^ 2 ≤ C * powerSum a k (coeff x) := by
  obtain ⟨k, hk⟩ := exists_dualSum_ne_top ha he
  refine ⟨k, _, hk, fun x => ?_⟩
  rw [← (hasSum_apply_basisState ha he x).tsum_eq]
  exact enorm_coeffFunctional_sq_le ha ⟨k, hk⟩ (one_add_pow_pos ha k) x

/-- **The continuous functionals in terms of their amplitudes**: there is a continuous functional
with `e(|i⟩) = cᵢ` if and only if `∑ᵢ (1 + aᵢ)^{-2k} |cᵢ|² < ∞` for some `k`. -/
theorem exists_continuous_functional_iff (c : κ → ℂ) :
    (∃ e : diagonalSpace a →ₗ[ℂ] ℂ,
      (letI := diagonalTopology a; Continuous e) ∧ ∀ i, e (basisState a i) = c i) ↔
        ∃ k, dualSum a k c ≠ ⊤ := by
  constructor
  · rintro ⟨e, he, hec⟩
    simpa only [hec] using exists_dualSum_ne_top ha he
  · exact fun hc => ⟨coeffFunctional ha c hc, continuous_coeffFunctional ha hc,
      coeffFunctional_basisState ha hc⟩

end QuantumEnsembles
