/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.MassShell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# How a Lorentz transformation changes lengths

Let `Λ` be an orthochronous Lorentz transformation with the rapidity `η ≥ 0`, that is,
`Λ₀₀ = cosh η`. This file bounds the space components of `Λ v`, the momentum after the
transformation, and the derivatives of the map `p ↦ p'` of `MassShell` and of its Jacobian
`E(p')/E(p)`.

**The proof.** Let `(cosh η, u)` be the first row of `Λ`. Then `|u| = sinh η`. The square of the
space part of `Λ v` is `(v⁰ cosh η + u·v⃗)² - (v⁰)² + v⃗²`, because `Λ` preserves `(v⁰)² - v⃗²`. For
`|v⁰| ≤ |v⃗|` it is at most `(cosh η + sinh η)² v⃗² = e^{2η} v⃗²`. No reduction to a
transformation in the direction of an axis is needed.

## Main definitions

* `logJacobianGrad μ Λ p`: the gradient of `log (E(p')/E(p))`.

## Main results

* `sum_mulVec_inr_sq_le`: the space part of `Λ v` has at most the length `e^η |v⃗|`, if
  `|v⁰| ≤ |v⃗|`;
* `norm_boostMomentum_le`: `|p'| ≤ e^η |p| + |μ| sinh η`;
* `sum_norm_boostMatrix_transpose_sq_le`: the transposed derivative of `p ↦ p'` has at most the norm
  `e^η`;
* `sum_logJacobianGrad_sq_le`: `|∇ log (E(p')/E(p))| ≤ sinh η / |μ|`.
-/

@[expose] public noncomputable section

open Matrix LorentzGroup
open scoped InnerProductSpace

namespace Relativity

variable {d : ℕ} {μ η : ℝ} {Λ : LorentzGroup d}

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- `(Λ⁻¹)₀₀ = Λ₀₀`: a transformation and its inverse have the same rapidity. -/
lemma inv_inl_inl (Λ : LorentzGroup d) : (Λ⁻¹).1 (.inl 0) (.inl 0) = Λ.1 (.inl 0) (.inl 0) := by
  change minkowskiMatrix.dual Λ.1 (.inl 0) (.inl 0) = _
  rw [minkowskiMatrix.dual_apply, minkowskiMatrix.inl_0_inl_0, one_mul, mul_one]

lemma mulVec_inl_eq (Λ : LorentzGroup d) (v : Fin 1 ⊕ Fin d → ℝ) : (Λ.1 *ᵥ v) (.inl 0) =
    Λ.1 (.inl 0) (.inl 0) * v (.inl 0) + ∑ k, Λ.1 (.inl 0) (.inr k) * v (.inr k) := by
  simp [mulVec, dotProduct]

lemma mulVec_inr_eq (Λ : LorentzGroup d) (v : Fin 1 ⊕ Fin d → ℝ) (i : Fin d) :
    (Λ.1 *ᵥ v) (.inr i) =
      Λ.1 (.inr i) (.inl 0) * v (.inl 0) + ∑ k, Λ.1 (.inr i) (.inr k) * v (.inr k) := by
  simp [mulVec, dotProduct]

/-- The first column of `Λ` is `(cosh η, w)` with `|w| = sinh η`. -/
lemma sum_col_sq (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) :
    ∑ i, Λ.1 (.inr i) (.inl 0) ^ 2 = Real.sinh η ^ 2 := by
  have h1 := mulVec_sq_sub Λ (Pi.single (.inl 0) 1)
  simp only [mulVec_single_one, col_apply] at h1
  simp only [Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne] at h1
  rw [hΛ, Real.cosh_sq] at h1
  simp at h1
  linarith

/-- The first row of `Λ` is `(cosh η, u)` with `|u| = sinh η`. -/
lemma sum_row_sq (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) :
    ∑ k, Λ.1 (.inl 0) (.inr k) ^ 2 = Real.sinh η ^ 2 :=
  sum_col_sq (Λ := transpose Λ) hΛ

/-- **The bound on lengths**: if `|v⁰| ≤ |v⃗|`, then the space part of `Λ v` has at most the length
`e^η |v⃗|`. -/
theorem sum_mulVec_inr_sq_le (hη : 0 ≤ η) (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η)
    {v : Fin 1 ⊕ Fin d → ℝ} (hv : v (.inl 0) ^ 2 ≤ ∑ k, v (.inr k) ^ 2) :
    ∑ i, (Λ.1 *ᵥ v) (.inr i) ^ 2 ≤ Real.exp η ^ 2 * ∑ k, v (.inr k) ^ 2 := by
  have h1 := mulVec_sq_sub Λ v
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Λ.1 (.inl 0) (.inr k))
    fun k => v (.inr k)
  rw [sum_row_sq hΛ] at h2
  rw [mulVec_inl_eq, hΛ] at h1
  set K := ∑ k, v (.inr k) ^ 2
  set t := ∑ k, Λ.1 (.inl 0) (.inr k) * v (.inr k)
  set v₀ := v (.inl 0)
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  have hc : 0 < Real.cosh η := Real.cosh_pos η
  have hcs := Real.cosh_sq η
  rw [← Real.cosh_add_sinh]
  set s := Real.sinh η
  set γ := Real.cosh η
  have hK : 0 ≤ K := (sq_nonneg _).trans hv
  -- `v₀ t ≤ s K`
  have h3 : v₀ * t ≤ s * K := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hs hK)
    rw [mul_pow, mul_pow]
    calc v₀ ^ 2 * t ^ 2 ≤ K * (s ^ 2 * K) := mul_le_mul hv h2 (sq_nonneg _) hK
      _ = s ^ 2 * K ^ 2 := by ring
  have h4 : γ * (v₀ * t) ≤ γ * (s * K) := mul_le_mul_of_nonneg_left h3 hc.le
  have h5 : s ^ 2 * v₀ ^ 2 ≤ s ^ 2 * K := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h6 : ∑ i, (Λ.1 *ᵥ v) (.inr i) ^ 2 = (γ * v₀ + t) ^ 2 - v₀ ^ 2 + K := by linarith
  have h7 : (γ * v₀ + t) ^ 2 = γ ^ 2 * v₀ ^ 2 + 2 * (γ * (v₀ * t)) + t ^ 2 := by ring
  have h8 : (γ + s) ^ 2 * K = γ ^ 2 * K + 2 * (γ * (s * K)) + s ^ 2 * K := by ring
  rw [h6, h7, h8, hcs]
  nlinarith

/-- **The momentum after the transformation**: `|p'| ≤ e^η |p| + |μ| sinh η`. -/
theorem norm_boostMomentum_le (hη : 0 ≤ η) (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) (p : 𝓔) :
    ‖boostMomentum μ Λ.1 p‖ ≤ Real.exp η * ‖p‖ + Real.sinh η * |μ| := by
  -- `P(p) = (|p|, p) + (E - |p|, 0)`
  let v : Fin 1 ⊕ Fin d → ℝ := Sum.elim (fun _ => ‖p‖) p
  let y : 𝓔 := WithLp.toLp 2 fun i => (Λ.1 *ᵥ v) (.inr i)
  let w : 𝓔 := WithLp.toLp 2 fun i => Λ.1 (.inr i) (.inl 0)
  have h1 : boostMomentum μ Λ.1 p = y + (energyMomentum μ p - ‖p‖) • w := by
    ext i
    rw [boostMomentum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change _ = (Λ.1 *ᵥ v) (.inr i) + _ * Λ.1 (.inr i) (.inl 0)
    rw [mulVec_inr_eq]
    simp only [v, Sum.elim_inl, Sum.elim_inr]
    ring
  have hy : ‖y‖ ≤ Real.exp η * ‖p‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact sum_mulVec_inr_sq_le hη hΛ (v := v) (EuclideanSpace.real_norm_sq_eq p).le
  have hs : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.2 hη
  have hw : ‖w‖ = Real.sinh η := by
    refine (sq_eq_sq₀ (norm_nonneg _) hs).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_col_sq hΛ
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add hy ?_)
  rw [norm_smul, hw, Real.norm_of_nonneg (sub_nonneg.2 (norm_le_energyMomentum p)), mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (energyMomentum_le p)) hs

/-! ### The derivative of `p ↦ p'` -/

/-- The derivative of `p ↦ p'` has at most the norm `e^η`. -/
lemma sum_boostMatrix_sq_le (hη : 0 ≤ η) (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) (p : 𝓔)
    (y : Fin d → ℝ) :
    ∑ i, (∑ k, boostMatrix μ Λ.1 p i k * y k) ^ 2 ≤ Real.exp η ^ 2 * ∑ k, y k ^ 2 := by
  let v : Fin 1 ⊕ Fin d → ℝ := Sum.elim (fun _ => (∑ k, p k * y k) / energyMomentum μ p) y
  have h1 : ∀ i, ∑ k, boostMatrix μ Λ.1 p i k * y k = (Λ.1 *ᵥ v) (.inr i) := fun i => by
    rw [mulVec_inr_eq]
    simp only [boostMatrix, of_apply, v, Sum.elim_inl, Sum.elim_inr, add_mul,
      Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1]
  refine sum_mulVec_inr_sq_le hη hΛ (v := v) ?_
  change ((∑ k, p k * y k) / energyMomentum μ p) ^ 2 ≤ ∑ k, y k ^ 2
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => p k) y
  rw [← EuclideanSpace.real_norm_sq_eq] at h2
  have h3 : ‖p‖ ^ 2 ≤ energyMomentum μ p ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_energyMomentum p) 2
  rw [div_pow]
  refine div_le_of_le_mul₀ (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  rw [mul_comm]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The transposed derivative has at most the norm `e^η` too. -/
lemma sum_boostMatrix_transpose_sq_le (hη : 0 ≤ η) (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η)
    (p : 𝓔) (z : Fin d → ℝ) :
    ∑ k, (∑ i, boostMatrix μ Λ.1 p i k * z i) ^ 2 ≤ Real.exp η ^ 2 * ∑ i, z i ^ 2 := by
  set y : Fin d → ℝ := fun k => ∑ i, boostMatrix μ Λ.1 p i k * z i with hy
  change ∑ k, y k ^ 2 ≤ _
  have h1 : ∑ k, y k ^ 2 = ∑ i, z i * ∑ k, boostMatrix μ Λ.1 p i k * y k := by
    simp only [sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hy]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z
    fun i => ∑ k, boostMatrix μ Λ.1 p i k * y k
  rw [← h1] at h2
  have h3 := sum_boostMatrix_sq_le (μ := μ) hη hΛ p y
  set Y := ∑ k, y k ^ 2
  set Z := ∑ i, z i ^ 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : Y * Y ≤ Real.exp η ^ 2 * Z * Y := by
    have := h2.trans (mul_le_mul_of_nonneg_left h3 hZ)
    nlinarith
  rcases hY.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h4 h0

/-- **The transposed derivative of `p ↦ p'` has at most the norm `e^η`**, on complex vectors. -/
theorem sum_norm_boostMatrix_transpose_sq_le (hη : 0 ≤ η)
    (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) (p : 𝓔) (z : Fin d → ℂ) :
    ∑ k, ‖∑ i, (boostMatrix μ Λ.1 p i k : ℂ) * z i‖ ^ 2 ≤ Real.exp η ^ 2 * ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [h1, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add (sum_boostMatrix_transpose_sq_le hη hΛ p _)
    (sum_boostMatrix_transpose_sq_le hη hΛ p _)

/-! ### The derivative of the Jacobian -/

/-- The derivative of `E(p')` along the axis `k`. -/
def boostEnergyGrad (μ : ℝ) (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  Λ (.inl 0) (.inl 0) * (p k / energyMomentum μ p) + Λ (.inl 0) (.inr k)

/-- The gradient of `log (E(p')/E(p))`. -/
def logJacobianGrad (μ : ℝ) (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  boostEnergyGrad μ Λ p k / energyMomentum μ (boostMomentum μ Λ p) -
    p k / energyMomentum μ p ^ 2

/-- **The gradient of the logarithm of the Jacobian** has at most the length `sinh η / |μ|`. -/
theorem sum_logJacobianGrad_sq_le (hμ : μ ≠ 0) (hΛ' : Λ ∈ orthochronous d)
    (hΛ : Λ.1 (.inl 0) (.inl 0) = Real.cosh η) (p : 𝓔) :
    ∑ k, logJacobianGrad μ Λ.1 p k ^ 2 ≤ (Real.sinh η / |μ|) ^ 2 := by
  have hE := energyMomentum_pos hμ p
  have hE' := energyMomentum_pos hμ (boostMomentum μ Λ.1 p)
  have hF := energyMomentum_boostMomentum (μ := μ) hΛ' p
  rw [mulVec_inl_eq] at hF
  simp only [fourMomentum_inl, fourMomentum_inr] at hF
  have hμE : μ ^ 2 ≤ energyMomentum μ (boostMomentum μ Λ.1 p) ^ 2 := by
    rw [energyMomentum_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set E := energyMomentum μ p with hEdef
  set F := energyMomentum μ (boostMomentum μ Λ.1 p)
  set t := ∑ k, Λ.1 (.inl 0) (.inr k) * p k with ht
  have hp : ∑ k, p k ^ 2 ≤ E ^ 2 := by
    rw [hEdef, energyMomentum_sq, EuclideanSpace.real_norm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  -- `E(p') L = u - v (u·v)` with the velocity `v = p / E`
  have h1 : ∀ k, logJacobianGrad μ Λ.1 p k = (Λ.1 (.inl 0) (.inr k) - p k * (t / E ^ 2)) / F := by
    intro k
    change (Λ.1 (.inl 0) (.inl 0) * (p k / E) + Λ.1 (.inl 0) (.inr k)) / F - p k / E ^ 2 = _
    rw [div_sub_div _ _ hE'.ne' (pow_pos hE 2).ne', div_eq_div_iff (by positivity) hE'.ne', hF]
    field_simp
    ring
  have h2 : ∑ k, (Λ.1 (.inl 0) (.inr k) - p k * (t / E ^ 2)) ^ 2 ≤ Real.sinh η ^ 2 := by
    have h3 : ∑ k, (Λ.1 (.inl 0) (.inr k) - p k * (t / E ^ 2)) ^ 2 =
        Real.sinh η ^ 2 - 2 * (t / E ^ 2) * t + (t / E ^ 2) ^ 2 * ∑ k, p k ^ 2 := by
      rw [← sum_row_sq hΛ, ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h4 : (t / E ^ 2) ^ 2 * ∑ k, p k ^ 2 ≤ (t / E ^ 2) ^ 2 * E ^ 2 :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    have h5 : (t / E ^ 2) ^ 2 * E ^ 2 = t / E ^ 2 * t := by field_simp
    have h6 : 0 ≤ t / E ^ 2 * t := by
      rw [← h5]
      positivity
    rw [h3]
    linarith
  simp only [h1, div_pow, ← Finset.sum_div, sq_abs]
  exact div_le_div₀ (sq_nonneg _) h2 (by positivity) hμE

end Relativity
