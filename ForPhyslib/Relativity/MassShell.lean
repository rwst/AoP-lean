/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.Energy
public import Physlib.Relativity.LorentzGroup.Proper
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lorentz transformations of the momentum of a particle with a mass

The energy-momentum vector of a particle with the momentum `p` and the mass `m` is
`P(p) = (√(p² + μ²), p)` with `μ = m c`. An orthochronous Lorentz transformation `Λ` maps it to the
vector of the same particle with another momentum, `Λ P(p) = P(p')`. This file studies the map
`p ↦ p'` on `ℝᵈ`.

`μ` is any real number here, and the results that need `μ ≠ 0` say so. Physlib defines the Lorentz
group as a group of matrices. The metric is `diag(1, -1, …, -1)`. `orthochronous d` is the subgroup
of the `Λ` with `0 ≤ Λ₀₀`, the condition `LorentzGroup.IsOrthochronous` of Physlib. Its file is not
imported, because it does not compile with the version of Mathlib used here.

**The Jacobian.** `d³p / E` is invariant, that is, the Jacobian of `p ↦ p'` is `E(p')/E(p)`. The
proof: complete `p` to coordinates `(s, q) ↦ s P(p) + (⟨p, q⟩/P⁰, q)` near the mass shell, with the
determinant `μ²/P⁰(p)`. In these coordinates `Λ` is the identity in `s` and the derivative of
`p ↦ p'` in `q`, and `|det Λ| = 1`.

## Main definitions

* `orthochronous d`: the Lorentz transformations that do not reverse the time;
* `fourMomentum μ p`: the energy-momentum vector `P(p)`;
* `boostMomentum μ Λ p`: the space components of `Λ P(p)`, for any matrix `Λ`.

## Main results

* `mulVec_mul_sub`: `Λ` preserves the product `v⁰ w⁰ - v⃗·w⃗`;
* `mulVec_fourMomentum`: `Λ P(p) = P(p')`;
* `boostMomentum_mul`, `boostMomentum_one`: the action of the orthochronous transformations;
* `hasTemperateGrowth_boostMomentum`: `p'` has temperate growth as a function of `Λ` and `p`;
* `hasFDerivAt_boostMomentum`: the derivative of `p ↦ p'`;
* `abs_det_fderiv_boostMomentum`: **the Jacobian** is `E(p')/E(p)`.
-/

@[expose] public noncomputable section

open Matrix LorentzGroup
open scoped InnerProductSpace ContDiff

namespace Relativity

variable {d : ℕ} {μ : ℝ}

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- The energy-momentum vector `(√(p² + μ²), p)`. -/
def fourMomentum (μ : ℝ) (p : EuclideanSpace ℝ (Fin d)) : Fin 1 ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => energyMomentum μ p) p

@[simp] lemma fourMomentum_inl (p : 𝓔) (i : Fin 1) :
    fourMomentum μ p (.inl i) = energyMomentum μ p := rfl

@[simp] lemma fourMomentum_inr (p : 𝓔) (i : Fin d) : fourMomentum μ p (.inr i) = p i := rfl

/-- The momentum `p'` after the transformation `Λ`: the space components of `Λ P(p)`. -/
def boostMomentum (μ : ℝ) (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (Λ *ᵥ fourMomentum μ p) (.inr i)

lemma boostMomentum_apply (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (p : 𝓔) (i : Fin d) :
    boostMomentum μ Λ p i =
      Λ (.inr i) (.inl 0) * energyMomentum μ p + ∑ k, Λ (.inr i) (.inr k) * p k := by
  simp [boostMomentum, mulVec, dotProduct]

/-! ### The mass shell -/

open minkowskiMatrix in
/-- `Λᵀ η Λ = η`, for the products with a vector: `(Λ v)ᵀ η Λ = vᵀ η`. -/
lemma vecMul_mulVec (Λ : LorentzGroup d) (v : Fin 1 ⊕ Fin d → ℝ) :
    ((Λ.1 *ᵥ v) ᵥ* η) ᵥ* Λ.1 = v ᵥ* η := by
  rw [← vecMul_transpose, vecMul_vecMul, vecMul_vecMul,
    ← Matrix.mul_assoc, (mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ.1).1 Λ.2]

/-- The components of `vecMul_mulVec`. -/
lemma mulVec_inl_mul (Λ : LorentzGroup d) (v : Fin 1 ⊕ Fin d → ℝ) (a : Fin 1 ⊕ Fin d) :
    (Λ.1 *ᵥ v) (.inl 0) * Λ.1 (.inl 0) a - ∑ i, (Λ.1 *ᵥ v) (.inr i) * Λ.1 (.inr i) a =
      Sum.elim (fun _ => v (.inl 0)) (fun k => -v (.inr k)) a := by
  have h1 := congrFun (vecMul_mulVec Λ v) a
  rw [minkowskiMatrix.vecMul_apply, vecMul, dotProduct, Fintype.sum_sum_type] at h1
  simp only [minkowskiMatrix.vecMul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i] at h1
  rw [mul_one] at h1
  have h2 : ∑ i, (Λ.1 *ᵥ v) (.inr i) * -1 * Λ.1 (.inr i) a =
      -∑ i, (Λ.1 *ᵥ v) (.inr i) * Λ.1 (.inr i) a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [sub_eq_add_neg, h1]
  rcases a with a | k
  · rw [Fin.fin_one_eq_zero a]
    simp [minkowskiMatrix.inl_0_inl_0]
  · simp [minkowskiMatrix.inr_i_inr_i]

/-- **The Lorentz transformations preserve the product** `v⁰ w⁰ - v⃗·w⃗`. -/
theorem mulVec_mul_sub (Λ : LorentzGroup d) (v w : Fin 1 ⊕ Fin d → ℝ) :
    (Λ.1 *ᵥ v) (.inl 0) * (Λ.1 *ᵥ w) (.inl 0) - ∑ i, (Λ.1 *ᵥ v) (.inr i) * (Λ.1 *ᵥ w) (.inr i) =
      v (.inl 0) * w (.inl 0) - ∑ i, v (.inr i) * w (.inr i) := by
  have h1 : ∑ a, ((Λ.1 *ᵥ v) (.inl 0) * Λ.1 (.inl 0) a -
      ∑ i, (Λ.1 *ᵥ v) (.inr i) * Λ.1 (.inr i) a) * w a =
        (Λ.1 *ᵥ v) (.inl 0) * (Λ.1 *ᵥ w) (.inl 0) -
          ∑ i, (Λ.1 *ᵥ v) (.inr i) * (Λ.1 *ᵥ w) (.inr i) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rfl
  rw [← h1]
  simp only [mulVec_inl_mul, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
  rfl

/-- The Lorentz transformations preserve `(v⁰)² - v⃗²`. -/
lemma mulVec_sq_sub (Λ : LorentzGroup d) (v : Fin 1 ⊕ Fin d → ℝ) :
    (Λ.1 *ᵥ v) (.inl 0) ^ 2 - ∑ i, (Λ.1 *ᵥ v) (.inr i) ^ 2 =
      v (.inl 0) ^ 2 - ∑ i, v (.inr i) ^ 2 := by
  simpa only [sq] using mulVec_mul_sub Λ v v

/-- If `Λ₀₀ ≥ 0`, then `Λ` maps vectors with `v⁰ ≥ |v⃗|` to vectors with `v⁰ ≥ 0`. -/
lemma mulVec_inl_nonneg {Λ : LorentzGroup d} (hΛ : 0 ≤ Λ.1 (.inl 0) (.inl 0))
    {v : Fin 1 ⊕ Fin d → ℝ} (hv : 0 ≤ v (.inl 0))
    (hv' : ∑ i, v (.inr i) ^ 2 ≤ v (.inl 0) ^ 2) : 0 ≤ (Λ.1 *ᵥ v) (.inl 0) := by
  -- the first row `(γ, u)` of `Λ` satisfies `γ² = 1 + u²`
  have h1 : Λ.1 (.inl 0) (.inl 0) ^ 2 = 1 + ∑ k, Λ.1 (.inl 0) (.inr k) ^ 2 := by
    have h2 := mulVec_sq_sub (transpose Λ) (Pi.single (.inl 0) 1)
    simp only [transpose_val, mulVec_single_one, col_apply, transpose_apply] at h2
    simp at h2
    linarith
  have h3 : (Λ.1 *ᵥ v) (.inl 0) =
      Λ.1 (.inl 0) (.inl 0) * v (.inl 0) + ∑ k, Λ.1 (.inl 0) (.inr k) * v (.inr k) := by
    simp [mulVec, dotProduct]
  have h4 : (∑ k, Λ.1 (.inl 0) (.inr k) * v (.inr k)) ^ 2 ≤
      (Λ.1 (.inl 0) (.inl 0) * v (.inl 0)) ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_pow]
    exact mul_le_mul (by linarith) hv' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [h3]
  have h5 := abs_le_of_sq_le_sq' h4 (mul_nonneg hΛ hv)
  linarith [h5.1]

variable (d) in
/-- The Lorentz transformations that do not reverse the time, `0 ≤ Λ₀₀`. -/
def orthochronous : Subgroup (LorentzGroup d) where
  carrier := {Λ | 0 ≤ Λ.1 (.inl 0) (.inl 0)}
  one_mem' := by simp
  mul_mem' {Λ Λ'} h h' := by
    have h1 : (Λ * Λ').1 (.inl 0) (.inl 0) = (Λ.1 *ᵥ Λ'.1.col (.inl 0)) (.inl 0) := rfl
    have h2 := mulVec_sq_sub Λ' (Pi.single (.inl 0) 1)
    simp only [mulVec_single_one] at h2
    simp at h2
    rw [Set.mem_ofPred_eq, h1]
    exact mulVec_inl_nonneg h h' (by simp only [col_apply]; linarith)
  inv_mem' {Λ} h := by
    change 0 ≤ (Λ⁻¹).1 (.inl 0) (.inl 0)
    have h1 : (Λ⁻¹).1 (.inl 0) (.inl 0) = Λ.1 (.inl 0) (.inl 0) := by
      change minkowskiMatrix.dual Λ.1 (.inl 0) (.inl 0) = _
      rw [minkowskiMatrix.dual_apply, minkowskiMatrix.inl_0_inl_0, one_mul, mul_one]
    rw [h1]
    exact h

/-- The time component of `Λ P(p)` is not negative, if `Λ` is orthochronous. -/
lemma mulVec_fourMomentum_inl_nonneg {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d) (p : 𝓔) :
    0 ≤ (Λ.1 *ᵥ fourMomentum μ p) (.inl 0) := by
  refine mulVec_inl_nonneg hΛ (energyMomentum_nonneg p) ?_
  simp only [fourMomentum_inl, fourMomentum_inr]
  rw [energyMomentum_sq, EuclideanSpace.real_norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **An orthochronous Lorentz transformation maps the mass shell to itself**: `Λ P(p) = P(p')`. -/
theorem mulVec_fourMomentum {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d) (p : 𝓔) :
    Λ.1 *ᵥ fourMomentum μ p = fourMomentum μ (boostMomentum μ Λ.1 p) := by
  funext a
  rcases a with a | i
  · rw [Fin.fin_one_eq_zero a, fourMomentum_inl, energyMomentum, eq_comm,
      Real.sqrt_eq_iff_eq_sq (by positivity) (mulVec_fourMomentum_inl_nonneg hΛ p),
      EuclideanSpace.real_norm_sq_eq]
    have h1 := mulVec_sq_sub Λ (fourMomentum μ p)
    simp only [fourMomentum_inl, fourMomentum_inr] at h1
    rw [energyMomentum_sq, EuclideanSpace.real_norm_sq_eq] at h1
    simp only [boostMomentum]
    linarith
  · rfl

/-- The energy after a transformation. -/
lemma energyMomentum_boostMomentum {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d) (p : 𝓔) :
    energyMomentum μ (boostMomentum μ Λ.1 p) = (Λ.1 *ᵥ fourMomentum μ p) (.inl 0) := by
  rw [mulVec_fourMomentum hΛ]
  rfl

@[simp] lemma boostMomentum_one (p : 𝓔) : boostMomentum μ 1 p = p := by
  ext i
  simp [boostMomentum]

/-- **The transformations act on the momenta.** -/
theorem boostMomentum_mul (Λ : LorentzGroup d) {Λ' : LorentzGroup d} (hΛ' : Λ' ∈ orthochronous d)
    (p : 𝓔) : boostMomentum μ (Λ * Λ').1 p = boostMomentum μ Λ.1 (boostMomentum μ Λ'.1 p) := by
  ext i
  change ((Λ.1 * Λ'.1) *ᵥ fourMomentum μ p) (.inr i) =
    (Λ.1 *ᵥ fourMomentum μ (boostMomentum μ Λ'.1 p)) (.inr i)
  rw [← mulVec_fourMomentum hΛ', mulVec_mulVec]

/-! ### Growth -/

/-- **`p'` has temperate growth as a function of `Λ` and `p` together.** -/
theorem hasTemperateGrowth_boostMomentum (hμ : μ ≠ 0) :
    (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      boostMomentum μ (of x.1) x.2).HasTemperateGrowth := by
  have hcoord : ∀ a b, (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      x.1 a b).HasTemperateGrowth := fun a b => by
    let L : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin d => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin d => Fin 1 ⊕ Fin d → ℝ) a)
    exact (L.comp (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin d)))).hasTemperateGrowth
  have hp : ∀ k, (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      x.2 k).HasTemperateGrowth := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ
      (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (EuclideanSpace ℝ (Fin d)))).hasTemperateGrowth
  have hE : (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      energyMomentum μ x.2).HasTemperateGrowth :=
    (hasTemperateGrowth_energyMomentum hμ).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
        (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  have h1 : (fun x : (Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      boostMomentum μ (of x.1) x.2) = fun x => ∑ i, (x.1 (.inr i) (.inl 0) * energyMomentum μ x.2 +
        ∑ k, x.1 (.inr i) (.inr k) * x.2 k) • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    ext i
    simp [boostMomentum_apply, Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact .sum fun i _ => (((hcoord _ _).mul hE).add (.sum fun k _ => (hcoord _ _).mul (hp k))).smul
    (.const _)

/-! ### The Jacobian -/

/-- The derivative of `p ↦ p'`, as a matrix. -/
def boostMatrix (μ : ℝ) (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  of fun i k => Λ (.inr i) (.inl 0) * (p k / energyMomentum μ p) + Λ (.inr i) (.inr k)

/-- The coordinates `(s, q) ↦ s P(p) + (⟨p, q⟩/P⁰, q)` near the mass shell. -/
def shellMatrix (μ : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  fromBlocks (of fun _ _ => energyMomentum μ p) (of fun _ k => p k / energyMomentum μ p)
    (of fun i _ => p i) 1

lemma det_shellMatrix (hμ : μ ≠ 0) (p : 𝓔) :
    (shellMatrix μ p).det = μ ^ 2 / energyMomentum μ p := by
  have h1 := (energyMomentum_pos hμ p).ne'
  rw [shellMatrix, det_fromBlocks_one₂₂, det_unique, Matrix.sub_apply, Matrix.mul_apply, of_apply]
  simp only [of_apply]
  have h2 : ∑ k, p k / energyMomentum μ p * p k = ‖p‖ ^ 2 / energyMomentum μ p := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1, ← sq, energyMomentum_sq,
    add_sub_cancel_left]

/-- In the coordinates near the mass shell, `Λ` acts as the identity on `s` and as the derivative of
`p ↦ p'` on `q`. -/
lemma mul_shellMatrix (hμ : μ ≠ 0) {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d) (p : 𝓔) :
    Λ.1 * shellMatrix μ p =
      shellMatrix μ (boostMomentum μ Λ.1 p) * fromBlocks 1 0 0 (boostMatrix μ Λ.1 p) := by
  have hE := (energyMomentum_pos hμ p).ne'
  have hE' := (energyMomentum_pos hμ (boostMomentum μ Λ.1 p)).ne'
  have hrow := fun a => congrFun (mulVec_fourMomentum (μ := μ) hΛ p) a
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, fourMomentum_inl, fourMomentum_inr] at hrow
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases b with b | k
  · rw [Fin.fin_one_eq_zero b]
    have h1 := hrow a
    rcases a with a | i
    · rw [Fin.fin_one_eq_zero a] at h1 ⊢
      simpa [shellMatrix] using h1
    · simpa [shellMatrix] using h1
  · rcases a with a | i
    · rw [Fin.fin_one_eq_zero a]
      have h0 := mulVec_inl_mul Λ (fourMomentum μ p) (.inl 0)
      have hk := mulVec_inl_mul Λ (fourMomentum μ p) (.inr k)
      simp only [mulVec_fourMomentum hΛ, fourMomentum_inl, fourMomentum_inr, Sum.elim_inl,
        Sum.elim_inr] at h0 hk
      have h2 : ∑ i, boostMomentum μ Λ.1 p i / energyMomentum μ (boostMomentum μ Λ.1 p) *
          boostMatrix μ Λ.1 p i k = ((∑ i, boostMomentum μ Λ.1 p i * Λ.1 (.inr i) (.inl 0)) *
            (p k / energyMomentum μ p) + ∑ i, boostMomentum μ Λ.1 p i * Λ.1 (.inr i) (.inr k)) /
              energyMomentum μ (boostMomentum μ Λ.1 p) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [boostMatrix, of_apply]
        ring
      simp only [shellMatrix, fromBlocks_apply₁₂, fromBlocks_apply₂₂, fromBlocks_apply₁₁, of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.zero_apply,
        mul_zero, zero_add, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [h2, eq_div_iff hE', ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 h0),
        ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 hk)]
      field_simp
      ring
    · simp [shellMatrix, boostMatrix, Matrix.one_apply]

/-- **The Jacobian of a Lorentz transformation of the momenta** is `±E(p')/E(p)`. -/
theorem abs_det_boostMatrix (hμ : μ ≠ 0) {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d) (p : 𝓔) :
    |(boostMatrix μ Λ.1 p).det| =
      energyMomentum μ (boostMomentum μ Λ.1 p) / energyMomentum μ p := by
  have h1 := congrArg det (mul_shellMatrix hμ hΛ p)
  rw [det_mul, det_mul, det_shellMatrix hμ, det_shellMatrix hμ, det_fromBlocks_zero₂₁, det_one,
    one_mul] at h1
  have hE := energyMomentum_pos hμ p
  have hE' := energyMomentum_pos hμ (boostMomentum μ Λ.1 p)
  have h2 : (boostMatrix μ Λ.1 p).det =
      Λ.1.det * (energyMomentum μ (boostMomentum μ Λ.1 p) / energyMomentum μ p) := by
    field_simp at h1 ⊢
    linarith
  have h3 : |Λ.1.det| = 1 := by
    rcases det_eq_one_or_neg_one Λ with h | h <;> simp [h]
  rw [h2, abs_mul, h3, one_mul, abs_of_pos (by positivity)]

/-- The derivative of `p ↦ p'`. -/
theorem hasFDerivAt_boostMomentum (hμ : μ ≠ 0) (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (p : 𝓔) : HasFDerivAt (boostMomentum μ Λ)
      (toEuclideanLin (boostMatrix μ Λ p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h1 : (fun q : 𝓔 => boostMomentum μ Λ q i) = fun q => Λ (.inr i) (.inl 0) *
      energyMomentum μ q + ∑ k, Λ (.inr i) (.inr k) * q k :=
    funext fun q => boostMomentum_apply Λ q i
  rw [h1]
  refine (((hasFDerivAt_energyMomentum hμ p).const_mul _).add (HasFDerivAt.fun_sum fun k _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := p)).const_mul _)).congr_fderiv ?_
  ext q
  change Λ (.inr i) (.inl 0) * ((energyMomentum μ p)⁻¹ * ⟪p, q⟫_ℝ) + (∑ k, Λ (.inr i) (.inr k) •
    (EuclideanSpace.proj (𝕜 := ℝ) k : 𝓔 →L[ℝ] ℝ)) q = ∑ k, boostMatrix μ Λ p i k * q k
  rw [_root_.sum_apply]
  simp only [boostMatrix, of_apply, add_mul, Finset.sum_add_distrib]
  rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **The invariant measure `d³p / E`**: the Jacobian of `p ↦ p'` is `E(p')/E(p)`. -/
theorem abs_det_fderiv_boostMomentum (hμ : μ ≠ 0) {Λ : LorentzGroup d} (hΛ : Λ ∈ orthochronous d)
    (p : 𝓔) : |LinearMap.det (fderiv ℝ (boostMomentum μ Λ.1) p : 𝓔 →ₗ[ℝ] 𝓔)| =
      energyMomentum μ (boostMomentum μ Λ.1 p) / energyMomentum μ p := by
  rw [(hasFDerivAt_boostMomentum hμ Λ.1 p).fderiv, ← abs_det_boostMatrix hμ hΛ p]
  congr 1
  exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _

end Relativity
