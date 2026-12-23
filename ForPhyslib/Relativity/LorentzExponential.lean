/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.Relativity.MassShell
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Physlib.Relativity.LorentzAlgebra.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
import ForMathlib.Analysis.SpecialFunctions.ExponentialCubic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# One-parameter groups of Lorentz transformations

For a matrix `A` in the Lorentz algebra, `s ↦ exp (s A)` is a one-parameter group of Lorentz
transformations that do not reverse the time. The two basic cases are

* the boosts in the direction `n`, a unit vector, with the rapidity `s`:
  `v⁰ ↦ cosh s v⁰ + sinh s (n·v⃗)`, `v⃗ ↦ v⃗ + (sinh s v⁰ + (cosh s - 1) (n·v⃗)) n`;
* the rotations about `n` by the angle `s`:
  `v⁰ ↦ v⁰`, `v⃗ ↦ cos s v⃗ + sin s (n × v⃗) + (1 - cos s) (n·v⃗) n`.

Physlib has a file with the exponential map of the Lorentz algebra. It is not imported, because it
does not compile with the version of Mathlib used here.

## Main definitions

* `lorentzExp A`: the Lorentz transformation `exp A`, for `A` in the Lorentz algebra;
* `boostGenerator n`, `rotationGenerator θ`: the elements of the Lorentz algebra that generate the
  boosts and the rotations.

## Main results

* `lorentzExp_add_smul`, `continuous_lorentzExp_smul`, `hasDerivAt_lorentzExp_smul`: `exp (s A)` is
  a continuous one-parameter group with the derivative `A` at `s = 0`;
* `lorentzExp_boostGenerator_mulVec`, `lorentzExp_rotationGenerator_mulVec`: **the formulas for the
  boosts and the rotations**.
-/

@[expose] public noncomputable section

open Matrix LorentzGroup minkowskiMatrix

namespace Relativity

/-! ### The exponential map -/

section Exp

open scoped Matrix.Norms.Operator

/-- `exp A` is a Lorentz transformation, for `A` in the Lorentz algebra. -/
lemma exp_mem_lorentzGroup (A : lorentzAlgebra) :
    NormedSpace.exp A.1 ∈ LorentzGroup 3 := by
  have h1 : A.1ᵀ = η * -A.1 * η := by
    calc A.1ᵀ = A.1ᵀ * η * η := by rw [Matrix.mul_assoc, minkowskiMatrix.sq, Matrix.mul_one]
      _ = _ := by rw [lorentzAlgebra.transpose_eta, neg_mul, mul_neg]
  have h2 : NormedSpace.exp A.1ᵀ = η * NormedSpace.exp (-A.1) * η := by
    rw [h1]
    exact NormedSpace.exp_units_conj
      (⟨η, η, minkowskiMatrix.sq, minkowskiMatrix.sq⟩ : (Matrix _ _ ℝ)ˣ) (-A.1)
  have h3 : NormedSpace.exp (-A.1) * NormedSpace.exp A.1 = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A.1).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  rw [mem_iff_transpose_mul_minkowskiMatrix_mul_self, ← Matrix.exp_transpose, h2]
  calc η * NormedSpace.exp (-A.1) * η * η * NormedSpace.exp A.1
      = η * NormedSpace.exp (-A.1) * (η * η) * NormedSpace.exp A.1 := by
        simp only [Matrix.mul_assoc]
    _ = η := by rw [minkowskiMatrix.sq, Matrix.mul_one, Matrix.mul_assoc, h3, Matrix.mul_one]

/-- A square of a Lorentz transformation does not reverse the time. -/
lemma mul_self_mem_orthochronous {d : ℕ} (Λ : LorentzGroup d) : Λ * Λ ∈ orthochronous d := by
  have h1 := mulVec_sq_sub Λ (Pi.single (.inl 0) 1)
  have h2 := mulVec_sq_sub (LorentzGroup.transpose Λ) (Pi.single (.inl 0) 1)
  simp only [transpose_val, mulVec_single_one, col_apply, transpose_apply] at h1 h2
  simp at h1 h2
  have h3 : (Λ * Λ).1 (.inl 0) (.inl 0) = Λ.1 (.inl 0) (.inl 0) ^ 2 +
      ∑ i, Λ.1 (.inl 0) (.inr i) * Λ.1 (.inr i) (.inl 0) := by
    change (Λ.1 * Λ.1) _ _ = _
    simp [Matrix.mul_apply, Fintype.sum_sum_type, pow_two]
  have h4 : -(∑ i, Λ.1 (.inl 0) (.inr i) ^ 2 + ∑ i, Λ.1 (.inr i) (.inl 0) ^ 2) ≤
      2 * ∑ i, Λ.1 (.inl 0) (.inr i) * Λ.1 (.inr i) (.inl 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (Λ.1 (.inl 0) (.inr i) + Λ.1 (.inr i) (.inl 0))]
  change 0 ≤ (Λ * Λ).1 (.inl 0) (.inl 0)
  rw [h3]
  linarith

/-- `exp A` does not reverse the time: it is the square of `exp (A/2)`. -/
lemma exp_mem_orthochronous (A : lorentzAlgebra) :
    (⟨NormedSpace.exp A.1, exp_mem_lorentzGroup A⟩ : LorentzGroup 3) ∈ orthochronous 3 := by
  let Λ : LorentzGroup 3 := ⟨NormedSpace.exp ((1 / 2 : ℝ) • A).1, exp_mem_lorentzGroup _⟩
  have h1 : (⟨NormedSpace.exp A.1, exp_mem_lorentzGroup A⟩ : LorentzGroup 3) = Λ * Λ := by
    refine Subtype.ext ?_
    change NormedSpace.exp A.1 = NormedSpace.exp ((1 / 2 : ℝ) • A.1) *
      NormedSpace.exp ((1 / 2 : ℝ) • A.1)
    rw [← Matrix.exp_add_of_commute _ _ rfl, ← add_smul]
    norm_num
  rw [h1]
  exact mul_self_mem_orthochronous Λ

/-- **The Lorentz transformation `exp A`**, for `A` in the Lorentz algebra. -/
def lorentzExp (A : lorentzAlgebra) : orthochronous 3 :=
  ⟨⟨NormedSpace.exp A.1, exp_mem_lorentzGroup A⟩, exp_mem_orthochronous A⟩

lemma coe_lorentzExp (A : lorentzAlgebra) : (lorentzExp A).1.1 = NormedSpace.exp A.1 := rfl

/-- `exp ((s + t) A) = exp (s A) exp (t A)`. -/
theorem lorentzExp_add_smul (A : lorentzAlgebra) (s t : ℝ) :
    lorentzExp ((s + t) • A) = lorentzExp (s • A) * lorentzExp (t • A) := by
  refine Subtype.ext (Subtype.ext ?_)
  change NormedSpace.exp ((s + t) • A.1) = NormedSpace.exp (s • A.1) * NormedSpace.exp (t • A.1)
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl A.1).smul_left s).smul_right t

/-- `s ↦ exp (s A)` is continuous. -/
theorem continuous_lorentzExp_smul (A : lorentzAlgebra) :
    Continuous fun s : ℝ => lorentzExp (s • A) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (differentiable_exp_smul_const ℝ A.1).continuous

/-- The derivative of `exp (s A)` at `s = 0` is `A`, for the entries. -/
theorem hasDerivAt_lorentzExp_smul (A : lorentzAlgebra) (a b : Fin 1 ⊕ Fin 3) :
    HasDerivAt (fun s : ℝ => (lorentzExp (s • A)).1.1 a b) (A.1 a b) 0 := by
  have h1 := hasDerivAt_exp_smul_const A.1 (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  let L : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ a b
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1

end Exp

/-! ### Boosts -/

/-- The generator of the boosts in the direction `n`: `v⁰ ↦ n·v⃗`, `v⃗ ↦ v⁰ n`. -/
def boostGenerator (n : Fin 3 → ℝ) : lorentzAlgebra :=
  ⟨fromBlocks 0 (of fun _ k => n k) (of fun i _ => n i) 0, by
    rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_block]
    simp only [fromBlocks_transpose, neg_mul, fromBlocks_multiply, fromBlocks_neg]
    congr 1 <;> ext i j <;> simp⟩

lemma boostGenerator_mulVec_inl (n : Fin 3 → ℝ) (v : Fin 1 ⊕ Fin 3 → ℝ) (i : Fin 1) :
    ((boostGenerator n).1 *ᵥ v) (.inl i) = ∑ k, n k * v (.inr k) := by
  simp [boostGenerator, mulVec, dotProduct]

lemma boostGenerator_mulVec_inr (n : Fin 3 → ℝ) (v : Fin 1 ⊕ Fin 3 → ℝ) (i : Fin 3) :
    ((boostGenerator n).1 *ᵥ v) (.inr i) = n i * v (.inl 0) := by
  simp [boostGenerator, mulVec, dotProduct]

lemma boostGenerator_smul (r : ℝ) (n : Fin 3 → ℝ) :
    boostGenerator (r • n) = r • boostGenerator n := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change _ = r * (boostGenerator n).1 a b
  rcases a with a | a <;> rcases b with b | b <;> simp [boostGenerator]

/-! ### Rotations -/

open TauCeti in
/-- The generator of the rotations about `θ`: `v⁰ ↦ 0`, `v⃗ ↦ θ × v⃗`. -/
def rotationGenerator (θ : Fin 3 → ℝ) : lorentzAlgebra :=
  ⟨fromBlocks 0 0 0 (crossProductMatrix ℝ θ), by
    rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_block]
    simp only [fromBlocks_transpose, neg_mul, fromBlocks_multiply, fromBlocks_neg,
      transpose_crossProductMatrix]
    simp⟩

lemma rotationGenerator_mulVec_inl (θ : Fin 3 → ℝ) (v : Fin 1 ⊕ Fin 3 → ℝ) (i : Fin 1) :
    ((rotationGenerator θ).1 *ᵥ v) (.inl i) = 0 := by
  simp [rotationGenerator, mulVec, dotProduct]

lemma rotationGenerator_mulVec_inr (θ : Fin 3 → ℝ) (v : Fin 1 ⊕ Fin 3 → ℝ) (i : Fin 3) :
    ((rotationGenerator θ).1 *ᵥ v) (.inr i) = (θ ⨯₃ fun k => v (.inr k)) i := by
  rw [← TauCeti.crossProductMatrix_mulVec]
  simp [rotationGenerator, mulVec, dotProduct]

/-- The rotation vector `r n` stands for the rotation about `n` by the angle `r`. -/
lemma rotationGenerator_smul (r : ℝ) (n : Fin 3 → ℝ) :
    rotationGenerator (r • n) = r • rotationGenerator n := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change _ = r * (rotationGenerator n).1 a b
  rcases a with a | a <;> rcases b with b | b <;> simp [rotationGenerator]

/-! ### The formulas -/

section Formulas

open scoped Matrix.Norms.Operator

/-- **The boost in the direction of the unit vector `n` with the rapidity `s`**:
`v⁰ ↦ cosh s v⁰ + sinh s (n·v⃗)`, `v⃗ ↦ v⃗ + (sinh s v⁰ + (cosh s - 1) (n·v⃗)) n`. -/
theorem lorentzExp_boostGenerator_mulVec {n : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (s : ℝ)
    (v : Fin 1 ⊕ Fin 3 → ℝ) : (lorentzExp (s • boostGenerator n)).1.1 *ᵥ v =
      Sum.elim (fun _ => Real.cosh s * v (.inl 0) + Real.sinh s * ∑ k, n k * v (.inr k))
        fun i => v (.inr i) +
          (Real.sinh s * v (.inl 0) + (Real.cosh s - 1) * ∑ k, n k * v (.inr k)) * n i := by
  set A := (boostGenerator n).1 with hA
  have hn' : ∀ r : ℝ, ∑ k, n k * (n k * r) = r := fun r => by
    conv_rhs => rw [← one_mul r, ← hn, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : A ^ 3 = A := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    generalize (Pi.single j 1 : Fin 1 ⊕ Fin 3 → ℝ) = w
    rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec]
    funext a
    rcases a with a | i
    · simp only [hA, boostGenerator_mulVec_inl, boostGenerator_mulVec_inr, hn']
    · simp only [hA, boostGenerator_mulVec_inl, boostGenerator_mulVec_inr, hn']
  have h2 : (lorentzExp (s • boostGenerator n)).1.1 =
      1 + Real.sinh s • A + (Real.cosh s - 1) • A ^ 2 :=
    NormedSpace.exp_smul_of_pow_three_eq_self h1 s
  rw [h2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  funext a
  rcases a with a | i
  · rw [Fin.fin_one_eq_zero a]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, boostGenerator_mulVec_inl,
      boostGenerator_mulVec_inr, hn', Sum.elim_inl]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, boostGenerator_mulVec_inl,
      boostGenerator_mulVec_inr, Sum.elim_inr]
    ring

/-- The time component of a boost with the rapidity `s` is `cosh s`. -/
lemma lorentzExp_boostGenerator_inl_inl {n : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (s : ℝ) :
    (lorentzExp (s • boostGenerator n)).1.1 (.inl 0) (.inl 0) = Real.cosh s := by
  have h1 := congrFun (lorentzExp_boostGenerator_mulVec hn s (Pi.single (.inl 0) 1)) (.inl 0)
  simpa using h1

/-- **The rotation about the unit vector `n` by the angle `s`**: `v⁰ ↦ v⁰`,
`v⃗ ↦ cos s v⃗ + sin s (n × v⃗) + (1 - cos s) (n·v⃗) n`. -/
theorem lorentzExp_rotationGenerator_mulVec {n : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (s : ℝ)
    (v : Fin 1 ⊕ Fin 3 → ℝ) : (lorentzExp (s • rotationGenerator n)).1.1 *ᵥ v =
      Sum.elim (fun _ => v (.inl 0)) fun i => Real.cos s * v (.inr i) +
        Real.sin s * (n ⨯₃ fun k => v (.inr k)) i +
          (1 - Real.cos s) * (∑ k, n k * v (.inr k)) * n i := by
  set A := (rotationGenerator n).1 with hA
  -- `n × (n × w) = (n·w) n - w`
  have h0 : ∀ (w : Fin 3 → ℝ) i, (n ⨯₃ (n ⨯₃ w)) i = (∑ k, n k * w k) * n i - w i := fun w i => by
    simp only [Fin.sum_univ_three] at hn ⊢
    fin_cases i <;> simp [cross_apply]
    · linear_combination -(w 0) * hn
    · linear_combination -(w 1) * hn
    · linear_combination -(w 2) * hn
  have h1 : A ^ 3 = -A := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    generalize (Pi.single j 1 : Fin 1 ⊕ Fin 3 → ℝ) = w
    rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec]
    funext a
    rcases a with a | i
    · simp only [hA, rotationGenerator_mulVec_inl, Pi.neg_apply, neg_zero]
    · simp only [hA, rotationGenerator_mulVec_inr, Pi.neg_apply]
      rw [h0]
      have h2 : ∑ k, n k * (n ⨯₃ fun k => w (.inr k)) k = 0 := by
        simp only [Fin.sum_univ_three]
        simp [cross_apply]
        ring
      rw [h2, zero_mul, zero_sub]
  have h2 : (lorentzExp (s • rotationGenerator n)).1.1 =
      1 + Real.sin s • A + (1 - Real.cos s) • A ^ 2 :=
    NormedSpace.exp_smul_of_pow_three_eq_neg h1 s
  rw [h2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  funext a
  rcases a with a | i
  · rw [Fin.fin_one_eq_zero a]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, rotationGenerator_mulVec_inl,
      Sum.elim_inl, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, rotationGenerator_mulVec_inr,
      Sum.elim_inr, h0]
    ring

end Formulas

end Relativity
