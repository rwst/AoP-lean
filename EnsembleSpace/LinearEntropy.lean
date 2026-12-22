/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.EntropyUniqueness
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two orthogonal ensembles do not fix the entropy

The uniqueness of the entropy (`EnsembleSpace.IsEntropy.exists_eq_mul_binEntropy`) needs three
pairwise orthogonal ensembles. This file shows that two are not enough.

The space is the ball of radius `1/2` of a real inner product space, with the usual mixing and the
entropy `S(x) = -‖x‖²`. The entropy of a mixture increases by `p p̄ ‖a - b‖²`, and `‖a - b‖ ≤ 1`.
So `S` is continuous and satisfies the whole axiom of entropy with `I(p, p̄) = p p̄` in place of
Shannon's entropy. Two ensembles are orthogonal if and only if they are antipodal points of the
sphere, so there are orthogonal pairs, but no three pairwise orthogonal ensembles.

In dimension one this is the space of a classical system with two states, and in dimension three
it is the Bloch ball of a qubit, with `x` half the Bloch vector. In both cases `S` is, up to a
positive factor and a constant, the linear entropy `1 - ∑ᵢ pᵢ²` or `1 - tr ρ²`.

## Main definitions

* `EnsembleSpace.LinearEntropy.Ball E`: the ball of radius `1/2`;
* `EnsembleSpace.LinearEntropy.linearEntropy`: the entropy `-‖x‖²`.

## Main results

* `EnsembleSpace.LinearEntropy.isEntropy`: the axiom of entropy with `I(p, p̄) = p p̄`;
* `EnsembleSpace.LinearEntropy.continuous_mix_ball`, `continuous_linearEntropy`: the topological
  part of the axioms;
* `EnsembleSpace.LinearEntropy.isOrthogonalWith_iff`: orthogonal ensembles are antipodal;
* `EnsembleSpace.LinearEntropy.not_eq_mul_binEntropy`: `p p̄` is not a multiple of the binary
  entropy.
-/

@[expose] public noncomputable section

open Convexity Metric Real unitInterval

namespace EnsembleSpace.LinearEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The ball of radius `1/2`. -/
abbrev Ball : Type _ := closedBall (0 : E) 2⁻¹

lemma isConvexSet_closedBall :
    letI := ConvexSpace.ofModule (R := ℝ) (M := E)
    IsConvexSet ℝ (closedBall (0 : E) 2⁻¹) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := E)
  refine .of_convexCombPair_mem fun p q hp hq hpq f hf g hg ↦ ?_
  rw [convexCombPair_eq_sum]
  exact convex_closedBall (0 : E) 2⁻¹ hf hg hp hq hpq

instance : ConvexSpace ℝ (Ball E) :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := E)
  ConvexSpace.subtype _ isConvexSet_closedBall

/-- Mixing is the mixing of vectors. -/
lemma coe_mix (p : I) (a b : Ball E) :
    ((mix p a b : Ball E) : E) = (p : ℝ) • (a : E) + (σ p : ℝ) • (b : E) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := E)
  rw [mix]
  erw [subtypeVal_convexCombPair _ isConvexSet_closedBall]
  rw [convexCombPair_eq_sum]

/-- Mixing is continuous. -/
theorem continuous_mix_ball : Continuous fun q : I × Ball E × Ball E ↦ mix q.1 q.2.1 q.2.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_mix]
  fun_prop

/-- The entropy `S(x) = -‖x‖²`. -/
def linearEntropy (a : Ball E) : ℝ := -‖(a : E)‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem continuous_linearEntropy : Continuous (linearEntropy (E := E)) := by
  unfold linearEntropy
  fun_prop

omit [InnerProductSpace ℝ E] in
lemma norm_le (a : Ball E) : ‖(a : E)‖ ≤ 2⁻¹ := mem_closedBall_zero_iff.1 a.2

/-- The increase of the entropy in a mixture is `p p̄ ‖a - b‖²`. -/
theorem linearEntropy_mix (p : I) (a b : Ball E) :
    linearEntropy (mix p a b) =
      p * linearEntropy a + σ p * linearEntropy b + p * σ p * ‖(a : E) - b‖ ^ 2 := by
  simp only [linearEntropy, coe_mix, norm_add_sq_real, norm_sub_sq_real, norm_smul, inner_smul_left,
    inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, coe_symm_eq, RCLike.conj_to_real]
  ring

lemma parallelogram (a b : Ball E) :
    ‖(a : E) + b‖ ^ 2 + ‖(a : E) - b‖ ^ 2 = 2 * ‖(a : E)‖ ^ 2 + 2 * ‖(b : E)‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

omit [InnerProductSpace ℝ E] in
lemma sq_norm_le (a : Ball E) : ‖(a : E)‖ ^ 2 ≤ 1 / 4 := by
  nlinarith [norm_le a, norm_nonneg (a : E)]

lemma sq_norm_sub_le (a b : Ball E) : ‖(a : E) - b‖ ^ 2 ≤ 1 := by
  linarith [parallelogram a b, sq_norm_le a, sq_norm_le b, sq_nonneg ‖(a : E) + b‖]

lemma mul_symm_pos {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) : 0 < (p : ℝ) * σ p :=
  mul_pos hp₀ (by rw [coe_symm_eq]; linarith)

lemma eq_add_iff {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (a b : Ball E) :
    linearEntropy (mix p a b) = p * σ p + p * linearEntropy a + σ p * linearEntropy b ↔
      ‖(a : E) - b‖ ^ 2 = 1 := by
  rw [linearEntropy_mix, ← mul_eq_left₀ (mul_symm_pos hp₀ hp₁).ne']
  constructor <;> intro h <;> linarith

lemma isOrthogonalWith_iff_sq (a b : Ball E) :
    IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a b ↔ ‖(a : E) - b‖ ^ 2 = 1 := by
  refine ⟨fun h ↦ (eq_add_iff (p := half) (by norm_num) (by norm_num) a b).1 (h half), fun h p ↦ ?_⟩
  rw [linearEntropy_mix, h]
  ring

/-- Two ensembles are orthogonal if and only if they are antipodal points of the sphere. -/
theorem isOrthogonalWith_iff (a b : Ball E) :
    IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a b ↔ ‖(a : E)‖ = 2⁻¹ ∧ (b : E) = -a := by
  rw [isOrthogonalWith_iff_sq]
  constructor
  · intro h
    have h1 := parallelogram a b
    have h2 : ‖(a : E) + b‖ ^ 2 = 0 := by
      linarith [sq_norm_le a, sq_norm_le b, sq_nonneg ‖(a : E) + b‖]
    refine ⟨?_, eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))⟩
    have h3 : ‖(a : E)‖ ^ 2 = 2⁻¹ ^ 2 := by linarith [sq_norm_le a, sq_norm_le b]
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h3
  · rintro ⟨h1, h2⟩
    rw [h2, sub_neg_eq_add, ← two_smul ℝ, norm_smul, h1]
    norm_num

/-- **The axiom of entropy holds with `I(p, p̄) = p p̄`** for the entropy `-‖x‖²` on the ball. -/
theorem isEntropy : IsEntropy (fun p ↦ p * σ p) (linearEntropy (E := E)) where
  mix_ge p a b := by
    rw [linearEntropy_mix]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg p.2.1 (σ p).2.1) (sq_nonneg _))
  eq_of_mix_eq p a b h := by
    rw [linearEntropy_mix, add_eq_left, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at h
    rcases h with (h | h) | h
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (Subtype.ext (by rw [coe_symm_eq, sub_eq_zero] at h; exact h.symm)))
    · exact .inl (Subtype.ext h)
  mix_le p a b := by
    rw [linearEntropy_mix]
    linarith [mul_le_of_le_one_right (mul_nonneg p.2.1 (σ p).2.1) (sq_norm_sub_le a b)]
  isOrthogonalWith_of_eq p a b hp₀ hp₁ h :=
    (isOrthogonalWith_iff_sq a b).2 ((eq_add_iff hp₀ hp₁ a b).1 h)
  isOrthogonalWith_mix_iff p a b c hp₀ hp₁ := by
    constructor
    · rintro ⟨hb, hc⟩
      have : b = c := Subtype.ext
        (((isOrthogonalWith_iff a b).1 hb).2.trans ((isOrthogonalWith_iff a c).1 hc).2.symm)
      rwa [← this, mix_self]
    · -- `‖a - (p b + p̄ c)‖² ≤ p ‖a - b‖² + p̄ ‖a - c‖²`
      intro h
      rw [isOrthogonalWith_iff_sq] at h
      have e : ‖(a : E) - (mix p b c : Ball E)‖ ^ 2 = p * ‖(a : E) - b‖ ^ 2 +
          σ p * ‖(a : E) - c‖ ^ 2 - p * σ p * ‖(b : E) - c‖ ^ 2 := by
        have : (a : E) - (mix p b c : Ball E) = (p : ℝ) • ((a : E) - b) + (σ p : ℝ) • (a - c) := by
          rw [coe_mix, coe_symm_eq]
          module
        have e' : (b : E) - c = (a - c) - (a - b) := by abel
        rw [this, e', norm_add_sq_real, norm_sub_sq_real ((a : E) - c), norm_smul, norm_smul,
          inner_smul_left, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, coe_symm_eq, RCLike.conj_to_real, real_inner_comm ((a : E) - c)]
        ring
      have h1 := sq_norm_sub_le a b
      have h2 := sq_norm_sub_le a c
      have h3 : 0 ≤ (p : ℝ) * σ p * ‖(b : E) - c‖ ^ 2 :=
        mul_nonneg (mul_symm_pos hp₀ hp₁).le (sq_nonneg _)
      rw [coe_symm_eq] at e h3
      rw [isOrthogonalWith_iff_sq, isOrthogonalWith_iff_sq]
      constructor <;> nlinarith

/-- In a nontrivial space there is a pair of distinct orthogonal ensembles. -/
theorem exists_isOrthogonalWith [Nontrivial E] :
    ∃ a b : Ball E, a ≠ b ∧ IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a b := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (c := 2⁻¹) (by norm_num)
  let a : Ball E := ⟨v, by simp [hv]⟩
  let b : Ball E := ⟨-v, by simp [hv]⟩
  have hab : IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a b :=
    (isOrthogonalWith_iff a b).2 ⟨hv, rfl⟩
  refine ⟨a, b, fun h ↦ ?_, hab⟩
  have := (isOrthogonalWith_iff_sq a b).1 hab
  simp [h] at this

/-- `p p̄` is not a multiple of the binary entropy. -/
theorem not_eq_mul_binEntropy : ¬ ∃ κ : ℝ, ∀ p : I, (p : ℝ) * σ p = κ * binEntropy p := by
  rintro ⟨κ, hκ⟩
  have h1 := hκ half
  have h2 := hκ ⟨1 / 4, by norm_num, by norm_num⟩
  have e : log (3 / 4) = log 3 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have e' : log (1 / 4) = -(2 * log 2) := by
    rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [coe_half, coe_symm_half, binEntropy_two_inv] at h1
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, coe_symm_eq] at h2
  norm_num at h1 h2
  norm_num [e, e'] at h2
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at h1
  -- `5 log 2 = 3 log 3`, but `2 ^ 5 ≠ 3 ^ 3`
  have h3 : 5 * log 2 = 3 * log 3 := mul_left_cancel₀ hκ0 (by linarith)
  have h4 : log ((2 : ℝ) ^ 5) = log ((3 : ℝ) ^ 3) := by
    rw [log_pow, log_pow]; exact_mod_cast h3
  have h5 := log_injOn_pos (by norm_num : (0 : ℝ) < 2 ^ 5) (by norm_num : (0 : ℝ) < 3 ^ 3) h4
  norm_num at h5

/-- There are no three pairwise orthogonal ensembles in the ball. -/
theorem not_three_orthogonal (a b c : Ball E) :
    ¬ (IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a b ∧
      IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy a c ∧
      IsOrthogonalWith (fun p ↦ p * σ p) linearEntropy b c) := by
  rintro ⟨hab, hac, hbc⟩
  have h := (isOrthogonalWith_iff_sq b c).1 hbc
  rw [((isOrthogonalWith_iff a b).1 hab).2, ((isOrthogonalWith_iff a c).1 hac).2] at h
  simp at h

end EnsembleSpace.LinearEntropy
