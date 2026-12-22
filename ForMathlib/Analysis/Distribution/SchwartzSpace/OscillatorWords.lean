/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm
public import ForMathlib.Analysis.Normed.Module.Seminorm.Words
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The powers of the oscillator and the words in the coordinates and derivatives

On `𝓢(ℝ^ι)` let `H = ½ ∑ᵢ (xᵢ² - ∂ᵢ²)`. The norm `‖Hᵏ f‖` is equivalent to the sum of the norms
`‖xⱼ₁ ⋯ ∂ⱼᵣ f‖` over the words with at most `2k` letters `xᵢ` and `∂ᵢ`. So a bound for the words of
a given length is a bound for a given power of `H`.

In one direction `Hᵏ` is a combination of words with `2k` letters. In the other direction the ladder
relations show `∑_α λ_αᴷ |c_α(xᵢ f)|² ≤ C ∑_α λ_αᴷ⁺¹ |c_α(f)|²` for the Hermite coefficients, and
the same for `∂ᵢ`.

## Main definitions

* `SchwartzMap.l2Seminorm`: the norm of `L²(ℝ^ι)`, as a seminorm on `𝓢(ℝ^ι)`;
* `SchwartzMap.oscillatorLetter`: the letters `xᵢ` and `∂ᵢ`.

## Main results

* `SchwartzMap.oscillatorSeminorm_le_words`, `SchwartzMap.exists_words_le_oscillatorSeminorm`: the
  two inequalities.
-/

open MeasureTheory
open scoped SchwartzMap InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace SchwartzMap

variable (ι : Type*) [Fintype ι]

/-- The norm of `L²(ℝ^ι)`, as a seminorm on `𝓢(ℝ^ι)`. -/
def l2Seminorm : Seminorm ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (normSeminorm ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))).comp
    (toLpCLM ℂ ℂ 2 volume).toLinearMap

variable {ι}

lemma l2Seminorm_apply (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    l2Seminorm ι f = ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ := rfl

variable [DecidableEq ι]

/-- The letters `xᵢ` and `∂ᵢ`. -/
def oscillatorLetter : ι ⊕ ι → Module.End ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  Sum.elim (fun i => (coordMulCLM i).toLinearMap) fun i => (coordDerivCLM i).toLinearMap

/-! ### `Hᵏ` is bounded by the words with `2k` letters -/

lemma words_oscillatorCLM_le (K : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (l2Seminorm ι).words oscillatorLetter K (oscillatorCLM f) ≤
      (l2Seminorm ι).words oscillatorLetter (K + 2) f := by
  set N := fun K => (l2Seminorm ι).words oscillatorLetter K with hN
  have h1 : oscillatorCLM f = (2⁻¹ : ℂ) • ∑ i, (oscillatorLetter (.inl i)
      (oscillatorLetter (.inl i) f) - oscillatorLetter (.inr i) (oscillatorLetter (.inr i) f)) := by
    simp only [oscillatorCLM, _root_.smul_apply, _root_.sum_apply, _root_.sub_apply]
    rfl
  have h2 : N K (∑ i, (oscillatorLetter (.inl i) (oscillatorLetter (.inl i) f) -
      oscillatorLetter (.inr i) (oscillatorLetter (.inr i) f))) ≤
        ∑ j, N K (oscillatorLetter j (oscillatorLetter j f)) := by
    refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => map_sub_le_add _ _ _
  have h3 : ∑ j, N K (oscillatorLetter j (oscillatorLetter j f)) ≤ N (K + 2) f :=
    (Finset.sum_le_sum fun j _ => Seminorm.words_letter_le K j _).trans
      (Seminorm.sum_words_le_succ (K + 1) f)
  rw [h1]
  change N K _ ≤ N (K + 2) f
  rw [map_smul_eq_mul]
  have h4 : ‖(2⁻¹ : ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (apply_nonneg _ _) h4).trans (h2.trans h3)

/-- **`‖Hᵏ f‖` is at most the sum over the words with at most `2k` letters.** -/
theorem oscillatorSeminorm_le_words (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    oscillatorSeminorm ι k f ≤ (l2Seminorm ι).words oscillatorLetter (2 * k) f := by
  have key : ∀ K, (l2Seminorm ι).words oscillatorLetter K ((oscillatorCLM ^ k) f) ≤
      (l2Seminorm ι).words oscillatorLetter (K + 2 * k) f := by
    induction k with
    | zero => exact fun K => le_rfl
    | succ k ih =>
      intro K
      rw [pow_succ', mul_apply_eq_comp]
      refine (words_oscillatorCLM_le K _).trans ((ih (K + 2)).trans (le_of_eq ?_))
      rw [show K + 2 + 2 * k = K + 2 * (k + 1) by ring]
  have h1 := key 0
  rwa [zero_add] at h1

/-! ### The words are bounded by the powers of `H` -/

/-- `∑_α λ_αᴷ |c_α(f)|²`. -/
def eigenvalueSum (K : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) : ℝ≥0∞ :=
  ∑' α, ENNReal.ofReal (oscillatorEigenvalue ι α ^ K) * ‖hermiteCoeff α f‖ₑ ^ 2

omit [DecidableEq ι] in
lemma one_le_two_mul_oscillatorEigenvalue [Nonempty ι] (α : ι → ℕ) :
    1 ≤ 2 * oscillatorEigenvalue ι α := by
  have h1 := card_div_two_le_oscillatorEigenvalue α
  have h2 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  linarith

lemma oscillatorEigenvalue_update (α : ι → ℕ) (i : ι) (k : ℕ) :
    oscillatorEigenvalue ι (Function.update α i k) + α i = oscillatorEigenvalue ι α + k := by
  have h1 : (hermiteWeight (Function.update α i k) + α i : ℝ) = hermiteWeight α + k := by
    exact_mod_cast hermiteWeight_update α i k
  simp only [hermiteWeight, Nat.cast_add, Nat.cast_sum, Nat.cast_one] at h1
  simp only [oscillatorEigenvalue]
  linarith

omit [DecidableEq ι] in
lemma coord_le_oscillatorEigenvalue (α : ι → ℕ) (i : ι) :
    (α i : ℝ) ≤ oscillatorEigenvalue ι α := by
  have h1 := Finset.single_le_sum (f := fun j => (α j : ℝ)) (fun j _ => Nat.cast_nonneg _)
    (Finset.mem_univ i)
  have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / 2 := by positivity
  unfold oscillatorEigenvalue
  exact h1.trans (le_add_of_nonneg_right h2)

/-- The estimate behind both ladder relations: an operator that shifts the coefficients by one. -/
lemma eigenvalueSum_le_of_ladder [Nonempty ι] (K : ℕ) (i : ι) {f g : 𝓢(EuclideanSpace ℝ ι, ℂ)}
    (h : ∀ α, ‖hermiteCoeff α g‖ ≤
      √(((α i : ℝ) + 1) / 2) * ‖hermiteCoeff (Function.update α i (α i + 1)) f‖ +
        √((α i : ℝ) / 2) * ‖hermiteCoeff (Function.update α i (α i - 1)) f‖) :
    eigenvalueSum K g ≤ ENNReal.ofReal (1 + 3 ^ (K + 1)) * eigenvalueSum (K + 1) f := by
  set ν := oscillatorEigenvalue ι
  set F : (ι → ℕ) → ℝ≥0∞ := fun α => ENNReal.ofReal (ν α ^ (K + 1)) * ‖hermiteCoeff α f‖ₑ ^ 2
  have hν : ∀ α, 0 ≤ ν α := oscillatorEigenvalue_nonneg
  have hF : ∀ α c, 0 ≤ c → ENNReal.ofReal (c * (ν α ^ (K + 1) * ‖hermiteCoeff α f‖ ^ 2)) =
      ENNReal.ofReal c * F α := fun α c hc => by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (pow_nonneg (hν α) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 : ∀ α, ENNReal.ofReal (ν α ^ K) * ‖hermiteCoeff α g‖ₑ ^ 2 ≤
      F (Function.update α i (α i + 1)) +
        if α i = 0 then 0 else ENNReal.ofReal (3 ^ (K + 1)) * F (Function.update α i (α i - 1)) :=
    fun α => by
      set x := ‖hermiteCoeff (Function.update α i (α i + 1)) f‖
      set y := ‖hermiteCoeff (Function.update α i (α i - 1)) f‖
      have h2 : ‖hermiteCoeff α g‖ ^ 2 ≤ ((α i : ℝ) + 1) * x ^ 2 + α i * y ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (h α) 2).trans ?_
        have h3 := Real.sq_sqrt (show 0 ≤ ((α i : ℝ) + 1) / 2 by positivity)
        have h4 := Real.sq_sqrt (show 0 ≤ (α i : ℝ) / 2 by positivity)
        have h5 := sq_nonneg (√(((α i : ℝ) + 1) / 2) * x - √((α i : ℝ) / 2) * y)
        calc _ ≤ 2 * (√(((α i : ℝ) + 1) / 2) ^ 2 * x ^ 2 + √((α i : ℝ) / 2) ^ 2 * y ^ 2) := by
              nlinarith
          _ = _ := by rw [h3, h4]; ring
      -- the raised coefficient
      have h3 : ν α ^ K * ((α i : ℝ) + 1) ≤ ν (Function.update α i (α i + 1)) ^ (K + 1) := by
        have h4 := oscillatorEigenvalue_update α i (α i + 1)
        push_cast at h4
        have h5 : ν (Function.update α i (α i + 1)) = ν α + 1 := by simp only [ν]; linarith
        have h6 : (α i : ℝ) ≤ ν α := coord_le_oscillatorEigenvalue α i
        rw [h5, pow_succ]
        have := hν α
        gcongr
        linarith
      have h4 : ν α ^ K * (α i * y ^ 2) ≤ if α i = 0 then 0 else
          3 ^ (K + 1) * (ν (Function.update α i (α i - 1)) ^ (K + 1) * y ^ 2) := by
        split_ifs with h0
        · simp [h0]
        have h4 := oscillatorEigenvalue_update α i (α i - 1)
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0), Nat.cast_one] at h4
        have h5 : ν α = ν (Function.update α i (α i - 1)) + 1 := by simp only [ν]; linarith
        have h6 : (α i : ℝ) ≤ ν α := coord_le_oscillatorEigenvalue α i
        have h7 : ν α ≤ 3 * ν (Function.update α i (α i - 1)) := by
          have h8 : 1 ≤ 2 * ν (Function.update α i (α i - 1)) :=
            one_le_two_mul_oscillatorEigenvalue _
          linarith
        calc ν α ^ K * (α i * y ^ 2) ≤ ν α ^ K * (ν α * y ^ 2) := by
              have := hν α
              gcongr
          _ = ν α ^ (K + 1) * y ^ 2 := by ring
          _ ≤ (3 * ν (Function.update α i (α i - 1))) ^ (K + 1) * y ^ 2 := by
              have := hν α
              gcongr
          _ = _ := by rw [mul_pow, mul_assoc]
      have h5 : ν α ^ K * ‖hermiteCoeff α g‖ ^ 2 ≤
          1 * (ν (Function.update α i (α i + 1)) ^ (K + 1) * x ^ 2) + if α i = 0 then 0 else
            3 ^ (K + 1) * (ν (Function.update α i (α i - 1)) ^ (K + 1) * y ^ 2) :=
        calc _ ≤ ν α ^ K * (((α i : ℝ) + 1) * x ^ 2 + α i * y ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (hν α) _)
          _ = ν α ^ K * ((α i : ℝ) + 1) * x ^ 2 + ν α ^ K * (α i * y ^ 2) := by ring
          _ ≤ _ := by
              rw [one_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) h4
      calc _ = ENNReal.ofReal (ν α ^ K * ‖hermiteCoeff α g‖ ^ 2) := by
            rw [ENNReal.ofReal_mul (pow_nonneg (hν α) _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm]
        _ ≤ _ := ENNReal.ofReal_le_ofReal h5
        _ ≤ _ := ENNReal.ofReal_add_le
        _ = _ := by
            rw [hF _ _ zero_le_one, ENNReal.ofReal_one, one_mul]
            congr 1
            split_ifs
            · exact ENNReal.ofReal_zero
            · exact hF _ _ (by positivity)
  -- the sums over the shifted coefficients
  have h2 : ∑' α, F (Function.update α i (α i + 1)) ≤ ∑' α, F α := by
    refine _root_.tsum_comp_le_tsum_of_injective (f := fun α => Function.update α i (α i + 1))
      (fun α β hαβ => funext fun j => ?_) F
    have h3 := congrFun hαβ j
    by_cases hj : j = i
    · subst hj
      simpa using h3
    · simpa [Function.update_of_ne hj] using h3
  have h3 : ∑' α, (if α i = 0 then 0 else ENNReal.ofReal (3 ^ (K + 1)) *
      F (Function.update α i (α i - 1))) ≤ ENNReal.ofReal (3 ^ (K + 1)) * ∑' α, F α := by
    rw [← ENNReal.tsum_mul_left]
    have h4 : Function.support (fun α : ι → ℕ => if α i = 0 then 0 else
        ENNReal.ofReal (3 ^ (K + 1)) * F (Function.update α i (α i - 1))) ⊆ {α | α i ≠ 0} :=
      fun α hα h0 => hα (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset h4]
    refine le_of_eq_of_le (tsum_congr fun α => ite_eq_right α.2)
      (_root_.tsum_comp_le_tsum_of_injective
        (f := fun α : {α : ι → ℕ | α i ≠ 0} => Function.update α.1 i (α.1 i - 1))
        (fun α β hαβ => Subtype.ext (funext fun j => ?_))
        fun α => ENNReal.ofReal (3 ^ (K + 1)) * F α)
    have h5 := congrFun hαβ j
    by_cases hj : j = i
    · subst hj
      have h6 : α.1 j ≠ 0 := α.2
      have h7 : β.1 j ≠ 0 := β.2
      simp only [Function.update_self] at h5
      omega
    · simpa [Function.update_of_ne hj] using h5
  calc _ ≤ _ := tsum_le_tsum h1
    _ = _ := _root_.tsum_add
    _ ≤ ∑' α, F α + ENNReal.ofReal (3 ^ (K + 1)) * ∑' α, F α := add_le_add h2 h3
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, one_add_mul]
        rfl

/-- `∑_α λ_αᴷ |c_α(X f)|² ≤ C ∑_α λ_αᴷ⁺¹ |c_α(f)|²` for `X = xᵢ` and `X = ∂ᵢ`. -/
lemma eigenvalueSum_letter_le [Nonempty ι] (K : ℕ) (j : ι ⊕ ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    eigenvalueSum K (oscillatorLetter j f) ≤
      ENNReal.ofReal (1 + 3 ^ (K + 1)) * eigenvalueSum (K + 1) f := by
  have hs : ∀ (r : ℝ) (z : ℂ), ‖(√r : ℂ) * z‖ = √r * ‖z‖ := fun r z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  rcases j with i | i
  · refine eigenvalueSum_le_of_ladder K i fun α => ?_
    change ‖hermiteCoeff α (coordMulCLM i f)‖ ≤ _
    rw [hermiteCoeff_coordMulCLM, ← hs, ← hs]
    exact norm_add_le _ _
  · refine eigenvalueSum_le_of_ladder K i fun α => ?_
    change ‖hermiteCoeff α (coordDerivCLM i f)‖ ≤ _
    rw [hermiteCoeff_coordDerivCLM, ← hs, ← hs]
    exact norm_sub_le _ _

omit [DecidableEq ι] in
lemma eigenvalueSum_le_succ [Nonempty ι] (K : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    eigenvalueSum K f ≤ ENNReal.ofReal 2 * eigenvalueSum (K + 1) f := by
  rw [eigenvalueSum, eigenvalueSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 := one_le_two_mul_oscillatorEigenvalue α
  have h2 := pow_nonneg (oscillatorEigenvalue_nonneg (ι := ι) α) K
  rw [pow_succ]
  nlinarith

/-- The words with at most `K` letters are bounded by `∑_α λ_αᴷ |c_α(f)|²`. -/
theorem exists_words_sq_le_eigenvalueSum [Nonempty ι] (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ENNReal.ofReal ((l2Seminorm ι).words oscillatorLetter K f ^ 2) ≤
        ENNReal.ofReal C * eigenvalueSum K f := by
  induction K with
  | zero =>
    refine ⟨1, zero_le_one, fun f => le_of_eq ?_⟩
    rw [Seminorm.words_zero, l2Seminorm_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ← tsum_enorm_hermiteCoeff_sq, eigenvalueSum]
    simp
  | succ K ih =>
    obtain ⟨C, hC, h⟩ := ih
    set M : ℝ := (Fintype.card (ι ⊕ ι) : ℝ)
    refine ⟨2 * (C * 2 + M * (M * (C * (1 + 3 ^ (K + 1))))), by positivity, fun f => ?_⟩
    set N := (l2Seminorm ι).words oscillatorLetter K
    have h1 : (l2Seminorm ι).words oscillatorLetter (K + 1) f ^ 2 ≤
        2 * (N f ^ 2 + M * ∑ j, N (oscillatorLetter j f) ^ 2) := by
      rw [Seminorm.words_succ]
      have h2 : (∑ j, N (oscillatorLetter j f)) ^ 2 ≤ M * ∑ j, N (oscillatorLetter j f) ^ 2 := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun j => N (oscillatorLetter j f))
        rwa [Finset.card_univ] at h3
      nlinarith [sq_nonneg (N f - ∑ j, N (oscillatorLetter j f))]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ M),
      ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    have h2 : ENNReal.ofReal (N f ^ 2) ≤ ENNReal.ofReal (C * 2) * eigenvalueSum (K + 1) f := by
      rw [ENNReal.ofReal_mul hC, mul_assoc]
      exact (h f).trans (mul_le_mul_right (eigenvalueSum_le_succ K f) _)
    have h3 : ∑ j, ENNReal.ofReal (N (oscillatorLetter j f) ^ 2) ≤
        ENNReal.ofReal (M * (C * (1 + 3 ^ (K + 1)))) * eigenvalueSum (K + 1) f := by
      refine (Finset.sum_le_sum fun j _ => (h _).trans
        (mul_le_mul_right (eigenvalueSum_letter_le K j f) _)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC, ENNReal.ofReal_natCast]
      ring
    calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (C * 2) * eigenvalueSum (K + 1) f +
          ENNReal.ofReal M * (ENNReal.ofReal (M * (C * (1 + 3 ^ (K + 1)))) *
            eigenvalueSum (K + 1) f)) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (q := M * (C * (1 + 3 ^ (K + 1)))) (by positivity : 0 ≤ M)]
          ring

/-- **The words with at most `2k` letters `xᵢ`, `∂ᵢ` are bounded by `‖Hᵏ f‖`.** -/
theorem exists_words_le_oscillatorSeminorm (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
      (l2Seminorm ι).words oscillatorLetter (2 * k) f ≤ C * oscillatorSeminorm ι k f := by
  obtain ⟨C, hC, h⟩ := exists_words_sq_le_eigenvalueSum (ι := ι) (2 * k)
  refine ⟨√C, Real.sqrt_nonneg _, fun f => ?_⟩
  have h1 := h f
  rw [eigenvalueSum, tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : 0 ≤ oscillatorSeminorm ι k f := apply_nonneg _ _
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt hC]

end SchwartzMap
