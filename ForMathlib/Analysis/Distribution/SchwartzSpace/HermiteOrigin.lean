/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteEquiv
public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# The powers of the oscillator control the value at the origin

Let `H = ½ ∑ᵢ (xᵢ² - ∂ᵢ²)` be the harmonic oscillator on `𝓢(ℝ^ι)`, `d = card ι`, with eigenvalues
`λ_α = |α| + d/2`. Then `∑_α λ_α^{-p} < ∞` for every `p > d`. The Hermite functions satisfy
`|ψₙ(0)| ≤ 1`, so the expansion `f(0) = ∑_α c_α(f) h_α(0)` and the Cauchy–Schwarz inequality give
`|f(0)| ≤ G ‖H^k f‖_{L²}` for `2 k > d`.

## Main results

* `SchwartzMap.summable_inv_oscillatorEigenvalue_pow`: `∑_α λ_α^{-p} < ∞` for `p > d`;
* `SchwartzMap.apply_eq_tsum_hermiteCoeff`: `f(x) = ∑_α c_α(f) h_α(x)`;
* `SchwartzMap.exists_norm_apply_zero_le`: `|f(0)| ≤ G ‖H^k f‖` for `2 k > d`.
-/

open MeasureTheory TauCeti
open scoped ENNReal SchwartzMap

@[expose] public noncomputable section

/-- `ψ_{n+1}(0)² ≤ ψ_{n-1}(0)²`, so the values of the Hermite functions at `0` are bounded. -/
lemma TauCeti.abs_hermiteFunction_apply_zero_le : ∀ n : ℕ, |hermiteFunction n 0| ≤ 1
  | 0 => by
    have h : 1 ≤ √√Real.pi := by
      rw [Real.one_le_sqrt, Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    rw [hermiteFunction_zero, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    simpa using h
  | 1 => by simp [hermiteFunction_one]
  | n + 2 => by
    have h := mul_hermiteFunction (n + 1) 0
    have ih := abs_hermiteFunction_apply_zero_le n
    rw [zero_mul, Nat.add_sub_cancel] at h
    push_cast at h
    set a := √(((n : ℝ) + 1 + 1) / 2)
    set b := √(((n : ℝ) + 1) / 2)
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have h1 : a * |hermiteFunction (n + 1 + 1) 0| = b * |hermiteFunction n 0| := by
      calc a * |hermiteFunction (n + 1 + 1) 0| = |a * hermiteFunction (n + 1 + 1) 0| := by
            rw [abs_mul, abs_of_pos ha]
        _ = b * |hermiteFunction n 0| := by
            rw [eq_neg_of_add_eq_zero_left h.symm, abs_neg, abs_mul, abs_of_nonneg hb]
    refine le_of_mul_le_mul_left ?_ ha
    rw [h1, mul_one]
    exact (mul_le_of_le_one_right hb ih).trans hab

namespace SchwartzMap

variable {ι : Type*} [Fintype ι]

/-- `|h_α(0)| ≤ 1`. -/
lemma norm_hermitePiFun_zero_le (α : ι → ℕ) : ‖hermitePiFun α 0‖ ≤ 1 := by
  rw [hermitePiFun, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_hermiteFunction_apply_zero_le _

/-- **The count of the eigenvalues of the oscillator**: `∑_α λ_α^{-p} < ∞` for `p > d`. -/
theorem summable_inv_oscillatorEigenvalue_pow [Nonempty ι] {p : ℕ} (hp : Fintype.card ι < p) :
    Summable fun α : ι → ℕ => (oscillatorEigenvalue ι α ^ p)⁻¹ := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set q : ℝ := p / Fintype.card ι with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hd]; exact_mod_cast hp
  set g : ℕ → ℝ := fun k => (((k : ℝ) + 1 / 2) ^ q)⁻¹
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hg : Summable g := by
    have h1 : Summable fun k : ℕ => 2 ^ q * (((k : ℝ) + 1) ^ q)⁻¹ := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq1)
      simpa using this
    refine h1.of_nonneg_of_le hg0 fun k => ?_
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
      one_le_div (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h0 : ∀ α : ι → ℕ, 0 < oscillatorEigenvalue ι α := oscillatorEigenvalue_pos
  -- `λ^{-p} ≤ ∏ᵢ (αᵢ + 1/2)^{-p/d}`
  have hle : ∀ α : ι → ℕ, (oscillatorEigenvalue ι α ^ p)⁻¹ ≤ ∏ i, g (α i) := fun α => by
    rw [Finset.prod_inv_distrib]
    refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
    have h1 : ∏ i, ((α i : ℝ) + 1 / 2) ^ q ≤ ∏ _i : ι, oscillatorEigenvalue ι α ^ q := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have h2 : (α i : ℝ) ≤ ∑ j, (α j : ℝ) :=
        Finset.single_le_sum (f := fun j => (α j : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_univ i)
      have h3 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      unfold oscillatorEigenvalue
      linarith
    refine h1.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul (h0 α).le, hq,
      div_mul_cancel₀ _ hd.ne', Real.rpow_natCast]
  have hfin : ∑' α : ι → ℕ, ∏ i, ENNReal.ofReal (g (α i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_pi_prod_le fun k => ENNReal.ofReal (g k))
    refine ENNReal.prod_ne_top fun _ _ => ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
    exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal hfin).of_nonneg_of_le
    (fun α => by have := h0 α; positivity) fun α => ?_
  rw [ENNReal.toReal_prod]
  simpa [hg0] using hle α

/-- The expansion in Hermite functions converges at every point: `f(x) = ∑_α c_α(f) h_α(x)`. -/
theorem apply_eq_tsum_hermiteCoeff [Nonempty ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) : f x = ∑' α, hermiteCoeff α f * hermitePiFun α x := by
  classical
  have hc : ∀ K, coeffNorm K (fun α => hermiteCoeff α f) ≠ ⊤ := fun K => by
    rw [← hermiteNorm_eq_coeffNorm]
    exact hermiteNorm_ne_top K f
  rw [← hermiteSeries_apply _ hc]
  congr 1
  exact eq_of_hermiteCoeff_eq fun α => (hermiteCoeff_hermiteSeries _ hc α).symm

/-- **The value at the origin is controlled by a power of the oscillator**: for `2 k > d` there is
a `G` with `|f(0)| ≤ G ‖H^k f‖_{L²}` for all Schwartz functions `f`. -/
theorem exists_norm_apply_zero_le [Nonempty ι] [DecidableEq ι] {k : ℕ}
    (hk : Fintype.card ι < 2 * k) :
    ∃ G : ℝ, ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), ‖f 0‖ ≤ G * oscillatorSeminorm ι k f := by
  have hs := summable_inv_oscillatorEigenvalue_pow hk
  refine ⟨√(∑' α : ι → ℕ, (oscillatorEigenvalue ι α ^ (2 * k))⁻¹), fun f => ?_⟩
  set a : (ι → ℕ) → ℝ := fun α => (oscillatorEigenvalue ι α ^ k)⁻¹
  set b : (ι → ℕ) → ℝ := fun α => oscillatorEigenvalue ι α ^ k * ‖hermiteCoeff α f‖
  have h0 : ∀ α : ι → ℕ, 0 < oscillatorEigenvalue ι α := oscillatorEigenvalue_pos
  have ha0 : ∀ α, 0 ≤ a α := fun α => by have := h0 α; positivity
  have hb0 : ∀ α, 0 ≤ b α := fun α => by have := h0 α; positivity
  have ha2 : ∀ α, a α ^ 2 = (oscillatorEigenvalue ι α ^ (2 * k))⁻¹ := fun α => by
    rw [inv_pow, ← pow_mul, mul_comm]
  have hpars := tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq k f
  have hb2 : ∀ α, ENNReal.ofReal (oscillatorEigenvalue ι α ^ (2 * k)) * ‖hermiteCoeff α f‖ₑ ^ 2 =
      ENNReal.ofReal (b α ^ 2) := fun α => by
    have := (h0 α).le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      mul_pow, ← pow_mul, mul_comm k 2]
  simp_rw [hb2] at hpars
  have hbs : Summable fun α => b α ^ 2 := by
    have h1 : ∑' α, ENNReal.ofReal (b α ^ 2) ≠ ⊤ := hpars ▸ ENNReal.ofReal_ne_top
    refine (ENNReal.summable_toReal h1).congr fun α => ?_
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  have hbt : ∑' α, b α ^ 2 = oscillatorSeminorm ι k f ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun α => sq_nonneg _) hbs] at hpars
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun α => sq_nonneg _) (sq_nonneg _)).1 hpars
  obtain ⟨hab, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (Real.HolderConjugate.two_two) ha0 hb0 (by simpa [ha2] using hs) (by simpa using hbs)
  have h1 : ∀ α, ‖hermiteCoeff α f * hermitePiFun α 0‖ ≤ a α * b α := fun α => by
    have h2 : a α * b α = ‖hermiteCoeff α f‖ := by
      have := (h0 α).ne'
      simp only [a, b]
      field_simp
    rw [norm_mul, h2]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_hermitePiFun_zero_le α)
  rw [apply_eq_tsum_hermiteCoeff]
  refine (tsum_of_norm_bounded hab.hasSum h1).trans (hle.trans_eq ?_)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ha2, hbt]
  rw [Real.sqrt_sq (apply_nonneg _ _)]

end SchwartzMap
