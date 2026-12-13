/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.VonNeumannRelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The entropy of a mixture of density operators

## i. Overview

For density operators `ρ`, `σ` on a Hilbert space of any dimension and `τ = p ρ + (1 - p) σ`,
the von Neumann entropy in `[0, ∞]` satisfies
`p S(ρ) + (1 - p) S(σ) ≤ S(τ) ≤ p S(ρ) + (1 - p) S(σ) + h(p)`
with the binary entropy `h(p) = -p log p - (1 - p) log (1 - p)`. For `0 < p < 1` and finite
entropy, the lower bound is attained only for `ρ = σ` and the upper bound only for `ρ σ = 0`.

* **The lower bound.** The cross term `-tr (ρ log τ)` is affine in `ρ`, and it is `S(τ)` for
  `ρ = τ`. So `S(τ) = p (D(ρ‖τ) + S(ρ)) + (1 - p) (D(σ‖τ) + S(σ))`, and Klein's inequality with
  its equality case gives the claim.
* **The upper bound.** Expand `ρ` and `σ` in eigenvectors, so that `τ = ∑ₖ wₖ |vₖ⟩⟨vₖ|` for unit
  vectors `vₖ` that need not be orthogonal. Then `S(τ) ≤ ∑ₖ η(wₖ)`, `η(x) = -x log x`: in an
  eigenbasis `(fⱼ, tⱼ)` of `τ` put `dⱼₖ = wₖ |⟨vₖ, fⱼ⟩|² / tⱼ`. The rows of `d` sum to one, its
  columns to at most one, and `∑ⱼ dⱼₖ tⱼ = wₖ`. Summing the scalar identity
  `-t log w + w = k(t, w) + η(t) + t` with the weights `dⱼₖ` gives
  `∑ₖ η(wₖ) + ∑ⱼₖ dⱼₖ wₖ = ∑ⱼₖ dⱼₖ k(tⱼ, wₖ) + S(τ) + 1`, where `k ≥ 0` is the Klein term and the
  second sum is at most one. No operator monotonicity of the logarithm is needed.

## ii. Key results

- `QuantumMechanics.vonNeumannEntropy_smul_add_smul`: `S(τ)` through relative entropies.
- `QuantumMechanics.le_vonNeumannEntropy_smul_add_smul`: concavity.
- `QuantumMechanics.vonNeumannEntropy_smul_add_smul_eq_iff`: equality iff `ρ = σ`.
- `QuantumMechanics.IsDensityOperator.mul_vonNeumannEntropy_le`: `p S(ρ) ≤ S(σ)` if `p ρ ≤ σ`.
- `QuantumMechanics.IsPureDecomposition.vonNeumannEntropy_le`: `S(∑ₖ wₖ |vₖ⟩⟨vₖ|) ≤ ∑ₖ η(wₖ)`.
- `QuantumMechanics.vonNeumannEntropy_smul_add_smul_le`: the upper bound.
- `QuantumMechanics.vonNeumannEntropy_smul_add_smul_eq_add_binEntropy_iff`: equality iff `ρ σ = 0`.
- `QuantumMechanics.mul_smul_add_smul_eq_zero_iff`: `ρ (p σ + (1 - p) τ) = 0` iff `ρ σ = 0` and
  `ρ τ = 0`.
- `QuantumMechanics.vonNeumannEntropy_smul_add_smul_ne_top_iff`: the mixture has finite entropy
  iff both components have.
- `QuantumMechanics.relativeEntropy_mixture_le`: `p D(ρ‖τ) + (1 - p) D(σ‖τ) ≤ h(p)`.

## iii. Table of contents

- A. Concavity
- B. Decompositions into pure states
- C. The upper bound
- D. Finite entropy

## iv. References

- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), §11.3.5–11.3.6.
- A. Wehrl, *General properties of entropy*, Rev. Mod. Phys. **50** (1978), 221–260, §II.B.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal ComplexOrder
open Real ContinuousLinearMap
open ContinuousLinearMap (re_inner_apply_nonneg)

namespace QuantumMechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ σ τ : E →L[ℂ] E} {p : ℝ}

/-! ## A. Concavity -/

omit [CompleteSpace E] in
lemma re_inner_smul_add_smul (ρ σ : E →L[ℂ] E) (a b : ℝ) (x : E) :
    (⟪x, ((a : ℂ) • ρ + (b : ℂ) • σ) x⟫_ℂ).re = a * (⟪x, ρ x⟫_ℂ).re + b * (⟪x, σ x⟫_ℂ).re := by
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul]

/-- `⟨x, (a ρ + b σ) x⟩ = a ⟨x, ρ x⟩ + b ⟨x, σ x⟩` in `[0, ∞]`. -/
lemma ofReal_re_inner_smul_add_smul (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (x : E) :
    ENNReal.ofReal (⟪x, ((a : ℂ) • ρ + (b : ℂ) • σ) x⟫_ℂ).re =
      ENNReal.ofReal a * ENNReal.ofReal (⟪x, ρ x⟫_ℂ).re +
        ENNReal.ofReal b * ENNReal.ofReal (⟪x, σ x⟫_ℂ).re := by
  rw [re_inner_smul_add_smul, ENNReal.ofReal_add (mul_nonneg ha (re_inner_apply_nonneg hρ x))
    (mul_nonneg hb (re_inner_apply_nonneg hσ x)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

/-- The cross term `-tr (ρ log τ)` is affine in `ρ`. -/
theorem crossEntropy_smul_add_smul (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hτ : IsDensityOperator τ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    crossEntropy ((a : ℂ) • ρ + (b : ℂ) • σ) τ =
      ENNReal.ofReal a * crossEntropy ρ τ + ENNReal.ofReal b * crossEntropy σ τ := by
  have h0 : 0 ≤ (a : ℂ) • ρ + (b : ℂ) • σ :=
    add_nonneg (smul_nonneg (by exact_mod_cast ha) hρ) (smul_nonneg (by exact_mod_cast hb) hσ)
  rw [hτ.isEigenbasis.crossEntropy_eq hτ h0, hτ.isEigenbasis.crossEntropy_eq hτ hρ,
    hτ.isEigenbasis.crossEntropy_eq hτ hσ, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  congr 1
  ext j
  rw [ofReal_re_inner_smul_add_smul hρ hσ ha hb]
  ring

/-- For `τ = p ρ + (1 - p) σ`, `S(τ) = p (D(ρ‖τ) + S(ρ)) + (1 - p) (D(σ‖τ) + S(σ))`. -/
theorem vonNeumannEntropy_smul_add_smul (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (hτ : τ = (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) :
    vonNeumannEntropy τ =
      ENNReal.ofReal p * (relativeEntropy ρ τ + vonNeumannEntropy ρ) +
        ENNReal.ofReal (1 - p) * (relativeEntropy σ τ + vonNeumannEntropy σ) := by
  have hd : IsDensityOperator τ := hτ ▸ hρ.smul_add_smul hσ h0 h1
  rw [relativeEntropy_add_vonNeumannEntropy hρ hd, relativeEntropy_add_vonNeumannEntropy hσ hd,
    ← crossEntropy_smul_add_smul hρ.nonneg hσ.nonneg hd h0 (sub_nonneg.mpr h1), ← hτ,
    crossEntropy_self hd]

/-- **Concavity of the entropy**: `p S(ρ) + (1 - p) S(σ) ≤ S(p ρ + (1 - p) σ)`. -/
theorem le_vonNeumannEntropy_smul_add_smul (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ ≤
      vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) := by
  rw [vonNeumannEntropy_smul_add_smul hρ hσ h0 h1 rfl]
  gcongr <;> exact le_add_self

/-- **The entropy of a part**: if `p ρ ≤ σ` for density operators `ρ`, `σ` and `p < 1`, then
`p S(ρ) ≤ S(σ)`. Here `σ = p ρ + (1 - p) τ` with a density operator `τ`. -/
theorem IsDensityOperator.mul_vonNeumannEntropy_le (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (h0 : 0 ≤ p) (h1 : p < 1)
    (h : ∀ x, p * (⟪x, ρ x⟫_ℂ).re ≤ (⟪x, σ x⟫_ℂ).re) :
    ENNReal.ofReal p * vonNeumannEntropy ρ ≤ vonNeumannEntropy σ := by
  set D := σ - (p : ℂ) • ρ with hD
  have hσD : σ = (p : ℂ) • ρ + D := by rw [hD, add_sub_cancel]
  have hpρ : 0 ≤ (p : ℂ) • ρ := smul_nonneg (by exact_mod_cast h0) hρ.nonneg
  have hD0 : 0 ≤ D := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ContinuousLinearMap.isPositive_def'.2
      ⟨hσ.isSelfAdjoint.sub (IsSelfAdjoint.of_nonneg hpρ), fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, hD, sub_apply, smul_apply,
      inner_sub_right, inner_smul_right, RCLike.conj_re]
    change 0 ≤ (_ - _ : ℂ).re
    rw [Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg]
    exact h x
  have hq : 0 < 1 - p := by linarith
  have hDt : posTrace D = ENNReal.ofReal (1 - p) := by
    have h2 := hσ.posTrace_eq_one
    rw [hσD, posTrace_add hpρ hD0, posTrace_smul h0, hρ.posTrace_eq_one, mul_one] at h2
    rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ← h2, ENNReal.add_sub_cancel_left
      ENNReal.ofReal_ne_top]
  set τ := (((1 - p)⁻¹ : ℝ) : ℂ) • D with hτ
  have hτd : IsDensityOperator τ := isDensityOperator_iff.2
    ⟨smul_nonneg (by exact_mod_cast (inv_pos.2 hq).le) hD0, by
      rw [hτ, posTrace_smul (inv_pos.2 hq).le, hDt, ← ENNReal.ofReal_mul (inv_pos.2 hq).le,
        inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one]⟩
  have hσ' : σ = (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • τ := by
    rw [hτ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne', Complex.ofReal_one, one_smul]
    exact hσD
  rw [hσ']
  exact le_self_add.trans (le_vonNeumannEntropy_smul_add_smul hρ hτd h0 h1.le)

/-- **Strict concavity**: for `0 < p < 1` and finite entropy, `S(p ρ + (1 - p) σ)` equals
`p S(ρ) + (1 - p) S(σ)` only for `ρ = σ`. -/
theorem vonNeumannEntropy_smul_add_smul_eq_iff (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (h0 : 0 < p) (h1 : p < 1)
    (hS : vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) ≠ ⊤) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) =
      ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ ↔
      ρ = σ := by
  set τ := (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ with hτ
  have hd : IsDensityOperator τ := hρ.smul_add_smul hσ h0.le h1.le
  constructor
  · intro h
    have hid := vonNeumannEntropy_smul_add_smul hρ hσ h0.le h1.le hτ
    have hfin := h ▸ hS
    rw [h, mul_add, mul_add, add_add_add_comm] at hid
    have hz := (ENNReal.add_left_inj hfin).mp (hid.symm.trans (zero_add _).symm)
    have hz1 := (add_eq_zero.mp hz).1
    have hz2 := (add_eq_zero.mp hz).2
    rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr h0).ne',
      relativeEntropy_eq_zero_iff hρ hd] at hz1
    rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne',
      relativeEntropy_eq_zero_iff hσ hd] at hz2
    exact hz1.trans hz2.symm
  · rintro rfl
    have : τ = ρ := by
      rw [hτ, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    rw [this, ← add_mul, ← ENNReal.ofReal_add h0.le (sub_pos.mpr h1).le, add_sub_cancel,
      ENNReal.ofReal_one, one_mul]

/-! ## B. Decompositions into pure states -/

/-- `τ = ∑ₖ wₖ |vₖ⟩⟨vₖ|` for unit vectors `vₖ`, not necessarily orthogonal, and weights `wₖ ≥ 0`,
stated for the quadratic forms in `[0, ∞]`. -/
structure IsPureDecomposition (τ : E →L[ℂ] E) {ι : Type*} (v : ι → E) (w : ι → ℝ) : Prop where
  norm_eq_one : ∀ k, ‖v k‖ = 1
  nonneg : ∀ k, 0 ≤ w k
  ofReal_inner_apply : ∀ x, ENNReal.ofReal (⟪x, τ x⟫_ℂ).re =
    ∑' k, ENNReal.ofReal (w k) * ENNReal.ofReal (‖⟪v k, x⟫_ℂ‖ ^ 2)

/-- An eigenbasis is a decomposition into pure states. -/
lemma IsEigenbasis.isPureDecomposition {ι : Type*} {e : HilbertBasis ι ℂ E} {ev : ι → ℝ}
    (he : IsEigenbasis ρ e ev) (hρ : IsDensityOperator ρ) : IsPureDecomposition ρ e ev :=
  ⟨e.orthonormal.1, fun k => (he.eigenvalue_mem_Icc hρ k).1, he.ofReal_re_inner_apply hρ⟩

lemma ofReal_mul_negLogENNReal {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal b * negLogENNReal b = ENNReal.ofReal (negMulLog b) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  · rw [negLogENNReal, ite_eq_right hb'.ne', ← ENNReal.ofReal_mul hb, negMulLog]
    congr 1
    ring

namespace IsPureDecomposition

variable {ι κ : Type*} {v : ι → E} {w : ι → ℝ} (h : IsPureDecomposition τ v w)
  {f : HilbertBasis κ ℂ E} {t : κ → ℝ}

include h

/-- The weights sum to the trace. -/
lemma tsum_ofReal_eq_one (hτ : IsDensityOperator τ) : ∑' k, ENNReal.ofReal (w k) = 1 := by
  set f := hτ.eigenbasis
  rw [← hτ.posTrace_eq_one, posTrace_eq_tsum hτ.nonneg f]
  simp_rw [h.ofReal_inner_apply]
  rw [tsum_comm]
  congr 1
  ext k
  simp_rw [ENNReal.tsum_mul_left, norm_inner_symm (v k)]
  rw [f.tsum_ofReal_norm_inner_sq, h.norm_eq_one k]
  simp

lemma le_one (hτ : IsDensityOperator τ) (k : ι) : w k ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, ← h.tsum_ofReal_eq_one hτ]
  exact le_tsum (fun k => ENNReal.ofReal (w k)) k

/-- `wₖ ∑ⱼ |⟨vₖ, fⱼ⟩|² / tⱼ ≤ 1` over the nonzero eigenvalues `tⱼ` of `τ`, since
`wₖ |vₖ⟩⟨vₖ| ≤ τ`. -/
lemma mul_sum_div_le_one (hτ : IsDensityOperator τ) (hf : IsEigenbasis τ f t) (k : ι)
    (J : Finset κ) : w k * ∑ j ∈ J, ‖⟪v k, f j⟫_ℂ‖ ^ 2 / t j ≤ 1 := by
  classical
  set s := ∑ j ∈ J, ‖⟪v k, f j⟫_ℂ‖ ^ 2 / t j with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hf.eigenvalue_mem_Icc hτ j).1
  have hsq : ∀ j, ⟪f j, v k⟫_ℂ * ⟪v k, f j⟫_ℂ = ((‖⟪v k, f j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [← inner_conj_symm (f j) (v k), Complex.conj_mul']
    push_cast
    rfl
  set c : κ → ℂ := fun j => ⟪f j, v k⟫_ℂ / t j
  set x := ∑ j ∈ J, c j • f j with hx
  have h1 : ⟪v k, x⟫_ℂ = s := by
    rw [hx, inner_sum, hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, div_mul_eq_mul_div, hsq, Complex.ofReal_div]
  have h2 : ⟪x, τ x⟫_ℂ = s := by
    have hτx : τ x = ∑ j ∈ J, (c j * t j) • f j := by
      rw [hx, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hf.apply_eq, smul_smul]
    rw [hτx, hx, f.orthonormal.inner_sum, hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, map_div₀, inner_conj_symm, Complex.conj_ofReal]
    rcases eq_or_ne (t j) 0 with h0 | h0
    · simp [h0]
    · have h0' : (t j : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [div_mul_cancel₀ _ h0', div_mul_eq_mul_div, mul_comm, hsq, Complex.ofReal_div]
  have h3 : ENNReal.ofReal (w k) * ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal s := by
    have h4 := h.ofReal_inner_apply x
    rw [h2, Complex.ofReal_re] at h4
    rw [h4]
    refine le_trans (le_of_eq ?_) (le_tsum
      (fun k => ENNReal.ofReal (w k) * ENNReal.ofReal (‖⟪v k, x⟫_ℂ‖ ^ 2)) k)
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_mul (h.nonneg k), ENNReal.ofReal_le_ofReal_iff hs0] at h3
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact zero_le_one
  · nlinarith

/-- The weights `dⱼₖ = wₖ |⟨vₖ, fⱼ⟩|² / tⱼ`, zero when `tⱼ = 0`, compare the eigenvalues `tⱼ` of
`τ` with the `wₖ`. This is the scalar Klein identity, summed with these weights. -/
private lemma key (hτ : IsDensityOperator τ) (hf : IsEigenbasis τ f t) :
    ∃ d : κ → ι → ℝ≥0∞,
      (∀ j k, ENNReal.ofReal (t j) * d j k =
        ENNReal.ofReal (w k) * ENNReal.ofReal (‖⟪v k, f j⟫_ℂ‖ ^ 2)) ∧
      (∀ j k, t j = 0 → d j k = 0) ∧
      (∀ k, ∑' j, d j k ≤ 1) ∧
      ∑' k, ENNReal.ofReal (negMulLog (w k)) + ∑' j, ∑' k, d j k * ENNReal.ofReal (w k) =
        ∑' j, ∑' k, d j k * kleinTerm (t j) (w k) + vonNeumannEntropy τ + 1 := by
  set c : κ → ι → ℝ≥0∞ := fun j k =>
    ENNReal.ofReal (w k) * ENNReal.ofReal (‖⟪v k, f j⟫_ℂ‖ ^ 2) with hc
  have ht := fun j => hf.eigenvalue_mem_Icc hτ j
  have hrow : ∀ j, ∑' k, c j k = ENNReal.ofReal (t j) := fun j => by
    rw [← h.ofReal_inner_apply, hf.inner_apply, Complex.ofReal_re]
  have hcol : ∀ k, ∑' j, c j k = ENNReal.ofReal (w k) := fun k => by
    simp_rw [hc, ENNReal.tsum_mul_left, norm_inner_symm (v k)]
    rw [f.tsum_ofReal_norm_inner_sq, h.norm_eq_one k]
    simp
  have hc0 : ∀ j k, t j = 0 → c j k = 0 := fun j k h0 => by
    have := hrow j
    rw [h0, ENNReal.ofReal_zero, tsum_eq_zero_iff] at this
    exact this k
  set d : κ → ι → ℝ≥0∞ := fun j k => (ENNReal.ofReal (t j))⁻¹ * c j k with hd
  have htne : ∀ j, t j ≠ 0 → ENNReal.ofReal (t j) ≠ 0 := fun j h0 =>
    (ENNReal.ofReal_pos.mpr ((ht j).1.lt_of_ne' h0)).ne'
  have htd : ∀ j k, ENNReal.ofReal (t j) * d j k = c j k := fun j k => by
    by_cases h0 : t j = 0
    · simp [hc0 j k h0, h0]
    · rw [hd, ← mul_assoc, ENNReal.mul_inv_cancel (htne j h0) ENNReal.ofReal_ne_top, one_mul]
  have hd0 : ∀ j k, t j = 0 → d j k = 0 := fun j k h0 => by simp [hd, hc0 j k h0]
  have hdrow : ∀ j, t j ≠ 0 → ∑' k, d j k = 1 := fun j h0 => by
    simp_rw [hd, ENNReal.tsum_mul_left]
    rw [hrow, ENNReal.inv_mul_cancel (htne j h0) ENNReal.ofReal_ne_top]
  refine ⟨d, htd, hd0, fun k => ?_, ?_⟩
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun J => ?_
    have e : ∀ j, d j k = ENNReal.ofReal (w k * (‖⟪v k, f j⟫_ℂ‖ ^ 2 / t j)) := fun j => by
      by_cases h0 : t j = 0
      · simp [hd0 j k h0, h0]
      · have hpos := (ht j).1.lt_of_ne' h0
        simp only [hd, hc]
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (h.nonneg k),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
        congr 1
        ring
    simp_rw [e]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (h.nonneg k) (div_nonneg (sq_nonneg _) (ht j).1), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_one.mpr (h.mul_sum_div_le_one hτ hf k J)
  · have e1 : ∑' j, ∑' k, d j k * (ENNReal.ofReal (t j) * negLogENNReal (w k)) =
        ∑' k, ENNReal.ofReal (negMulLog (w k)) := by
      rw [tsum_comm]
      congr 1
      ext k
      rw [← ofReal_mul_negLogENNReal (h.nonneg k), ← hcol k, ← ENNReal.tsum_mul_right]
      congr 1
      ext j
      rw [← htd j k]
      ring
    have e2 : ∑' j, ∑' k, d j k * ENNReal.ofReal (negMulLog (t j)) = vonNeumannEntropy τ := by
      rw [hf.vonNeumannEntropy_eq hτ]
      congr 1
      ext j
      by_cases h0 : t j = 0
      · simp [h0]
      · rw [ENNReal.tsum_mul_right, hdrow j h0, one_mul]
    have e3 : ∑' j, ∑' k, d j k * ENNReal.ofReal (t j) = 1 := by
      rw [← hf.tsum_ofReal_eq_one hτ]
      congr 1
      ext j
      refine Eq.trans ?_ (hrow j)
      congr 1
      ext k
      rw [← htd j k, mul_comm]
    rw [← e1, ← e2, ← e3]
    simp only [← tsum_add, ← mul_add]
    congr 1
    ext j
    congr 1
    ext k
    rw [ofReal_mul_negLog_add (ht j).1 (ht j).2 (h.nonneg k) (h.le_one hτ k)]

omit h in
private lemma tsum_tsum_mul_le {d : κ → ι → ℝ≥0∞} (hd : ∀ k, ∑' j, d j k ≤ 1)
    (hw : ∑' k, ENNReal.ofReal (w k) = 1) : ∑' j, ∑' k, d j k * ENNReal.ofReal (w k) ≤ 1 := by
  rw [tsum_comm, ← hw]
  refine tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (hd k)

/-- **The entropy of a mixture of pure states is at most the Shannon entropy of the weights**:
`S(∑ₖ wₖ |vₖ⟩⟨vₖ|) ≤ ∑ₖ η(wₖ)` for unit vectors `vₖ`. -/
theorem vonNeumannEntropy_le (hτ : IsDensityOperator τ) :
    vonNeumannEntropy τ ≤ ∑' k, ENNReal.ofReal (negMulLog (w k)) := by
  obtain ⟨d, -, -, hd, hid⟩ := h.key hτ hτ.isEigenbasis
  have hR := tsum_tsum_mul_le hd (h.tsum_ofReal_eq_one hτ)
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  calc vonNeumannEntropy τ + 1 ≤ _ + vonNeumannEntropy τ + 1 := by gcongr; exact le_add_self
    _ = _ := hid.symm
    _ ≤ _ := by gcongr

/-- If every `vₖ` of nonzero weight is an eigenvector of `τ` with eigenvalue `wₖ`, the entropy is
the Shannon entropy of the weights. -/
theorem vonNeumannEntropy_eq_of_apply_eq (hτ : IsDensityOperator τ)
    (hv : ∀ k, w k ≠ 0 → τ (v k) = (w k : ℂ) • v k) :
    vonNeumannEntropy τ = ∑' k, ENNReal.ofReal (negMulLog (w k)) := by
  set f := hτ.eigenbasis
  set t := hτ.eigenvalue
  have hf : IsEigenbasis τ f t := hτ.isEigenbasis
  obtain ⟨d, htd, hd0, -, hid⟩ := h.key hτ hf
  have hor : ∀ j k, d j k = 0 ∨ t j = w k := fun j k => by
    by_cases hk : w k = 0
    · left
      by_cases h0 : t j = 0
      · exact hd0 j k h0
      · have := htd j k
        rw [hk, ENNReal.ofReal_zero, zero_mul, mul_eq_zero, or_iff_right] at this
        · exact this
        · exact (ENNReal.ofReal_pos.mpr ((hf.eigenvalue_mem_Icc hτ j).1.lt_of_ne' h0)).ne'
    · by_cases htw : t j = w k
      · exact Or.inr htw
      · left
        by_cases h0 : t j = 0
        · exact hd0 j k h0
        have e1 : ⟪τ (v k), f j⟫_ℂ = ⟪v k, τ (f j)⟫_ℂ := hτ.isSelfAdjoint.isSymmetric (v k) (f j)
        rw [hv k hk, hf.apply_eq, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at e1
        have e2 : ⟪v k, f j⟫_ℂ = 0 := e1.resolve_left fun h => htw (by exact_mod_cast h.symm)
        have := htd j k
        rw [e2, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, mul_zero, mul_eq_zero,
          or_iff_right] at this
        · exact this
        · exact (ENNReal.ofReal_pos.mpr ((hf.eigenvalue_mem_Icc hτ j).1.lt_of_ne' h0)).ne'
  have hK : ∑' j, ∑' k, d j k * kleinTerm (t j) (w k) = 0 := by
    simp only [tsum_eq_zero_iff, mul_eq_zero]
    intro j k
    refine (hor j k).imp_right fun hjk => ?_
    exact (kleinTerm_eq_zero_iff (hf.eigenvalue_mem_Icc hτ j).1 (h.nonneg k)).mpr hjk
  have hR : ∑' j, ∑' k, d j k * ENNReal.ofReal (w k) = 1 := by
    rw [← hf.tsum_ofReal_eq_one hτ]
    congr 1
    ext j
    rw [← Complex.ofReal_re (t j), ← hf.inner_apply, h.ofReal_inner_apply]
    congr 1
    ext k
    rw [← htd j k]
    rcases hor j k with h' | h'
    · simp [h']
    · rw [h', mul_comm]
  rw [hK, hR, zero_add] at hid
  exact ((ENNReal.add_left_inj ENNReal.one_ne_top).mp hid).symm

/-- **The equality case**: if `S(∑ₖ wₖ |vₖ⟩⟨vₖ|) = ∑ₖ η(wₖ) < ∞`, every `vₖ` of nonzero weight is an
eigenvector of `τ` with eigenvalue `wₖ`. -/
theorem apply_eq_of_vonNeumannEntropy_eq (hτ : IsDensityOperator τ)
    (hS : vonNeumannEntropy τ ≠ ⊤)
    (heq : vonNeumannEntropy τ = ∑' k, ENNReal.ofReal (negMulLog (w k))) {k : ι}
    (hk : w k ≠ 0) : τ (v k) = (w k : ℂ) • v k := by
  set f := hτ.eigenbasis
  set t := hτ.eigenvalue
  have hf : IsEigenbasis τ f t := hτ.isEigenbasis
  obtain ⟨d, htd, -, hd, hid⟩ := h.key hτ hf
  have hR := tsum_tsum_mul_le hd (h.tsum_ofReal_eq_one hτ)
  have hK : ∑' j, ∑' k, d j k * kleinTerm (t j) (w k) = 0 := by
    rw [← heq, add_comm (∑' j, ∑' k, d j k * kleinTerm (t j) (w k)), add_assoc] at hid
    have h1 := (ENNReal.add_right_inj hS).mp hid
    rw [h1] at hR
    have h2 : ∑' j, ∑' k, d j k * kleinTerm (t j) (w k) + 1 ≤ 0 + 1 := by rwa [zero_add]
    exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h2) zero_le
  have hin : ∀ j, ⟪f j, τ (v k)⟫_ℂ = ⟪f j, (w k : ℂ) • v k⟫_ℂ := fun j => by
    have e1 : ⟪τ (f j), v k⟫_ℂ = ⟪f j, τ (v k)⟫_ℂ := hτ.isSelfAdjoint.isSymmetric (f j) (v k)
    rw [← e1, hf.apply_eq, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    by_cases h0 : ⟪f j, v k⟫_ℂ = 0
    · simp [h0]
    have hne : d j k ≠ 0 := fun hdz => by
      have := htd j k
      rw [hdz, mul_zero, eq_comm, mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero]
        at this
      rcases this with h' | h'
      · exact hk (le_antisymm h' (h.nonneg k))
      · have : 0 < ‖⟪v k, f j⟫_ℂ‖ ^ 2 := by
          rw [norm_inner_symm]
          have := norm_pos_iff.mpr h0
          positivity
        exact this.not_ge h'
    simp only [tsum_eq_zero_iff, mul_eq_zero] at hK
    have := (hK j k).resolve_left hne
    rw [kleinTerm_eq_zero_iff (hf.eigenvalue_mem_Icc hτ j).1 (h.nonneg k)] at this
    rw [this]
  refine f.repr.injective ?_
  ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hin j]

end IsPureDecomposition

/-! ## C. The upper bound -/

section Upper

variable {ι κ : Type*} {v : ι → E} {a : ι → ℝ} {u : κ → E} {b : κ → ℝ}

/-- Decompositions of `ρ` and `σ` combine to one of `p ρ + (1 - p) σ`. -/
lemma IsPureDecomposition.smul_add_smul (hv : IsPureDecomposition ρ v a)
    (hu : IsPureDecomposition σ u b) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsPureDecomposition ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) (Sum.elim v u)
      (Sum.elim (fun i => p * a i) fun j => (1 - p) * b j) := by
  have h1' : 0 ≤ 1 - p := sub_nonneg.mpr h1
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [hv.norm_eq_one i, hu.norm_eq_one j]
  · rintro (i | j)
    exacts [mul_nonneg h0 (hv.nonneg i), mul_nonneg h1' (hu.nonneg j)]
  · rw [ofReal_re_inner_smul_add_smul hρ hσ h0 h1', hv.ofReal_inner_apply, hu.ofReal_inner_apply,
      CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    simp only [Sum.elim_inl, Sum.elim_inr, ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1',
      mul_assoc, ENNReal.tsum_mul_left]

lemma tsum_ofReal_negMulLog_mul (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) (ha : ∑' i, ENNReal.ofReal (a i) = 1) :
    ∑' i, ENNReal.ofReal (negMulLog (p * a i)) =
      ENNReal.ofReal p * ∑' i, ENNReal.ofReal (negMulLog (a i)) + ENNReal.ofReal (negMulLog p) := by
  have e : ∀ i, ENNReal.ofReal (negMulLog (p * a i)) =
      ENNReal.ofReal p * ENNReal.ofReal (negMulLog (a i)) +
        ENNReal.ofReal (a i) * ENNReal.ofReal (negMulLog p) := fun i => by
    rw [negMulLog_mul, add_comm,
      ENNReal.ofReal_add (mul_nonneg h0 (negMulLog_nonneg (ha0 i) (ha1 i)))
        (mul_nonneg (ha0 i) (negMulLog_nonneg h0 h1)), ENNReal.ofReal_mul h0,
      ENNReal.ofReal_mul (ha0 i)]
  simp_rw [e]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ha, one_mul]

/-- The Shannon entropy of the combined eigenvalues of `ρ` and `σ` is
`p S(ρ) + (1 - p) S(σ) + h(p)`. -/
private lemma tsum_negMulLog_sumElim (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑' k, ENNReal.ofReal (negMulLog (Sum.elim (fun i => p * hρ.eigenvalue i)
      (fun j => (1 - p) * hσ.eigenvalue j) k)) =
      ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ +
        ENNReal.ofReal (binEntropy p) := by
  have h1' : 0 ≤ 1 - p := sub_nonneg.mpr h1
  have h1'' : 1 - p ≤ 1 := by linarith
  have hr := fun i => hρ.isEigenbasis.eigenvalue_mem_Icc hρ i
  have hs := fun i => hσ.isEigenbasis.eigenvalue_mem_Icc hσ i
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [tsum_ofReal_negMulLog_mul h0 h1 (fun i => (hr i).1) (fun i => (hr i).2)
      (hρ.isEigenbasis.tsum_ofReal_eq_one hρ),
    tsum_ofReal_negMulLog_mul h1' h1'' (fun i => (hs i).1) (fun i => (hs i).2)
      (hσ.isEigenbasis.tsum_ofReal_eq_one hσ),
    ← hρ.isEigenbasis.vonNeumannEntropy_eq hρ, ← hσ.isEigenbasis.vonNeumannEntropy_eq hσ,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ENNReal.ofReal_add (negMulLog_nonneg h0 h1) (negMulLog_nonneg h1' h1'')]
  ring

private lemma isPureDecomposition_eigen (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsPureDecomposition ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ)
      (Sum.elim hρ.eigenbasis hσ.eigenbasis)
      (Sum.elim (fun i => p * hρ.eigenvalue i) fun j => (1 - p) * hσ.eigenvalue j) :=
  (hρ.isEigenbasis.isPureDecomposition hρ).smul_add_smul (hσ.isEigenbasis.isPureDecomposition hσ)
    hρ.nonneg hσ.nonneg h0 h1

/-- **The entropy of a mixture is at most the average entropy plus the entropy of mixing**:
`S(p ρ + (1 - p) σ) ≤ p S(ρ) + (1 - p) S(σ) + h(p)`. -/
theorem vonNeumannEntropy_smul_add_smul_le (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) ≤
      ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ +
        ENNReal.ofReal (binEntropy p) := by
  rw [← tsum_negMulLog_sumElim hρ hσ h0 h1]
  exact (isPureDecomposition_eigen hρ hσ h0 h1).vonNeumannEntropy_le
    (hρ.smul_add_smul hσ h0 h1)

lemma mul_eq_zero_comm_of_isSelfAdjoint (hρ : IsSelfAdjoint ρ) (hσ : IsSelfAdjoint σ)
    (h : ρ * σ = 0) : σ * ρ = 0 := by
  have := congrArg star h
  rwa [star_mul, hρ.star_eq, hσ.star_eq, star_zero] at this

/-- A positive operator `A` with `A (B + C) = 0` for `B, C ≥ 0` has `A B = 0`:
`A B A ≤ A (B + C) A = 0`, and `A B A = |√B A|²`. -/
lemma mul_eq_zero_of_mul_add_eq_zero {A B C : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : A * (B + C) = 0) : A * B = 0 := by
  have hAs := hA.isSelfAdjoint
  have hs := (CFC.sqrt_nonneg B).isSelfAdjoint
  have h1 : A * B * A + A * C * A = 0 := by rw [← add_mul, ← mul_add, h, zero_mul]
  have h2 : A * B * A = 0 :=
    ((add_eq_zero_iff_of_nonneg (hAs.conjugate_nonneg hB) (hAs.conjugate_nonneg hC)).mp h1).1
  have h3 : star (CFC.sqrt B * A) * (CFC.sqrt B * A) = 0 := by
    rw [star_mul, hAs.star_eq, hs.star_eq, mul_assoc, ← mul_assoc (CFC.sqrt B),
      CFC.sqrt_mul_sqrt_self B hB, ← mul_assoc, h2]
  have h4 : CFC.sqrt B * A = 0 := star_mul_self_eq_zero.mp h3
  refine mul_eq_zero_comm_of_isSelfAdjoint hB.isSelfAdjoint hAs ?_
  rw [← CFC.sqrt_mul_sqrt_self B hB, mul_assoc, h4, mul_zero]

/-- A density operator is orthogonal to both components iff it is orthogonal to their mixture. -/
lemma mul_smul_add_smul_eq_zero_iff (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (h0 : 0 < p)
    (h1 : p < 1) :
    ρ * ((p : ℂ) • σ + ((1 - p : ℝ) : ℂ) • τ) = 0 ↔ ρ * σ = 0 ∧ ρ * τ = 0 := by
  have h1' : 0 < 1 - p := sub_pos.mpr h1
  have hσ' : 0 ≤ (p : ℂ) • σ := smul_nonneg (by exact_mod_cast h0.le) hσ
  have hτ' : 0 ≤ ((1 - p : ℝ) : ℂ) • τ := smul_nonneg (by exact_mod_cast h1'.le) hτ
  constructor
  · intro h
    have hb := mul_eq_zero_of_mul_add_eq_zero hρ hσ' hτ' h
    have hc := mul_eq_zero_of_mul_add_eq_zero hρ hτ' hσ' (by rwa [add_comm])
    rw [mul_smul_comm, smul_eq_zero] at hb hc
    exact ⟨hb.resolve_left (by exact_mod_cast h0.ne'), hc.resolve_left (by exact_mod_cast h1'.ne')⟩
  · rintro ⟨hb, hc⟩
    rw [mul_add, mul_smul_comm, mul_smul_comm, hb, hc, smul_zero, smul_zero, add_zero]

/-- For `ρ σ = 0` the entropy of the mixture is the average entropy plus the entropy of mixing,
in `[0, ∞]`. -/
theorem vonNeumannEntropy_smul_add_smul_of_mul_eq_zero (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ρ * σ = 0) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) =
      ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ +
        ENNReal.ofReal (binEntropy p) := by
  have h' := mul_eq_zero_comm_of_isSelfAdjoint hρ.isSelfAdjoint hσ.isSelfAdjoint h
  -- An eigenvector of one factor with nonzero eigenvalue is in the kernel of the other.
  have hker : ∀ {A B : E →L[ℂ] E} {x : E} {r : ℝ}, B * A = 0 → A x = (r : ℂ) • x → r ≠ 0 →
      B x = 0 := fun {A B x r} hBA hx hr => by
    have h2 : B (A x) = 0 := by rw [← mul_apply_eq_comp, hBA, zero_apply]
    rw [hx, map_smul, smul_eq_zero] at h2
    exact h2.resolve_left (by exact_mod_cast hr)
  rw [← tsum_negMulLog_sumElim hρ hσ h0 h1]
  refine (isPureDecomposition_eigen hρ hσ h0 h1).vonNeumannEntropy_eq_of_apply_eq
    (hρ.smul_add_smul hσ h0 h1) ?_
  rintro (i | j) hk
  · simp only [Sum.elim_inl] at hk ⊢
    have hi := hρ.isEigenbasis.apply_eq i
    rw [add_apply, smul_apply, smul_apply, hker h' hi (right_ne_zero_of_mul hk), hi, smul_zero,
      add_zero, smul_smul, Complex.ofReal_mul]
  · simp only [Sum.elim_inr] at hk ⊢
    have hj := hσ.isEigenbasis.apply_eq j
    rw [add_apply, smul_apply, smul_apply, hker h hj (right_ne_zero_of_mul hk), hj, smul_zero,
      zero_add, smul_smul, Complex.ofReal_mul]

/-- **The equality case of the upper bound**: for `0 < p < 1` and finite entropy,
`S(p ρ + (1 - p) σ) = p S(ρ) + (1 - p) S(σ) + h(p)` iff `ρ σ = 0`. -/
theorem vonNeumannEntropy_smul_add_smul_eq_add_binEntropy_iff (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (h0 : 0 < p) (h1 : p < 1)
    (hS : vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) ≠ ⊤) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) =
      ENNReal.ofReal p * vonNeumannEntropy ρ + ENNReal.ofReal (1 - p) * vonNeumannEntropy σ +
        ENNReal.ofReal (binEntropy p) ↔ ρ * σ = 0 := by
  refine ⟨fun h => ?_,
    vonNeumannEntropy_smul_add_smul_of_mul_eq_zero hρ hσ h0.le h1.le⟩
  rw [← tsum_negMulLog_sumElim hρ hσ h0.le h1.le] at h
  refine mul_eq_zero_comm_of_isSelfAdjoint hσ.isSelfAdjoint hρ.isSelfAdjoint ?_
  have hi : ∀ i, (σ * ρ) (hρ.eigenbasis i) = 0 := fun i => by
    have hρi := hρ.isEigenbasis.apply_eq i
    rw [mul_apply_eq_comp, hρi, map_smul]
    by_cases hz : hρ.eigenvalue i = 0
    · simp [hz]
    have := (isPureDecomposition_eigen hρ hσ h0.le h1.le).apply_eq_of_vonNeumannEntropy_eq
      (hρ.smul_add_smul hσ h0.le h1.le) hS h (k := Sum.inl i)
      (by simpa using ⟨h0.ne', hz⟩)
    simp only [Sum.elim_inl] at this
    rw [add_apply, smul_apply, smul_apply, hρi, smul_smul, ← Complex.ofReal_mul,
      add_eq_left, smul_eq_zero] at this
    rw [this.resolve_left (by exact_mod_cast (sub_pos.mpr h1).ne'), smul_zero]
  exact ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hρ.eigenbasis.dense_span)
    (by rintro _ ⟨i, rfl⟩; simpa using hi i)

end Upper

/-! ## D. Finite entropy -/

/-- A mixture with weights `0 < p < 1` has finite entropy iff both components have. -/
theorem vonNeumannEntropy_smul_add_smul_ne_top_iff (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (h0 : 0 < p) (h1 : p < 1) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) ≠ ⊤ ↔
      vonNeumannEntropy ρ ≠ ⊤ ∧ vonNeumannEntropy σ ≠ ⊤ := by
  constructor
  · intro h
    have hle := ne_top_of_le_ne_top h (le_vonNeumannEntropy_smul_add_smul hρ hσ h0.le h1.le)
    rw [ENNReal.add_ne_top] at hle
    refine ⟨fun h' => hle.1 ?_, fun h' => hle.2 ?_⟩
    · rw [h', ENNReal.mul_top (ENNReal.ofReal_pos.mpr h0).ne']
    · rw [h', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne']
  · rintro ⟨h2, h3⟩
    exact ne_top_of_le_ne_top (by finiteness)
      (vonNeumannEntropy_smul_add_smul_le hρ hσ h0.le h1.le)

/-- Mixtures of density operators of finite entropy have finite entropy. -/
theorem vonNeumannEntropy_smul_add_smul_ne_top (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hSρ : vonNeumannEntropy ρ ≠ ⊤) (hSσ : vonNeumannEntropy σ ≠ ⊤)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    vonNeumannEntropy ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (vonNeumannEntropy_smul_add_smul_le hρ hσ h0 h1)

/-- For finite entropies, the entropy gained by mixing is
`p D(ρ‖τ) + (1 - p) D(σ‖τ) ≤ h(p)`, `τ = p ρ + (1 - p) σ`. -/
theorem relativeEntropy_mixture_le (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hSρ : vonNeumannEntropy ρ ≠ ⊤) (hSσ : vonNeumannEntropy σ ≠ ⊤) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hτ : τ = (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) :
    ENNReal.ofReal p * relativeEntropy ρ τ + ENNReal.ofReal (1 - p) * relativeEntropy σ τ ≤
      ENNReal.ofReal (binEntropy p) := by
  have hle := vonNeumannEntropy_smul_add_smul_le hρ hσ h0 h1
  rw [← hτ, vonNeumannEntropy_smul_add_smul hρ hσ h0 h1 hτ, mul_add, mul_add, add_add_add_comm,
    add_comm (ENNReal.ofReal p * vonNeumannEntropy ρ + _)] at hle
  exact (ENNReal.add_le_add_iff_right (by finiteness)).mp hle

end QuantumMechanics
