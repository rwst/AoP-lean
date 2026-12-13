/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.PositiveTrace

/-!
# The decay of the weights of a density operator

## i. Overview

Let `bₐ` be a Hilbert basis and `uₐ > 0` numbers with `∑ₐ uₐ⁻¹ < ∞`, and let `ρ ≥ 0` satisfy
`∑ₐ uₐᵏ ⟨bₐ, ρ bₐ⟩ < ∞`. Then the eigenvalues of `ρ` decrease like `n^{-k}`: if `n ≥ 1` orthonormal
eigenvectors have eigenvalues at least `p`, then `p nᵏ ≤ C`.

**Proof.** Let `Sₐ = ∑ᵢ |⟨bₐ, eᵢ⟩|²` for the `n` eigenvectors. Then `Sₐ ≤ 1` and
`p Sₐ ≤ ⟨bₐ, ρ bₐ⟩`, and `∑ₐ Sₐ = n`. For every `t > 0`, `Sₐ ≤ t uₐ⁻¹ + t^{-k} uₐᵏ Sₐ`, by
distinguishing `uₐ ≤ t` and `uₐ > t`. Summing gives `n ≤ t Z + t^{-k} M / p`, and `t = n / (2 Z)`
gives the bound. No ordering of the eigenvalues and no min-max principle is needed.

## ii. Key results

- `QuantumMechanics.mul_sum_norm_inner_sq_le`: `p ∑ᵢ |⟨x, eᵢ⟩|² ≤ ⟨x, ρ x⟩`.
- `QuantumMechanics.exists_weight_le_of_summable`: the bound on the weights.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace QuantumMechanics

/-- For orthonormal eigenvectors `eᵢ` of a positive operator `ρ` with eigenvalues at least `p ≥ 0`,
`p ∑ᵢ |⟨x, eᵢ⟩|² ≤ ⟨x, ρ x⟩`. -/
lemma mul_sum_norm_inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) {κ : Type*} (s : Finset κ) {e : κ → E}
    (he : Orthonormal ℂ e) {p : ℝ} {q : κ → ℝ} (hq : ∀ i ∈ s, p ≤ q i)
    (h : ∀ i ∈ s, ρ (e i) = (q i : ℂ) • e i) (x : E) :
    p * ∑ i ∈ s, ‖⟪x, e i⟫_ℂ‖ ^ 2 ≤ (⟪x, ρ x⟫_ℂ).re := by
  set y := ∑ i ∈ s, ⟪e i, x⟫_ℂ • e i with hy
  have hρy : ρ y = ∑ i ∈ s, ((q i : ℂ) * ⟪e i, x⟫_ℂ) • e i := by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, h i hi, smul_smul, mul_comm]
  have hsum : ⟪x, ρ y⟫_ℂ = ((∑ i ∈ s, q i * ‖⟪x, e i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hρy, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm (e i) x, mul_assoc, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj']
    push_cast
    ring
  have hyy : ⟪y, ρ y⟫_ℂ = ⟪x, ρ y⟫_ℂ := by
    rw [hρy, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_right, inner_smul_right, hy, sum_inner]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_conj_symm, inner_self_eq_norm_sq_to_K, he.1 i]
      simp
    · intro j _ hj
      rw [inner_smul_left, he.2 hj, mul_zero]
    · exact fun hn => (hn hi).elim
  have hsa : ⟪y, ρ x⟫_ℂ = starRingEnd ℂ ⟪x, ρ y⟫_ℂ := by
    rw [inner_conj_symm]
    exact (hρ.isSelfAdjoint.isSymmetric y x).symm
  have hpos := ContinuousLinearMap.re_inner_apply_nonneg hρ (x - y)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hyy, hsa, hsum,
    Complex.conj_ofReal, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
    sub_self, sub_zero, sub_nonneg] at hpos
  refine le_trans ?_ hpos
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by gcongr; exact hq i hi

/-- `∑ₐ |⟨bₐ, x⟩|² = ‖x‖²`. -/
lemma hasSum_norm_inner_basis_sq {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis α ℂ E) (x : E) : HasSum (fun a => ‖⟪b a, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat,
    Real.rpow_two] using h

/-- The elementary estimate behind the decay of the weights. -/
private lemma mul_pow_le_of_forall {n Z M p : ℝ} {k : ℕ} (hn : 1 ≤ n) (hZ : 0 < Z)
    (hp : 0 < p) (h : ∀ t : ℝ, 0 < t → n ≤ t * Z + (t ^ k)⁻¹ * (M / p)) :
    p * n ^ k ≤ 2 * (2 * Z) ^ k * M := by
  have hn0 : 0 < n := by linarith
  have h1 := h (n / (2 * Z)) (by positivity)
  have h2 : n / (2 * Z) * Z = n / 2 := by field_simp
  rw [h2, div_pow, inv_div] at h1
  have h3 : n / 2 ≤ (2 * Z) ^ k * M / (n ^ k * p) := by
    have : (2 * Z) ^ k / n ^ k * (M / p) = (2 * Z) ^ k * M / (n ^ k * p) := by field_simp
    linarith
  rw [div_le_div_iff₀ two_pos (by positivity)] at h3
  have h4 : p * n ^ k ≤ n * (n ^ k * p) := by
    rw [mul_comm p]
    exact le_mul_of_one_le_left (by positivity) hn
  linarith

/-- **The decay of the weights.** Let `bₐ` be a Hilbert basis, `uₐ > 0` with `∑ₐ uₐ⁻¹ < ∞`, and
`ρ ≥ 0` with `∑ₐ uₐᵏ ⟨bₐ, ρ bₐ⟩ < ∞`. There is a `C` such that `n ≥ 1` orthonormal eigenvectors of
`ρ` have eigenvalues at least `p` only if `p nᵏ ≤ C`. -/
theorem exists_weight_le_of_summable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis α ℂ E) {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) {u : α → ℝ}
    (hu0 : ∀ a, 0 < u a) (hsZ : Summable fun a => (u a)⁻¹) (k : ℕ)
    (hsM : Summable fun a => u a ^ k * (⟪b a, ρ (b a)⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type*} (s : Finset κ) (e : κ → E) (q : κ → ℝ) (p : ℝ),
      s.Nonempty → Orthonormal ℂ e → (∀ i ∈ s, ρ (e i) = (q i : ℂ) • e i) → (∀ i ∈ s, p ≤ q i) →
        p * (s.card : ℝ) ^ k ≤ C := by
  set w : α → ℝ := fun a => (⟪b a, ρ (b a)⟫_ℂ).re
  have hw0 : ∀ α, 0 ≤ w α := fun α => ContinuousLinearMap.re_inner_apply_nonneg hρ _
  set Z := ∑' α, (u α)⁻¹ + 1
  set M := ∑' α, u α ^ k * w α
  have hZ : 0 < Z := by
    have : 0 ≤ ∑' α, (u α)⁻¹ := tsum_nonneg fun α => (inv_pos.2 (hu0 α)).le
    positivity
  have hM : 0 ≤ M := tsum_nonneg fun α => mul_nonneg (pow_nonneg (hu0 α).le k) (hw0 α)
  refine ⟨2 * (2 * Z) ^ k * M, by positivity, fun s e q p hs he h hq => ?_⟩
  have hn : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  rcases le_or_gt p 0 with hp | hp
  · exact (mul_nonpos_of_nonpos_of_nonneg hp (by positivity)).trans (by positivity)
  refine mul_pow_le_of_forall hn hZ hp fun t ht => ?_
  -- `S α = ∑ᵢ |⟨h_α, eᵢ⟩|²`
  set S : α → ℝ := fun α => ∑ i ∈ s, ‖⟪b α, e i⟫_ℂ‖ ^ 2
  have hS0 : ∀ α, 0 ≤ S α := fun α => Finset.sum_nonneg fun i _ => by positivity
  have hS1 : ∀ α, S α ≤ 1 := fun α => by
    have := he.sum_inner_products_le (s := s) (b α)
    rw [b.orthonormal.1 α, one_pow] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
  have hSw : ∀ α, S α ≤ w α / p := fun α => by
    rw [le_div_iff₀' hp]
    exact mul_sum_norm_inner_sq_le hρ s he hq h _
  have hSn : HasSum S s.card := by
    have := hasSum_sum (s := s) fun i _ => hasSum_norm_inner_basis_sq b (e i)
    simpa [he.1] using this
  have hterm : ∀ α, S α ≤ t * (u α)⁻¹ + (t ^ k)⁻¹ * ((u α ^ k * w α) / p) := fun α => by
    have hu := hu0 α
    have hw := hw0 α
    rcases le_or_gt (u α) t with hut | hut
    · have h1 : 1 ≤ t * (u α)⁻¹ := by rwa [← div_eq_mul_inv, one_le_div₀ hu]
      have h2 : 0 ≤ (t ^ k)⁻¹ * ((u α ^ k * w α) / p) := by positivity
      linarith [hS1 α]
    · have h1 : 1 ≤ (t ^ k)⁻¹ * u α ^ k := by
        rw [inv_mul_eq_div, one_le_div₀ (by positivity)]
        exact pow_le_pow_left₀ ht.le hut.le k
      have h2 : 0 ≤ t * (u α)⁻¹ := by positivity
      have h3 : (t ^ k)⁻¹ * ((u α ^ k * w α) / p) = ((t ^ k)⁻¹ * u α ^ k) * (w α / p) := by ring
      have h4 : w α / p ≤ ((t ^ k)⁻¹ * u α ^ k) * (w α / p) :=
        le_mul_of_one_le_left (by positivity) h1
      linarith [hSw α]
  have hle := hasSum_le hterm hSn
    ((hsZ.hasSum.mul_left t).add ((hsM.hasSum.div_const p).mul_left (t ^ k)⁻¹))
  refine hle.trans ?_
  have : t * ∑' α, (u α)⁻¹ ≤ t * Z := by gcongr; simp [Z]
  linarith

end QuantumMechanics
