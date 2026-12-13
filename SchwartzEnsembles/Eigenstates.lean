/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.Characterization

/-!
# Eigenstates and weights of Schwartz ensembles

Corollary 5 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`). Let `ρ` be a
Schwartz ensemble.

1. Every eigenstate of `ρ` with non-zero weight is a Schwartz function.
2. The weights `p₀ ≥ p₁ ≥ …` fall off faster than every power: `pᵢ ≤ C_k (i+1)^{-k}`.
3. Eigenvectors with weight zero need not be Schwartz functions.
4. A countable mixture `∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` is a Schwartz ensemble iff
   `∑ᵢ qᵢ ⟨φᵢ, N^k φᵢ⟩ < ∞` for every `k`.

**The proof of 2.** The note compares singular values. Here is an elementary argument, with
`s = 2d`, `Z = ∑_α ν_α^{-s} < ∞` and `M = M_{s(k-1)}(ρ)`. Let `e₀, …, e_{n-1}` be orthonormal
eigenvectors with weights at least `p`. For every `t > 0` and every `α`,
`1 ≤ t ν_α^{-s} + t^{-(k-1)} ν_α^{s(k-1)}`. Multiply by `|⟨h_α, eᵢ⟩|²` and sum over `α` and `i`. By
Bessel's inequality the first term gives at most `t Z`, and since
`p ∑ᵢ |⟨h_α, eᵢ⟩|² ≤ ⟨h_α, ρ h_α⟩`, the second gives at most `t^{-(k-1)} M / p`. So
`n ≤ t Z + t^{-(k-1)} M / p`, and `t = n / (2Z)` gives `p ≤ 2 M (2Z)^{k-1} n^{-k}`.

## Main results

* `IsSchwartzDensity.exists_toLp_eq_of_apply_eq_smul`: item 1;
* `IsSchwartzDensity.exists_weight_le`: item 2, for finite families of eigenvectors;
* `IsSchwartzDensity.exists_antitone_weight_le`: item 2, for a decreasing sequence of weights;
* `exists_proj_apply_eq_zero_and_forall_toLp_ne`: item 3;
* `isSchwartzDensity_iff_tsum_stateMoment_ne_top`: item 4.
-/

open MeasureTheory QuantumMechanics SchwartzMap InnerProductSpace
open scoped ENNReal NNReal SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι]

/-! ### Item 4: mixtures -/

/-- **Corollary 5, item 4.** A countable mixture `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` is a Schwartz ensemble iff
`∑ᵢ qᵢ ⟨φᵢ, N^k φᵢ⟩ < ∞` for every `k`. -/
theorem isSchwartzDensity_iff_tsum_stateMoment_ne_top {κ : Type*} {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsDensityOperator ρ) {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) {φ : κ → L2 ι}
    (h : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (ρ x)) :
    IsSchwartzDensity ρ ↔ ∀ k, ∑' i, ENNReal.ofReal (q i) * stateMoment k (φ i) ≠ ⊤ := by
  simp_rw [← countMoment_eq_tsum hq h]
  exact ⟨fun h => h.2, fun h => ⟨hρ, h⟩⟩

/-! ### Item 1: eigenstates -/

/-- **Corollary 5, item 1.** Every eigenstate of a Schwartz ensemble with non-zero weight is a
Schwartz function. -/
theorem IsSchwartzDensity.exists_toLp_eq_of_apply_eq_smul [Nonempty ι] [DecidableEq ι]
    {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSchwartzDensity ρ) {ψ : L2 ι} {p : ℂ} (hp : p ≠ 0)
    (h : ρ ψ = p • ψ) : ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ψ := by
  obtain ⟨f, hf⟩ := exists_toLp_eq_apply hρ.1.nonneg hρ.2 ψ
  refine ⟨p⁻¹ • f, ?_⟩
  change toLpCLM ℂ ℂ 2 volume (p⁻¹ • f) = ψ
  rw [map_smul]
  change p⁻¹ • f.toLp 2 volume = ψ
  rw [hf, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-! ### Item 2: the weights -/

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

variable [Nonempty ι]

omit [Nonempty ι] in
/-- `∑_α |⟨h_α, x⟩|² = ‖x‖²`. -/
lemma hasSum_norm_inner_hermitePiBasis_sq (x : L2 ι) :
    HasSum (fun α => ‖⟪hermitePiBasis α, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := hermitePiBasis.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.hasSum_ofReal.1 ?_
  push_cast
  refine h.congr_fun fun α => ?_
  rw [← inner_conj_symm x (hermitePiBasis α), Complex.conj_mul']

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

/-- **Corollary 5, item 2.** The weights of a Schwartz ensemble fall off faster than every power:
for every `k` there is a `C` such that `n ≥ 1` orthonormal eigenvectors have weights at least `p`
only if `p ≤ C n^{-k}`. -/
theorem IsSchwartzDensity.exists_weight_le {ρ : L2 ι →L[ℂ] L2 ι} (hρ : IsSchwartzDensity ρ)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type*} (s : Finset κ) (e : κ → L2 ι) (q : κ → ℝ) (p : ℝ),
      s.Nonempty → Orthonormal ℂ e → (∀ i ∈ s, ρ (e i) = (q i : ℂ) • e i) → (∀ i ∈ s, p ≤ q i) →
        p * (s.card : ℝ) ^ k ≤ C := by
  -- `u α = ν_α^{2d}`, `w α = ⟨h_α, ρ h_α⟩`
  set u : (ι → ℕ) → ℝ := fun α => oscillatorEigenvalue ι α ^ (2 * Fintype.card ι) with hu
  set w : (ι → ℕ) → ℝ := fun α => (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re
  have hu0 : ∀ α, 0 < u α := fun α => pow_pos (oscillatorEigenvalue_pos α) _
  have hw0 : ∀ α, 0 ≤ w α := fun α => ContinuousLinearMap.re_inner_apply_nonneg hρ.1.nonneg _
  have hsZ : Summable fun α => (u α)⁻¹ :=
    summable_of_eigenvalue_pow_mul_le (fun α => (inv_pos.2 (hu0 α)).le) (C := 1) fun α =>
      (mul_inv_cancel₀ (hu0 α).ne').le
  have hsM : Summable fun α => u α ^ k * w α := by
    refine (ENNReal.summable_toReal (hρ.2 (2 * Fintype.card ι * k))).congr fun α => ?_
    have h0 := pow_nonneg (oscillatorEigenvalue_nonneg (ι := ι) α) (2 * Fintype.card ι * k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (hw0 α), hu, pow_mul]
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
  set S : (ι → ℕ) → ℝ := fun α => ∑ i ∈ s, ‖⟪hermitePiBasis α, e i⟫_ℂ‖ ^ 2
  have hS0 : ∀ α, 0 ≤ S α := fun α => Finset.sum_nonneg fun i _ => by positivity
  have hS1 : ∀ α, S α ≤ 1 := fun α => by
    have := he.sum_inner_products_le (s := s) (hermitePiBasis α)
    rw [hermitePiBasis.orthonormal.1 α, one_pow] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
  have hSw : ∀ α, S α ≤ w α / p := fun α => by
    rw [le_div_iff₀' hp]
    exact mul_sum_norm_inner_sq_le hρ.1.nonneg s he hq h _
  have hSn : HasSum S s.card := by
    have := hasSum_sum (s := s) fun i _ => hasSum_norm_inner_hermitePiBasis_sq (e i)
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

/-- **Corollary 5, item 2**, for a sequence: if `e₀, e₁, …` are orthonormal eigenvectors of a
Schwartz ensemble with weights `p₀ ≥ p₁ ≥ …`, then `pᵢ ≤ C (i+1)^{-k}`, with a `C` that depends only on the
ensemble and on `k`. -/
theorem IsSchwartzDensity.exists_antitone_weight_le {ρ : L2 ι →L[ℂ] L2 ι}
    (hρ : IsSchwartzDensity ρ) (k : ℕ) : ∃ C : ℝ, ∀ (e : ℕ → L2 ι) (p : ℕ → ℝ),
      Orthonormal ℂ e → (∀ i, ρ (e i) = (p i : ℂ) • e i) → Antitone p →
        ∀ i, p i ≤ C / ((i : ℝ) + 1) ^ k := by
  obtain ⟨C, -, hC⟩ := hρ.exists_weight_le k
  refine ⟨C, fun e p he h hp i => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have := hC (Finset.range (i + 1)) e p (p i) ⟨0, by simp⟩ he (fun j _ => h j) fun j hj =>
    hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  simpa using this

/-! ### Item 3: weight zero -/

variable [DecidableEq ι]

/-- There are vectors of `L²(ℝᵈ)` that are not Schwartz functions: the coefficients
`(1 + |α|)^{-2d}` are square-summable, but do not decrease rapidly. -/
theorem exists_forall_toLp_ne : ∃ g : L2 ι, ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 ≠ g := by
  set u : (ι → ℕ) → ℝ := fun α => oscillatorEigenvalue ι α ^ (2 * Fintype.card ι)
  have hu0 : ∀ α, 0 < u α := fun α => pow_pos (oscillatorEigenvalue_pos α) _
  have hs : Summable fun α => (u α)⁻¹ ^ 2 := by
    refine summable_of_eigenvalue_pow_mul_le (fun α => by positivity)
      (C := (2 / Fintype.card ι) ^ (2 * Fintype.card ι)) fun α => ?_
    have h1 := oscillatorEigenvalue_pow_le (Nat.zero_le (2 * Fintype.card ι)) α
    rw [pow_zero, Nat.sub_zero] at h1
    change u α * (u α)⁻¹ ^ 2 ≤ _
    rw [sq, ← mul_assoc, mul_inv_cancel₀ (hu0 α).ne', one_mul, inv_le_iff_one_le_mul₀ (hu0 α)]
    exact h1
  have hmem : Memℓp (fun α => (((u α)⁻¹ : ℝ) : ℂ)) 2 := by
    refine memℓp_gen ?_
    simpa [Complex.norm_real, abs_of_pos (hu0 _)] using hs
  refine ⟨hermitePiBasis.repr.symm ⟨_, hmem⟩, fun f hf => ?_⟩
  obtain ⟨C, hC⟩ := (exists_toLp_eq_iff_pow_mul_le _).1 ⟨f, hf⟩ (2 * Fintype.card ι + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have h1 := hC fun _ => N
  have h2 : ⟪hermitePiBasis (fun _ => N), hermitePiBasis.repr.symm ⟨_, hmem⟩⟫_ℂ =
      (((u fun _ => N)⁻¹ : ℝ) : ℂ) := by
    rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [h2, Complex.norm_of_nonneg (inv_pos.2 (hu0 _)).le, pow_succ, mul_right_comm,
    mul_inv_cancel₀ (hu0 _).ne', one_mul] at h1
  have h3 : (N : ℝ) ≤ oscillatorEigenvalue ι fun _ => N := by
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    simp only [oscillatorEigenvalue, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  linarith

/-- **Corollary 5, item 3.** Eigenvectors of a Schwartz ensemble with weight zero need not be
Schwartz functions: for every pure state `|φ⟩⟨φ|` of the Schwartz space there is a unit vector `ψ`
with `|φ⟩⟨φ| ψ = 0` that is not a Schwartz function. -/
theorem exists_proj_apply_eq_zero_and_forall_toLp_ne (φ : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hφ : ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ = 1) :
    ∃ ψ : L2 ι, ‖ψ‖ = 1 ∧ Wigner.proj (φ.toLp 2) ψ = 0 ∧
      ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 ≠ ψ := by
  obtain ⟨g, hg⟩ := exists_forall_toLp_ne (ι := ι)
  set φ' : L2 ι := φ.toLp 2 with hφ'
  set χ := g - ⟪φ', g⟫_ℂ • φ' with hχ
  have hg' : g = χ + ⟪φ', g⟫_ℂ • φ' := by rw [hχ, sub_add_cancel]
  -- `χ` and its multiples are not Schwartz functions
  have key : ∀ (c : ℂ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)), χ ≠ c • f.toLp 2 := fun c f hf =>
    hg (c • f + ⟪φ', g⟫_ℂ • φ) <|
      calc (c • f + ⟪φ', g⟫_ℂ • φ).toLp 2 (volume : Measure (EuclideanSpace ℝ ι))
          = c • f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)) + ⟪φ', g⟫_ℂ • φ' := rfl
        _ = g := by rw [← hf, ← hg']
  have hχ0 : χ ≠ 0 := fun h0 => key 0 φ (by rw [h0, zero_smul])
  have hn : (‖χ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hχ0
  refine ⟨(‖χ‖ : ℂ)⁻¹ • χ, ?_, ?_, fun f hf => key ‖χ‖ f ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hχ0)]
  · have h0 : ⟪φ', χ⟫_ℂ = 0 := by
      rw [hχ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
      simp
    rw [Wigner.proj, rankOne_apply, inner_smul_right, h0, mul_zero, zero_smul]
  · rw [hf, smul_smul, mul_inv_cancel₀ hn, one_smul]

end SchwartzEnsembles
