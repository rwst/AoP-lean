/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteOscillator

/-!
# The powers of the oscillator generate the topology of the Schwartz space

Let `H = ½ ∑ᵢ (xᵢ² - ∂ᵢ²)` be the harmonic oscillator on `𝓢(ℝ^ι)`, `ι` nonempty
(`SchwartzMap.oscillatorCLM`). The norms `f ↦ ‖H^k f‖_{L²}` generate the topology of `𝓢(ℝ^ι)`
(B. Simon 1971). Since `H ≥ dim/2`, they are ordered up to constants:
`‖H^j f‖ ≤ (2/dim)^{k-j} ‖H^k f‖` for `j ≤ k`. So a seminorm is continuous iff it is bounded by a
single one of them.

## Main definitions

* `SchwartzMap.oscillatorSeminorm k`: the seminorm `f ↦ ‖H^k f‖_{L²}`.

## Main results

* `SchwartzMap.tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq`: `‖H^k f‖² = ∑_α λ_α^{2k} |c_α(f)|²`;
* `SchwartzMap.withSeminorms_oscillatorSeminorm`: these seminorms generate the topology;
* `SchwartzMap.exists_le_oscillatorSeminorm`: a continuous seminorm is bounded by one of them;
* `SchwartzMap.exists_toLp_eq_iff_pow_mul_le`: a vector `g` of `L²(ℝ^ι)` is a Schwartz function iff
  `sup_α λ_α^k |⟪h_α, g⟫| < ∞` for every `k`;
* `SchwartzMap.summable_of_eigenvalue_pow_mul_le`: `∑_α λ_α^{-2 dim} < ∞`, as a criterion for
  summability.

## References

* B. Simon, Distributions and their Hermite expansions, J. Math. Phys. 12 (1971) 140–148.
-/

open MeasureTheory
open scoped SchwartzMap InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace SchwartzMap

variable {ι : Type*} [Fintype ι]

local notation "𝓗" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))

lemma oscillatorEigenvalue_pos [Nonempty ι] (α : ι → ℕ) : 0 < oscillatorEigenvalue ι α := by
  have h1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold oscillatorEigenvalue
  positivity

lemma card_div_two_le_oscillatorEigenvalue (α : ι → ℕ) :
    (Fintype.card ι : ℝ) / 2 ≤ oscillatorEigenvalue ι α := by
  unfold oscillatorEigenvalue
  have : (0 : ℝ) ≤ ∑ i, (α i : ℝ) := by positivity
  linarith

/-- `λ^j ≤ (2/dim)^{k-j} λ^k` for the eigenvalues `λ = |α| + dim/2` and `j ≤ k`. -/
lemma oscillatorEigenvalue_pow_le [Nonempty ι] {j k : ℕ} (hjk : j ≤ k) (α : ι → ℕ) :
    oscillatorEigenvalue ι α ^ j ≤
      (2 / Fintype.card ι : ℝ) ^ (k - j) * oscillatorEigenvalue ι α ^ k := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : 1 ≤ 2 / Fintype.card ι * oscillatorEigenvalue ι α := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith [card_div_two_le_oscillatorEigenvalue α]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left, pow_add, mul_left_comm, ← mul_pow]
  exact le_mul_of_one_le_right (pow_nonneg (oscillatorEigenvalue_nonneg α) _) (one_le_pow₀ h1)

variable [DecidableEq ι]

/-- `c_α(H^k f) = λ_α^k c_α(f)`. -/
lemma hermiteCoeff_oscillatorCLM_pow (k : ℕ) (α : ι → ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    hermiteCoeff α ((oscillatorCLM ^ k) f) =
      (oscillatorEigenvalue ι α : ℂ) ^ k * hermiteCoeff α f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hermiteCoeff_oscillatorCLM, ih]
    ring

omit [DecidableEq ι] in
/-- Parseval's identity for a Schwartz function. -/
lemma tsum_enorm_hermiteCoeff_sq (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∑' α, ‖hermiteCoeff α f‖ₑ ^ 2 = ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ₑ ^ 2 := by
  simpa [hermiteCoeff_apply] using (hermitePiBasis (ι := ι)).tsum_eNorm_inner_sq (f.toLp 2)

/-- The seminorm `f ↦ ‖H^k f‖_{L²}` of the harmonic oscillator `H`. -/
def oscillatorSeminorm (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Seminorm ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (normSeminorm ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))).comp
    ((toLpCLM ℂ ℂ 2 volume).comp (oscillatorCLM ^ k)).toLinearMap

lemma oscillatorSeminorm_apply (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    oscillatorSeminorm ι k f =
      ‖((oscillatorCLM ^ k) f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ :=
  rfl

lemma continuous_oscillatorSeminorm (k : ℕ) : Continuous (oscillatorSeminorm ι k) :=
  ((toLpCLM ℂ ℂ 2 volume).comp (oscillatorCLM ^ k)).continuous.norm

/-- `‖H^k f‖² = ∑_α λ_α^{2k} |c_α(f)|²`. -/
theorem tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∑' α, ENNReal.ofReal (oscillatorEigenvalue ι α ^ (2 * k)) * ‖hermiteCoeff α f‖ₑ ^ 2 =
      ENNReal.ofReal (oscillatorSeminorm ι k f ^ 2) := by
  rw [oscillatorSeminorm_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← tsum_enorm_hermiteCoeff_sq]
  refine tsum_congr fun α => ?_
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  rw [hermiteCoeff_oscillatorCLM_pow, eNorm_mul, mul_pow, ← Complex.ofReal_pow, pow_mul',
    ENNReal.ofReal_pow (by positivity), ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `‖H^j f‖ ≤ (2/dim)^{k-j} ‖H^k f‖` for `j ≤ k`. -/
theorem oscillatorSeminorm_le [Nonempty ι] {j k : ℕ} (hjk : j ≤ k)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    oscillatorSeminorm ι j f ≤ (2 / Fintype.card ι : ℝ) ^ (k - j) * oscillatorSeminorm ι k f := by
  have hk : 0 ≤ oscillatorSeminorm ι k f := apply_nonneg _ _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
    ← tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq,
    ← tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [pow_mul', pow_mul', ← mul_pow]
  have := oscillatorEigenvalue_nonneg (ι := ι) α
  exact pow_le_pow_left₀ (by positivity) (oscillatorEigenvalue_pow_le hjk α) 2

/-- `λ_α^k |c_α(f)| ≤ ‖H^k f‖`. -/
lemma eigenvalue_pow_mul_norm_hermiteCoeff_le (k : ℕ) (α : ι → ℕ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    oscillatorEigenvalue ι α ^ k * ‖hermiteCoeff α f‖ ≤ oscillatorSeminorm ι k f := by
  have h1 : ‖hermiteCoeff α ((oscillatorCLM ^ k) f)‖ ≤ oscillatorSeminorm ι k f := by
    rw [hermiteCoeff_apply, oscillatorSeminorm_apply]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [hermitePiBasis.orthonormal.1 α, one_mul]
  rwa [hermiteCoeff_oscillatorCLM_pow, norm_mul, norm_pow,
    Complex.norm_of_nonneg (oscillatorEigenvalue_nonneg α)] at h1

/-- The weighted supremum of the Hermite coefficients is bounded by the oscillator seminorm. -/
lemma hermiteNorm_le_oscillatorSeminorm [Nonempty ι] (K : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    hermiteNorm K f ≤ ENNReal.ofReal (2 ^ K * oscillatorSeminorm ι K f) := by
  refine iSup_le fun α => ?_
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  have h1 := eigenvalue_pow_mul_norm_hermiteCoeff_le K α f
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (hermiteWeight α : ℝ) ^ K * ‖hermiteCoeff α f‖
      ≤ (2 * oscillatorEigenvalue ι α) ^ K * ‖hermiteCoeff α f‖ := by
        gcongr
        exact hermiteWeight_le_two_mul α
    _ = 2 ^ K * (oscillatorEigenvalue ι α ^ K * ‖hermiteCoeff α f‖) := by ring
    _ ≤ _ := by gcongr

/-- **The norms `‖H^k f‖` generate the topology of the Schwartz space.** -/
theorem withSeminorms_oscillatorSeminorm [Nonempty ι] :
    WithSeminorms (oscillatorSeminorm ι) := by
  refine (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι) ℂ).congr ?_ ?_
  · intro k
    obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ _ ℂ)
      (oscillatorSeminorm ι k) (continuous_oscillatorSeminorm k)
    exact ⟨s, C, h⟩
  · rintro ⟨k, m⟩
    obtain ⟨C, hC, h⟩ := exists_seminorm_le_hermiteNorm (ι := ι) k m
    set K := 2 * Fintype.card ι + k + m
    refine ⟨{K}, C.toNNReal * 2 ^ K, fun f => ?_⟩
    rw [Finset.sup_singleton]
    change SchwartzMap.seminorm ℂ k m f ≤ (C.toReal * 2 ^ K) * oscillatorSeminorm ι K f
    have h0 : 0 ≤ oscillatorSeminorm ι K f := apply_nonneg _ _
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_assoc,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    exact (h f).trans (by gcongr; exact hermiteNorm_le_oscillatorSeminorm K f)

/-- A continuous seminorm on the Schwartz space is bounded by a single `‖H^k f‖`. -/
theorem exists_le_oscillatorSeminorm [Nonempty ι] (q : Seminorm ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hq : Continuous q) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, q f ≤ C * oscillatorSeminorm ι k f := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous withSeminorms_oscillatorSeminorm q hq
  set k := s.sup id
  refine ⟨k, C * ∑ j ∈ s, (2 / Fintype.card ι : ℝ) ^ (k - j), by positivity, fun f => ?_⟩
  refine (h f).trans ?_
  rw [mul_assoc]
  change (C : ℝ) * (s.sup (oscillatorSeminorm ι)) f ≤ _
  gcongr
  refine (Seminorm.finset_sup_apply_le ?_ fun j hj => ?_)
  · exact mul_nonneg (by positivity) (apply_nonneg _ _)
  · refine (oscillatorSeminorm_le (Finset.le_sup (f := id) hj) f).trans ?_
    have h0 : 0 ≤ oscillatorSeminorm ι k f := apply_nonneg _ _
    gcongr
    exact Finset.single_le_sum (f := fun j => (2 / Fintype.card ι : ℝ) ^ (k - j))
      (fun _ _ => by positivity) hj

/-- `H^k h_α = λ_α^k h_α`. -/
lemma toLp_oscillatorCLM_pow_hermitePi (k : ℕ) (α : ι → ℕ) :
    ((oscillatorCLM ^ k) (hermitePi α)).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)) =
      (oscillatorEigenvalue ι α : ℂ) ^ k • hermitePiBasis α := by
  refine eq_of_inner_hermitePiBasis_eq fun β => ?_
  rw [← hermiteCoeff_apply, hermiteCoeff_oscillatorCLM_pow, hermiteCoeff_apply, toLp_hermitePi,
    inner_smul_right]
  rcases eq_or_ne β α with rfl | h
  · rfl
  · rw [hermitePiBasis.orthonormal.2 h, mul_zero, mul_zero]

/-- `‖H^k h_α‖ = λ_α^k`. -/
lemma oscillatorSeminorm_hermitePi (k : ℕ) (α : ι → ℕ) :
    oscillatorSeminorm ι k (hermitePi α) = oscillatorEigenvalue ι α ^ k := by
  rw [oscillatorSeminorm_apply, toLp_oscillatorCLM_pow_hermitePi, norm_smul,
    hermitePiBasis.orthonormal.1 α, mul_one, norm_pow,
    Complex.norm_of_nonneg (oscillatorEigenvalue_nonneg α)]

omit [DecidableEq ι] in
/-- From weights `λ_α` to weights `1 + |α|`. -/
lemma coeffNorm_ne_top_of_pow_mul_le [Nonempty ι] {c : (ι → ℕ) → ℂ} {K : ℕ} {C : ℝ}
    (h : ∀ α, oscillatorEigenvalue ι α ^ K * ‖c α‖ ≤ C) : coeffNorm K c ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ K * C)) (iSup_le fun α => ?_)
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (hermiteWeight α : ℝ) ^ K * ‖c α‖
      ≤ (2 * oscillatorEigenvalue ι α) ^ K * ‖c α‖ := by
        gcongr
        exact hermiteWeight_le_two_mul α
    _ = 2 ^ K * (oscillatorEigenvalue ι α ^ K * ‖c α‖) := by ring
    _ ≤ 2 ^ K * C := by gcongr; exact h α

/-- **The Schwartz functions in `L²(ℝ^ι)`**: `g` is a Schwartz function iff its Hermite
coefficients decrease faster than every power of `λ_α`. -/
theorem exists_toLp_eq_iff_pow_mul_le [Nonempty ι] (g : 𝓗) :
    (∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = g) ↔
      ∀ k : ℕ, ∃ C : ℝ, ∀ α, oscillatorEigenvalue ι α ^ k * ‖⟪hermitePiBasis α, g⟫_ℂ‖ ≤ C := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, rfl⟩ k
    exact ⟨_, fun α => eigenvalue_pow_mul_norm_hermiteCoeff_le k α f⟩
  · refine ⟨hermiteSeries _ fun K => coeffNorm_ne_top_of_pow_mul_le (h K).choose_spec,
      eq_of_inner_hermitePiBasis_eq fun α => ?_⟩
    rw [← hermiteCoeff_apply, hermiteCoeff_hermiteSeries]

omit [DecidableEq ι] in
/-- A family `a_α ≥ 0` with `λ_α^{2 dim} a_α` bounded is summable: `∑_α λ_α^{-2 dim} < ∞`. -/
theorem summable_of_eigenvalue_pow_mul_le [Nonempty ι] {a : (ι → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    {C : ℝ} (h : ∀ α, oscillatorEigenvalue ι α ^ (2 * Fintype.card ι) * a α ≤ C) :
    Summable a := by
  have h1 : coeffNorm (0 + 2 * Fintype.card ι) (fun α => (a α : ℂ)) ≠ ⊤ := by
    rw [zero_add]
    refine coeffNorm_ne_top_of_pow_mul_le (C := C) fun α => ?_
    rw [Complex.norm_of_nonneg (ha α)]
    exact h α
  have h2 := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top tsum_invSq_ne_top) h1)
    (tsum_weight_mul_le 0 fun α => (a α : ℂ))
  refine (ENNReal.summable_toReal h2).congr fun α => ?_
  simp [← ofReal_norm, abs_of_nonneg (ha α), ha α]

end SchwartzMap
