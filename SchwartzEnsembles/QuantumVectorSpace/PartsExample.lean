/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.HiddenPhase

/-!
# The means of the parts of a difference are not bounded by the means of the ensembles

The example after Lemma 3 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `e₀, e₁` be orthonormal eigenvectors of an observable `N`
with the eigenvalues `ν₀, ν₁`, let `c, s ≥ 0` with `c² + s² = 1`, and let `ρ, σ` be the pure
ensembles of `c e₀ ± s e₁`. Then

* `(ρ - σ)₊ = 2 c s |χ⟩⟨χ|` with `χ = (e₀ + e₁)/√2`, so `E[N | (ρ - σ)₊] = c s (ν₀ + ν₁)`;
* `E[N | ρ] = E[N | σ] = c² ν₀ + s² ν₁`.

For `c² = ν₁/(ν₀ + ν₁)` the ratio `E[N | (ρ - σ)₊] / (E[N | ρ] + E[N | σ])` is
`(ν₀ + ν₁)/(4 √(ν₀ ν₁))`. For the oscillator levels `ν₀ = 1/2`, `νₙ = n + 1/2` it grows without
limit. So the bound of Lemma 3 cannot be replaced by the means of `ρ` and `σ`.

## Main results

* `posPart_proj_sub_proj`: `(|c e₀ + s e₁⟩⟨…| - |c e₀ - s e₁⟩⟨…|)₊ = c s |e₀ + e₁⟩⟨e₀ + e₁|`;
* `IsStateSpace.expectation_parts`: the averages of `N`;
* `parts_ratio`: the ratio;
* `tendsto_parts_ratio`: it grows without limit for the oscillator.
-/

open QuantumMechanics QuantumVectorSpaces Filter Topology
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e₀ e₁ : H}

/-- **The positive part of a difference of two pure states**:
`(|c e₀ + s e₁⟩⟨…| - |c e₀ - s e₁⟩⟨…|)₊ = c s |e₀ + e₁⟩⟨e₀ + e₁|`. -/
theorem posPart_proj_sub_proj (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) :
    (Wigner.proj ((c : ℂ) • e₀ + (s : ℂ) • e₁) - Wigner.proj ((c : ℂ) • e₀ - (s : ℂ) • e₁))⁺ =
      ((c * s : ℝ) : ℂ) • Wigner.proj (e₀ + e₁) := by
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₀]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; norm_num
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hsub :
      Wigner.proj ((c : ℂ) • e₀ + (s : ℂ) • e₁) - Wigner.proj ((c : ℂ) • e₀ - (s : ℂ) • e₁) =
      ((c * s : ℝ) : ℂ) • Wigner.proj (e₀ + e₁) - ((c * s : ℝ) : ℂ) • Wigner.proj (e₀ - e₁) := by
    ext x
    simp only [sub_apply, smul_apply, Wigner.proj_apply,
      inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
    module
  have hmul : (((c * s : ℝ) : ℂ) • Wigner.proj (e₀ + e₁)) *
      (((c * s : ℝ) : ℂ) • Wigner.proj (e₀ - e₁)) = 0 := by
    ext x
    simp only [mul_apply_eq_comp, smul_apply, Wigner.proj_apply, zero_apply, map_smul,
      inner_add_left, inner_sub_left, inner_sub_right, h00, h11, h01, h10]
    module
  have hb : 0 ≤ ((c * s : ℝ) : ℂ) • Wigner.proj (e₀ + e₁) := by
    rw [Complex.coe_smul]; exact smul_nonneg hcs (proj_nonneg _)
  have hc' : 0 ≤ ((c * s : ℝ) : ℂ) • Wigner.proj (e₀ - e₁) := by
    rw [Complex.coe_smul]; exact smul_nonneg hcs (proj_nonneg _)
  exact (CFC.posPart_negPart_unique hsub hmul hb hc').1

end Hilbert

/-- **The ratio**: for `c² = ν₁/(ν₀ + ν₁)` and `s² = ν₀/(ν₀ + ν₁)`,
`c s (ν₀ + ν₁) / (2 (c² ν₀ + s² ν₁)) = (ν₀ + ν₁)/(4 √(ν₀ ν₁))`. -/
theorem parts_ratio {ν₀ ν₁ : ℝ} (h₀ : 0 < ν₀) (h₁ : 0 < ν₁) :
    √(ν₁ / (ν₀ + ν₁)) * √(ν₀ / (ν₀ + ν₁)) * (ν₀ + ν₁) /
        (2 * (√(ν₁ / (ν₀ + ν₁)) ^ 2 * ν₀ + √(ν₀ / (ν₀ + ν₁)) ^ 2 * ν₁)) =
      (ν₀ + ν₁) / (4 * √(ν₀ * ν₁)) := by
  have hs : 0 < ν₀ + ν₁ := by positivity
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.sqrt_mul (by positivity),
    div_mul_div_comm, mul_comm ν₁, ← sq,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]
  have hq : 0 < √(ν₀ * ν₁) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(ν₀ * ν₁) ^ 2 = ν₀ * ν₁ := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsq]
  ring

/-- **The ratio grows without limit** for the oscillator levels `ν₀ = 1/2`, `νₙ = n + 1/2`. -/
theorem tendsto_parts_ratio :
    Tendsto (fun n : ℕ => (1 / 2 + (n + 1 / 2)) / (4 * √(1 / 2 * (n + 1 / 2)))) atTop atTop := by
  have key : ∀ n : ℕ, √((n : ℝ) + 1 / 2) / (4 * √(1 / 2)) ≤
      (1 / 2 + (n + 1 / 2)) / (4 * √(1 / 2 * (n + 1 / 2))) := fun n => by
    have ha : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hsa : 0 < √((n : ℝ) + 1 / 2) := Real.sqrt_pos.2 ha
    have h2 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [Real.sqrt_mul (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    have : √((n : ℝ) + 1 / 2) * √((n : ℝ) + 1 / 2) = n + 1 / 2 :=
      Real.mul_self_sqrt ha.le
    nlinarith [mul_pos h2 hsa]
  refine tendsto_atTop_mono key ?_
  refine Tendsto.atTop_div_const (by positivity) ?_
  exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-! ### The averages of `N` -/

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- **The averages of `N`** in the two pure ensembles `ρ, σ` of `c e₀ ± s e₁` and in the pure
ensemble of `χ = (e₀ + e₁)/√2`, for orthonormal eigenvectors `e₀ = j v₀`, `e₁ = j v₁` of an
observable `N`: `E[N | ρ] = E[N | σ] = c² ν₀ + s² ν₁` and `E[N | χ] = (ν₀ + ν₁)/2`. -/
theorem IsStateSpace.expectation_parts (h : IsStateSpace j X) {N : V →ₗ[ℂ] H}
    (hN : IsObservable j N) {v₀ v₁ : V} (h₀ : ‖j v₀‖ = 1) (h₁ : ‖j v₁‖ = 1)
    (h01 : ⟪j v₀, j v₁⟫_ℂ = 0) {ν₀ ν₁ : ℝ} (hN₀ : N v₀ = (ν₀ : ℂ) • j v₀)
    (hN₁ : N v₁ = (ν₁ : ℂ) • j v₁) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    expectation j N (Wigner.proj (j ((c : ℂ) • v₀ + (s : ℂ) • v₁))) = c ^ 2 * ν₀ + s ^ 2 * ν₁ ∧
    expectation j N (Wigner.proj (j ((c : ℂ) • v₀ - (s : ℂ) • v₁))) = c ^ 2 * ν₀ + s ^ 2 * ν₁ ∧
    expectation j N (Wigner.proj (j (((√2 : ℝ) : ℂ)⁻¹ • (v₀ + v₁)))) = (ν₀ + ν₁) / 2 := by
  obtain ⟨B, hB, hNB⟩ := hN.exists_norm_le h
  have h10 : ⟪j v₁, j v₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h00 : ⟪j v₀, j v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₀]; norm_num
  have h11 : ⟪j v₁, j v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; norm_num
  have hnorm : ∀ a b : ℂ, ⟪j (a • v₀ + b • v₁), j (a • v₀ + b • v₁)⟫_ℂ =
      conj a * a + conj b * b := fun a b => by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h00, h11, h01, h10]
    ring
  have hexp : ∀ a b : ℂ, ⟪j (a • v₀ + b • v₁), N (a • v₀ + b • v₁)⟫_ℂ =
      conj a * a * ν₀ + conj b * b * ν₁ := fun a b => by
    simp only [map_add, map_smul, hN₀, hN₁, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h00, h11, h01, h10]
    ring
  have hunit : ∀ a b : ℂ, conj a * a + conj b * b = 1 → ‖j (a • v₀ + b • v₁)‖ = 1 :=
    fun a b hab => by
      have := hnorm a b
      rw [hab] at this
      have h2 : ‖j (a • v₀ + b • v₁)‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), this]
        simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hreal : ∀ x : ℝ, conj (x : ℂ) * x = ((x ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.conj_ofReal]; push_cast; ring
  have hcs' : conj (c : ℂ) * c + conj (s : ℂ) * s = 1 := by
    rw [hreal, hreal]; exact_mod_cast hcs
  have hcs'' : conj (c : ℂ) * c + conj (-(s : ℂ)) * -(s : ℂ) = 1 := by
    rw [map_neg, neg_mul_neg]; exact hcs'
  have hr : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hχ : conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ +
      conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 := by
    rw [← Complex.ofReal_inv, hreal, inv_pow, hr]; norm_num
  have hχv : ((√2 : ℝ) : ℂ)⁻¹ • (v₀ + v₁) =
      ((√2 : ℝ) : ℂ)⁻¹ • v₀ + ((√2 : ℝ) : ℂ)⁻¹ • v₁ := smul_add _ _ _
  have hsub : (c : ℂ) • v₀ - (s : ℂ) • v₁ = (c : ℂ) • v₀ + (-(s : ℂ)) • v₁ := by
    rw [neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.expectation_proj_apply (hunit _ _ hcs') hB hNB, hexp, hreal, hreal]; push_cast; ring
  · rw [hsub, h.expectation_proj_apply (hunit _ _ hcs'') hB hNB, hexp, map_neg, neg_mul_neg,
      hreal, hreal]; push_cast; ring
  · rw [hχv, h.expectation_proj_apply (hunit _ _ hχ) hB hNB, hexp, ← Complex.ofReal_inv, hreal,
      inv_pow, hr]
    push_cast; ring

end QuantumEnsembles
