/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.PhaseSpaceReflection
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz
public import SchwartzEnsembles.QuantumVectorSpace.Topology
public import SchwartzEnsembles.WignerFunction

/-!
# The Wigner function at a point

Example 12 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`). With the normalization of "Ensembles for Schwartz spaces"
(`ħ = 1`),

`W_ρ(x₀, k₀) = π^{-d} E[Π | ρ]`,

where `(Π ψ)(x) = e^{2i⟨k₀, x - x₀⟩} ψ(2x₀ - x)` is the reflection about the point `(x₀, k₀)` of
phase space (`QuantumMechanics.reflectionL2`), a self-adjoint unitary with the two values `±1`.
The substitution `x = x₀ - s/2` turns the integral of the Wigner function into
`2ᵈ ⟨ψ, Π ψ⟩` for each state of a decomposition.

So the Wigner function at a point is a bounded observable on `𝓢(ℝᵈ)`, although the density of
positions, its integral over the momenta, is not (Example 11). In particular `W_ρ(x₀, k₀)` does not
depend on the decomposition of `ρ`, at every point (the note "Ensembles for Schwartz spaces" has
this only almost everywhere, `SchwartzEnsembles.wignerFunction_ae_eq`).

## Main results

* `SchwartzEnsembles.hasSum_wignerFunction`: `π^d W(x₀, k₀) = ∑ᵢ pᵢ ⟨ψᵢ, Π ψᵢ⟩`, for every
  decomposition `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` in `L²(ℝᵈ)`;
* `QuantumEnsembles.isObservable_reflection`: `Π` is an observable on `𝓢(ℝᵈ)`;
* `QuantumEnsembles.wignerFunction_eq_expectation`: **Example 12**,
  `W_ρ(x₀, k₀) = π^{-d} E[Π | ρ]` on the ensembles over `𝓢(ℝᵈ)`.
-/

open MeasureTheory QuantumMechanics QuantumVectorSpaces ProbabilisticTheory Module
open scoped InnerProductSpace ComplexConjugate ENNReal Real SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι] (x₀ k₀ : EuclideanSpace ℝ ι)

/-- `∫ G(x₀ - s/2) ds = 2ᵈ ∫ G`. -/
lemma integral_comp_sub_half {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : EuclideanSpace ℝ ι → F) :
    ∫ s, G (x₀ - (2⁻¹ : ℝ) • s) = (2 ^ Fintype.card ι : ℝ) • ∫ x, G x := by
  have h := Measure.integral_comp_smul (μ := volume) (fun s => G (x₀ + s)) (-2⁻¹ : ℝ)
  simp only [neg_smul, ← sub_eq_add_neg, finrank_euclideanSpace] at h
  rw [h, integral_add_left_eq_self (fun s => G s) x₀]
  congr 1
  rw [abs_inv, abs_pow, abs_neg, abs_inv, abs_two, inv_pow, inv_inv]

lemma integrable_comp_sub_half {F : Type*} [NormedAddCommGroup F] {G : EuclideanSpace ℝ ι → F}
    (hG : Integrable G) : Integrable fun s => G (x₀ - (2⁻¹ : ℝ) • s) := by
  have := (hG.comp_add_left x₀).comp_smul (show (-2⁻¹ : ℝ) ≠ 0 by norm_num)
  simpa [Function.comp_def, ← sub_eq_add_neg] using this

/-- The integrand of the Wigner function of one state, after `x = x₀ - s/2`. -/
lemma wignerIntegrand_eq (f : EuclideanSpace ℝ ι → ℂ) (s : EuclideanSpace ℝ ι) :
    f (x₀ + (2⁻¹ : ℝ) • s) * conj (f (x₀ - (2⁻¹ : ℝ) • s)) *
      Complex.exp (-(Complex.I * ⟪k₀, s⟫_ℝ)) =
    (fun x => conj (f x) * reflFun x₀ k₀ f x) (x₀ - (2⁻¹ : ℝ) • s) := by
  simp only [reflFun, reflPhase]
  have h1 : (2 : ℝ) • x₀ - (x₀ - (2⁻¹ : ℝ) • s) = x₀ + (2⁻¹ : ℝ) • s := by module
  have h2 : (2 : ℂ) * (⟪k₀, x₀ - (2⁻¹ : ℝ) • s - x₀⟫_ℝ : ℝ) * Complex.I =
      -(Complex.I * ⟪k₀, s⟫_ℝ) := by
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right]
    push_cast
    ring
  rw [h1, h2]
  ring

variable {κ : Type*} {p : κ → ℝ} {ψ : κ → L2 ι}

/-- **The Wigner function at a point**: `π^d W(x₀, k₀) = ∑ᵢ pᵢ ⟨ψᵢ, Π ψᵢ⟩`, with the reflection `Π`
about `(x₀, k₀)`. -/
theorem hasSum_wignerFunction [Countable κ] (hp : ∀ i, 0 ≤ p i)
    (hfin : ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 ≠ ⊤) :
    HasSum (fun i => (p i : ℂ) * ⟪ψ i, reflectionL2 x₀ k₀ (ψ i)⟫_ℂ)
      ((π ^ Fintype.card ι : ℂ) * wignerFunction p ψ (x₀, k₀)) := by
  set d := Fintype.card ι
  set e : EuclideanSpace ℝ ι → ℂ := fun s => Complex.exp (-(Complex.I * ⟪k₀, s⟫_ℝ))
  set F : κ → EuclideanSpace ℝ ι → ℂ := fun i s =>
    (p i : ℂ) * (ψ i (x₀ + (2⁻¹ : ℝ) • s) * conj (ψ i (x₀ - (2⁻¹ : ℝ) • s))) * e s with hF
  -- one state: `G = conj ψ · Π ψ`
  set G : κ → EuclideanSpace ℝ ι → ℂ := fun i x => conj (ψ i x) * reflFun x₀ k₀ (ψ i) x
  have hGae : ∀ i, G i =ᵐ[volume] fun x => conj (ψ i x) * reflectionL2 x₀ k₀ (ψ i) x := fun i => by
    filter_upwards [coeFn_reflectionL2 x₀ k₀ (ψ i)] with x hx
    simp only [G, hx]
  have hGi : ∀ i, Integrable (G i) := fun i =>
    (integrable_conj_mul (ψ i) (reflectionL2 x₀ k₀ (ψ i))).congr (hGae i).symm
  have hG : ∀ i, ∫ x, G i x = ⟪ψ i, reflectionL2 x₀ k₀ (ψ i)⟫_ℂ := fun i => by
    rw [integral_congr_ae (hGae i), integral_conj_mul]
  have hFG : ∀ i, F i = fun s => (p i : ℂ) * G i (x₀ - (2⁻¹ : ℝ) • s) := fun i => by
    funext s
    simp only [hF, G]
    rw [mul_assoc, wignerIntegrand_eq]
  have hFi : ∀ i, Integrable (F i) := fun i => by
    rw [hFG]; exact (integrable_comp_sub_half x₀ (hGi i)).const_mul _
  have hFint : ∀ i, ∫ s, F i s = (2 ^ d : ℂ) * ((p i : ℂ) * ⟪ψ i, reflectionL2 x₀ k₀ (ψ i)⟫_ℂ) :=
    fun i => by
      rw [hFG, integral_const_mul, integral_comp_sub_half, hG, Complex.real_smul]
      push_cast; ring
  -- summability of the norms
  have hs : Summable fun i => p i * ‖ψ i‖ ^ 2 := by
    refine (summable_iff_tsum_ofReal_ne_top fun i => mul_nonneg (hp i) (by positivity)).2 ?_
    simpa only [ENNReal.ofReal_mul (hp _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      using hfin
  have hn : Summable fun i => ∫ s, ‖F i s‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun s => norm_nonneg _)
      (fun i => ?_) (hs.mul_left (2 ^ d))
    have h1 : (fun s => ‖F i s‖) = fun s => p i * ‖G i (x₀ - (2⁻¹ : ℝ) • s)‖ := by
      rw [hFG]; funext s; rw [norm_mul, Complex.norm_of_nonneg (hp i)]
    rw [h1, integral_const_mul, integral_comp_sub_half (G := fun x => ‖G i x‖), smul_eq_mul]
    have h2 : ∫ x, ‖G i x‖ ≤ ‖ψ i‖ ^ 2 := by
      have h3 := integral_congr_ae ((hGae i).fun_comp norm)
      simp only [Function.comp_def] at h3
      rw [h3]
      simp only [norm_mul, RCLike.norm_conj]
      refine (integral_norm_mul_norm_le _ _).trans ?_
      rw [norm_reflectionL2, sq]
    calc p i * (2 ^ d * ∫ x, ‖G i x‖) ≤ p i * (2 ^ d * ‖ψ i‖ ^ 2) := by gcongr; exact hp i
      _ = 2 ^ d * (p i * ‖ψ i‖ ^ 2) := by ring
  have h := hasSum_integral_of_summable_integral_norm hFi hn
  simp only [hFint] at h
  have hW : ∫ s, ∑' i, F i s =
      (2 * π) ^ d * wignerFunction p ψ (x₀, k₀) := by
    have hπ : ((2 * π) ^ d : ℂ) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    rw [wignerFunction_apply, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [hF, e, densityMatrix, ← tsum_mul_right]
  rw [hW] at h
  have h2 : (2 ^ d : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 := h.mul_left ((2 ^ d : ℂ)⁻¹)
  simp only [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h4
  convert h4 using 1
  rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

end SchwartzEnsembles

namespace QuantumEnsembles

open SchwartzEnsembles

variable {n : ℕ} (x₀ k₀ : EuclideanSpace ℝ (Fin n))

/-- The reflection `Π` about `(x₀, k₀)` on `V = 𝓢(ℝⁿ)`, as a map `V → L²(ℝⁿ)`. -/
abbrev reflectionObs : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] L2 (Fin n) :=
  (reflectionL2 x₀ k₀).toLinearMap ∘ₗ schwartzInclusion n

/-- **`Π` is a bounded observable on `𝓢(ℝⁿ)`.** -/
theorem isObservable_reflection : IsObservable (schwartzInclusion n) (reflectionObs x₀ k₀) :=
  fun _ _ => (inner_reflectionL2_left x₀ k₀ _ _).symm

/-- **Example 12.** `W_ρ(x₀, k₀) = π^{-n} E[Π | ρ]` for the ensembles over `𝓢(ℝⁿ)`, in every
decomposition `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` with `ψᵢ ∈ 𝓢(ℝⁿ)`. -/
theorem wignerFunction_eq_expectation {ħ : ℝ} (hħ : ħ ≠ 0)
    (ρ : Ensembles (schwartzInclusion n) (obsN n ħ)) {κ : Type*} [Countable κ] {p : κ → ℝ}
    {v : κ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hp : ∀ i, 0 ≤ p i)
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (schwartzInclusion n (v i)) x) (ρ.1 x)) :
    wignerFunction p (fun i => schwartzInclusion n (v i)) (x₀, k₀) =
      ((π ^ n : ℂ))⁻¹ * expectation (schwartzInclusion n) (reflectionObs x₀ k₀) ρ.1 := by
  have h := isStateSpace_schwartz n hħ
  have h1 := h.hasSum_expectation ρ.2 (one_mem _) (B := reflectionObs x₀ k₀)
    (fun w => by simp [norm_reflectionL2]) hp hdec
  have hfin := tsum_weight_mul_enorm_sq ρ.2.1 hp hdec
  have h2 := hasSum_wignerFunction x₀ k₀ hp (hfin ▸ ENNReal.one_ne_top)
  rw [Fintype.card_fin] at h2
  rw [h1.unique h2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)), one_mul]

end QuantumEnsembles
