/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.FormOperator
public import SchwartzEnsembles.QuantumVectorSpace.PositionDensity

/-!
# The density at a point as a mean of energies

Example 11 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`), second part. A free particle of mass `m` on the line, with a
repulsive point interaction of strength `g ≥ 0` at `x₀`:

`H_g = P²/2m + g δ(x - x₀)`,

the self-adjoint operator of the form `‖P ψ‖² / 2m + g |ψ(x₀)|²` (`formHamiltonian` with
`A₀ = P / √(2m)` and `e(ψ) = √g ψ(x₀)`). `H_0` is the free Hamiltonian, with
`E[H_0 | ρ] = E[P² | ρ] / 2m`.

* `ρ(x₀, x₀) = (E[H_g | ρ] - E[H_0 | ρ]) / g`: the density at `x₀` is the increase of the mean
  energy per strength of the interaction;
* a Schwartz function with `ψ(x₀) ≠ 0` is not in the domain of `H_g` (the note: the domain has a
  kink at `x₀`). Here this follows from the form: `ψ ∈ D(H_g)` would make `ψ ↦ ψ(x₀)` a vector of
  `L²`;
* so the mean square of `H_g` is infinite on every ensemble with `ρ(x₀, x₀) ≠ 0`.

## Main results

* `QuantumEnsembles.positionDensity_eq_div`: `ρ(x₀, x₀) = (E[H_g | ρ] - E[H_0 | ρ]) / g`;
* `QuantumEnsembles.notMem_domain_pointHamiltonian`: `ψ(x₀) ≠ 0` gives `ψ ∉ D(H_g)`;
* `QuantumEnsembles.lintegral_sq_pointRV`: the mean square of `H_g` is infinite.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory MeasureTheory
open SchwartzMap SchwartzEnsembles
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {ħ : ℝ} (m g : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))

/-- `A₀ = P / √(2m)`. -/
def kineticRoot (ħ m : ℝ) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  ((√(2 * m))⁻¹ : ℂ) • momOpN 1 ħ 0

/-- `e(ψ) = √g ψ(x₀)`. -/
def pointFunctional : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] ℂ := (√g : ℂ) • evalAt x₀

/-- **The Hamiltonian** `H_g = P²/2m + g δ(x - x₀)`, as the operator of its form. -/
abbrev pointHamiltonian (ħ m : ℝ) : L2 (Fin 1) →ₗ.[ℂ] L2 (Fin 1) :=
  formHamiltonian (schwartzInclusion 1) (kineticRoot ħ m) (pointFunctional g x₀)

lemma kineticRoot_mem_algebra : kineticRoot ħ m ∈ algebra (obsN 1 ħ) :=
  Subalgebra.smul_mem _ momOpN_mem_algebra _

variable {m g} (hħ : ħ ≠ 0)
include hħ

lemma kineticRoot_symm (v w : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ⟪schwartzInclusion 1 (kineticRoot ħ m v), schwartzInclusion 1 w⟫_ℂ =
      ⟪schwartzInclusion 1 v, schwartzInclusion 1 (kineticRoot ħ m w)⟫_ℂ := by
  have h := (isStateSpace_schwartz 1 hħ).inner_obs (.mom 0) v w
  simp only [kineticRoot, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right]
  rw [show (obsN 1 ħ) (.mom 0) = momOpN 1 ħ 0 from rfl] at h
  rw [h, ← Complex.ofReal_inv, Complex.conj_ofReal]

lemma norm_pointFunctional_sq_le (hm : 0 < m) (hg : 0 ≤ g) :
    ∃ c : ℝ, ∀ v, ‖pointFunctional g x₀ v‖ ^ 2 ≤
      c * (‖schwartzInclusion 1 v‖ * ‖schwartzInclusion 1 (kineticRoot ħ m v)‖) := by
  have hħ' : 0 < |ħ| := abs_pos.2 hħ
  have hs : 0 < √(2 * m) := Real.sqrt_pos.2 (by linarith)
  refine ⟨g * √(2 * m) / |ħ|, fun v => ?_⟩
  have h1 := abs_mul_norm_sq_evalAt_le (ħ := ħ) v x₀
  have h2 : ‖schwartzInclusion 1 (kineticRoot ħ m v)‖ =
      (√(2 * m))⁻¹ * ‖schwartzInclusion 1 (momOpN 1 ħ 0 v)‖ := by
    rw [kineticRoot, LinearMap.smul_apply, map_smul, norm_smul, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  rw [pointFunctional, LinearMap.smul_apply, evalAt_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hg, h2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hħ']
  have : g * (|ħ| * ‖v x₀‖ ^ 2) ≤ g * (‖schwartzInclusion 1 v‖ *
      ‖schwartzInclusion 1 (momOpN 1 ħ 0 v)‖) := mul_le_mul_of_nonneg_left h1 hg
  have e : g * √(2 * m) * (‖schwartzInclusion 1 v‖ * ((√(2 * m))⁻¹ *
      ‖schwartzInclusion 1 (momOpN 1 ħ 0 v)‖)) = g * (‖schwartzInclusion 1 v‖ *
      ‖schwartzInclusion 1 (momOpN 1 ħ 0 v)‖) := by field_simp
  rw [e]; linarith

/-- `H_g` is self-adjoint. -/
lemma isSelfAdjoint_pointHamiltonian (hm : 0 < m) (hg : 0 ≤ g) :
    IsSelfAdjoint (pointHamiltonian g x₀ ħ m) :=
  isSelfAdjoint_formHamiltonian (isStateSpace_schwartz 1 hħ).denseRange (kineticRoot_symm hħ)
    (norm_pointFunctional_sq_le x₀ hħ hm hg)

/-- The distribution of the values of `H_g` on the ensembles over `𝓢(ℝ)`. -/
abbrev pointRV (hm : 0 < m) (hg : 0 ≤ g) : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → Measure ℝ :=
  (isStateSpace_schwartz 1 hħ).formRV (kineticRoot_symm hħ) (norm_pointFunctional_sq_le x₀ hħ hm hg)

/-- **A Schwartz function with `ψ(x₀) ≠ 0` is not in the domain of `H_g`**, for `g > 0`. -/
theorem notMem_domain_pointHamiltonian (hm : 0 < m) (hg : 0 < g)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)}
    (hψ : ψ x₀ ≠ 0) : schwartzInclusion 1 ψ ∉ (pointHamiltonian g x₀ ħ m).domain := by
  intro hmem
  have hsg : (√g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hg).ne'
  obtain ⟨w, hw⟩ := exists_inner_eq_of_mem_domain_formHamiltonian
    (isStateSpace_schwartz 1 hħ).denseRange (kineticRoot_symm hħ)
    (norm_pointFunctional_sq_le x₀ hħ hm hg.le) hmem (by
      rw [pointFunctional, LinearMap.smul_apply, evalAt_apply, smul_eq_mul]
      exact mul_ne_zero hsg hψ)
  refine not_exists_inner_eq_evalAt x₀ ⟨(√g : ℂ)⁻¹ • w, fun φ => ?_⟩
  have := hw φ
  rw [pointFunctional, LinearMap.smul_apply, smul_eq_mul] at this
  rw [inner_smul_left, ← this, map_inv₀, Complex.conj_ofReal, inv_mul_cancel_left₀ hsg]

variable {F : Ensembles (schwartzInclusion 1) (obsN 1 ħ) → ℝ}
  (hF : ∀ (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) {κ : Type} (p : κ → ℝ)
    (v : κ → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)), (∀ i, 0 ≤ p i) →
    (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (schwartzInclusion 1 (v i)) x) (ρ.1 x)) →
      HasSum (fun i => p i * ‖evalAt x₀ (v i)‖ ^ 2) (F ρ))
include hF

omit hħ in
lemma hasSum_pointFunctional (hg : 0 ≤ g) (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ))
    {κ : Type} (p : κ → ℝ) (v : κ → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hp : ∀ i, 0 ≤ p i)
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (schwartzInclusion 1 (v i)) x) (ρ.1 x)) :
    HasSum (fun i => p i * ‖pointFunctional g x₀ (v i)‖ ^ 2) (g * F ρ) := by
  refine ((hF ρ p v hp hdec).mul_left g).congr_fun fun i => ?_
  rw [pointFunctional, LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hg, evalAt_apply]
  ring

/-- **The mean of `H_g`**: `E[H_g | ρ] = E[P² | ρ] / 2m + g ρ(x₀, x₀)`, with `E[P²/2m | ρ]` written
as the mean square `M_{A₀}(ρ)` of `A₀ = P / √(2m)`. -/
theorem integral_pointRV (hm : 0 < m) (hg : 0 ≤ g)
    (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) :
    Integrable (fun x => x) (pointRV x₀ hħ hm hg ρ) ∧
      ∫ x, x ∂pointRV x₀ hħ hm hg ρ =
        (meanSq (schwartzInclusion 1) (schwartzInclusion 1 ∘ₗ kineticRoot ħ m) ρ.1).toReal +
          g * F ρ :=
  (isStateSpace_schwartz 1 hħ).integral_formRV (kineticRoot_symm hħ)
    (norm_pointFunctional_sq_le x₀ hħ hm hg) (F := fun ρ => g * F ρ)
    (fun ρ _ p v hp hdec => hasSum_pointFunctional x₀ hF hg ρ p v hp hdec)
    (kineticRoot_mem_algebra m) ρ

/-- **Example 11, the density as a mean.** `ρ(x₀, x₀) = (E[H_g | ρ] - E[H_0 | ρ]) / g`. -/
theorem positionDensity_eq_div (hm : 0 < m) (hg : 0 < g)
    (ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)) :
    F ρ = (∫ x, x ∂pointRV x₀ hħ hm hg.le ρ - ∫ x, x ∂pointRV (g := 0) x₀ hħ hm le_rfl ρ) / g := by
  rw [(integral_pointRV x₀ hħ hF hm hg.le ρ).2, (integral_pointRV x₀ hħ hF hm le_rfl ρ).2]
  field_simp
  ring

/-- **Example 11, the spread of `H_g`.** For `g > 0` the mean square of `H_g` is infinite on every
ensemble with `ρ(x₀, x₀) ≠ 0`. -/
theorem lintegral_sq_pointRV (hm : 0 < m) (hg : 0 < g)
    {ρ : Ensembles (schwartzInclusion 1) (obsN 1 ħ)}
    (hρ : F ρ ≠ 0) : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂pointRV x₀ hħ hm hg.le ρ = ⊤ := by
  have hsg : (√g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hg).ne'
  refine (isStateSpace_schwartz 1 hħ).lintegral_sq_formRV (kineticRoot_symm hħ)
    (norm_pointFunctional_sq_le x₀ hħ hm hg.le) (F := fun ρ => g * F ρ)
    (fun ρ _ p v hp hdec => hasSum_pointFunctional x₀ hF hg.le ρ p v hp hdec) ?_
    (mul_ne_zero hg.ne' hρ)
  rintro ⟨w, hw⟩
  refine not_exists_inner_eq_evalAt x₀ ⟨(√g : ℂ)⁻¹ • w, fun φ => ?_⟩
  have := hw φ
  rw [pointFunctional, LinearMap.smul_apply, smul_eq_mul] at this
  rw [inner_smul_left, ← this, map_inv₀, Complex.conj_ofReal, inv_mul_cancel_left₀ hsg]

end QuantumEnsembles
