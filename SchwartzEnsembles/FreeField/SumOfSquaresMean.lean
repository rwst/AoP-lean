/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.OneBodyOrder

/-!
# The mean of a sum of squares over all particles, in any mixture of states

Let `s₁, …, s_d` be observables of one particle, for example the coordinates of its position, and
`b = ∑ᵢ sᵢ²`. The average of `dΓ(b)` is defined for the ensembles over `V`. A transformation that
does not map `V` to `V`, such as the time evolution of a massless field, turns them into density
operators for which the definition does not apply. But `dΓ(b) ≥ 0`, so its mean makes sense as a
number in `[0, ∞]`. With the modes `eⱼ` and the occupation numbers `n`

`⟨ψ, dΓ(b) ψ⟩ = ∑ᵢⱼ ‖a(sᵢ eⱼ) ψ‖² = ∑ᵢⱼₙ |⟨a†(sᵢ eⱼ) n, ψ⟩|²`,

and the last sum has a meaning for all states `ψ`. For a density operator `ρ` it is
`∑ᵢⱼₙ ⟨g, ρ g⟩` with the vectors `g = a†(sᵢ eⱼ) |n⟩ ∈ V`.

## Main definitions

* `sumSqVec s (i, j, n)`: the vector `a†(sᵢ eⱼ) |n⟩`;
* `sumSqMean s ρ`: the mean of `dΓ(∑ᵢ sᵢ²)` in `ρ`, in `[0, ∞]`.

## Main results

* `sumSqMean_eq_tsum`: the mean in a mixture of states;
* `sumSqMean_eq_expectation`: **for an ensemble over `V` it is the average of `dΓ(∑ᵢ sᵢ²)`**;
* `sumSqMean_le_of_tendsto`: **it is lower semicontinuous**. A bound for the means in a sequence of
  density operators holds for the limit.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {κ : Type*}

/-- The vector `a†(sᵢ eⱼ) |n⟩`. -/
def sumSqVec (s : κ → Module.End ℂ (OneParticle h)) (p : κ × ι × (ι →₀ ℕ)) :
    ℓ²(ι →₀ ℕ, ℂ) :=
  incl h (creation (s p.1 (mode h p.2.1)) (occ h p.2.2))

/-- **The mean of `dΓ(∑ᵢ sᵢ²)`** in a density operator `ρ`, in `[0, ∞]`. -/
def sumSqMean (s : κ → Module.End ℂ (OneParticle h)) (ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)) :
    ℝ≥0∞ :=
  ∑' p, ENNReal.ofReal (⟪sumSqVec s p, ρ (sumSqVec s p)⟫_ℂ).re

/-- **The mean is lower semicontinuous**: a bound for the means in a sequence of operators holds for
the limit, also for weak convergence. -/
theorem sumSqMean_le_of_tendsto {β : Type*} {l : Filter β} [l.NeBot]
    {s : κ → Module.End ℂ (OneParticle h)} {σ : β → ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}
    {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}
    (hσ : ∀ x, Tendsto (fun b => ⟪x, σ b x⟫_ℂ) l (𝓝 ⟪x, ρ x⟫_ℂ)) {C : ℝ≥0∞}
    (hC : ∀ᶠ b in l, sumSqMean s (σ b) ≤ C) : sumSqMean s ρ ≤ C := by
  rw [sumSqMean, tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have h1 : Tendsto (fun b => ∑ p ∈ S, ENNReal.ofReal (⟪sumSqVec s p, σ b (sumSqVec s p)⟫_ℂ).re) l
      (𝓝 (∑ p ∈ S, ENNReal.ofReal (⟪sumSqVec s p, ρ (sumSqVec s p)⟫_ℂ).re)) :=
    tendsto_finsetSum _ fun p _ => ENNReal.tendsto_ofReal
      ((Complex.continuous_re.tendsto _).comp (hσ _))
  exact le_of_tendsto h1 (hC.mono fun b hb => (sum_le_tsum S).trans hb)

/-- The mean in a mixture `ρ = ∑ₖ pₖ |φₖ⟩⟨φₖ|` of states. -/
theorem sumSqMean_eq_tsum (s : κ → Module.End ℂ (OneParticle h)) {ν : Type*} {p : ν → ℝ}
    (hp : ∀ k, 0 ≤ p k) {φ : ν → ℓ²(ι →₀ ℕ, ℂ)} {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}
    (hdec : ∀ x, HasSum (fun k => (p k : ℂ) • Wigner.proj (φ k) x) (ρ x)) :
    sumSqMean s ρ =
      ∑' k, ENNReal.ofReal (p k) * ∑' q, ‖⟪sumSqVec s q, φ k⟫_ℂ‖ₑ ^ 2 := by
  have h2 : ∀ q, ENNReal.ofReal (⟪sumSqVec s q, ρ (sumSqVec s q)⟫_ℂ).re =
      ∑' k, ENNReal.ofReal (p k) * ‖⟪sumSqVec s q, φ k⟫_ℂ‖ₑ ^ 2 := fun q => by
    have h3 : HasSum (fun k => p k * ‖⟪sumSqVec s q, φ k⟫_ℂ‖ ^ 2)
        (⟪sumSqVec s q, ρ (sumSqVec s q)⟫_ℂ).re := by
      refine (Complex.hasSum_re ((hdec _).mapL (innerSL ℂ (sumSqVec s q)))).congr_fun fun k => ?_
      rw [innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul, Wigner.inner_proj_apply,
        Complex.ofReal_re, norm_inner_symm]
    rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hp k) (sq_nonneg _)) h3.summable]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (hp k), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [sumSqMean, h2]
  rw [tsum_comm]
  exact tsum_congr fun k => ENNReal.tsum_mul_left

variable [IsPowerSummable h] [Countable ι]

omit [IsPowerSummable h] [Countable ι] in
/-- `⟨a†(f) n, ψ⟩ = (a(f) ψ)(n)`. -/
lemma inner_creation_occ (f : OneParticle h) (n : ι →₀ ℕ) (ψ : FockSpace h) :
    ⟪incl h (creation f (occ h n)), incl h ψ⟫_ℂ = coeff (annihilation f ψ) n := by
  rw [inner_creation, diagonalInclusion_basisState, inner_diagonalBasis]
  rfl

/-- `⟨φ, dΓ(∑ᵢ bᵢ) ψ⟩ = ∑ᵢ ⟨φ, dΓ(bᵢ) ψ⟩`. -/
lemma inner_dGamma_sum [Fintype κ] {b : κ → Module.End ℂ (OneParticle h)}
    (hb : ∀ i, IsBoundedOneBody (b i)) (hs : IsBoundedOneBody (∑ i, b i)) (φ ψ : FockSpace h) :
    ⟪incl h φ, incl h (dGamma (∑ i, b i) hs ψ)⟫_ℂ =
      ∑ i, ⟪incl h φ, incl h (dGamma (b i) (hb i) ψ)⟫_ℂ := by
  simp only [← inner_pairVec_one]
  refine (hasSum_inner_removeOne isBoundedOneBody_one hs φ ψ).unique
    ((hasSum_sum fun i _ =>
      hasSum_inner_removeOne isBoundedOneBody_one (hb i) φ ψ).congr_fun fun n => ?_)
  rw [LinearMap.sum_apply, map_sum, inner_sum]

variable [Fintype κ] {s : κ → Module.End ℂ (OneParticle h)}

/-- `∑ᵢⱼₙ |⟨a†(sᵢ eⱼ) n, ψ⟩|² = ⟨ψ, dΓ(∑ᵢ sᵢ²) ψ⟩` for the states in `V`. -/
lemma tsum_enorm_inner_sumSqVec (hs : ∀ i, IsSymmetricOneBody (s i))
    (hb : IsBoundedOneBody (∑ i, s i * s i)) (ψ : FockSpace h) :
    ∑' p, ‖⟪sumSqVec s p, incl h ψ⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (⟪incl h ψ, incl h (dGamma (∑ i, s i * s i) hb ψ)⟫_ℂ).re := by
  have hsq : ∀ i, IsBoundedOneBody (s i * s i) := fun i =>
    isBoundedOneBody_of_inner (b := s i * s i) (b' := s i * s i) fun f g => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hs, hs]
  have h1 : ∀ i, HasSum (fun j => ‖incl h (annihilation (s i (mode h j)) ψ)‖ ^ 2)
      (⟪incl h ψ, incl h (dGamma (s i * s i) (hsq i) ψ)⟫_ℂ).re := fun i =>
    (Complex.hasSum_re (hasSum_inner_annihilation (hs i) (hs i) (hsq i) ψ ψ)).congr_fun fun j =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [tsum_prod', tsum_fintype, inner_dGamma_sum hsq, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ => (h1 i).nonneg fun j => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_prod', ← (h1 i).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) (h1 i).summable]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [sumSqVec, inner_creation_occ]
  rfl

variable {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)} {ħ : ℝ}

/-- **For an ensemble over `V` the mean is the average of the observable `dΓ(∑ᵢ sᵢ²)`.** So it is
finite. -/
theorem sumSqMean_eq_expectation (hs : ∀ i, IsSymmetricOneBody (s i))
    (hb : IsBoundedOneBody (∑ i, s i * s i)) (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    sumSqMean s ρ = ENNReal.ofReal
      (expectation (incl h) (incl h ∘ₗ dGamma (∑ i, s i * s i) hb) ρ).re := by
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  have hsym : IsSymmetricOneBody (∑ i, s i * s i) := fun f g => by
    simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum, mul_apply_eq_comp, hs _ _ g,
      hs _ f]
  have hobs : IsObservable (incl h) (incl h ∘ₗ dGamma (∑ i, s i * s i) hb) :=
    fun ψ φ => (inner_dGamma hb hb hsym ψ φ).symm
  obtain ⟨A, hA, hBA⟩ := hobs.exists_norm_le hS
  obtain ⟨ν, _, p, v, -, hp, -, hdec⟩ := hS.exists_decomposition hρ
  have hp0 : ∀ k, 0 ≤ p k := fun k => (hp k).le
  have h1 := Complex.hasSum_re (hS.hasSum_expectation hρ hA hBA hp0 hdec)
  simp only [Complex.re_ofReal_mul, LinearMap.comp_apply] at h1
  have hpos : ∀ k, 0 ≤ (⟪incl h (v k), incl h (dGamma (∑ i, s i * s i) hb (v k))⟫_ℂ).re := fun k =>
    inner_dGamma_nonneg hb (fun f => by
      simp only [LinearMap.sum_apply, map_sum, inner_sum, mul_apply_eq_comp, ← hs _ f]
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => inner_self_nonneg (𝕜 := ℂ)) (v k)
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hp0 k) (hpos k))
    h1.summable, sumSqMean_eq_tsum s hp0 hdec]
  refine tsum_congr fun k => ?_
  rw [tsum_enorm_inner_sumSqVec hs hb, ENNReal.ofReal_mul (hp0 k)]

end QuantumEnsembles.FreeField
