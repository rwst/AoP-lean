/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.DistributionField
public import SchwartzEnsembles.FreeField.OneBody

/-!
# The bound of `a(T)` by a one-particle observable

The estimate behind Eq. (32) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for a general continuous functional `T` on the one-particle states
and a general one-particle operator `b`:

if `|T(f)|² ≤ K ⟨f, b f⟩` for all `f`, then `|E[a(T)|ρ]|² ≤ K E[dΓ(b)|ρ]` for every ensemble `ρ`
over `V`.

This follows from `⟨ψ, dΓ(b) ψ⟩ = ∑ₙ ⟨ψ_n, b ψ_n⟩`, where `ψ_n` is the fibre of `ψ` over the
occupation numbers `n`, and `‖a(T) ψ‖² = ∑ₙ |T(ψ_n)|²`.

## Main results

* `coeff_dGamma_eq_sum_fibre`: the amplitudes of `dΓ(b) ψ` in terms of the fibres;
* `hasSum_inner_fibre`: `⟨ψ, dΓ(b) ψ⟩ = ∑ₙ ⟨ψ_n, b ψ_n⟩`;
* `norm_annihilationDist_sq_le_dGamma`: `‖a(T) ψ‖² ≤ K ⟨ψ, dΓ(b) ψ⟩`;
* `norm_apply_meanState_sq_le`: `|E[a(T)|ρ]|² ≤ K E[dΓ(b)|ρ]`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] [IsPowerSummable h] [Countable ι] {ħ : ℝ}
  {b : Module.End ℂ (OneParticle h)}

/-- The amplitudes of `dΓ(b) ψ` are sums over the particles:
`(dΓ(b) ψ)(m) = ∑ᵢ √mᵢ (b ψ_{m - δᵢ})ᵢ` with the fibres of `ψ`. -/
theorem coeff_dGamma_eq_sum_fibre (hb : IsBoundedOneBody b) (ψ : FockSpace h) (m : ι →₀ ℕ) :
    coeff (dGamma b hb ψ) m =
      ∑ i ∈ m.support, ((√(m i : ℝ) : ℝ) : ℂ) * coeff (b (fibre (m - single i 1) ψ)) i := by
  rw [coeff_dGamma]
  refine HasSum.tsum_eq ((hasSum_sum fun i _ => (hasSum_coeff_oneBody hb
    (fibre (m - single i 1) ψ) i).mul_left (((√(m i : ℝ) : ℝ) : ℂ))).congr_fun fun j => ?_)
  rw [oneBodyTerm, create]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_fibre, lower]
  ring

omit [IsPowerSummable h] [Countable ι] in
/-- The sum of the squares of the amplitudes of all fibres is finite, also after `b`. -/
lemma tsum_fibre_ne_top (hb : IsBoundedOneBody b) (ψ : FockSpace h) :
    ∑' q : (ι →₀ ℕ) × ι, ‖coeff (b (fibre q.1 ψ)) q.2‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨m, C, hC⟩ := hb 0
  obtain ⟨C', -, hC'⟩ := exists_tsum_powerSum_fibre_le h
  rw [_root_.tsum_prod (f := fun n i => ‖coeff (b (fibre n ψ)) i‖ₑ ^ 2)]
  have h1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (powerSum_ne_top fockValue_nonneg ψ _)) (hC' 0 m (coeff ψ))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) h1) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h2 := hC (fibre n ψ)
  rw [show coeff (fibre n ψ) = _ from funext (coeff_fibre n ψ)] at h2
  simpa [powerSum] using h2

omit [IsBoundedBelow h] [IsPowerSummable h] [Countable ι] in
lemma isBoundedOneBody_one : IsBoundedOneBody (1 : Module.End ℂ (OneParticle h)) :=
  fun k => ⟨k, 1, fun f => by simp⟩

/-- **The mean of `dΓ(b)`** is the sum of the means of `b` in the fibres:
`⟨ψ, dΓ(b) ψ⟩ = ∑ₙ ⟨ψ_n, b ψ_n⟩`. -/
theorem hasSum_inner_fibre (hb : IsBoundedOneBody b) (ψ : FockSpace h) :
    HasSum (fun n => ⟪diagonalInclusion h (fibre n ψ), diagonalInclusion h (b (fibre n ψ))⟫_ℂ)
      ⟪incl h ψ, incl h (dGamma b hb ψ)⟫_ℂ := by
  -- all pairs of occupation numbers and modes
  let G : (ι →₀ ℕ) × ι → ℂ := fun q => conj (coeff (fibre q.1 ψ) q.2) * coeff (b (fibre q.1 ψ)) q.2
  let G' : (ι →₀ ℕ) × ι → ℂ := fun q => conj (coeff ψ q.1) *
    (((√(q.1 q.2 : ℝ) : ℝ) : ℂ) * coeff (b (fibre (q.1 - single q.2 1) ψ)) q.2)
  have hs : Summable G := by
    refine summable_mul_of_sq ?_ (tsum_fibre_ne_top hb ψ)
    simp only [RCLike.eNorm_conj]
    exact tsum_fibre_ne_top isBoundedOneBody_one ψ
  have h1 : G' ∘ shiftPair = G := funext fun ⟨n, j⟩ => by
    simp only [Function.comp_apply, shiftPair, G, G', add_tsub_cancel_right, coeff_fibre, map_mul,
      Complex.conj_ofReal]
    have h2 : ((n + single j 1 : ι →₀ ℕ) j : ℝ) = (n j : ℝ) + 1 := by simp
    rw [h2]
    ring
  have h2 : HasSum G' (∑' q, G q) := by
    refine (shiftPair_injective.hasSum_iff fun q hq => ?_).1 (by rw [h1]; exact hs.hasSum)
    have h3 : q.1 q.2 = 0 := by
      by_contra h0
      exact hq (mem_range_shiftPair h0)
    simp [G', h3]
  -- the sum over `m`
  have h3 : HasSum (fun m => conj (coeff ψ m) * coeff (dGamma b hb ψ) m) (∑' q, G q) := by
    refine h2.prod_fiberwise fun m => ?_
    rw [coeff_dGamma_eq_sum_fibre, Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      simp [G', Finsupp.notMem_support_iff.1 hi]
  have h4 : ⟪incl h ψ, incl h (dGamma b hb ψ)⟫_ℂ = ∑' q, G q := by
    rw [inner_eq_tsum]
    exact h3.tsum_eq
  rw [h4]
  refine hs.hasSum.prod_fiberwise fun n => ?_
  refine (lp.hasSum_inner (𝕜 := ℂ) (diagonalInclusion h (fibre n ψ))
    (diagonalInclusion h (b (fibre n ψ)))).congr_fun fun i => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

variable {T : OneParticle h →ₗ[ℂ] ℂ} (hT : letI := diagonalTopology h; Continuous T)
  (ρ : Ensembles (incl h) (fieldObs h ħ))

/-- **The bound of `a(T)`**: if `|T(f)|² ≤ K ⟨f, b f⟩`, then `‖a(T) ψ‖² ≤ K ⟨ψ, dΓ(b) ψ⟩`. -/
theorem norm_annihilationDist_sq_le_dGamma (hb : IsBoundedOneBody b) {K : ℝ}
    (hK : ∀ f, ‖T f‖ ^ 2 ≤ K * (⟪diagonalInclusion h f, diagonalInclusion h (b f)⟫_ℂ).re)
    (ψ : FockSpace h) : ‖incl h (annihilationDist T hT ψ)‖ ^ 2 ≤
      K * (⟪incl h ψ, incl h (dGamma b hb ψ)⟫_ℂ).re := by
  have h1 := (Complex.hasSum_re (hasSum_inner_fibre hb ψ)).mul_left K
  have h2 : HasSum (fun n => ‖T (fibre n ψ)‖ ^ 2) (‖incl h (annihilationDist T hT ψ)‖ ^ 2) := by
    have h3 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (incl h (annihilationDist T hT ψ))
      (incl h (annihilationDist T hT ψ)))
    rw [inner_self_eq_norm_sq_to_K] at h3
    have h4 : ((((‖incl h (annihilationDist T hT ψ)‖ : ℝ) : ℂ) ^ 2).re) =
        ‖incl h (annihilationDist T hT ψ)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    refine (h4 ▸ h3).congr_fun fun n => ?_
    rw [inner_self_eq_norm_sq_to_K]
    change _ = ((((‖coeff (annihilationDist T hT ψ) n‖ : ℝ) : ℂ) ^ 2).re)
    rw [coeff_annihilationDist, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hasSum_le (fun n => hK _) h2 h1

include hT in
/-- **The bound of the averages**: if `|T(f)|² ≤ K ⟨f, b f⟩` with a symmetric `b`, then
`|E[a(T)|ρ]|² ≤ K E[dΓ(b)|ρ]`. -/
theorem norm_apply_meanState_sq_le (hb : IsBoundedOneBody b)
    (hbs : ∀ f g, ⟪diagonalInclusion h (b f), diagonalInclusion h g⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ) {K : ℝ}
    (hK : ∀ f, ‖T f‖ ^ 2 ≤ K * (⟪diagonalInclusion h f, diagonalInclusion h (b f)⟫_ℂ).re) :
    ‖T (meanState ρ)‖ ^ 2 ≤ K * (expectation (incl h) (incl h ∘ₗ dGamma b hb) ρ.1).re := by
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  have hA : IsObservable (incl h) (incl h ∘ₗ dGamma b hb) := fun v w =>
    (inner_dGamma hb hb hbs v w).symm
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le hS
  obtain ⟨κ, _, p, v, hon, hp, -, hdec⟩ := hS.exists_decomposition ρ.2
  have hp0 := fun i => (hp i).le
  have hv : ∀ i, ‖incl h (v i)‖ = 1 := hon.1
  have h1 := (Complex.hasSum_re (hS.hasSum_expectation ρ.2 hB hAB hp0 hdec)).mul_left K
  set E := expectation (incl h) (incl h ∘ₗ dGamma b hb) ρ.1
  have h2 := hasSum_expectation_annihilationDist hT ρ hp0 hdec
  rw [expectation_annihilationDist hT] at h2
  have h3 : HasSum p 1 := by
    have h4 := hS.hasSum_trMul ρ 1 hp0 hdec
    rw [trMul_one] at h4
    have h5 := Complex.hasSum_re h4
    rw [Complex.one_re] at h5
    refine h5.congr_fun fun i => ?_
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv]
    simp
  -- the inequality of Cauchy and Schwarz, by the sign of a quadratic function
  set z := T (meanState ρ)
  have hterm : ∀ (t : ℝ) (i : κ), 2 * t * (p i * (conj z *
      ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re) ≤
        t ^ 2 * ‖z‖ ^ 2 * p i +
          K * ((p i : ℂ) * ⟪incl h (v i), (incl h ∘ₗ dGamma b hb) (v i)⟫_ℂ).re :=
    fun t i => by
      have h4 := norm_annihilationDist_sq_le_dGamma hT hb hK (v i)
      have h5 : (conj z * ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re ≤
          ‖z‖ * ‖incl h (annihilationDist T hT (v i))‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
        rw [hv, one_mul]
      have h5' : -(conj z * ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re ≤
          ‖z‖ * ‖incl h (annihilationDist T hT (v i))‖ := by
        refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
        rw [hv, one_mul]
      rw [Complex.re_ofReal_mul]
      set w := (conj z * ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re
      set a := ‖incl h (annihilationDist T hT (v i))‖
      have h6 : w ^ 2 ≤ (‖z‖ * a) ^ 2 := sq_le_sq' (by linarith) h5
      have h7 : 2 * t * w ≤ t ^ 2 * ‖z‖ ^ 2 +
          K * (⟪incl h (v i), incl h (dGamma b hb (v i))⟫_ℂ).re := by
        refine le_trans ?_ (add_le_add_right h4 _)
        rcases le_total 0 t with ht | ht
        · nlinarith [sq_nonneg (t * ‖z‖ - a), mul_le_mul_of_nonneg_left h5 ht]
        · nlinarith [sq_nonneg (t * ‖z‖ + a), mul_le_mul_of_nonneg_left h5' (neg_nonneg.2 ht)]
      have h8 := mul_le_mul_of_nonneg_left h7 (hp0 i)
      change 2 * t * (p i * w) ≤ t ^ 2 * ‖z‖ ^ 2 * p i +
        K * (p i * (⟪incl h (v i), incl h (dGamma b hb (v i))⟫_ℂ).re)
      linarith
  have hsum : HasSum (fun i => p i * (conj z *
      ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re) (‖z‖ ^ 2) := by
    have h4 := Complex.hasSum_re (h2.mul_left (conj z))
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h4
    refine h4.congr_fun fun i => ?_
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  have hquad : ∀ t : ℝ, 2 * t * ‖z‖ ^ 2 ≤ t ^ 2 * ‖z‖ ^ 2 * 1 + K * E.re := fun t =>
    hasSum_le (hterm t) (hsum.mul_left (2 * t)) ((h3.mul_left _).add h1)
  have := hquad 1
  linarith

end QuantumEnsembles.FreeField
