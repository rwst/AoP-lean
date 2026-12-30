/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm
public import ForPhyslib.QuantumMechanics.EntropyContinuity

/-!
# Schwartz ensembles

The note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`) determines the ensembles of
the quantum vector space `𝓢(ℝᵈ)`. They are the density operators `ρ` on `L²(ℝᵈ)` for which the count
operator `N = ½ ∑ⱼ (Xⱼ² + Pⱼ²)`, the energy of an oscillator in units of its quantum, has finite
moments of all orders. This file defines the moments and the ensembles and proves Lemma 1 of the
note, on mixtures.

Units: `ħ = 1`, and the length `ℓ` of the note is `1`. The dimension is `d = card ι ≥ 1`. The
eigenstates of `N` are the Hermite functions `h_α`, with eigenvalues `ν_α = |α| + d/2`
(`SchwartzMap.hermitePiBasis`, `SchwartzMap.oscillatorEigenvalue`).

## Main definitions

* `countMoment k ρ`: the moment `M_k(ρ) = ∑_α ν_α^k ⟨h_α, ρ h_α⟩ ∈ [0, ∞]`;
* `stateMoment k φ`: the same for a state, `⟨φ, N^k φ⟩ = ∑_α ν_α^k |⟨h_α, φ⟩|² ∈ [0, ∞]`;
* `IsSchwartzDensity ρ`: `ρ` is a density operator and all its moments are finite.

## Main results

* `countMoment_eq_tsum`: **Lemma 1.** If `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|`, then `M_k(ρ) = ∑ᵢ qᵢ ⟨φᵢ, N^k φᵢ⟩`;
* `stateMoment_toLp`: for a Schwartz function `f`, `⟨f, N^{2k} f⟩ = ‖N^k f‖²` is finite;
* `isSchwartzDensity_proj`: the pure state of a Schwartz function is a Schwartz ensemble.
-/

open MeasureTheory QuantumMechanics SchwartzMap
open scoped ENNReal NNReal InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

/-- `L²(ℝᵈ)`, the Hilbert completion of the Schwartz space. -/
abbrev L2 (ι : Type*) [Fintype ι] := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))

variable {ι : Type*} [Fintype ι]

/-- The moment `M_k(ρ) = E[N^k | ρ] = ∑_α ν_α^k ⟨h_α, ρ h_α⟩ ∈ [0, ∞]` of the count operator. -/
def countMoment (k : ℕ) (ρ : L2 ι →L[ℂ] L2 ι) : ℝ≥0∞ :=
  energy hermitePiBasis (fun α => oscillatorEigenvalue ι α ^ k) ρ

/-- The moment `⟨φ, N^k φ⟩ = ∑_α ν_α^k |⟨h_α, φ⟩|² ∈ [0, ∞]` of a vector. -/
def stateMoment (k : ℕ) (φ : L2 ι) : ℝ≥0∞ :=
  ∑' α, ENNReal.ofReal (oscillatorEigenvalue ι α ^ k) * ‖⟪hermitePiBasis α, φ⟫_ℂ‖ₑ ^ 2

/-- **The Schwartz ensembles**: the density operators on `L²(ℝᵈ)` for which all moments of the count
operator are finite. -/
structure IsSchwartzDensity (ρ : L2 ι →L[ℂ] L2 ι) : Prop where
  isDensityOperator : IsDensityOperator ρ
  countMoment_ne_top : ∀ k, countMoment k ρ ≠ ⊤

/-! ### Lemma 1: mixtures -/

/-- `⟨φ, |ψ⟩⟨ψ| φ⟩ = |⟨φ, ψ⟩|²`. -/
lemma re_inner_proj_apply (ψ φ : L2 ι) :
    (⟪φ, Wigner.proj ψ φ⟫_ℂ).re = ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  rw [Wigner.proj, InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm φ ψ,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_conj]

/-- **Lemma 1 (mixtures).** If `ρ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with `qᵢ ≥ 0`, then
`M_k(ρ) = ∑ᵢ qᵢ ⟨φᵢ, N^k φᵢ⟩`, where both sides can be infinite. The `φᵢ` need not be orthogonal.
The sum need only converge strongly. So the moments do not depend on the decomposition. -/
theorem countMoment_eq_tsum {κ : Type*} {ρ : L2 ι →L[ℂ] L2 ι} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i)
    {φ : κ → L2 ι} (h : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (ρ x)) (k : ℕ) :
    countMoment k ρ = ∑' i, ENNReal.ofReal (q i) * stateMoment k (φ i) := by
  have h1 : ∀ α, ENNReal.ofReal (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re =
      ∑' i, ENNReal.ofReal (q i) * ‖⟪hermitePiBasis α, φ i⟫_ℂ‖ₑ ^ 2 := fun α => by
    have hs : HasSum (fun i => q i * ‖⟪hermitePiBasis α, φ i⟫_ℂ‖ ^ 2)
        (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re := by
      refine (Complex.hasSum_re ((h (hermitePiBasis α)).mapL
        (innerSL ℂ (hermitePiBasis α)))).congr_fun fun i => ?_
      rw [innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul, re_inner_proj_apply]
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by have := hq i; positivity)
      hs.summable]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_mul (hq i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [countMoment, energy, stateMoment, h1, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun i => tsum_congr fun α => mul_left_comm _ _ _

/-- The moments of a pure state. -/
lemma countMoment_proj (k : ℕ) (φ : L2 ι) : countMoment k (Wigner.proj φ) = stateMoment k φ := by
  simpa using countMoment_eq_tsum (κ := Unit) (q := fun _ => 1) (fun _ => zero_le_one)
    (φ := fun _ => φ) (ρ := Wigner.proj φ) (fun x => by simp) k

/-! ### Moments of Schwartz functions -/

/-- The moments of different orders are comparable: `M_j ≤ (2/d)^{k-j} M_k` for `j ≤ k`. -/
lemma countMoment_le [Nonempty ι] {j k : ℕ} (hjk : j ≤ k) (ρ : L2 ι →L[ℂ] L2 ι) :
    countMoment j ρ ≤ ENNReal.ofReal ((2 / Fintype.card ι) ^ (k - j)) * countMoment k ρ := by
  rw [countMoment, countMoment, energy, energy, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (p := (2 / Fintype.card ι : ℝ) ^ (k - j)) (by positivity)]
  gcongr
  exact oscillatorEigenvalue_pow_le hjk α

variable [DecidableEq ι]

/-- `⟨f, N^{2k} f⟩ = ‖N^k f‖²` for a Schwartz function `f`. -/
theorem stateMoment_toLp (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    stateMoment (2 * k) (f.toLp 2) = ENNReal.ofReal (oscillatorSeminorm ι k f ^ 2) :=
  tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq k f

/-- All moments of a Schwartz function are finite. -/
theorem stateMoment_toLp_ne_top [Nonempty ι] (k : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    stateMoment k (f.toLp 2) ≠ ⊤ := by
  rw [← countMoment_proj]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    (countMoment_le (Nat.le_mul_of_pos_left k two_pos) _)
  rw [countMoment_proj, stateMoment_toLp]
  exact ENNReal.ofReal_ne_top

/-- **Every pure state of `𝓢(ℝᵈ)` is an ensemble**: for a Schwartz function `f` of norm one,
`|f⟩⟨f|` is a Schwartz ensemble. -/
theorem isSchwartzDensity_proj [Nonempty ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hf : ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ = 1) :
    IsSchwartzDensity (Wigner.proj (f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)))) :=
  ⟨isDensityOperator_proj hf, fun k => by
    rw [countMoment_proj]
    exact stateMoment_toLp_ne_top k f⟩

end SchwartzEnsembles
