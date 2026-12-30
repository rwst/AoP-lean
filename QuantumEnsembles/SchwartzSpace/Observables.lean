/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Barrelled
public import QuantumEnsembles.SchwartzSpace.Basic

/-!
# Observables on the Schwartz space

Lemma 3 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`). An operator `A`
defined on the whole Schwartz space, with values in `L²(ℝᵈ)` and `⟨φ, A ψ⟩ = ⟨A φ, ψ⟩`, is
automatically continuous (`SchwartzMap.continuous_of_inner_map_eq`), so it is bounded by a power of
the count operator, `‖A ψ‖ ≤ C ‖N^k ψ‖`, and its expectation is bounded by a moment.

The note uses the closed graph theorem for Fréchet spaces; here the Schwartz space is only used as a
barrelled space.

## Main results

* `exists_observable_bounds`: **Lemma 3**: `A` is continuous, and with the same `C` and `k`,
  `‖A ψ‖ ≤ C ‖N^k ψ‖` and `|⟨ψ, A ψ⟩| ≤ C (2/d)^k ⟨ψ, N^{2k} ψ⟩`;
* `enorm_expectation_le`: the last bound extends to `|E[A | ρ]| ≤ C (2/d)^k M_{2k}(ρ)` for finite
  mixtures `ρ` of Schwartz functions.
-/

open MeasureTheory QuantumMechanics SchwartzMap
open scoped ENNReal NNReal InnerProductSpace SchwartzMap

public section

namespace SchwartzEnsembles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
/-- A bound of the expectations of states by a moment extends to finite mixtures. -/
theorem enorm_expectation_le {A : 𝓢(EuclideanSpace ℝ ι, ℂ) → L2 ι} {B : ℝ≥0∞} {k : ℕ}
    (h : ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), ‖⟪f.toLp 2, A f⟫_ℂ‖ₑ ≤ B * stateMoment k (f.toLp 2))
    {κ : Type*} (s : Finset κ) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖∑ i ∈ s, (p i : ℂ) * ⟪(f i).toLp 2, A (f i)⟫_ℂ‖ₑ ≤
      B * countMoment k (∑ i ∈ s, (p i : ℂ) • Wigner.proj ((f i).toLp 2)) := by
  have hM := countMoment_eq_tsum (κ := s) (q := fun i => p i) (fun i => hp i)
    (φ := fun i => (f i).toLp 2) (ρ := ∑ i ∈ s, (p i : ℂ) • Wigner.proj ((f i).toLp 2))
    (fun x => by
      rw [_root_.sum_apply, ← Finset.sum_coe_sort]
      exact hasSum_fintype _) k
  have hsum := Finset.sum_coe_sort s fun i => ENNReal.ofReal (p i) *
    stateMoment k ((f i).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)))
  rw [hM, tsum_fintype, hsum, Finset.mul_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eNorm_mul, ← ofReal_norm (p i : ℂ), Complex.norm_of_nonneg (hp i), mul_left_comm]
  gcongr
  exact h (f i)

/-- A continuous operator on the Schwartz space is bounded by a power of the count operator. -/
lemma exists_norm_le_oscillatorSeminorm (A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι)
    (hA : Continuous A) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, ‖A f‖ ≤ C * oscillatorSeminorm ι k f :=
  exists_le_oscillatorSeminorm ((normSeminorm ℂ (L2 ι)).comp A) hA.norm

/-- `‖A f‖ ≤ C ‖N^k f‖` implies `|⟨f, A f⟩| ≤ C (2/d)^k ⟨f, N^{2k} f⟩`. -/
lemma enorm_inner_le_stateMoment {f : 𝓢(EuclideanSpace ℝ ι, ℂ)} {w : L2 ι} {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (h : ‖w‖ ≤ C * oscillatorSeminorm ι k f) :
    ‖⟪f.toLp 2, w⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (C * (2 / Fintype.card ι) ^ k) * stateMoment (2 * k) (f.toLp 2) := by
  have h0 : ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ ≤
      (2 / Fintype.card ι : ℝ) ^ k * oscillatorSeminorm ι k f :=
    oscillatorSeminorm_le (Nat.zero_le k) f
  have hk : 0 ≤ oscillatorSeminorm ι k f := apply_nonneg _ _
  rw [stateMoment_toLp, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul h0 h (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- **Lemma 3 (observables).** An operator `A` defined on the whole Schwartz space with
`⟨φ, A ψ⟩ = ⟨A φ, ψ⟩` is continuous, and there are `C` and `k` such that, for every Schwartz
function `ψ`, `‖A ψ‖ ≤ C ‖N^k ψ‖` and `|⟨ψ, A ψ⟩| ≤ C (2/d)^k ⟨ψ, N^{2k} ψ⟩`. By
`enorm_expectation_le` the last bound extends to finite mixtures `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`: the
expectation `E[A | ρ] = ∑ᵢ pᵢ ⟨ψᵢ, A ψᵢ⟩` satisfies `|E[A | ρ]| ≤ C (2/d)^k M_{2k}(ρ)`. -/
theorem exists_observable_bounds (A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι)
    (hA : ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ), ⟪f.toLp 2, A g⟫_ℂ = ⟪A f, g.toLp 2⟫_ℂ) :
    Continuous A ∧ ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      (∀ f, ‖A f‖ ≤ C * oscillatorSeminorm ι k f) ∧
      ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), ‖⟪f.toLp 2, A f⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (C * (2 / Fintype.card ι) ^ k) * stateMoment (2 * k) (f.toLp 2) := by
  have hc := continuous_of_inner_map_eq A hA
  obtain ⟨k, C, hC, h⟩ := exists_norm_le_oscillatorSeminorm A hc
  exact ⟨hc, k, C, hC, h, fun f => enorm_inner_le_stateMoment hC (h f)⟩

end SchwartzEnsembles
