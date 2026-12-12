/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance
public import EnsembleSpace.FiniteQuantum.Basic
import ForMathlib.Analysis.Matrix.PositivePart

/-!
# The mixing distance of the finite quantum space

Proposition 16 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case in finite dimension: the mixing distance of two density matrices is the trace distance
`D(ρ, τ) = ½ Tr |ρ - τ|`, the infimum in its definition is attained, and `D` is the largest
difference `Tr (Π ρ) - Tr (Π τ)` of the probabilities of "yes" in a projective measurement `Π`,
reached for the projector onto the positive eigenspace of `ρ - τ`.

The proof is the note's. Write `A = ρ - τ`, with eigenvalues `aᵢ`; since `Tr A = 0`,
`∑ᵢ aᵢ⁺ = ∑ᵢ aᵢ⁻ = T`, the trace distance. If `ρ ⊕ₖ c = τ ⊕ₖ d`, then `A = k d - k c ≤ k d`, and
the positive eigenvalues of a matrix below `k d ≥ 0` sum to at most `Tr (k d) = k`, so `k ≥ T`.
For `k = T > 0` the density matrices `c = A⁻ / T` and `d = A⁺ / T` hide the difference, since
`ρ + A⁻ = τ + A⁺`. For an effect `0 ≤ E ≤ 1`, `Tr (E A) = ∑ᵢ aᵢ ⟨uᵢ, E uᵢ⟩ ≤ ∑ᵢ aᵢ⁺` with `uᵢ`
the eigenvectors of `A`, and the projector onto the span of the `uᵢ` with `aᵢ > 0` attains it.

The statements use only the convex structure: the mixing distance does not involve the entropy.

## Main definitions

* `EnsembleSpace.FiniteQuantum.traceDist`: the trace distance.

## Main results

* `EnsembleSpace.FiniteQuantum.mixingDistance_eq_traceDist`: `D(ρ, τ) = ½ Tr |ρ - τ|`;
* `EnsembleSpace.FiniteQuantum.hides_mixingDistance`: the infimum is attained;
* `EnsembleSpace.FiniteQuantum.continuous_mixingDistance`: `D` is continuous;
* `EnsembleSpace.FiniteQuantum.re_trace_mul_sub_le_mixingDistance`: an effect `0 ≤ E ≤ 1`
  separates the probabilities by at most `D`;
* `EnsembleSpace.FiniteQuantum.isGreatest_re_trace_mul_sub`: `D` is the largest difference over
  projective measurements.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Matrix
open scoped ComplexOrder

namespace EnsembleSpace.FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Dilution of density matrices: `ρ ⊕ₖ c = (1 + k)⁻¹ (ρ + k c)`. -/
lemma val_dilute {k : ℝ} (hk : 0 ≤ k) (ρ c : DensityMatrix n 𝕜) :
    (dilute k ρ c).1 = (1 + k)⁻¹ • (ρ.1 + k • c.1) := by
  have h1k : 1 + k ≠ 0 := by positivity
  rw [dilute, val_mix, coe_symm_eq, coe_toI_inv hk, smul_add, smul_smul]
  congr 2
  field_simp
  ring

lemma isHermitian_sub (ρ τ : DensityMatrix n 𝕜) : (ρ.1 - τ.1).IsHermitian :=
  ρ.posSemidef.1.sub τ.posSemidef.1

variable [DecidableEq n]

/-- The trace distance `½ Tr |ρ - τ|`: half the sum of the absolute values of the eigenvalues of
`ρ - τ`. -/
def traceDist (ρ τ : DensityMatrix n 𝕜) : ℝ :=
  (∑ i, |(isHermitian_sub ρ τ).eigenvalues i|) / 2

/-- The trace distance is `½ Tr |ρ - τ|`, with `|ρ - τ|` from the functional calculus. -/
lemma traceDist_eq_re_trace_cfc_abs (ρ τ : DensityMatrix n 𝕜) :
    traceDist ρ τ = RCLike.re (cfc (fun x : ℝ ↦ |x|) (ρ.1 - τ.1)).trace / 2 := by
  simp [traceDist, (isHermitian_sub ρ τ).trace_cfc]

lemma sum_eigenvalues_sub (ρ τ : DensityMatrix n 𝕜) :
    ∑ i, (isHermitian_sub ρ τ).eigenvalues i = 0 := by
  have h := (isHermitian_sub ρ τ).trace_eq_sum_eigenvalues
  rw [trace_sub, ρ.trace_eq_one, τ.trace_eq_one, sub_self, ← RCLike.ofReal_sum] at h
  exact_mod_cast h.symm

/-- The trace distance is the sum of the positive eigenvalues of `ρ - τ`. -/
lemma traceDist_eq_sum_posPart (ρ τ : DensityMatrix n 𝕜) :
    traceDist ρ τ = ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁺ := by
  have h : ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁺ -
      ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁻ = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [posPart_sub_negPart] using sum_eigenvalues_sub ρ τ
  rw [traceDist, Finset.sum_congr rfl fun i _ ↦ (posPart_add_negPart _).symm,
    Finset.sum_add_distrib]
  linarith

/-- The trace distance is the sum of the negative parts of the eigenvalues of `ρ - τ`. -/
lemma traceDist_eq_sum_negPart (ρ τ : DensityMatrix n 𝕜) :
    traceDist ρ τ = ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁻ := by
  have h : ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁺ -
      ∑ i, ((isHermitian_sub ρ τ).eigenvalues i)⁻ = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [posPart_sub_negPart] using sum_eigenvalues_sub ρ τ
  rw [traceDist_eq_sum_posPart]
  linarith

lemma traceDist_nonneg (ρ τ : DensityMatrix n 𝕜) : 0 ≤ traceDist ρ τ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two

lemma eq_of_traceDist_eq_zero {ρ τ : DensityMatrix n 𝕜} (h : traceDist ρ τ = 0) : ρ = τ := by
  have h' : ∑ i, |(isHermitian_sub ρ τ).eigenvalues i| = 0 := by
    rw [traceDist] at h
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h'
  have h0 : (isHermitian_sub ρ τ).eigenvalues = 0 :=
    funext fun i ↦ abs_eq_zero.1 (h' i (Finset.mem_univ i))
  exact Subtype.ext (sub_eq_zero.1 ((isHermitian_sub ρ τ).eigenvalues_eq_zero_iff.1 h0))

/-- A dilution that hides the difference of `ρ` and `τ` is at least their trace distance. -/
lemma traceDist_le_of_hides {k : ℝ} (hk : 0 ≤ k) {ρ τ : DensityMatrix n 𝕜} (h : Hides k ρ τ) :
    traceDist ρ τ ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have h' := congrArg Subtype.val h
  rw [val_dilute hk, val_dilute hk] at h'
  have e : ρ.1 + k • c.1 = τ.1 + k • d.1 :=
    smul_right_injective _ (inv_ne_zero (by positivity : (1 + k) ≠ 0)) h'
  have hle := (isHermitian_sub ρ τ).sum_posPart_eigenvalues_le (d.posSemidef.smul hk)
    (B := k • d.1) (by
      have : k • d.1 - (ρ.1 - τ.1) = k • c.1 := by
        rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
        rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
      rw [this]
      exact c.posSemidef.smul hk)
  rw [trace_smul, d.trace_eq_one, RCLike.smul_re, RCLike.one_re, mul_one] at hle
  rwa [traceDist_eq_sum_posPart]

/-- The trace distance hides the difference: with `T = D(ρ, τ) > 0` and `A = ρ - τ`,
`ρ ⊕_T (A⁻ / T) = τ ⊕_T (A⁺ / T)`. -/
lemma hides_traceDist (ρ τ : DensityMatrix n 𝕜) : Hides (traceDist ρ τ) ρ τ := by
  rcases (traceDist_nonneg ρ τ).eq_or_lt with hT | hT
  · rw [← hT, eq_of_traceDist_eq_zero hT.symm]
    exact hides_zero_self τ
  set T := traceDist ρ τ with hTdef
  set A := ρ.1 - τ.1
  have hA : A.IsHermitian := isHermitian_sub ρ τ
  -- the normalized parts `A⁺ / T` and `A⁻ / T` of `A`
  have part (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (hsum : ∑ i, f (hA.eigenvalues i) = T) :
      T⁻¹ • cfc f A ∈ densityMatrices n 𝕜 := by
    refine ⟨(posSemidef_cfc A hf).smul (inv_nonneg.2 hT.le), ?_⟩
    rw [trace_smul, hA.trace_cfc, ← RCLike.ofReal_sum, hsum, RCLike.real_smul_eq_coe_mul,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hT.ne', RCLike.ofReal_one]
  let c : DensityMatrix n 𝕜 :=
    ⟨_, part (fun x ↦ x⁻) negPart_nonneg (traceDist_eq_sum_negPart ρ τ).symm⟩
  let d : DensityMatrix n 𝕜 :=
    ⟨_, part (fun x ↦ x⁺) posPart_nonneg (traceDist_eq_sum_posPart ρ τ).symm⟩
  refine ⟨c, d, Subtype.ext ?_⟩
  rw [val_dilute hT.le, val_dilute hT.le]
  congr 1
  simp only [c, d, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have key := hA.cfc_posPart_sub_cfc_negPart
  rw [add_comm τ.1]
  exact (sub_eq_sub_iff_add_eq_add.1 key).symm

/-- **Proposition 16**, quantum case in finite dimension: the mixing distance is the trace
distance. -/
theorem mixingDistance_eq_traceDist (ρ τ : DensityMatrix n 𝕜) :
    mixingDistance ρ τ = traceDist ρ τ :=
  le_antisymm (mixingDistance_le_of_hides (traceDist_nonneg ρ τ) (hides_traceDist ρ τ))
    (le_csInf (nonempty_hides ρ τ) fun _ hk ↦ traceDist_le_of_hides hk.1.1 hk.2)

/-- The mixing distance of density matrices is continuous. -/
theorem continuous_mixingDistance :
    Continuous fun q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ mixingDistance q.1 q.2 := by
  simp only [mixingDistance_eq_traceDist, traceDist_eq_re_trace_cfc_abs]
  have h : Continuous fun q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦
      cfc (fun x : ℝ ↦ |x|) (q.1.1 - q.2.1) :=
    (TauCeti.continuousOn_matrix_cfc continuous_abs).comp_continuous (by fun_prop)
      fun q ↦ isHermitian_sub q.1 q.2
  exact (RCLike.continuous_re.comp h.matrix_trace).div_const 2

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (ρ τ : DensityMatrix n 𝕜) : Hides (mixingDistance ρ τ) ρ τ := by
  rw [mixingDistance_eq_traceDist]
  exact hides_traceDist ρ τ

/-- For an effect `0 ≤ E ≤ 1`, the probabilities `Tr (E ρ)` and `Tr (E τ)` of "yes" differ by at
most the mixing distance. -/
lemma re_trace_mul_sub_le_mixingDistance (ρ τ : DensityMatrix n 𝕜) {E : Matrix n n 𝕜}
    (hE : E.PosSemidef) (hE₁ : (1 - E).PosSemidef) :
    RCLike.re (E * ρ.1).trace - RCLike.re (E * τ.1).trace ≤ mixingDistance ρ τ := by
  rw [mixingDistance_eq_traceDist, traceDist_eq_sum_posPart, ← map_sub, ← trace_sub, ← mul_sub]
  exact (isHermitian_sub ρ τ).re_trace_mul_le_sum_posPart hE hE₁

/-- The projector onto the positive eigenspace of `ρ - τ` reaches the mixing distance. -/
lemma re_trace_cfc_indicator_mul_sub (ρ τ : DensityMatrix n 𝕜) :
    RCLike.re (cfc ((Ioi 0).indicator (1 : ℝ → ℝ)) (ρ.1 - τ.1) * ρ.1).trace -
      RCLike.re (cfc ((Ioi 0).indicator (1 : ℝ → ℝ)) (ρ.1 - τ.1) * τ.1).trace =
      mixingDistance ρ τ := by
  rw [mixingDistance_eq_traceDist, traceDist_eq_sum_posPart, ← map_sub, ← trace_sub, ← mul_sub]
  exact (isHermitian_sub ρ τ).re_trace_cfc_indicator_mul

/-- **Proposition 16**, last statement: `D(ρ, τ)` is the largest difference of the probabilities
of "yes" that `ρ` and `τ` give in a projective measurement `Π = Πᴴ = Π²`. -/
theorem isGreatest_re_trace_mul_sub (ρ τ : DensityMatrix n 𝕜) :
    IsGreatest ((fun P : Matrix n n 𝕜 ↦ RCLike.re (P * ρ.1).trace - RCLike.re (P * τ.1).trace) ''
      {P | IsStarProjection P}) (mixingDistance ρ τ) :=
  ⟨⟨_, isStarProjection_cfc_indicator_Ioi _, re_trace_cfc_indicator_mul_sub ρ τ⟩, by
    rintro _ ⟨P, hP, rfl⟩
    exact re_trace_mul_sub_le_mixingDistance ρ τ (posSemidef_of_isStarProjection hP)
      (posSemidef_of_isStarProjection hP.one_sub)⟩

end EnsembleSpace.FiniteQuantum
