/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Topology.Instances.Matrix
import EnsembleSpace.FiniteQuantum.Entropy

/-!
# The finite quantum ensemble space

The quantum ensemble space of a system with a finite-dimensional Hilbert space `𝕜ⁿ`: the density
matrices, positive semidefinite `n × n` matrices of trace one, with the mixtures
`p ρ + (1 - p) τ`, the topology of the matrix entries and the von Neumann entropy
`S(ρ) = -Tr (ρ log ρ)`, in nats. The physical case is `𝕜 = ℂ`; any `RCLike` field works. This is
the finite-dimensional case of the quantum standard case of the note on ensemble space
completeness (`book-problems/ES4/ES4.tex`, Section 7), and it satisfies the axioms of ensemble,
mixture and entropy. Two density matrices are orthogonal exactly when `ρ τ = 0`, that is, when
their supports are orthogonal subspaces.

Concavity and the upper variability bound are TauCeti's concavity and subadditivity of the von
Neumann entropy; `S(p ρ) = p S(ρ) - p log p` turns `S(p ρ) + S(p̄ τ)` into
`I(p) + p S(ρ) + p̄ S(τ)`. Their cases of equality, strict concavity and
`S(A + B) = S(A) + S(B) ↔ A B = 0`, are proved in `EnsembleSpace.FiniteQuantum.Entropy`.

## Main definitions

* `EnsembleSpace.FiniteQuantum.DensityMatrix n 𝕜`: the density matrices.
* `EnsembleSpace.FiniteQuantum.vonNeumann`: the von Neumann entropy of a density matrix.
* `EnsembleSpace.FiniteQuantum.instEnsembleSpace`: the ensemble space of density matrices.

## Main results

* `EnsembleSpace.FiniteQuantum.val_mix`: mixing is the convex combination of matrices;
* `EnsembleSpace.FiniteQuantum.vonNeumann_mix_eq_upper_iff`: for `p ∈ (0, 1)` the upper bound is
  attained exactly when `ρ τ = 0`;
* `EnsembleSpace.FiniteQuantum.orthogonal_iff`: orthogonality is `ρ τ = 0`;
* `EnsembleSpace.FiniteQuantum.vonNeumann_le_log_card`: `S(ρ) ≤ log n`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Matrix
open scoped ComplexOrder

namespace EnsembleSpace.FiniteQuantum

variable (n 𝕜 : Type*) [Fintype n] [RCLike 𝕜]

/-- The density matrices on `𝕜ⁿ`: positive semidefinite matrices of trace one. -/
def densityMatrices : Set (Matrix n n 𝕜) := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- The density matrices on `𝕜ⁿ`, as a type. -/
abbrev DensityMatrix : Type _ := densityMatrices n 𝕜

lemma isConvexSet_densityMatrices :
    letI := ConvexSpace.ofModule (R := ℝ) (M := Matrix n n 𝕜)
    IsConvexSet ℝ (densityMatrices n 𝕜) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := Matrix n n 𝕜)
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  rw [sConvexComb_eq_sum]
  refine ⟨?_, ?_⟩
  · exact posSemidef_sum _ fun ρ hρ ↦ (hw hρ).1.smul (w.nonneg ρ)
  · rw [Finsupp.sum, trace_sum]
    have := w.total
    rw [Finsupp.sum] at this
    rw [← RCLike.ofReal_one (K := 𝕜), ← this, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [trace_smul, (hw hρ).2, RCLike.real_smul_eq_coe_mul, mul_one]

instance : ConvexSpace ℝ (DensityMatrix n 𝕜) :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := Matrix n n 𝕜)
  ConvexSpace.subtype _ (isConvexSet_densityMatrices n 𝕜)

variable {n 𝕜}

lemma DensityMatrix.posSemidef (ρ : DensityMatrix n 𝕜) : ρ.1.PosSemidef := ρ.2.1

lemma DensityMatrix.trace_eq_one (ρ : DensityMatrix n 𝕜) : ρ.1.trace = 1 := ρ.2.2

/-- Mixing density matrices is their convex combination. -/
lemma val_mix (p : I) (ρ τ : DensityMatrix n 𝕜) :
    (mix p ρ τ).1 = (p : ℝ) • ρ.1 + (σ p : ℝ) • τ.1 := by
  let := ConvexSpace.ofModule (R := ℝ) (M := Matrix n n 𝕜)
  rw [mix, subtypeVal_convexCombPair _ (isConvexSet_densityMatrices n 𝕜), convexCombPair_eq_sum]

variable [DecidableEq n]

/-- The von Neumann entropy `S(ρ) = -Tr (ρ log ρ)` of a density matrix, in nats. -/
def vonNeumann (ρ : DensityMatrix n 𝕜) : ℝ := ρ.1.vonNeumannEntropy

lemma vonNeumann_nonneg (ρ : DensityMatrix n 𝕜) : 0 ≤ vonNeumann ρ :=
  ρ.posSemidef.vonNeumannEntropy_nonneg (by simp [ρ.trace_eq_one])

lemma vonNeumann_le_log_card (ρ : DensityMatrix n 𝕜) : vonNeumann ρ ≤ log (Fintype.card n) :=
  ρ.posSemidef.vonNeumannEntropy_le_log_card ρ.trace_eq_one

lemma continuous_vonNeumann : Continuous (vonNeumann : DensityMatrix n 𝕜 → ℝ) :=
  continuousOn_vonNeumannEntropy.comp_continuous continuous_subtypeVal fun ρ ↦ ρ.posSemidef.1

/-- `S(c ρ) = c S(ρ) - c log c` for a density matrix `ρ`. -/
lemma vonNeumannEntropy_smul (c : ℝ) (ρ : DensityMatrix n 𝕜) :
    (c • ρ.1).vonNeumannEntropy = c * vonNeumann ρ + negMulLog c := by
  rw [ρ.posSemidef.1.vonNeumannEntropy_smul, ρ.trace_eq_one]
  simp [vonNeumann]

/-! ### The axioms of entropy -/

lemma vonNeumann_mix_ge (p : I) (ρ τ : DensityMatrix n 𝕜) :
    p * vonNeumann ρ + σ p * vonNeumann τ ≤ vonNeumann (mix p ρ τ) := by
  unfold vonNeumann
  rw [val_mix]
  exact concaveOn_vonNeumannEntropy.2 ρ.posSemidef τ.posSemidef p.2.1 (σ p).2.1
    (coe_add_coe_symm p)

lemma eq_of_vonNeumann_mix_eq (p : I) (ρ τ : DensityMatrix n 𝕜)
    (h : vonNeumann (mix p ρ τ) = p * vonNeumann ρ + σ p * vonNeumann τ) :
    ρ = τ ∨ p = 0 ∨ p = 1 := by
  by_contra! hne
  obtain ⟨hρτ, hp₀, hp₁⟩ := hne
  have hp₀' : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp₀ (Subtype.ext h.symm))
  have hp₁' : (0 : ℝ) < σ p := by
    rw [coe_symm_eq, sub_pos]
    exact lt_of_le_of_ne p.2.2 (fun h ↦ hp₁ (Subtype.ext h))
  have := strictConcaveOn_vonNeumannEntropy.2 ρ.posSemidef τ.posSemidef
    (fun h ↦ hρτ (Subtype.ext h))
    hp₀' hp₁' (coe_add_coe_symm p)
  unfold vonNeumann at h
  rw [val_mix] at h
  simp only [smul_eq_mul] at this
  exact this.ne h.symm

lemma vonNeumann_mix_le (p : I) (ρ τ : DensityMatrix n 𝕜) :
    vonNeumann (mix p ρ τ) ≤ binEntropy p + p * vonNeumann ρ + σ p * vonNeumann τ := by
  have := (ρ.posSemidef.smul p.2.1).vonNeumannEntropy_add_le (τ.posSemidef.smul (σ p).2.1)
  rw [vonNeumannEntropy_smul, vonNeumannEntropy_smul] at this
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← coe_symm_eq]
  unfold vonNeumann at this ⊢
  rw [val_mix]
  linarith

/-- For `p ∈ (0, 1)` the upper variability bound is attained exactly when `ρ τ = 0`. -/
lemma vonNeumann_mix_eq_upper_iff (p : I) (ρ τ : DensityMatrix n 𝕜) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    vonNeumann (mix p ρ τ) = binEntropy p + p * vonNeumann ρ + σ p * vonNeumann τ ↔
      ρ.1 * τ.1 = 0 := by
  have hq : (0 : ℝ) < σ p := by rw [coe_symm_eq]; linarith
  have key := (ρ.posSemidef.smul p.2.1).vonNeumannEntropy_add_eq_iff
    (τ.posSemidef.smul (σ p).2.1)
  rw [vonNeumannEntropy_smul, vonNeumannEntropy_smul, smul_mul_smul_comm, smul_eq_zero,
    or_iff_right (mul_pos hp₀ hq).ne'] at key
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← coe_symm_eq, ← key]
  unfold vonNeumann
  rw [val_mix]
  constructor <;> intro h <;> linarith

/-- Density matrices with `ρ τ = 0` reach the upper variability bound for every `p`. -/
lemma isOrthogonalFor_of_mul_eq_zero {ρ τ : DensityMatrix n 𝕜} (h : ρ.1 * τ.1 = 0) :
    IsOrthogonalFor vonNeumann ρ τ := by
  intro p
  rcases p.2.1.eq_or_lt with hp₀ | hp₀
  · have : p = 0 := Subtype.ext hp₀.symm
    subst this
    simp
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · have : p = 1 := Subtype.ext hp₁
    subst this
    simp
  exact (vonNeumann_mix_eq_upper_iff p ρ τ hp₀ hp₁).2 h

lemma isOrthogonalFor_iff {ρ τ : DensityMatrix n 𝕜} :
    IsOrthogonalFor vonNeumann ρ τ ↔ ρ.1 * τ.1 = 0 := by
  refine ⟨fun h ↦ ?_, isOrthogonalFor_of_mul_eq_zero⟩
  have hh : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  exact (vonNeumann_mix_eq_upper_iff ⟨2⁻¹, by norm_num, by norm_num⟩ ρ τ hh (by norm_num)).1
    (h _)

/-- The maximally mixed state `(card n)⁻¹ • 1`. -/
def maximallyMixed [Nonempty n] : DensityMatrix n 𝕜 :=
  ⟨((Fintype.card n : ℝ)⁻¹ : ℝ) • 1, PosSemidef.one.smul (by positivity), by
    simp [trace_smul, RCLike.real_smul_eq_coe_mul, Fintype.card_ne_zero]⟩

/-- The density matrices on `𝕜ⁿ`, `n ≠ 0`, with the von Neumann entropy form an ensemble
space. -/
instance instEnsembleSpace [Nonempty n] : EnsembleSpace (DensityMatrix n 𝕜) where
  nonempty := ⟨maximallyMixed⟩
  continuous_mix := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, val_mix, coe_symm_eq]
    fun_prop
  entropy := vonNeumann
  continuous_entropy := continuous_vonNeumann
  entropy_mix_ge := vonNeumann_mix_ge
  eq_of_entropy_mix_eq := eq_of_vonNeumann_mix_eq
  entropy_mix_le := vonNeumann_mix_le
  isOrthogonalFor_of_eq p ρ τ hp₀ hp₁ h :=
    isOrthogonalFor_of_mul_eq_zero ((vonNeumann_mix_eq_upper_iff p ρ τ hp₀ hp₁).1 h)
  isOrthogonalFor_mix_iff p a b c hp₀ hp₁ := by
    have hq : (0 : ℝ) < σ p := by rw [coe_symm_eq]; linarith
    simp only [isOrthogonalFor_iff, val_mix]
    constructor
    · rintro ⟨hb, hc⟩
      rw [mul_add, mul_smul_comm, mul_smul_comm, hb, hc, smul_zero, smul_zero, add_zero]
    · intro h
      -- `(p b + p̄ c) a = 0`, so `b a = 0` and `c a = 0`.
      have h' : ((p : ℝ) • b.1 + (σ p : ℝ) • c.1) * a.1 = 0 := by
        simpa [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, a.posSemidef.1.eq,
          b.posSemidef.1.eq, c.posSemidef.1.eq] using congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) h
      have hb := (b.posSemidef.smul p.2.1).mul_eq_zero_of_add_mul_eq_zero
        (c.posSemidef.smul (σ p).2.1) h'
      have hc := (c.posSemidef.smul (σ p).2.1).mul_eq_zero_of_add_mul_eq_zero
        (b.posSemidef.smul p.2.1)
        (by rwa [add_comm] at h')
      rw [smul_mul_assoc, smul_eq_zero, or_iff_right hp₀.ne'] at hb
      rw [smul_mul_assoc, smul_eq_zero, or_iff_right hq.ne'] at hc
      refine ⟨?_, ?_⟩
      · simpa [conjTranspose_mul, a.posSemidef.1.eq, b.posSemidef.1.eq] using
          congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) hb
      · simpa [conjTranspose_mul, a.posSemidef.1.eq, c.posSemidef.1.eq] using
          congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) hc

variable [Nonempty n]

@[simp] lemma entropy_eq_vonNeumann (ρ : DensityMatrix n 𝕜) : entropy ρ = vonNeumann ρ := rfl

/-- Two density matrices are orthogonal exactly when `ρ τ = 0`, that is, when their supports are
orthogonal. -/
lemma orthogonal_iff {ρ τ : DensityMatrix n 𝕜} : Orthogonal ρ τ ↔ ρ.1 * τ.1 = 0 :=
  isOrthogonalFor_iff

end EnsembleSpace.FiniteQuantum
