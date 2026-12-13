/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy
public import EnsembleSpace.Quantum.EntropicTopology
public import ForPhyslib.QuantumMechanics.DensityMatrixEmbedding

/-!
# Density operators as limits of density matrices

Inequalities between entropies, mixtures and mixing distances pass from density matrices to the
density operators of finite entropy on a Hilbert space `E` of any dimension. This file provides the
two maps that are needed.

* The **embedding** of the density matrices along a finite orthonormal family `v`,
  `M ↦ ∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ|`, preserves mixtures and the entropy.
* The **cutoff** of a density operator `ρ` to a finite part `F` of a Hilbert basis,
  `ρ ↦ PρP + (1 - tr PρP) |b₀⟩⟨b₀|`, has values in the density matrices and preserves mixtures. The
  second term replaces the division by `tr PρP` in the note on ensemble space completeness
  (`book-problems/ES4/ES4.tex`, proof of Proposition 17), which would not preserve mixtures.

Both preserve mixtures, so neither increases the mixing distance. The cutoffs converge to `ρ` for
the mixing distance, if `F` exhausts the basis. The entropies of the cutoffs need not converge, but
the gap in the upper variability bound does, because it is continuous for the mixing distance
(`EnsembleSpace.tendsto_mixingGap`).

## Main definitions

* `EnsembleSpace.Quantum.ofDensityMatrix`: the embedding;
* `EnsembleSpace.Quantum.toDensityMatrix`: the cutoff.

## Main results

* `EnsembleSpace.Quantum.vnEntropy_ofDensityMatrix`, `EnsembleSpace.Quantum.ofDensityMatrix_mix`,
  `EnsembleSpace.Quantum.toDensityMatrix_mix`: what the maps preserve;
* `EnsembleSpace.Quantum.tendsto_mixingDistance_cutoff`: the cutoffs converge;
* `EnsembleSpace.Quantum.tendsto_mixingGap_cutoff`,
  `EnsembleSpace.Quantum.tendsto_mixingDistance_cutoffMatrix`,
  `EnsembleSpace.Quantum.tendsto_mixingEntropy_cutoffMatrix`: the gaps, the mixing distances and the
  mixing entropies of the cutoffs converge.
-/

@[expose] public noncomputable section

open Convexity Filter QuantumMechanics Real Topology unitInterval
open EnsembleSpace.FiniteQuantum (DensityMatrix vonNeumann)
open scoped InnerProductSpace

namespace EnsembleSpace

/-- The mixing entropy is `log 2` minus the gap in the upper variability bound for equal weights. -/
lemma mixingEntropy_eq_sub_mixingGap {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] (a b : X) : mixingEntropy a b = log 2 - mixingGap entropy half a b := by
  rw [mixingEntropy, mixingGap, coe_half, coe_symm_half, binEntropy_two_inv]
  ring

namespace Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The embedding -/

section Embedding

variable {n : Type*} [Fintype n] [DecidableEq n] {v : n → E} (hv : Orthonormal ℂ v)

include hv in
lemma ofMatrix_mem (M : DensityMatrix n ℂ) : ofMatrix v M.1 ∈ densityOperators E :=
  ⟨isDensityOperator_ofMatrix hv M.posSemidef M.trace_eq_one, by
    rw [vonNeumannEntropy_ofMatrix hv M.posSemidef M.trace_eq_one]
    exact ENNReal.ofReal_ne_top⟩

/-- The density operator `∑ᵢⱼ Mᵢⱼ |vᵢ⟩⟨vⱼ|` of a density matrix `M`. -/
def ofDensityMatrix (M : DensityMatrix n ℂ) : DensityOperator E :=
  ⟨ofMatrix v M.1, ofMatrix_mem hv M⟩

/-- The embedding preserves the entropy. -/
@[simp] lemma vnEntropy_ofDensityMatrix (M : DensityMatrix n ℂ) :
    vnEntropy (ofDensityMatrix hv M) = vonNeumann M := by
  rw [vnEntropy, ofDensityMatrix, vonNeumannEntropy_ofMatrix hv M.posSemidef M.trace_eq_one]
  exact ENNReal.toReal_ofReal (FiniteQuantum.vonNeumann_nonneg M)

/-- The embedding preserves mixtures. -/
lemma ofDensityMatrix_mix (p : I) (M N : DensityMatrix n ℂ) :
    ofDensityMatrix hv (mix p M N) = mix p (ofDensityMatrix hv M) (ofDensityMatrix hv N) := by
  refine DensityOperator.ext ?_
  rw [val_mix]
  simp only [ofDensityMatrix]
  rw [FiniteQuantum.val_mix, ofMatrix_add, ofMatrix_smul, ofMatrix_smul]

lemma mixingDistance_ofDensityMatrix_le (M N : DensityMatrix n ℂ) :
    mixingDistance (ofDensityMatrix hv M) (ofDensityMatrix hv N) ≤ mixingDistance M N :=
  mixingDistance_map_le (ofDensityMatrix_mix hv) M N

/-- The embedding preserves the gap in the upper variability bound. -/
lemma mixingGap_ofDensityMatrix (p : I) (M N : DensityMatrix n ℂ) :
    mixingGap vnEntropy p (ofDensityMatrix hv M) (ofDensityMatrix hv N) =
      mixingGap vonNeumann p M N := by
  simp only [mixingGap, ← ofDensityMatrix_mix, vnEntropy_ofDensityMatrix]

end Embedding

/-! ### The cutoff -/

section Cutoff

variable {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℂ E)

/-- The cutoff of a density operator to the part `F` of a Hilbert basis, as a density matrix. -/
def toDensityMatrix {F : Finset ι} (i₀ : F) (ρ : DensityOperator E) : DensityMatrix F ℂ :=
  ⟨cutoff b i₀ ρ.1, posSemidef_cutoff b i₀ ρ.isDensityOperator,
    trace_cutoff b i₀ ρ.isDensityOperator⟩

/-- The cutoff preserves mixtures. -/
lemma toDensityMatrix_mix {F : Finset ι} (i₀ : F) (p : I) (ρ τ : DensityOperator E) :
    toDensityMatrix b i₀ (mix p ρ τ) =
      mix p (toDensityMatrix b i₀ ρ) (toDensityMatrix b i₀ τ) := by
  refine Subtype.ext ?_
  rw [FiniteQuantum.val_mix]
  simp only [toDensityMatrix]
  rw [val_mix]
  exact cutoff_smul_add_smul b i₀ ρ.isDensityOperator.nonneg τ.isDensityOperator.nonneg p.2.1
    (σ p).2.1 (coe_add_coe_symm p)

/-- The cutoff does not increase the mixing distance. -/
lemma mixingDistance_toDensityMatrix_le {F : Finset ι} (i₀ : F) (ρ τ : DensityOperator E) :
    mixingDistance (toDensityMatrix b i₀ ρ) (toDensityMatrix b i₀ τ) ≤ mixingDistance ρ τ :=
  mixingDistance_map_le (toDensityMatrix_mix b i₀) ρ τ

/-- The cutoff to the part `F ∪ {i₀}` of the Hilbert basis. -/
def cutoffMatrix (i₀ : ι) (F : Finset ι) (ρ : DensityOperator E) :
    DensityMatrix ↥(insert i₀ F) ℂ :=
  toDensityMatrix b ⟨i₀, Finset.mem_insert_self i₀ F⟩ ρ

omit [CompleteSpace E] [DecidableEq ι] in
lemma orthonormal_restrict (F : Finset ι) : Orthonormal ℂ fun i : F ↦ b i :=
  b.orthonormal.comp _ Subtype.val_injective

/-- The cutoffs converge for the mixing distance. -/
theorem tendsto_mixingDistance_cutoff (i₀ : ι) (ρ : DensityOperator E) :
    Tendsto (fun F ↦ mixingDistance
      (ofDensityMatrix (orthonormal_restrict b (insert i₀ F)) (cutoffMatrix b i₀ F ρ)) ρ)
      atTop (𝓝 0) :=
  tendsto_mixingDistance_of_tendsto_inner dense_univ fun x _ y _ ↦
    tendsto_inner_ofMatrix_cutoff b ρ.isDensityOperator i₀ x y

/-- The gap in the upper variability bound is the limit of the gaps of the cutoffs. -/
theorem tendsto_mixingGap_cutoff (i₀ : ι) (p : I) (ρ τ : DensityOperator E) :
    Tendsto (fun F ↦ mixingGap vonNeumann p (cutoffMatrix b i₀ F ρ) (cutoffMatrix b i₀ F τ))
      atTop (𝓝 (mixingGap vnEntropy p ρ τ)) :=
  (tendsto_mixingGap vnEntropy_mix_ge vnEntropy_mix_le (tendsto_const_nhds (x := p))
    (tendsto_mixingDistance_cutoff b i₀ ρ) (tendsto_mixingDistance_cutoff b i₀ τ)).congr
      fun _ ↦ mixingGap_ofDensityMatrix _ p _ _

/-- The mixing distance is the limit of the mixing distances of the cutoffs. -/
theorem tendsto_mixingDistance_cutoffMatrix (i₀ : ι) (ρ τ : DensityOperator E) :
    Tendsto (fun F ↦ mixingDistance (cutoffMatrix b i₀ F ρ) (cutoffMatrix b i₀ F τ))
      atTop (𝓝 (mixingDistance ρ τ)) := by
  have h := ((tendsto_mixingDistance_cutoff b i₀ ρ).add
    (tendsto_mixingDistance_cutoff b i₀ τ)).const_sub (mixingDistance ρ τ)
  rw [add_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun F ↦ ?_)
    fun F ↦ mixingDistance_toDensityMatrix_le b _ ρ τ
  have hv := orthonormal_restrict b (insert i₀ F)
  have h₁ := mixingDistance_triangle ρ (ofDensityMatrix hv (cutoffMatrix b i₀ F ρ)) τ
  have h₂ := mixingDistance_triangle (ofDensityMatrix hv (cutoffMatrix b i₀ F ρ))
    (ofDensityMatrix hv (cutoffMatrix b i₀ F τ)) τ
  have h₃ := mixingDistance_ofDensityMatrix_le hv (cutoffMatrix b i₀ F ρ) (cutoffMatrix b i₀ F τ)
  rw [mixingDistance_comm ρ (ofDensityMatrix _ _)] at h₁
  beta_reduce
  linarith

instance (i₀ : ι) (F : Finset ι) : Nonempty ↥(insert i₀ F) :=
  ⟨⟨i₀, Finset.mem_insert_self i₀ F⟩⟩

/-- The mixing entropy is the limit of the mixing entropies of the cutoffs. -/
theorem tendsto_mixingEntropy_cutoffMatrix [TopologicalSpace.SeparableSpace E] [Nontrivial E]
    (i₀ : ι) (ρ τ : DensityOperator E) :
    Tendsto (fun F ↦ mixingEntropy (cutoffMatrix b i₀ F ρ) (cutoffMatrix b i₀ F τ))
      atTop (𝓝 (mixingEntropy ρ τ)) := by
  simp only [mixingEntropy_eq_sub_mixingGap]
  exact (tendsto_mixingGap_cutoff b i₀ half ρ τ).const_sub (log 2)

end Cutoff

/-- A Hilbert basis and one of its elements. They exist if there is a density operator. -/
lemma exists_hilbertBasis_index (ρ : DensityOperator E) :
    ∃ (w : Set E) (_ : HilbertBasis w ℂ E), Nonempty w := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  refine ⟨w, b, not_isEmpty_iff.1 fun _ ↦ ρ.isDensityOperator.ne_zero ?_⟩
  have h (x : E) : x = 0 := (b.hasSum_repr x).unique hasSum_empty
  exact ContinuousLinearMap.ext fun x ↦ h _

end Quantum

end EnsembleSpace
