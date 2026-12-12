/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.MixtureComplete
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The finite quantum space is mixture complete

Theorem 19 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum case in
finite dimension: the density matrices on `𝕜ⁿ` form a mixture complete ensemble space. In finite
dimension more is true. The entropy is at most `log n`, so the condition on the entropies of the
partial mixtures is always satisfied, and every infinite mixture `∑ⱼ pⱼ ρⱼ` converges. Its limit is
the sum of the series of matrices.

The proof is not the one of the note, which has to control the entropy of the limit. The density
matrices are a closed set of matrices, and their entries are at most one in absolute value, so they
form a compact space. A compact ensemble space is mixture complete, and all its infinite mixtures
converge (`EnsembleSpace.Weights.exists_hasMixture_of_compactSpace`).

## Main results

* `EnsembleSpace.FiniteQuantum.instCompactSpace`: the density matrices on `𝕜ⁿ` form a compact space;
* `EnsembleSpace.FiniteQuantum.mixtureComplete`: the space is mixture complete;
* `EnsembleSpace.FiniteQuantum.exists_hasMixture`: every infinite mixture converges;
* `EnsembleSpace.FiniteQuantum.hasMixture_iff`: `∑ⱼ pⱼ ρⱼ` converges to `ρ` if and only if `ρ` is
  the sum of the series of matrices.
-/

@[expose] public noncomputable section

open Convexity Filter Matrix Set Topology
open scoped ComplexOrder

namespace EnsembleSpace.FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-! ### Compactness -/

/-- The entries of a density matrix are at most one in absolute value. -/
lemma norm_apply_le_one (ρ : DensityMatrix n 𝕜) (i j : n) : ‖ρ.1 i j‖ ≤ 1 := by
  have hd (k : n) : 0 ≤ ρ.1 k k := ρ.posSemidef.diag_nonneg
  refine ρ.posSemidef.norm_le_of_norm_apply_self_le (C := 1) (fun k ↦ ?_) i j
  have h : ρ.1 k k ≤ 1 := by
    rw [← ρ.trace_eq_one]
    exact Finset.single_le_sum (f := fun l ↦ ρ.1 l l) (fun l _ ↦ hd l) (Finset.mem_univ k)
  rw [← RCLike.norm_of_nonneg' (hd k)] at h
  exact_mod_cast h

variable (n 𝕜) in
lemma isClosed_densityMatrices : IsClosed (densityMatrices n 𝕜) :=
  isClosed_setOfPred_posSemidef.inter (isClosed_eq (by fun_prop) continuous_const)

variable (n 𝕜) in
lemma isCompact_densityMatrices : IsCompact (densityMatrices n 𝕜) := by
  refine (isCompact_univ_pi fun _ : n ↦ isCompact_univ_pi fun _ : n ↦
    isCompact_closedBall (0 : 𝕜) 1).of_isClosed_subset (isClosed_densityMatrices n 𝕜) ?_
  intro ρ hρ i _ j _
  simpa using norm_apply_le_one ⟨ρ, hρ⟩ i j

/-- The density matrices on `𝕜ⁿ` form a compact space. -/
instance instCompactSpace : CompactSpace (DensityMatrix n 𝕜) :=
  isCompact_iff_compactSpace.1 (isCompact_densityMatrices n 𝕜)

/-! ### The limit of an infinite mixture -/

section Limit

variable (p : Weights) (e : ℕ → DensityMatrix n 𝕜)

lemma val_partialMix (k : ℕ) :
    (p.partialMix e k).1 = (p.P k)⁻¹ • ∑ j ∈ Finset.range (k + 1), p j • (e j).1 :=
  map_finMix_smul (F := fun ρ : DensityMatrix n 𝕜 ↦ ρ.1) val_mix e
    Finset.nonempty_range_add_one fun j _ ↦ p.pos j

/-- The series of matrices `∑ⱼ pⱼ ρⱼ` converges absolutely in every entry. -/
lemma summable_smul_val : Summable fun j ↦ p j • (e j).1 := by
  refine Pi.summable.2 fun i ↦ Pi.summable.2 fun k ↦ .of_norm_bounded p.hasSum.summable fun j ↦ ?_
  rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (p.nonneg j)]
  exact mul_le_of_le_one_right (p.nonneg j) (norm_apply_le_one (e j) i k)

/-- The partial mixtures converge to the sum of the series of matrices. -/
lemma tendsto_val_partialMix :
    Tendsto (fun k ↦ (p.partialMix e k).1) atTop (𝓝 (∑' j, p j • (e j).1)) := by
  simp only [val_partialMix]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).smul
    ((summable_smul_val p e).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

variable {p e} in
/-- An infinite mixture converges to `ρ` if and only if `ρ` is the sum of the series of matrices
`∑ⱼ pⱼ ρⱼ`. -/
theorem hasMixture_iff {ρ : DensityMatrix n 𝕜} :
    p.HasMixture e ρ ↔ HasSum (fun j ↦ p j • (e j).1) ρ.1 := by
  rw [(summable_smul_val p e).hasSum_iff, Weights.HasMixture, tendsto_subtype_rng]
  exact ⟨fun h ↦ tendsto_nhds_unique (tendsto_val_partialMix p e) h,
    fun h ↦ h ▸ tendsto_val_partialMix p e⟩

end Limit

/-! ### Theorem 19 -/

variable [DecidableEq n] [Nonempty n]

variable (n 𝕜) in
/-- **Theorem 19** of the note, quantum case in finite dimension: the density matrices form a
mixture complete ensemble space. -/
theorem mixtureComplete : MixtureComplete (DensityMatrix n 𝕜) :=
  mixtureComplete_of_compactSpace _

variable (p : Weights) (e : ℕ → DensityMatrix n 𝕜)

/-- **Theorem 19** of the note, quantum case in finite dimension: every infinite mixture of density
matrices converges. -/
theorem exists_hasMixture : ∃ ρ, p.HasMixture e ρ := p.exists_hasMixture_of_compactSpace e

omit [Nonempty n] in
/-- The entropies of the partial mixtures are bounded by `log n`. So the condition of Theorem 19 is
always satisfied. -/
lemma bddAbove_vonNeumann_partialMix :
    BddAbove (range fun k ↦ vonNeumann (p.partialMix e k)) :=
  ⟨Real.log (Fintype.card n), by rintro _ ⟨k, rfl⟩; exact vonNeumann_le_log_card _⟩

/-! ### Theorem 15 for the finite quantum space

Part (a), the convergence of the submixtures, is a case of `exists_hasMixture`. Parts (c) and (d)
hold in every ensemble space for which the submixtures converge, see
`EnsembleSpace.Weights.eq_mix_of_hasMixture_comp` and
`EnsembleSpace.Weights.HasMixture.tendsto_entropy`. -/

variable {p e} {ρ : DensityMatrix n 𝕜}

/-- Every reordering of an infinite mixture converges to the same density matrix. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e ρ) (σ : ℕ ≃ ℕ) :
    (p.comp σ.toEmbedding).HasMixture (e ∘ σ) ρ :=
  p.hasMixture_comp_equiv (mixtureComplete n 𝕜) vonNeumann_nonneg h σ

/-- The partial mixtures converge also for the mixing distance, with `D(ρₖ, ρ) ≤ 1 - Pₖ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture (h : p.HasMixture e ρ) (k : ℕ) :
    mixingDistance (p.partialMix e k) ρ ≤ 1 - p.P k :=
  p.mixingDistance_partialMix_le_of_hasMixture (mixtureComplete n 𝕜) vonNeumann_nonneg h k

end EnsembleSpace.FiniteQuantum
