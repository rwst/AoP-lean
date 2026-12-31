/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixtureComplete
public import EnsembleSpace.Quantum.EntropicTopology
import ForPhyslib.QuantumMechanics.EntropyContinuity
import ForPhyslib.QuantumMechanics.TraceDistance

/-!
# The quantum space is mixture complete

Theorem 19 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum case on
a separable Hilbert space of any dimension: an infinite mixture `∑ⱼ pⱼ ρⱼ` of density operators of
finite entropy converges in `τ_S` if and only if the entropies of its partial mixtures `mₙ` are
bounded.

There is only one candidate for the limit, the operator `m = ∑ⱼ pⱼ ρⱼ`. The series converges
absolutely in the trace norm, and `m` is a density operator, but its entropy can be infinite. The
mixture converges exactly when it is finite. The proof is the one of the note:

* the entropy is lower semicontinuous in the trace norm, so `S(m) ≤ lim inf S(mₙ)`
  (`QuantumMechanics.vonNeumannEntropy_le_liminf`);
* `Pₙ mₙ ≤ m`, so `mₙ` is a component of `m` with the weight `Pₙ`, and concavity gives
  `Pₙ S(mₙ) ≤ S(m)`. Since `Pₙ → 1`, `lim sup S(mₙ) ≤ S(m)`.

So `S(mₙ) → S(m)` in `[0, ∞]` for every infinite mixture.

## Main definitions

* `EnsembleSpace.Quantum.mixTraceClass`: the operator `∑ⱼ pⱼ ρⱼ`, in the trace class.

## Main results

* `EnsembleSpace.Quantum.tendsto_vonNeumannEntropy_partialMix`: `S(mₙ) → S(m)` in `[0, ∞]`;
* `EnsembleSpace.Quantum.hasMixture_iff`: `∑ⱼ pⱼ ρⱼ` converges to `ρ` if and only if `ρ` is the sum
  of the series in the trace norm;
* `EnsembleSpace.Quantum.exists_hasMixture_iff_ne_top`: it converges if and only if the operator
  `∑ⱼ pⱼ ρⱼ` has finite entropy;
* `EnsembleSpace.Quantum.mixtureComplete`: the space is mixture complete;
* `EnsembleSpace.Quantum.exists_hasMixture_iff`: an infinite mixture converges if and only if the
  entropies of its partial mixtures are bounded.
-/

@[expose] public noncomputable section

open Convexity Filter PhyslibAlpha.ProbabilisticTheory QuantumMechanics Set Topology
open scoped ComplexOrder ENNReal

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (p : Weights) (e : ℕ → DensityOperator E)

/-! ### The operator of an infinite mixture -/

/-- The operator `∑ⱼ pⱼ ρⱼ` of the infinite mixture, in the trace class. -/
def mixTraceClass : TraceClass E := ∑' j, (p j : ℂ) • (e j).toTraceClass

lemma norm_toTraceClass (ρ : DensityOperator E) : ‖ρ.toTraceClass‖ = 1 :=
  ρ.isDensityOperator.traceNorm_eq_one

/-- The series `∑ⱼ pⱼ ρⱼ` converges absolutely in the trace norm. -/
lemma hasSum_mixTraceClass :
    HasSum (fun j ↦ (p j : ℂ) • (e j).toTraceClass) (mixTraceClass p e) :=
  (Summable.of_norm_bounded p.hasSum.summable fun j ↦ by
    rw [norm_smul, norm_toTraceClass, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (p.nonneg j)]).hasSum

lemma toTraceClass_partialMix (n : ℕ) : (p.partialMix e n).toTraceClass =
    ((p.P n)⁻¹ : ℝ) • ∑ j ∈ Finset.range (n + 1), p j • (e j).toTraceClass :=
  map_finMix_smul (F := DensityOperator.toTraceClass) (fun t ρ τ ↦ Subtype.ext (val_mix t ρ τ)) e
    Finset.nonempty_range_add_one fun j _ ↦ p.pos j

/-- The partial mixtures converge to the sum of the series in the trace norm. -/
lemma tendsto_toTraceClass_partialMix :
    Tendsto (fun n ↦ (p.partialMix e n).toTraceClass) atTop (𝓝 (mixTraceClass p e)) := by
  simp only [toTraceClass_partialMix]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).smul
    ((hasSum_mixTraceClass p e).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

lemma tendsto_traceENorm_partialMix :
    Tendsto (fun n ↦ traceENorm ((p.partialMix e n).1 - (mixTraceClass p e).1)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal
    (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_toTraceClass_partialMix p e))
  rw [ENNReal.ofReal_zero] at h
  exact h.congr fun n ↦ (traceENorm_eq_ofReal
    ((p.partialMix e n).toTraceClass - mixTraceClass p e).2).symm

/-- The operator of an infinite mixture is a density operator. -/
lemma isDensityOperator_mixTraceClass : IsDensityOperator (mixTraceClass p e).1 :=
  isDensityOperator_of_tendsto_traceENorm
    (.of_forall fun n ↦ (p.partialMix e n).isDensityOperator) (tendsto_traceENorm_partialMix p e)

/-- `Pₙ mₙ ≤ m`: the partial mixture `mₙ` is a component of `m` with the weight `Pₙ`. -/
lemma P_smul_partialMix_le (n : ℕ) :
    ((p.P n : ℝ) : ℂ) • (p.partialMix e n).1 ≤ (mixTraceClass p e).1 := by
  have hs := (hasSum_mixTraceClass p e).mapL TraceClass.toOperator
  have hP : ((p.P n : ℝ) : ℂ) • (p.partialMix e n).1 =
      ∑ j ∈ Finset.range (n + 1), TraceClass.toOperator ((p j : ℂ) • (e j).toTraceClass) := by
    have h := congrArg (fun T ↦ TraceClass.toOperator ((p.P n : ℂ) • T))
      (toTraceClass_partialMix p e n)
    rw [← map_sum]
    refine h.trans (congrArg TraceClass.toOperator ?_)
    rw [Complex.coe_smul, smul_inv_smul₀ (p.P_pos n).ne']
    rfl
  rw [hP]
  refine sum_le_hasSum _ (fun j _ ↦ ?_) hs
  rw [map_smul]
  exact smul_nonneg (by exact_mod_cast p.nonneg j) (e j).isDensityOperator.nonneg

/-! ### Convergence -/

/-- The entropies of the partial mixtures converge to the entropy of the mixture, in `[0, ∞]`. -/
theorem tendsto_vonNeumannEntropy_partialMix :
    Tendsto (fun n ↦ vonNeumannEntropy (p.partialMix e n).1) atTop
      (𝓝 (vonNeumannEntropy (mixTraceClass p e).1)) := by
  have hm := isDensityOperator_mixTraceClass p e
  refine tendsto_of_le_liminf_of_limsup_le (vonNeumannEntropy_le_liminf
    (fun n ↦ (p.partialMix e n).isDensityOperator) hm (tendsto_traceENorm_partialMix p e)) ?_
  have hP : Tendsto (fun n ↦ (ENNReal.ofReal (p.P n))⁻¹ * vonNeumannEntropy (mixTraceClass p e).1)
      atTop (𝓝 (vonNeumannEntropy (mixTraceClass p e).1)) := by
    have h := ENNReal.Tendsto.mul_const (b := vonNeumannEntropy (mixTraceClass p e).1)
      (ENNReal.tendsto_ofReal p.tendsto_P).inv (Or.inl (by simp))
    simpa using h
  rw [← hP.limsup_eq]
  refine limsup_le_limsup (.of_forall fun n ↦ ?_)
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 (p.P_pos n)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ofReal_mul_vonNeumannEntropy_le (p.partialMix e n).isDensityOperator hm (p.P_pos n)
    (P_smul_partialMix_le p e n)

variable {p e}

/-- An infinite mixture converges to `ρ` if and only if `ρ` is the sum of the series `∑ⱼ pⱼ ρⱼ` in
the trace norm. -/
theorem hasMixture_iff {ρ : DensityOperator E} :
    p.HasMixture e ρ ↔ HasSum (fun j ↦ (p j : ℂ) • (e j).toTraceClass) ρ.toTraceClass := by
  have hs := hasSum_mixTraceClass p e
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_iff.2 ⟨?_, ?_⟩⟩
  · rwa [tendsto_nhds_unique ((continuous_toTraceClass.tendsto ρ).comp h)
      (tendsto_toTraceClass_partialMix p e)]
  · rw [tendsto_mixingDistance_iff, h.unique hs]
    exact tendsto_toTraceClass_partialMix p e
  · have h₁ : ρ.1 = (mixTraceClass p e).1 := congrArg Subtype.val (h.unique hs)
    refine (ENNReal.tendsto_toReal ρ.vonNeumannEntropy_ne_top).comp ?_
    exact congrArg vonNeumannEntropy h₁ ▸ tendsto_vonNeumannEntropy_partialMix p e

variable (p e)

/-- An infinite mixture converges if and only if its operator `∑ⱼ pⱼ ρⱼ` has finite entropy. -/
theorem exists_hasMixture_iff_ne_top :
    (∃ ρ, p.HasMixture e ρ) ↔ vonNeumannEntropy (mixTraceClass p e).1 ≠ ⊤ := by
  refine ⟨fun ⟨ρ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : ρ.1 = (mixTraceClass p e).1 :=
      congrArg Subtype.val ((hasMixture_iff.1 h).unique (hasSum_mixTraceClass p e))
    exact congrArg vonNeumannEntropy h₁ ▸ ρ.vonNeumannEntropy_ne_top
  · exact ⟨⟨_, isDensityOperator_mixTraceClass p e, h⟩,
      hasMixture_iff.2 (hasSum_mixTraceClass p e)⟩

/-- If the entropies of the partial mixtures are bounded, the mixture has finite entropy. -/
lemma vonNeumannEntropy_mixTraceClass_ne_top
    (h : BddAbove (range fun n ↦ vnEntropy (p.partialMix e n))) :
    vonNeumannEntropy (mixTraceClass p e).1 ≠ ⊤ := by
  obtain ⟨B, hB⟩ := h
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
    (le_of_tendsto' (tendsto_vonNeumannEntropy_partialMix p e) fun n ↦ ?_)
  rw [← ENNReal.ofReal_toReal (p.partialMix e n).vonNeumannEntropy_ne_top]
  exact ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩)

/-! ### Theorem 19 -/

variable [TopologicalSpace.SeparableSpace E] [Nontrivial E]

variable (E) in
/-- **Theorem 19** of the note, quantum case: the density operators of finite entropy form a mixture
complete ensemble space. -/
theorem mixtureComplete : MixtureComplete (DensityOperator E) := fun p e h _ ↦
  (exists_hasMixture_iff_ne_top p e).2 (vonNeumannEntropy_mixTraceClass_ne_top p e h)

/-- **Theorem 19** of the note, quantum case: an infinite mixture converges if and only if the
entropies of its partial mixtures are bounded. -/
theorem exists_hasMixture_iff :
    (∃ ρ, p.HasMixture e ρ) ↔ BddAbove (range fun n ↦ vnEntropy (p.partialMix e n)) :=
  p.exists_hasMixture_iff (mixtureComplete E) vnEntropy_nonneg e

/-! ### Theorem 15 for the quantum space

Parts (c) and (d) hold in every ensemble space for which the submixtures converge, see
`EnsembleSpace.Weights.eq_mix_of_hasMixture_comp` and
`EnsembleSpace.Weights.HasMixture.tendsto_entropy`. -/

variable {p e} {ρ : DensityOperator E}

/-- Every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp (h : p.HasMixture e ρ) (f : ℕ ↪ ℕ) :
    ∃ ρ', (p.comp f).HasMixture (e ∘ f) ρ' :=
  p.exists_hasMixture_comp (mixtureComplete E) vnEntropy_nonneg h f

/-- Every reordering of a convergent mixture converges to the same density operator. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e ρ) (σ : ℕ ≃ ℕ) :
    (p.comp σ.toEmbedding).HasMixture (e ∘ σ) ρ :=
  p.hasMixture_comp_equiv (mixtureComplete E) vnEntropy_nonneg h σ

/-- The partial mixtures of a convergent mixture converge also for the mixing distance, with
`D(ρₙ, ρ) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture (h : p.HasMixture e ρ) (n : ℕ) :
    mixingDistance (p.partialMix e n) ρ ≤ 1 - p.P n :=
  p.mixingDistance_partialMix_le_of_hasMixture (mixtureComplete E) vnEntropy_nonneg h n

end EnsembleSpace.Quantum
