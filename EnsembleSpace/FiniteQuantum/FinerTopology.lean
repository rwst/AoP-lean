/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.MixtureComplete
public import EnsembleSpace.Refinement
import EnsembleSpace.FiniteQuantum.MixtureComplete
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# A finer admissible topology on the density matrices

Theorem 18 (b) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) says that
`τ_S` is the coarsest topology that satisfies the axioms of ensemble, mixture and entropy. It is not
the only one. In dimension at least two, already for a qubit, there is a strictly finer topology on
the density matrices that satisfies the axioms, with the same mixtures and the von Neumann entropy.

Fix a pure state `|i⟩` and an orthogonal one `|j⟩`. The *tilt* of a density matrix from `|i⟩` is

`g(ρ) = |ρᵢⱼ|² / (1 - ρᵢᵢ)`, and `g(|i⟩⟨i|) = 0`.

For a qubit with Bloch vector `x`, and `z` the Bloch vector of `|i⟩`, this is
`|x_⊥|² / (2 (1 - x · z))`, with `x_⊥` the part of `x` orthogonal to `z`. The denominator `1 - ρᵢᵢ`
is the probability of "no" in the test for `|i⟩`. The new topology is the coarsest one that contains
the topology of the matrix entries and makes `g` continuous.

* `0 ≤ g ≤ 1`, since `|ρᵢⱼ|² ≤ ρᵢᵢ ρⱼⱼ ≤ 1 - ρᵢᵢ`, and `g` is continuous for the matrix entries
  except at `|i⟩⟨i|`. So the topology changes only there: convergence to `|i⟩⟨i|` now requires
  `g → 0`.
* `g` is convex. At a mixture with the value `|i⟩⟨i|`, each component is `|i⟩⟨i|` or has weight zero,
  so the upper bound `p g(ρ) + (1 - p) g(τ)` for `g` tends to zero. Hence mixing stays continuous.
* The pure states `cos θ |i⟩ + sin θ |j⟩`, `θ ≠ 0`, have `g = cos² θ`. For `θ → 0` they do not
  converge to `|i⟩⟨i|` any more.

The same infinite mixtures converge as before, to the same limits, so the new space is mixture
complete as well. But it is not compact, and a small rotation of the preparation of `|i⟩` does not
give an ensemble close to `|i⟩⟨i|`.

## Main definitions

* `EnsembleSpace.FiniteQuantum.missProb`, `EnsembleSpace.FiniteQuantum.tilt`: `1 - ρᵢᵢ` and `g`;
* `EnsembleSpace.FiniteQuantum.tiltTopology`: the finer topology;
* `EnsembleSpace.FiniteQuantum.tiltEnsembleSpace`: the ensemble space with this topology;
* `EnsembleSpace.FiniteQuantum.rotated`: the pure state `cos θ |i⟩ + sin θ |j⟩`.

## Main results

* `EnsembleSpace.FiniteQuantum.tilt_mix_le`: `g` is convex;
* `EnsembleSpace.FiniteQuantum.not_tendsto_rotated`: the rotated pure states do not converge;
* `EnsembleSpace.FiniteQuantum.tiltTopology_lt`: the topology is strictly finer;
* `EnsembleSpace.FiniteQuantum.hasMixture_tiltTopology_iff`,
  `EnsembleSpace.FiniteQuantum.mixtureComplete_tiltTopology`: infinite mixtures;
* `EnsembleSpace.FiniteQuantum.not_compactSpace_tiltTopology`: the space is not compact;
* `EnsembleSpace.FiniteQuantum.exists_ensembleSpace_lt`: all in one statement.
-/

@[expose] public noncomputable section

open Convexity Filter Matrix Set Topology unitInterval
open scoped ComplexOrder

namespace EnsembleSpace.FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-! ### The tilt -/

/-- The probability `1 - ρᵢᵢ` of "no" in the test for the pure state `|i⟩`. -/
def missProb (i : n) (ρ : DensityMatrix n 𝕜) : ℝ := 1 - RCLike.re (ρ.1 i i)

/-- The tilt `|ρᵢⱼ|² / (1 - ρᵢᵢ)` of a density matrix `ρ` from the pure state `|i⟩` in the direction
of `|j⟩`. It is `0` for `|i⟩⟨i|`, by the convention `x / 0 = 0`. -/
def tilt (i j : n) (ρ : DensityMatrix n 𝕜) : ℝ := ‖ρ.1 i j‖ ^ 2 / missProb i ρ

variable {i j : n}

lemma missProb_mix (p : I) (ρ τ : DensityMatrix n 𝕜) :
    missProb i (mix p ρ τ) = p * missProb i ρ + σ p * missProb i τ := by
  simp only [missProb, val_mix, Matrix.add_apply, Matrix.smul_apply, map_add, RCLike.smul_re,
    coe_symm_eq]
  ring

lemma continuous_val_apply (i j : n) : Continuous fun ρ : DensityMatrix n 𝕜 ↦ ρ.1 i j :=
  continuous_subtypeVal.matrix_elem i j

lemma continuous_missProb : Continuous (missProb i : DensityMatrix n 𝕜 → ℝ) :=
  continuous_const.sub (RCLike.continuous_re.comp (continuous_val_apply i i))

/-- `|ρᵢⱼ|² ≤ 1 - ρᵢᵢ`, since `|ρᵢⱼ|² ≤ ρᵢᵢ ρⱼⱼ` and `ρᵢᵢ + ρⱼⱼ ≤ 1`. -/
lemma norm_sq_apply_le_missProb (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) :
    ‖ρ.1 i j‖ ^ 2 ≤ missProb i ρ := by
  classical
  have hd (k : n) : 0 ≤ RCLike.re (ρ.1 k k) := (RCLike.nonneg_iff.1 ρ.posSemidef.diag_nonneg).1
  have h₁ : RCLike.re (ρ.1 i i) + RCLike.re (ρ.1 j j) ≤ 1 := by
    have : ∑ k, RCLike.re (ρ.1 k k) = 1 := by
      simpa [Matrix.trace] using congrArg RCLike.re ρ.trace_eq_one
    rw [← this, ← Finset.sum_pair (f := fun k ↦ RCLike.re (ρ.1 k k)) hij]
    exact Finset.sum_le_univ_sum_of_nonneg hd
  have h₂ : ‖ρ.1 i j‖ ^ 2 ≤ RCLike.re (ρ.1 i i) * RCLike.re (ρ.1 j j) := by
    rw [← RCLike.normSq_eq_def']
    exact ρ.posSemidef.normSq_le i j
  rw [missProb]
  nlinarith [hd i, hd j]

lemma missProb_nonneg (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) : 0 ≤ missProb i ρ :=
  (sq_nonneg _).trans (norm_sq_apply_le_missProb hij ρ)

lemma tilt_nonneg (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) : 0 ≤ tilt i j ρ :=
  div_nonneg (sq_nonneg _) (missProb_nonneg hij ρ)

lemma tilt_le_one (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) : tilt i j ρ ≤ 1 :=
  div_le_one_of_le₀ (norm_sq_apply_le_missProb hij ρ) (missProb_nonneg hij ρ)

lemma tilt_eq_zero {ρ : DensityMatrix n 𝕜} (h : missProb i ρ = 0) : tilt i j ρ = 0 := by
  rw [tilt, h, div_zero]

lemma tilt_mul_missProb (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) :
    tilt i j ρ * missProb i ρ = ‖ρ.1 i j‖ ^ 2 := by
  refine div_mul_cancel_of_imp fun h ↦ le_antisymm ?_ (sq_nonneg _)
  rw [← h]
  exact norm_sq_apply_le_missProb hij ρ

/-- The tilt is convex. -/
lemma tilt_mix_le (hij : i ≠ j) (p : I) (ρ τ : DensityMatrix n 𝕜) :
    tilt i j (mix p ρ τ) ≤ p * tilt i j ρ + σ p * tilt i j τ := by
  have hp := p.2.1
  have hq := (σ p).2.1
  have hρ := tilt_nonneg hij ρ
  have hτ := tilt_nonneg hij τ
  refine div_le_of_le_mul₀ (missProb_nonneg hij _) (by positivity) ?_
  have hn : ‖(mix p ρ τ).1 i j‖ ≤ p * ‖ρ.1 i j‖ + σ p * ‖τ.1 i j‖ := by
    rw [val_mix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
  have h₁ := tilt_mul_missProb hij ρ
  have h₂ := tilt_mul_missProb hij τ
  -- `2 |ρᵢⱼ| |τᵢⱼ| ≤ g(ρ) h(τ) + g(τ) h(ρ)`
  have h₃ : 2 * (‖ρ.1 i j‖ * ‖τ.1 i j‖) ≤
      tilt i j ρ * missProb i τ + tilt i j τ * missProb i ρ := by
    have hA := missProb_nonneg hij ρ
    have hB := missProb_nonneg hij τ
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * (‖ρ.1 i j‖ * ‖τ.1 i j‖)) ^ 2
        = 4 * ((tilt i j ρ * missProb i ρ) * (tilt i j τ * missProb i τ)) := by rw [h₁, h₂]; ring
      _ ≤ _ := by
        nlinarith [sq_nonneg (tilt i j ρ * missProb i τ - tilt i j τ * missProb i ρ)]
  rw [missProb_mix]
  calc ‖(mix p ρ τ).1 i j‖ ^ 2 ≤ (p * ‖ρ.1 i j‖ + σ p * ‖τ.1 i j‖) ^ 2 := by gcongr
    _ = p ^ 2 * ‖ρ.1 i j‖ ^ 2 + σ p ^ 2 * ‖τ.1 i j‖ ^ 2 +
        p * σ p * (2 * (‖ρ.1 i j‖ * ‖τ.1 i j‖)) := by ring
    _ ≤ p ^ 2 * ‖ρ.1 i j‖ ^ 2 + σ p ^ 2 * ‖τ.1 i j‖ ^ 2 +
        p * σ p * (tilt i j ρ * missProb i τ + tilt i j τ * missProb i ρ) := by gcongr
    _ = _ := by rw [← h₁, ← h₂]; ring

/-- The tilt is continuous for the matrix entries, except at `|i⟩⟨i|`. -/
lemma continuousAt_tilt {ρ : DensityMatrix n 𝕜} (h : missProb i ρ ≠ 0) :
    ContinuousAt (tilt i j) ρ :=
  ContinuousAt.div ((continuous_val_apply i j).norm.pow 2).continuousAt
    continuous_missProb.continuousAt h

/-! ### The finer topology -/

variable (𝕜) in
/-- The coarsest topology on the density matrices that contains the topology of the matrix entries
and makes the tilt continuous. -/
abbrev tiltTopology (i j : n) : TopologicalSpace (DensityMatrix n 𝕜) :=
  refinedTopology (tilt i j)

variable (𝕜) in
lemma tiltTopology_le (i j : n) : tiltTopology 𝕜 i j ≤ instTopologicalSpaceSubtype :=
  refinedTopology_le _

/-- Convergence for the finer topology is convergence of the matrix entries and of the tilt. -/
lemma tendsto_tiltTopology_iff {ι : Type*} {l : Filter ι} {u : ι → DensityMatrix n 𝕜}
    {ρ : DensityMatrix n 𝕜} :
    Tendsto u l (@nhds _ (tiltTopology 𝕜 i j) ρ) ↔
      Tendsto u l (𝓝 ρ) ∧ Tendsto (fun k ↦ tilt i j (u k)) l (𝓝 (tilt i j ρ)) :=
  tendsto_refinedTopology_iff

/-- The tilt of a mixture depends continuously on the coefficient and on the two density matrices,
if their tilts are continuous. At `|i⟩⟨i|`, the only point where the tilt is not continuous, this
follows from its convexity. -/
lemma continuous_tilt_mix [DecidableEq n] [Nonempty n] (hij : i ≠ j) {Y : Type*}
    [TopologicalSpace Y] {p : Y → I} {a b : Y → DensityMatrix n 𝕜} (hp : Continuous p)
    (ha : Continuous fun y ↦ (a y).1) (hb : Continuous fun y ↦ (b y).1)
    (ha' : Continuous fun y ↦ tilt i j (a y))
    (hb' : Continuous fun y ↦ tilt i j (b y)) :
    Continuous fun y ↦ tilt i j (mix (p y) (a y) (b y)) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases h : missProb i (mix (p y) (a y) (b y)) = 0
  · have h₀ : (p y : ℝ) * tilt i j (a y) + σ (p y) * tilt i j (b y) = 0 := by
      rw [missProb_mix, add_eq_zero_iff_of_nonneg
        (mul_nonneg (p y).2.1 (missProb_nonneg hij _))
        (mul_nonneg (σ (p y)).2.1 (missProb_nonneg hij _)), mul_eq_zero, mul_eq_zero] at h
      rcases h with ⟨h₁ | h₁, h₂ | h₂⟩ <;>
        simp only [h₁, h₂, tilt_eq_zero, zero_mul, mul_zero, add_zero]
    have h₁ : Continuous fun y ↦ (p y : ℝ) * tilt i j (a y) + σ (p y) * tilt i j (b y) := by
      fun_prop
    rw [ContinuousAt, tilt_eq_zero h]
    exact squeeze_zero (fun _ ↦ tilt_nonneg hij _) (fun _ ↦ tilt_mix_le hij _ _ _)
      (h₀ ▸ h₁.tendsto y)
  · exact (continuousAt_tilt h).comp
      (f := fun y ↦ mix (p y) (a y) (b y))
      (continuous_mix.comp (hp.prodMk ((continuous_induced_rng.2 ha).prodMk
        (continuous_induced_rng.2 hb)))).continuousAt

variable [DecidableEq n] [Nonempty n]

variable (𝕜) in
/-- The density matrices with the finer topology form an ensemble space, with the same mixtures and
the von Neumann entropy. -/
@[implicit_reducible]
def tiltEnsembleSpace (hij : i ≠ j) : @EnsembleSpace (DensityMatrix n 𝕜) _ (tiltTopology 𝕜 i j) :=
  refineOfContinuous (tilt i j) <| by
    have h : Continuous[tiltTopology 𝕜 i j, _] fun ρ : DensityMatrix n 𝕜 ↦ ρ.1 :=
      continuous_le_dom (tiltTopology_le 𝕜 i j) continuous_subtypeVal
    have h' := continuous_refinedTopology (tilt i j : DensityMatrix n 𝕜 → ℝ)
    let := tiltTopology 𝕜 i j
    have h₁ : Continuous fun q : I × DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ q.2.1 := by fun_prop
    have h₂ : Continuous fun q : I × DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ q.2.2 := by fun_prop
    exact continuous_tilt_mix hij continuous_fst (h.comp h₁) (h.comp h₂) (h'.comp h₁)
      (h'.comp h₂)

lemma entropy_tiltEnsembleSpace (hij : i ≠ j) (ρ : DensityMatrix n 𝕜) :
    (tiltEnsembleSpace 𝕜 hij).entropy ρ = vonNeumann ρ := rfl

/-! ### It is strictly finer: rotated pure states -/

variable (𝕜) in
/-- The state vector `cos θ |i⟩ + sin θ |j⟩`. -/
def rotatedVec (i j : n) (θ : ℝ) : n → 𝕜 :=
  Pi.single i (Real.cos θ : 𝕜) + Pi.single j (Real.sin θ : 𝕜)

omit [Fintype n] [Nonempty n] in
lemma rotatedVec_apply_left (hij : i ≠ j) (θ : ℝ) : rotatedVec 𝕜 i j θ i = (Real.cos θ : 𝕜) := by
  simp [rotatedVec, hij]

omit [Fintype n] [Nonempty n] in
lemma rotatedVec_apply_right (hij : i ≠ j) (θ : ℝ) : rotatedVec 𝕜 i j θ j = (Real.sin θ : 𝕜) := by
  simp [rotatedVec, hij.symm]

variable (𝕜) in
/-- The pure state of the vector `cos θ |i⟩ + sin θ |j⟩`. -/
def rotated (hij : i ≠ j) (θ : ℝ) : DensityMatrix n 𝕜 :=
  ⟨vecMulVec (rotatedVec 𝕜 i j θ) (star (rotatedVec 𝕜 i j θ)), posSemidef_vecMulVec_self_star _, by
    have h : (Real.cos θ : 𝕜) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      norm_cast
      rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [trace_vecMulVec, rotatedVec, add_dotProduct, single_dotProduct, single_dotProduct]
    change _ * star (rotatedVec 𝕜 i j θ i) + _ * star (rotatedVec 𝕜 i j θ j) = _
    rw [rotatedVec_apply_left hij, rotatedVec_apply_right hij]
    simpa using h⟩

omit [Nonempty n] in
lemma continuous_rotated (hij : i ≠ j) : Continuous (rotated 𝕜 hij) := by
  have h : Continuous (rotatedVec 𝕜 i j) := by
    have h₁ : Continuous fun θ : ℝ ↦ (Pi.single i (Real.cos θ : 𝕜) : n → 𝕜) :=
      (continuous_single i).comp (RCLike.continuous_ofReal.comp Real.continuous_cos)
    have h₂ : Continuous fun θ : ℝ ↦ (Pi.single j (Real.sin θ : 𝕜) : n → 𝕜) :=
      (continuous_single j).comp (RCLike.continuous_ofReal.comp Real.continuous_sin)
    exact h₁.add h₂
  exact continuous_induced_rng.2 (h.matrix_vecMulVec h.star)

omit [Nonempty n] in
lemma missProb_rotated (hij : i ≠ j) (θ : ℝ) : missProb i (rotated 𝕜 hij θ) = Real.sin θ ^ 2 := by
  have h : (rotated 𝕜 hij θ).1 i i = ((Real.cos θ * Real.cos θ : ℝ) : 𝕜) := by
    change rotatedVec 𝕜 i j θ i * star (rotatedVec 𝕜 i j θ i) = _
    simp [rotatedVec_apply_left hij]
  rw [missProb, h, RCLike.ofReal_re, Real.sin_sq, sq]

omit [Nonempty n] in
/-- The rotated pure states have the tilt `cos² θ`, except at `θ = 0`. -/
lemma tilt_rotated (hij : i ≠ j) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    tilt i j (rotated 𝕜 hij θ) = Real.cos θ ^ 2 := by
  have h : (rotated 𝕜 hij θ).1 i j = ((Real.cos θ * Real.sin θ : ℝ) : 𝕜) := by
    change rotatedVec 𝕜 i j θ i * star (rotatedVec 𝕜 i j θ j) = _
    simp [rotatedVec_apply_left hij, rotatedVec_apply_right hij]
  rw [tilt, missProb_rotated, h, RCLike.norm_ofReal, sq_abs, mul_pow]
  field_simp

omit [Nonempty n] in
/-- For the finer topology the pure states `cos θ |i⟩ + sin θ |j⟩` do not converge to `|i⟩` for
`θ → 0`. -/
theorem not_tendsto_rotated (hij : i ≠ j) :
    ¬ Tendsto (rotated 𝕜 hij) (𝓝[≠] 0) (@nhds _ (tiltTopology 𝕜 i j) (rotated 𝕜 hij 0)) := by
  rw [tendsto_tiltTopology_iff, tilt_eq_zero (ρ := rotated 𝕜 hij 0) (by simp [missProb_rotated])]
  rintro ⟨-, h⟩
  have h₁ : Tendsto (fun θ : ℝ ↦ Real.cos θ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine zero_ne_one (tendsto_nhds_unique h (h₁.congr' ?_))
  have h₂ : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [h₂, self_mem_nhdsWithin] with θ hθ hθ₀
  exact (tilt_rotated hij ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).not.2 hθ₀)).symm

variable (𝕜) in
omit [Nonempty n] in
/-- The new topology is strictly finer than the topology of the matrix entries. -/
theorem tiltTopology_lt (hij : i ≠ j) : tiltTopology 𝕜 i j < instTopologicalSpaceSubtype := by
  refine (tiltTopology_le 𝕜 i j).lt_of_ne fun h ↦ not_tendsto_rotated (𝕜 := 𝕜) hij ?_
  rw [h]
  exact ((continuous_rotated hij).tendsto 0).mono_left nhdsWithin_le_nhds

private lemma eq_induced_of_compactSpace {Y Z : Type*} [tY : TopologicalSpace Y]
    [tZ : TopologicalSpace Z] [CompactSpace Y] [T2Space Z] {f : Y → Z} (hf : Continuous f)
    (hf' : Function.Injective f) : tY = tZ.induced f :=
  (hf.isClosedEmbedding hf').isInducing.eq_induced

variable (𝕜) in
omit [Nonempty n] in
/-- The density matrices are not compact for the finer topology. -/
theorem not_compactSpace_tiltTopology (hij : i ≠ j) :
    ¬ @CompactSpace (DensityMatrix n 𝕜) (tiltTopology 𝕜 i j) := by
  intro h
  have := @eq_induced_of_compactSpace _ _ (tiltTopology 𝕜 i j) instTopologicalSpaceSubtype h _ id
    (continuous_id_iff_le.2 (tiltTopology_le 𝕜 i j)) Function.injective_id
  rw [induced_id] at this
  exact (tiltTopology_lt 𝕜 hij).ne this

/-! ### Infinite mixtures -/

omit [DecidableEq n] [Nonempty n] in
/-- The same infinite mixtures converge for the finer topology, to the same limits. A mixture is
`|i⟩⟨i|` only if all its components are. -/
theorem hasMixture_tiltTopology_iff (hij : i ≠ j) {p : Weights} {e : ℕ → DensityMatrix n 𝕜}
    {ρ : DensityMatrix n 𝕜} :
    (letI := tiltTopology 𝕜 i j; p.HasMixture e ρ) ↔ p.HasMixture e ρ := by
  refine tendsto_tiltTopology_iff.trans (and_iff_left_of_imp fun h ↦ ?_)
  by_cases h₀ : missProb i ρ = 0
  · -- the partial sums of `∑ⱼ pⱼ (1 - (eⱼ)ᵢᵢ)` increase to `1 - ρᵢᵢ = 0`, so they vanish
    have hS (k : ℕ) : ∑ l ∈ Finset.range (k + 1), p l * missProb i (e l) =
        p.P k * missProb i (p.partialMix e k) := by
      have : missProb i (p.partialMix e k) =
          (p.P k)⁻¹ * ∑ l ∈ Finset.range (k + 1), p l * missProb i (e l) :=
        map_finMix missProb_mix e Finset.nonempty_range_add_one fun l _ ↦ p.pos l
      rw [this, mul_inv_cancel_left₀ (p.P_pos k).ne']
    have hmono : Monotone fun k ↦ ∑ l ∈ Finset.range (k + 1), p l * missProb i (e l) :=
      fun k l hkl ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega))
        fun _ _ _ ↦ mul_nonneg (p.nonneg _) (missProb_nonneg hij _)
    have hlim : Tendsto (fun k ↦ ∑ l ∈ Finset.range (k + 1), p l * missProb i (e l)) atTop
        (𝓝 0) := by
      have := p.tendsto_P.mul (((continuous_missProb (i := i)).tendsto ρ).comp h)
      rw [h₀, mul_zero] at this
      exact this.congr fun k ↦ (hS k).symm
    have hz (k : ℕ) : missProb i (p.partialMix e k) = 0 := by
      have := hmono.ge_of_tendsto hlim k
      simp only [hS] at this
      exact le_antisymm (nonpos_of_mul_nonpos_right this (p.P_pos k)) (missProb_nonneg hij _)
    simp [tilt_eq_zero, hz, h₀]
  · exact (continuousAt_tilt h₀).tendsto.comp h

/-- The finer topology gives a mixture complete ensemble space too. -/
theorem mixtureComplete_tiltTopology (hij : i ≠ j) :
    @MixtureComplete (DensityMatrix n 𝕜) _ (tiltTopology 𝕜 i j) (tiltEnsembleSpace 𝕜 hij) := by
  intro p e _ _
  obtain ⟨ρ, hρ⟩ := exists_hasMixture p e
  exact ⟨ρ, (hasMixture_tiltTopology_iff hij).2 hρ⟩

variable (n 𝕜) in
/-- **`τ_S` is not the only admissible topology.** In dimension at least two there is a topology on
the density matrices, strictly finer than that of the matrix entries, which satisfies the axioms
with the same mixtures and the von Neumann entropy and is mixture complete. -/
theorem exists_ensembleSpace_lt [Nontrivial n] :
    ∃ t < (instTopologicalSpaceSubtype : TopologicalSpace (DensityMatrix n 𝕜)),
      ∃ E : @EnsembleSpace (DensityMatrix n 𝕜) _ t,
        (∀ ρ, E.entropy ρ = vonNeumann ρ) ∧ @MixtureComplete (DensityMatrix n 𝕜) _ t E := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  exact ⟨tiltTopology 𝕜 i j, tiltTopology_lt 𝕜 hij, tiltEnsembleSpace 𝕜 hij,
    entropy_tiltEnsembleSpace hij, mixtureComplete_tiltTopology hij⟩

end EnsembleSpace.FiniteQuantum
