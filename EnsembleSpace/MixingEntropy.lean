/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic

/-!
# The mixing entropy

The mixing entropy `MS(a, b) = S(½ a + ½ b) - ½ S(a) - ½ S(b)` of the chapter *Ensemble
spaces* of *Assumptions of Physics* (section *Mixing entropy as pseudo-distance*). It is
continuous, symmetric, vanishes exactly on equal ensembles and is at most `log 2`, with equality
exactly for orthogonal ensembles. Its continuity makes every ensemble space Hausdorff
(`pm-es-Hausdorff`) and makes it tend to zero along convergent sequences
(`pm-es-mixingEntropyConverge`).

## Main definitions

* `EnsembleSpace.half`: the coefficient `½ ∈ [0, 1]`.
* `EnsembleSpace.mixingEntropy`: the mixing entropy, in nats.

## Main results

* `EnsembleSpace.continuous_mixingEntropy`, `EnsembleSpace.mixingEntropy_comm`;
* `EnsembleSpace.mixingEntropy_nonneg`, `EnsembleSpace.mixingEntropy_eq_zero_iff`;
* `EnsembleSpace.mixingEntropy_le_log_two`, `EnsembleSpace.mixingEntropy_eq_log_two_iff`;
* `EnsembleSpace.instT2Space`: ensemble spaces are Hausdorff;
* `EnsembleSpace.tendsto_mixingEntropy`: `aᵢ → a` implies `MS(aᵢ, a) → 0`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Filter Topology

namespace EnsembleSpace

/-- The mixing coefficient `½`. -/
def half : I := ⟨2⁻¹, by norm_num, by norm_num⟩

@[simp] lemma coe_half : (half : ℝ) = 2⁻¹ := rfl

@[simp] lemma coe_symm_half : (σ half : ℝ) = 2⁻¹ := by
  rw [coe_symm_eq, coe_half]; norm_num

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- The mixing entropy `MS(a, b) = S(½ a + ½ b) - ½ S(a) - ½ S(b)`, in nats. -/
def mixingEntropy (a b : X) : ℝ := entropy (mix half a b) - 2⁻¹ * entropy a - 2⁻¹ * entropy b

lemma continuous_mixingEntropy : Continuous fun q : X × X ↦ mixingEntropy q.1 q.2 := by
  unfold mixingEntropy
  have hmix : Continuous fun q : X × X ↦ mix half q.1 q.2 :=
    continuous_mix.comp (continuous_const.prodMk continuous_id)
  exact ((continuous_entropy.comp hmix).sub (continuous_const.mul
    (continuous_entropy.comp continuous_fst))).sub
    (continuous_const.mul (continuous_entropy.comp continuous_snd))

lemma mixingEntropy_comm (a b : X) : mixingEntropy a b = mixingEntropy b a := by
  have : σ half = half := Subtype.ext (coe_symm_half.trans coe_half.symm)
  rw [mixingEntropy, mixingEntropy, mix_symm, this]
  ring

@[simp] lemma mixingEntropy_self (a : X) : mixingEntropy a a = 0 := by
  rw [mixingEntropy, mix_self]; ring

lemma mixingEntropy_nonneg (a b : X) : 0 ≤ mixingEntropy a b := by
  have := entropy_mix_ge half a b
  rw [coe_half, coe_symm_half] at this
  rw [mixingEntropy]; linarith

/-- The mixing entropy vanishes only on equal ensembles (strict concavity). -/
lemma mixingEntropy_eq_zero_iff {a b : X} : mixingEntropy a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rw [mixingEntropy] at h
  have := eq_of_entropy_mix_eq half a b (by rw [coe_half, coe_symm_half]; linarith)
  rcases this with h | h | h
  · exact h
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact absurd (congrArg Subtype.val h) (by norm_num)

lemma mixingEntropy_pos {a b : X} (h : a ≠ b) : 0 < mixingEntropy a b :=
  (mixingEntropy_nonneg a b).lt_of_ne (Ne.symm (mixingEntropy_eq_zero_iff.not.2 h))

/-- The mixing entropy is at most one bit (upper variability bound at `p = ½`). -/
lemma mixingEntropy_le_log_two (a b : X) : mixingEntropy a b ≤ log 2 := by
  have := entropy_mix_le half a b
  rw [coe_half, coe_symm_half, binEntropy_two_inv] at this
  rw [mixingEntropy]; linarith

/-- The mixing entropy is one bit exactly for orthogonal ensembles. -/
lemma mixingEntropy_eq_log_two_iff {a b : X} : mixingEntropy a b = log 2 ↔ Orthogonal a b := by
  refine ⟨fun h ↦ isOrthogonalFor_of_eq half a b (by norm_num) (by norm_num) ?_, fun h ↦ ?_⟩
  · rw [coe_half, coe_symm_half, binEntropy_two_inv]
    rw [mixingEntropy] at h; linarith
  · have := h half
    rw [coe_half, coe_symm_half, binEntropy_two_inv] at this
    rw [mixingEntropy, this]; ring

lemma not_orthogonal_self (a : X) : ¬ Orthogonal a a := by
  rw [← mixingEntropy_eq_log_two_iff, mixingEntropy_self]
  exact (log_pos one_lt_two).ne

/-- Ensemble spaces are Hausdorff: the diagonal is the zero set of the continuous mixing
entropy. -/
instance (priority := 100) instT2Space : T2Space X := by
  refine t2_iff_isClosed_diagonal.2 ?_
  have : Set.diagonal X = (fun q : X × X ↦ mixingEntropy q.1 q.2) ⁻¹' {0} := by
    ext q; simp [mixingEntropy_eq_zero_iff, Set.mem_diagonal_iff]
  rw [this]
  exact isClosed_singleton.preimage continuous_mixingEntropy

/-- If `aᵢ → a`, then `MS(aᵢ, a) → 0`. -/
lemma tendsto_mixingEntropy {ι : Type*} {l : Filter ι} {u : ι → X} {a : X}
    (h : Tendsto u l (𝓝 a)) : Tendsto (fun i ↦ mixingEntropy (u i) a) l (𝓝 0) := by
  have := (continuous_mixingEntropy.tendsto (a, a)).comp (h.prodMk_nhds tendsto_const_nhds)
  simpa [Function.comp_def] using this

end EnsembleSpace
