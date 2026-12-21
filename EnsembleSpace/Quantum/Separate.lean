/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Orthogonality
public import EnsembleSpace.Quantum.EntropicTopology
import EnsembleSpace.DiscreteClassical.Separate
import EnsembleSpace.InternalPoint
import EnsembleSpace.Quantum.OrthonormalStates
import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture

/-!
# Separateness in the quantum ensemble spaces

The statements of the book (chapter *Ensemble spaces*) on separateness and decomposability, for the
density operators of finite entropy on a separable Hilbert space `E ≠ 0` of any dimension.

* **Mixtures do not preserve separateness** if the dimension is at least two. For orthogonal unit
  vectors `x`, `y`, the equal mixture of `|x⟩` and `|y⟩` is also the equal mixture of
  `|x + y⟩/√2` and `|x - y⟩/√2`. So `|x + y⟩/√2` is a component of it, but it is separate from
  `|x⟩` and from `|y⟩`, because distinct pure states are separate.
* **Every decomposable density operator is a mixture of two orthogonal ones.** A density operator is
  a mixture `∑ᵢ aᵢ |ψᵢ⟩⟨ψᵢ|` of orthonormal pure states, and its entropy is the Shannon entropy of
  the probabilities `aᵢ`. If it is decomposable, it is not an extreme point, so the entropy is not
  zero, and the distribution `a` is a mixture of two distributions with disjoint supports.

Both parts of the decomposition have finite entropy, because this is so for the distributions.

## Main results

* `EnsembleSpace.Quantum.isExtremePoint_iff`, `EnsembleSpace.Quantum.isExtremePoint_iff_pureState`:
  the extreme points are the density operators of entropy zero, that is, the pure states;
* `EnsembleSpace.Quantum.not_preservesSeparateness`;
* `EnsembleSpace.Quantum.isOrthogonallyDecomposable`,
  `EnsembleSpace.Quantum.separatelyDecomposable`.
-/

@[expose] public section

open Convexity QuantumMechanics QuantumMechanics.Wigner Set TopologicalSpace unitInterval
open EnsembleSpace.DiscreteClassical (Distribution weightedEntropy)
open scoped InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

/-- A density operator whose entropy is not zero is a mixture of two orthogonal ones, with a
coefficient in `(0, 1)`. -/
theorem isOrthogonallyDecomposable_of_vnEntropy_ne_zero {ρ : DensityOperator E}
    (h : vnEntropy ρ ≠ 0) : IsOrthogonallyDecomposable ρ := by
  obtain ⟨ι, _, ψ, f, hψ, hf₀, hf₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
  -- the probabilities have finite Shannon entropy
  have hS : Summable fun i ↦ ((1 : ι → Ioc (0 : ℝ) 1) i : ℝ) * Real.negMulLog (f i) := by
    have h₁ := ρ.vonNeumannEntropy_ne_top
    rw [← hρ, vonNeumannEntropy_tsum_smul_proj hψ hf₀ hf₁,
      ← summable_iff_tsum_ofReal_ne_top fun i ↦ Real.negMulLog_nonneg (hf₀ i)
        (le_hasSum hf₁ i fun j _ ↦ hf₀ j)] at h₁
    simpa using h₁
  set a : Distribution (1 : ι → Ioc (0 : ℝ) 1) := .ofFun f hf₀ hf₁ hS
  obtain rfl : ρ = mixOrthonormal hψ a := DensityOperator.ext hρ.symm
  rw [vnEntropy_mixOrthonormal] at h
  obtain ⟨p, hp₀, hp₁, b, c, hbc, hab⟩ :=
    DiscreteClassical.exists_eq_mix_of_weightedEntropy_ne_zero h
  refine ⟨p, hp₀, hp₁, mixOrthonormal hψ b, mixOrthonormal hψ c, fun q ↦ ?_, by
    rw [hab, mixOrthonormal_mix]⟩
  simp only [entropy_eq_vnEntropy, ← mixOrthonormal_mix, vnEntropy_mixOrthonormal]
  exact DiscreteClassical.isOrthogonalFor_of_disjoint (fun i ↦ ⟨hbc i, fun _ ↦ rfl⟩) q

/-- The extreme points are the density operators of entropy zero. -/
theorem isExtremePoint_iff {ρ : DensityOperator E} : IsExtremePoint ρ ↔ vnEntropy ρ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isExtremePoint_of_forall_entropy_le fun x ↦ ?_⟩
  · by_contra hS
    obtain ⟨p, hp₀, hp₁, b, c, hbc, rfl⟩ := isOrthogonallyDecomposable_of_vnEntropy_ne_zero hS
    refine isExtremePoint_iff_not_isDecomposable.1 h ⟨p, hp₀, hp₁, b, c, ?_, rfl⟩
    rintro rfl
    exact not_orthogonal_self b hbc
  · rw [entropy_eq_vnEntropy, h]
    exact vnEntropy_nonneg x

/-- The extreme points are the pure states. -/
theorem isExtremePoint_iff_pureState {ρ : DensityOperator E} :
    IsExtremePoint ρ ↔ ∃ (ψ : E) (hψ : ‖ψ‖ = 1), ρ = pureState ψ hψ := by
  rw [isExtremePoint_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨ψ, hψ, h'⟩ := ρ.isDensityOperator.vonNeumannEntropy_eq_zero_iff.1
      (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right ρ.vonNeumannEntropy_ne_top)
    exact ⟨ψ, hψ, DensityOperator.ext h'⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact vnEntropy_pureState ψ hψ

/-- A decomposable density operator is a mixture of two orthogonal ones. -/
theorem isOrthogonallyDecomposable {ρ : DensityOperator E} (h : IsDecomposable ρ) :
    IsOrthogonallyDecomposable ρ :=
  isOrthogonallyDecomposable_of_vnEntropy_ne_zero fun h' ↦
    isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_iff.2 h') h

variable (E) in
/-- **The quantum ensemble spaces are separately decomposable.** -/
theorem separatelyDecomposable : SeparatelyDecomposable (DensityOperator E) :=
  fun _ h ↦ (isOrthogonallyDecomposable h).isSeparatelyDecomposable

/-- Distinct pure states are separate. -/
lemma separate_pureState {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : pureState x hx ≠ pureState y hy) : Separate (pureState x hx) (pureState y hy) :=
  (isExtremePoint_iff_pureState.2 ⟨x, hx, rfl⟩).separate
    (isExtremePoint_iff_pureState.2 ⟨y, hy, rfl⟩) h

omit [SeparableSpace E] [Nontrivial E] in
private lemma pureState_ne {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, z⟫_ℂ ≠ 0)
    (h' : ⟪y, z⟫_ℂ = 0) : pureState x hx ≠ pureState y hy := fun he ↦ by
  have h₁ := congrArg (fun ρ : DensityOperator E ↦ ρ.1 z) he
  simp only [pureState, proj, InnerProductSpace.rankOne_apply, h', zero_smul, smul_eq_zero, h,
    false_or] at h₁
  simp [h₁] at hx

/-- Mixtures do not preserve separateness if there are two orthogonal unit vectors. -/
theorem not_preservesSeparateness_of_inner_eq_zero {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 0) : ¬ PreservesSeparateness (DensityOperator E) := by
  have hyx : ⟪y, x⟫_ℂ = 0 := inner_eq_zero_symm.1 hxy
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hcc : c * c = 2⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hc₀ : c ≠ 0 := fun h ↦ by simp [h] at hcc
  have hxx : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hx]
  have hyy : ⟪y, y⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hy]
  have hcs : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have hnorm {v : E} (h : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
    rw [@norm_eq_sqrt_re_inner ℂ, h]
    simp
  have hu : ‖c • (x + y)‖ = 1 := hnorm <| by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hxx, hyy, hxy,
      hyx, hcs]
    linear_combination 2 * hcc
  have hv : ‖c • (x - y)‖ = 1 := hnorm <| by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hxx, hyy, hxy,
      hyx, hcs]
    linear_combination 2 * hcc
  have key : mix half (pureState x hx) (pureState y hy) =
      mix half (pureState _ hu) (pureState _ hv) := by
    refine DensityOperator.ext (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [val_mix, val_mix]
    simp only [pureState, proj, coe_half, coe_symm_half, _root_.add_apply,
      _root_.smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_add_left, inner_sub_left, hcs]
    have h₁ (s t : ℂ) : (c * (s + t)) • c • (x + y) + (c * (s - t)) • c • (x - y) =
        s • x + t • y := by
      linear_combination (norm := module) (2 * hcc) • (s • x + t • y)
    rw [← smul_add, ← smul_add, h₁]
  intro h
  refine h (pureState _ hu) (pureState x hx) (pureState y hy)
    (separate_pureState _ _ (pureState_ne (z := y) hu hx ?_ hxy))
    (separate_pureState _ _ (pureState_ne (z := x) hu hy ?_ hyx)) half ?_
  · rw [inner_smul_left, inner_add_left, hxy, hyy, zero_add, mul_one, hcs]
    exact hc₀
  · rw [inner_smul_left, inner_add_left, hxx, hyx, add_zero, mul_one, hcs]
    exact hc₀
  · rw [key]
    exact (isComponent_mix_left (by norm_num [half]) _ _).hasCommonComponent

variable (E) in
/-- **Mixtures do not preserve separateness** in the quantum ensemble spaces of dimension at least
two. -/
theorem not_preservesSeparateness (hE : 1 < Module.rank ℂ E) :
    ¬ PreservesSeparateness (DensityOperator E) := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨v, hv⟩ : ∃ v : E, ∀ r : ℂ, r • x ≠ v := by
    by_contra! h
    exact hE.not_ge (rank_le_one_iff.2 ⟨x, h⟩)
  have hy : v - ⟪x, v⟫_ℂ • x ≠ 0 := sub_ne_zero.2 (hv _).symm
  refine not_preservesSeparateness_of_inner_eq_zero hx
    (y := (‖v - ⟪x, v⟫_ℂ • x‖⁻¹ : ℂ) • (v - ⟪x, v⟫_ℂ • x)) (norm_smul_inv_norm hy) ?_
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp

end EnsembleSpace.Quantum
