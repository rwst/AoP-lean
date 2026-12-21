/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.FiniteQuantum.FinerTopology
public import EnsembleSpace.Orthogonality
import EnsembleSpace.FiniteClassical.Separate
import EnsembleSpace.InternalPoint

/-!
# Separateness in the finite quantum ensemble space

The statements of the book (chapter *Ensemble spaces*) on separateness and decomposability, for the
density matrices of a system with a finite-dimensional Hilbert space.

* **Mixtures do not preserve separateness** if the dimension is at least two. Let `|θ⟩` be the pure
  state `cos θ |i⟩ + sin θ |j⟩`. For every `θ` the equal mixture of `|θ⟩` and `|θ + π/2⟩` is the
  same ensemble, the centre `½ (|i⟩⟨i| + |j⟩⟨j|)` of the Bloch ball. So `|π/4⟩` is a component of
  the equal mixture of `|i⟩` and `|j⟩`. But it is separate from both, because distinct pure states
  are separate. In dimension one there is only one density matrix, and the statement is wrong.
* **Every decomposable density matrix is a mixture of two orthogonal ones.** The eigenvalues of `ρ`
  are a probability distribution on `n` outcomes, whose Shannon entropy is `S(ρ)`. If `ρ` is
  decomposable, it is not an extreme point, so `S(ρ) ≠ 0`. Then the distribution is a mixture of two
  distributions with disjoint supports, and `ρ` is the corresponding mixture of density matrices.

## Main definitions

* `EnsembleSpace.FiniteQuantum.ofUnitary`: the density matrix `∑ᵢ wᵢ |uᵢ⟩⟨uᵢ|` of a probability
  distribution `w` and an orthonormal basis `u`.

## Main results

* `EnsembleSpace.FiniteQuantum.isExtremePoint_iff`: the extreme points are the density matrices of
  entropy zero, among them all with `ρ² = ρ`
  (`EnsembleSpace.FiniteQuantum.isExtremePoint_of_isIdempotentElem`);
* `EnsembleSpace.FiniteQuantum.not_preservesSeparateness_iff`: mixtures do not preserve separateness
  exactly if the dimension is at least two;
* `EnsembleSpace.FiniteQuantum.isOrthogonallyDecomposable`,
  `EnsembleSpace.FiniteQuantum.separatelyDecomposable`.
-/

@[expose] public section

open Convexity Matrix unitInterval
open scoped ComplexOrder

namespace EnsembleSpace.FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] [DecidableEq n]

/-! ### Density matrices that are diagonal in a given basis -/

/-- The density matrix `U diag(w) U*`, that is, `∑ᵢ wᵢ |uᵢ⟩⟨uᵢ|` for the columns `uᵢ` of `U`: the
pure state `uᵢ` is prepared with the probability `wᵢ`. -/
def ofUnitary (U : unitaryGroup n 𝕜) (w : StdSimplex ℝ n) : DensityMatrix n 𝕜 :=
  ⟨U.1 * diagonal (fun i ↦ (w.weights i : 𝕜)) * star U.1, by
    refine ⟨?_, ?_⟩
    · exact (PosSemidef.diagonal fun i ↦
        RCLike.ofReal_nonneg.2 (w.weights_nonneg i)).mul_mul_conjTranspose_same U.1
    · rw [trace_mul_cycle, UnitaryGroup.star_mul_self, one_mul, trace_diagonal,
        ← RCLike.ofReal_sum, w.total_of_fintype, RCLike.ofReal_one]⟩

/-- Mixing the distributions mixes the density matrices. -/
lemma ofUnitary_mix (U : unitaryGroup n 𝕜) (p : I) (a b : StdSimplex ℝ n) :
    ofUnitary U (mix p a b) = mix p (ofUnitary U a) (ofUnitary U b) := by
  refine Subtype.ext ?_
  have h : diagonal (fun i ↦ ((mix p a b).weights i : 𝕜)) =
      (p : ℝ) • diagonal (fun i ↦ (a.weights i : 𝕜)) +
        (σ p : ℝ) • diagonal (fun i ↦ (b.weights i : 𝕜)) := by
    rw [← diagonal_smul, ← diagonal_smul, diagonal_add]
    refine congrArg _ (funext fun i ↦ ?_)
    simp [FiniteClassical.weights_mix_apply, RCLike.real_smul_eq_coe_mul]
  rw [val_mix]
  simp only [ofUnitary, h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- Distributions with disjoint supports give density matrices with orthogonal supports. -/
lemma ofUnitary_mul_ofUnitary (U : unitaryGroup n 𝕜) {a b : StdSimplex ℝ n}
    (h : ∀ i, a.weights i = 0 ∨ b.weights i = 0) : (ofUnitary U a).1 * (ofUnitary U b).1 = 0 := by
  have h₀ : diagonal (fun i ↦ (a.weights i : 𝕜)) * diagonal (fun i ↦ (b.weights i : 𝕜)) = 0 := by
    rw [diagonal_mul_diagonal, ← diagonal_zero]
    refine congrArg _ (funext fun i ↦ ?_)
    rcases h i with h | h <;> simp [h]
  simp only [ofUnitary]
  calc U.1 * diagonal (fun i ↦ (a.weights i : 𝕜)) * star U.1 *
        (U.1 * diagonal (fun i ↦ (b.weights i : 𝕜)) * star U.1)
      = U.1 * (diagonal (fun i ↦ (a.weights i : 𝕜)) * (star U.1 * U.1) *
          diagonal (fun i ↦ (b.weights i : 𝕜))) * star U.1 := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [UnitaryGroup.star_mul_self, Matrix.mul_one, h₀, Matrix.mul_zero,
        Matrix.zero_mul]

/-- Every density matrix is diagonal in a basis of eigenvectors, and its entropy is the Shannon
entropy of the eigenvalues. -/
lemma exists_eq_ofUnitary (ρ : DensityMatrix n 𝕜) :
    ∃ (U : unitaryGroup n 𝕜) (w : StdSimplex ℝ n), ρ = ofUnitary U w ∧
      vonNeumann ρ = FiniteClassical.shannon w := by
  have h := ρ.posSemidef.1
  refine ⟨h.eigenvectorUnitary, FiniteClassical.ofFun h.eigenvalues
    ρ.posSemidef.eigenvalues_nonneg ?_, Subtype.ext ?_, ?_⟩
  · have := h.trace_eq_sum_eigenvalues
    rw [ρ.trace_eq_one] at this
    exact_mod_cast this.symm
  · simp only [ofUnitary, FiniteClassical.weights_ofFun]
    exact h.spectral_theorem
  · rw [vonNeumann, h.vonNeumannEntropy_eq_sum_negMulLog, FiniteClassical.shannon]
    simp

/-- A density matrix whose entropy is not zero is a mixture of two orthogonal ones, with a
coefficient in `(0, 1)`. -/
theorem exists_eq_mix_of_vonNeumann_ne_zero {ρ : DensityMatrix n 𝕜} (h : vonNeumann ρ ≠ 0) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ τ υ : DensityMatrix n 𝕜,
      τ.1 * υ.1 = 0 ∧ ρ = mix p τ υ := by
  obtain ⟨U, w, rfl, hS⟩ := exists_eq_ofUnitary ρ
  obtain ⟨p, hp₀, hp₁, b, c, hbc, rfl⟩ := FiniteClassical.exists_eq_mix_of_shannon_ne_zero (hS ▸ h)
  exact ⟨p, hp₀, hp₁, _, _, ofUnitary_mul_ofUnitary U hbc, ofUnitary_mix U p b c⟩

/-! ### Extreme points and decomposability -/

/-- A density matrix with `ρ² = ρ` has entropy zero. -/
lemma vonNeumann_eq_zero_of_isIdempotentElem {ρ : DensityMatrix n 𝕜} (h : IsIdempotentElem ρ.1) :
    vonNeumann ρ = 0 := by
  rw [vonNeumann, vonNeumannEntropy_def,
    cfc_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_, cfc_const_zero, trace_zero, map_zero]
  rcases h.spectrum_subset ℝ hx with rfl | rfl <;> simp

variable [Nonempty n]

/-- The extreme points are the density matrices of entropy zero. -/
theorem isExtremePoint_iff {ρ : DensityMatrix n 𝕜} : IsExtremePoint ρ ↔ vonNeumann ρ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isExtremePoint_of_forall_entropy_le fun x ↦ ?_⟩
  · by_contra hS
    obtain ⟨p, hp₀, hp₁, b, c, hbc, rfl⟩ := exists_eq_mix_of_vonNeumann_ne_zero hS
    refine isExtremePoint_iff_not_isDecomposable.1 h ⟨p, hp₀, hp₁, b, c, ?_, rfl⟩
    rintro rfl
    exact not_orthogonal_self b (orthogonal_iff.2 hbc)
  · rw [entropy_eq_vonNeumann, h]
    exact vonNeumann_nonneg x

/-- The pure states, given by the density matrices with `ρ² = ρ`, are extreme points. -/
theorem isExtremePoint_of_isIdempotentElem {ρ : DensityMatrix n 𝕜} (h : IsIdempotentElem ρ.1) :
    IsExtremePoint ρ := isExtremePoint_iff.2 (vonNeumann_eq_zero_of_isIdempotentElem h)

/-- A decomposable density matrix is a mixture of two orthogonal ones. -/
theorem isOrthogonallyDecomposable {ρ : DensityMatrix n 𝕜} (h : IsDecomposable ρ) :
    IsOrthogonallyDecomposable ρ := by
  obtain ⟨p, hp₀, hp₁, b, c, hbc, h⟩ := exists_eq_mix_of_vonNeumann_ne_zero
    fun h' ↦ isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_iff.2 h') h
  exact ⟨p, hp₀, hp₁, b, c, orthogonal_iff.2 hbc, h⟩

variable (n 𝕜) in
/-- **The finite quantum ensemble space is separately decomposable.** -/
theorem separatelyDecomposable : SeparatelyDecomposable (DensityMatrix n 𝕜) :=
  fun _ h ↦ (isOrthogonallyDecomposable h).isSeparatelyDecomposable

/-! ### Mixtures do not preserve separateness -/

section Rotated

variable {i j : n}

omit [Fintype n] [Nonempty n] in
private lemma rotatedVec_eq (θ : ℝ) (k : n) : rotatedVec 𝕜 i j θ k =
    ((Real.cos θ * (Pi.single i 1 : n → ℝ) k +
      Real.sin θ * (Pi.single j 1 : n → ℝ) k : ℝ) : 𝕜) := by
  simp only [rotatedVec, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

omit [Nonempty n] in
/-- The rotated states are pure. -/
lemma isIdempotentElem_rotated (hij : i ≠ j) (θ : ℝ) :
    IsIdempotentElem (rotated 𝕜 hij θ).1 := by
  have h := (rotated 𝕜 hij θ).trace_eq_one
  simp only [rotated, trace_vecMulVec] at h
  rw [IsIdempotentElem, rotated]
  simp only [vecMulVec_mul_vecMulVec, dotProduct_comm (star _), h, one_smul]

omit [Nonempty n] in
/-- The equal mixture of two orthogonal states in the plane of `|i⟩` and `|j⟩` does not depend on
the direction of the states. -/
lemma mix_half_rotated (hij : i ≠ j) (θ θ' : ℝ) :
    mix half (rotated 𝕜 hij θ) (rotated 𝕜 hij (θ + Real.pi / 2)) =
      mix half (rotated 𝕜 hij θ') (rotated 𝕜 hij (θ' + Real.pi / 2)) := by
  suffices h : ∀ θ : ℝ, (rotated 𝕜 hij θ).1 + (rotated 𝕜 hij (θ + Real.pi / 2)).1 =
      of fun k l ↦ (((Pi.single i 1 : n → ℝ) k * (Pi.single i 1 : n → ℝ) l +
        (Pi.single j 1 : n → ℝ) k * (Pi.single j 1 : n → ℝ) l : ℝ) : 𝕜) by
    refine Subtype.ext ?_
    rw [val_mix, val_mix, coe_symm_half, coe_half, ← smul_add, ← smul_add, h, h]
  intro θ
  ext k l
  simp only [rotated, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, rotatedVec_eq,
    RCLike.star_def, RCLike.conj_ofReal, of_apply, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  norm_cast
  linear_combination ((Pi.single i 1 : n → ℝ) k * (Pi.single i 1 : n → ℝ) l +
    (Pi.single j 1 : n → ℝ) k * (Pi.single j 1 : n → ℝ) l) * Real.sin_sq_add_cos_sq θ

/-- Rotated states with different probabilities of `|i⟩` are separate. -/
lemma separate_rotated (hij : i ≠ j) {θ θ' : ℝ} (h : Real.sin θ ^ 2 ≠ Real.sin θ' ^ 2) :
    Separate (rotated 𝕜 hij θ) (rotated 𝕜 hij θ') :=
  (isExtremePoint_of_isIdempotentElem (isIdempotentElem_rotated hij θ)).separate
    (isExtremePoint_of_isIdempotentElem (isIdempotentElem_rotated hij θ')) fun h' ↦ h <| by
      rw [← missProb_rotated (𝕜 := 𝕜) hij, h', missProb_rotated]

end Rotated

variable (n 𝕜) in
/-- **Mixtures do not preserve separateness** in the density matrices of dimension at least two. -/
theorem not_preservesSeparateness [Nontrivial n] :
    ¬ PreservesSeparateness (DensityMatrix n 𝕜) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  intro h
  refine h (rotated 𝕜 hij (Real.pi / 4)) (rotated 𝕜 hij 0) (rotated 𝕜 hij (0 + Real.pi / 2))
    (separate_rotated hij (by rw [hs]; norm_num)) (separate_rotated hij (by rw [hs]; norm_num))
    half ?_
  rw [mix_half_rotated hij 0 (Real.pi / 4)]
  exact (isComponent_mix_left (by norm_num [half]) _ _).hasCommonComponent

variable (n 𝕜) in
/-- Mixtures do not preserve separateness exactly if the dimension is at least two. -/
theorem not_preservesSeparateness_iff :
    ¬ PreservesSeparateness (DensityMatrix n 𝕜) ↔ Nontrivial n := by
  refine ⟨fun h ↦ ?_, fun _ ↦ not_preservesSeparateness n 𝕜⟩
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have (ρ τ : DensityMatrix n 𝕜) : ρ = τ := by
    refine Subtype.ext (Matrix.ext fun k l ↦ ?_)
    have h₁ := ρ.trace_eq_one.trans τ.trace_eq_one.symm
    have := uniqueOfSubsingleton k
    rw [trace, trace, Fintype.sum_unique, Fintype.sum_unique] at h₁
    rw [Subsingleton.elim k default, Subsingleton.elim l default]
    exact h₁
  exact h fun e a b ha _ _ ↦ absurd (this e a ▸ ha) (not_separate_self a)

end EnsembleSpace.FiniteQuantum
