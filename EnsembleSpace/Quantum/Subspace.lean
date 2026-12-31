/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Quantum.Capacity
public import EnsembleSpace.ComplementaryCapacity

import ForPhyslib.QuantumMechanics.EntropyContinuity

/-!
# The orthogonal subspaces of the quantum ensemble spaces are the closed subspaces

The orthogonal subspaces of the space of the density operators of finite entropy on a Hilbert space
`E` are the sets of the density operators with range in a closed subspace `K`, which means that the
projector `P` onto `K` has the probability `tr(P ρ) = 1`. The lattice of the orthogonal subspaces is
isomorphic to the lattice of the closed subspaces of `E`.

The complement of a set `A` of density operators consists of the density operators `σ` with
`ρ σ = 0` for all `ρ` in `A`. Their range is in the intersection of the kernels of the `ρ`, a
closed subspace. The complement of the subspace `K` is `Kᗮ`, since `K` contains the pure states of
its unit vectors.

## Main definitions

* `EnsembleSpace.Quantum.orthogonalSubspaceEquiv`: the isomorphism between the closed subspaces of
  `E` and the orthogonal subspaces.

## Main results

* `EnsembleSpace.Quantum.orthogonalSet_supportedIn`: the complement of `K` is `Kᗮ`;
* `EnsembleSpace.Quantum.isOrthogonalSubspace_iff`;
* `EnsembleSpace.Quantum.prob_eq_one_iff`, `EnsembleSpace.Quantum.isOrthogonalSubspace_iff_prob`;
* `EnsembleSpace.Quantum.not_hasComplementaryCapacity`: the fraction capacities of complementary
  subspaces do not add up to one if the dimension of `E` is at least two.
-/

@[expose] public section

open Convexity Order QuantumMechanics QuantumMechanics.Wigner Set TopologicalSpace unitInterval
open ContinuousLinearMap (posTrace_eq_zero_iff)
open PhyslibAlpha.ProbabilisticTheory (trace_add)
open scoped ComplexOrder ENNReal InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma pureState_mem_supportedIn_iff {K : Submodule ℂ E} {x : E} (hx : ‖x‖ = 1) :
    pureState x hx ∈ supportedIn K ↔ x ∈ K := by
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · simpa [pureState, proj, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hx]
      using h x
  · simpa [pureState, proj, InnerProductSpace.rankOne_apply] using K.smul_mem _ h

lemma supportedIn_subset_iff {K L : Submodule ℂ E} : supportedIn K ⊆ supportedIn L ↔ K ≤ L := by
  refine ⟨fun h x hx ↦ ?_, fun h ρ hρ x ↦ h (hρ x)⟩
  rcases eq_or_ne x 0 with rfl | hx₀
  · exact L.zero_mem
  have hn : ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := by simp [norm_smul, hx₀]
  have := (pureState_mem_supportedIn_iff hn).1
    (h ((pureState_mem_supportedIn_iff hn).2 (K.smul_mem _ hx)))
  exact (L.smul_mem_iff (by simpa using hx₀)).1 this

variable [SeparableSpace E] [Nontrivial E]

/-- The complement of a set `A` of density operators: the range is in all kernels. -/
lemma orthogonalSet_eq (A : Set (DensityOperator E)) :
    orthogonalSet A = supportedIn (⨅ ρ ∈ A, ρ.1.ker) := by
  ext τ
  simp only [mem_orthogonalSet, orthogonal_iff, supportedIn, mem_ofPred_eq, Submodule.mem_iInf]
  exact ⟨fun h x ρ hρ ↦ congrArg (fun T : E →L[ℂ] E ↦ T x) (h ρ hρ),
    fun h ρ hρ ↦ ContinuousLinearMap.ext fun x ↦ h x ρ hρ⟩

omit [SeparableSpace E] [Nontrivial E] in
lemma isClosed_iInf_ker (A : Set (DensityOperator E)) :
    IsClosed ((⨅ ρ ∈ A, ρ.1.ker : Submodule ℂ E) : Set E) := by
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun ρ ↦ isClosed_iInter fun _ ↦ ρ.1.isClosed_ker

/-- **The orthogonal complement of the subspace `K` is the subspace `Kᗮ`.** -/
theorem orthogonalSet_supportedIn (K : Submodule ℂ E) :
    orthogonalSet (supportedIn K) = supportedIn Kᗮ := by
  refine Subset.antisymm (fun τ hτ y ↦ ?_) fun τ hτ ρ hρ ↦ orthogonal_iff.2 ?_
  · refine (K.mem_orthogonal _).2 fun x hx ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx₀
    · simp
    have hn : ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := by simp [norm_smul, hx₀]
    have h₁ := congrArg (· y) (orthogonal_iff.1 (hτ _
      ((pureState_mem_supportedIn_iff hn).2 (K.smul_mem _ hx))))
    simpa [pureState, proj, InnerProductSpace.rankOne_apply, inner_smul_left, hx₀] using h₁
  · refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
    have h₁ : ⟪ρ.1 z, τ.1 y⟫_ℂ = 0 := (K.mem_orthogonal _).1 (hτ y) _ (hρ z)
    have h₂ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      ρ.isDensityOperator.isSelfAdjoint) z (τ.1 y)
    simpa using h₂.symm.trans h₁

/-- **The orthogonal subspaces are the closed subspaces of the Hilbert space.** -/
theorem isOrthogonalSubspace_iff {A : Set (DensityOperator E)} :
    IsOrthogonalSubspace A ↔ ∃ K : Submodule ℂ E, IsClosed (K : Set E) ∧ A = supportedIn K := by
  refine ⟨fun h ↦ ⟨_, isClosed_iInf_ker _, h.symm.trans (orthogonalSet_eq _)⟩, ?_⟩
  rintro ⟨K, hK, rfl⟩
  have : CompleteSpace K := hK.completeSpace_coe
  rw [IsOrthogonalSubspace, orthogonalSet_supportedIn, orthogonalSet_supportedIn,
    K.orthogonal_orthogonal]

variable (E) in
/-- **The lattice of the orthogonal subspaces is the lattice of the closed subspaces of the Hilbert
space.** -/
noncomputable def orthogonalSubspaceEquiv :
    ClosedSubmodule ℂ E ≃o OrthogonalSubspace (DensityOperator E) :=
  .ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun K ↦ Concept.ofIsExtent _ (supportedIn K.toSubmodule)
        (isOrthogonalSubspace_iff_isExtent.1 (isOrthogonalSubspace_iff.2 ⟨_, K.isClosed, rfl⟩)))
      fun _ _ ↦ Concept.extent_subset_extent_iff.symm.trans supportedIn_subset_iff)
    fun A ↦ by
      obtain ⟨K, hK, hA⟩ := isOrthogonalSubspace_iff.1 A.isOrthogonalSubspace
      exact ⟨⟨K, hK⟩, Concept.ext hA.symm⟩

@[simp] lemma extent_orthogonalSubspaceEquiv (K : ClosedSubmodule ℂ E) :
    (orthogonalSubspaceEquiv E K).extent = supportedIn K.toSubmodule := rfl

omit [SeparableSpace E] [Nontrivial E] in
/-- The probabilities of an effect `P` and of its complement `1 - P` add up to one. -/
lemma prob_add_prob_one_sub (P : E →L[ℂ] E) (ρ : DensityOperator E) :
    prob P ρ + prob (1 - P) ρ = 1 := by
  have hρ := ρ.isDensityOperator
  have h₁ := isTraceClass_mul_left P hρ.isTraceClass
  have h₂ := isTraceClass_mul_left (1 - P) hρ.isTraceClass
  have h₃ : P * ρ.1 + (1 - P) * ρ.1 = ρ.1 := by rw [← add_mul, add_sub_cancel, one_mul]
  rw [prob, prob, ← Complex.add_re, ← trace_add h₁ h₂,
    trace_eq_of_eq h₃ _ hρ.isTraceClass, trace_eq_posTrace hρ.nonneg,
    hρ.posTrace_eq_one]
  simp

omit [SeparableSpace E] [Nontrivial E] in
/-- **A projector `P` has the probability one if and only if the range of `ρ` is in the range of
`P`.** -/
theorem prob_eq_one_iff {P : E →L[ℂ] E} (hP : IsStarProjection P) {ρ : DensityOperator E} :
    prob P ρ = 1 ↔ ρ ∈ supportedIn P.range := by
  refine ⟨fun h ↦ ?_, prob_eq_one hP⟩
  have hρ := ρ.isDensityOperator
  have hQ : IsStarProjection (1 - P) := hP.one_sub
  -- the probability of `1 - P` is zero
  have h₀ : prob (1 - P) ρ = 0 := by
    have := prob_add_prob_one_sub P ρ
    linarith
  have h₁ : (1 - P) * ρ.1 * (1 - P) = 0 := by
    rw [← posTrace_eq_zero_iff (conj_nonneg hQ hρ.nonneg), ← ofReal_prob hQ, h₀,
      ENNReal.ofReal_zero]
  -- `s (1 - P) = 0` for the square root `s` of `ρ`
  have hs : CFC.sqrt ρ.1 * CFC.sqrt ρ.1 = ρ.1 := CFC.sqrt_mul_sqrt_self ρ.1 hρ.nonneg
  have hs' : star (CFC.sqrt ρ.1) = CFC.sqrt ρ.1 :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ.1)).star_eq
  have h₂ : CFC.sqrt ρ.1 * (1 - P) = 0 := by
    rw [← star_mul_self_eq_zero, star_mul, hs', hQ.isSelfAdjoint.star_eq, ← h₁]
    simp only [mul_assoc]
    rw [← mul_assoc (CFC.sqrt ρ.1), hs]
  have h₃ : (1 - P) * ρ.1 = 0 := by
    have := congrArg star h₂
    rw [star_mul, hs', hQ.isSelfAdjoint.star_eq, star_zero] at this
    rw [← hs, ← mul_assoc, this, zero_mul]
  rw [sub_mul, one_mul, sub_eq_zero] at h₃
  exact (mem_supportedIn_range_iff hP).2 h₃.symm

/-- **The orthogonal subspaces** are the sets of the density operators `ρ` with `tr(P ρ) = 1`, for
the projectors `P`. -/
theorem isOrthogonalSubspace_iff_prob {A : Set (DensityOperator E)} :
    IsOrthogonalSubspace A ↔
      ∃ P : E →L[ℂ] E, IsStarProjection P ∧ A = {ρ | prob P ρ = 1} := by
  rw [isOrthogonalSubspace_iff]
  constructor
  · rintro ⟨K, hK, rfl⟩
    have : CompleteSpace K := hK.completeSpace_coe
    refine ⟨K.starProjection, isStarProjection_starProjection, ?_⟩
    refine Set.ext fun ρ ↦ Iff.trans ?_ (prob_eq_one_iff isStarProjection_starProjection).symm
    rw [Submodule.range_starProjection]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P.range, ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem, ?_⟩
    ext ρ
    exact prob_eq_one_iff hP

/-- **In a Hilbert space of dimension at least two the fraction capacities of orthogonal complements
do not always add up to one.** For a pure state that is neither in `K` nor in `Kᗮ` both are zero. -/
theorem not_hasComplementaryCapacity (hE : 1 < Module.rank ℂ E) :
    ¬ HasComplementaryCapacity (Orthogonal (X := DensityOperator E)) := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨v, hv⟩ : ∃ v : E, ∀ r : ℂ, r • x ≠ v := by
    by_contra! h
    exact hE.not_ge (rank_le_one_iff.2 ⟨x, h⟩)
  -- a vector that is neither a multiple of `x` nor orthogonal to `x`
  set y : E := v - ⟪x, v⟫_ℂ • x + x with hy
  have hxy : ⟪x, y⟫_ℂ = 1 := by
    rw [hy, inner_add_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  have hyK : y ∉ Submodule.span ℂ {x} := fun h ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    refine hv (r + ⟪x, v⟫_ℂ - 1) ?_
    rw [sub_smul, add_smul, hr, hy, one_smul]
    abel
  have hyK' : y ∉ (Submodule.span ℂ {x})ᗮ := fun h ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hxy] at h
    exact one_ne_zero h
  have hy₀ : y ≠ 0 := fun h ↦ hyK (h ▸ Submodule.zero_mem _)
  have hn : ‖((‖y‖ : ℂ)⁻¹) • y‖ = 1 := by simp [norm_smul, hy₀]
  have hnK {K : Submodule ℂ E} (h : y ∉ K) : ((‖y‖ : ℂ)⁻¹) • y ∉ K :=
    fun h' ↦ h ((K.smul_mem_iff (by simpa using hy₀)).1 h')
  intro h
  have h₁ := h (pureState _ hn) (orthogonalSubspaceEquiv E
    ⟨Submodule.span ℂ {x}, Submodule.isClosed_of_finiteDimensional _⟩)
  rw [← OrthogonalSubspace.orthogonalSet_extent, extent_orthogonalSubspaceEquiv,
    orthogonalSet_supportedIn, fractionCapacity_pureState_eq_zero hn (hnK hyK),
    fractionCapacity_pureState_eq_zero hn (hnK hyK'), add_zero] at h₁
  exact zero_ne_one h₁

end EnsembleSpace.Quantum
