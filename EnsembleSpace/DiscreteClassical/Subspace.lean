/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Capacity
public import EnsembleSpace.ProbabilityRepresentation

/-!
# The subspaces of the discrete classical ensemble spaces are the events

The separate subspaces of the space of the discrete probability distributions of finite entropy are
the sets of the distributions with support in `U`, where `U` is any set of outcomes. This holds for
every weight `w` of the entropy. For the Shannon entropy, `w = 1`, orthogonality is separateness, so
the orthogonal subspaces are the same sets. The lattice of the subspaces is therefore the Boolean
algebra of all sets of outcomes.

The fraction capacity of a subspace is the probability of the event. So for the Shannon entropy this
space satisfies the assumptions of the representation by probability measures,
`EnsembleSpace.HasSigmaAdditiveCapacity.exists_probabilityMeasure`.

## Main definitions

* `EnsembleSpace.DiscreteClassical.separateSubspaceEquiv`,
  `EnsembleSpace.DiscreteClassical.orthogonalSubspaceEquiv`: the isomorphisms between the sets of
  outcomes and the subspaces.

## Main results

* `EnsembleSpace.DiscreteClassical.isSeparateSubspace_iff`,
  `EnsembleSpace.DiscreteClassical.isOrthogonalSubspace_iff`;
* `EnsembleSpace.DiscreteClassical.hasComplementaryCapacity_separate`,
  `EnsembleSpace.DiscreteClassical.hasSigmaAdditiveCapacity`,
  `EnsembleSpace.DiscreteClassical.capacitySeparatesPoints`.
-/

@[expose] public noncomputable section

open Convexity Order Set unitInterval
open scoped ENNReal

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-- The complement of a set `A` of distributions consists of the distributions that vanish where
some element of `A` does not. -/
lemma separateSet_eq (A : Set (Distribution w)) :
    separateSet A = supportedOn w {i | ∀ a ∈ A, a i = 0} := by
  ext b
  simp only [separateSet, separate_iff, supportedOn, mem_ofPred_eq, not_forall]
  exact ⟨fun h i ⟨a, ha, hi⟩ ↦ (h a ha i).resolve_left hi,
    fun h a ha i ↦ or_iff_not_imp_left.2 fun hi ↦ h i ⟨a, ha, hi⟩⟩

/-- The complement of the event `U` is the event `Uᶜ`. -/
lemma separateSet_supportedOn (U : Set α) : separateSet (supportedOn w U) = supportedOn w Uᶜ := by
  classical
  rw [separateSet_eq]
  congr 1
  ext i
  refine ⟨fun h hi ↦ ?_, fun hi a ha ↦ ha i hi⟩
  have := h _ (pointMass_mem_supportedOn hi)
  simp [pointMass_apply] at this

/-- **The separate subspaces are the events**, for every weight of the entropy. -/
theorem isSeparateSubspace_iff {A : Set (Distribution w)} :
    IsSeparateSubspace A ↔ ∃ U : Set α, A = supportedOn w U := by
  refine ⟨fun h ↦ ⟨_, h.symm.trans (separateSet_eq _)⟩, ?_⟩
  rintro ⟨U, rfl⟩
  rw [IsSeparateSubspace, separateSet_supportedOn, separateSet_supportedOn, compl_compl]

lemma supportedOn_subset_iff {U V : Set α} : supportedOn w U ⊆ supportedOn w V ↔ U ⊆ V := by
  classical
  refine ⟨fun h i hi ↦ not_not.1 fun hi' ↦ ?_, fun h a ha i hi ↦ ha i fun hi' ↦ hi (h hi')⟩
  have := h (pointMass_mem_supportedOn hi) i hi'
  simp [pointMass_apply] at this

variable (w) in
/-- **The lattice of the separate subspaces is the Boolean algebra of the events.** -/
def separateSubspaceEquiv : Set α ≃o SeparateSubspace (Distribution w) :=
  .ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun U ↦ Concept.ofIsExtent _ (supportedOn w U)
        (isSeparateSubspace_iff_isExtent.1 (isSeparateSubspace_iff.2 ⟨U, rfl⟩)))
      fun U V ↦ (Concept.extent_subset_extent_iff.symm.trans supportedOn_subset_iff))
    fun A ↦ by
      obtain ⟨U, hU⟩ := isSeparateSubspace_iff.1 A.isSeparateSubspace
      exact ⟨U, Concept.ext hU.symm⟩

@[simp] lemma extent_separateSubspaceEquiv (U : Set α) :
    (separateSubspaceEquiv w U).extent = supportedOn w U := rfl

variable (w) in
/-- **The fraction capacities of an event and of its complement add up to one.** -/
theorem hasComplementaryCapacity_separate :
    HasComplementaryCapacity (Separate (X := Distribution w)) := by
  intro a (A : SeparateSubspace (Distribution w))
  obtain ⟨U, hU⟩ := isSeparateSubspace_iff.1 A.isSeparateSubspace
  rw [← A.separateSet_extent, hU, separateSet_supportedOn, fractionCapacity_supportedOn,
    fractionCapacity_supportedOn, ← ENNReal.ofReal_add (eventProb_nonneg a U)
      (eventProb_nonneg a Uᶜ), eventProb_add_compl, ENNReal.ofReal_one]

/-! ### The Shannon entropy -/

section Shannon

variable [Countable α] [Nonempty α]

/-- For the Shannon entropy orthogonality is separateness. -/
lemma orthogonal_eq_separate :
    (Orthogonal : Distribution (1 : α → Ioc (0 : ℝ) 1) → _ → Prop) = Separate := by
  ext a b
  rw [orthogonal_iff_of_one, separate_iff]

/-- **The orthogonal subspaces are the events**, for the Shannon entropy. -/
theorem isOrthogonalSubspace_iff {A : Set (Distribution (1 : α → Ioc (0 : ℝ) 1))} :
    IsOrthogonalSubspace A ↔ ∃ U : Set α, A = supportedOn 1 U := by
  rw [isOrthogonalSubspace_iff_isExtent, orthogonal_eq_separate, ← isSeparateSubspace_iff_isExtent,
    isSeparateSubspace_iff]

variable (α) in
/-- **The lattice of the orthogonal subspaces is the Boolean algebra of the events**, for the
Shannon entropy. -/
def orthogonalSubspaceEquiv :
    Set α ≃o OrthogonalSubspace (Distribution (1 : α → Ioc (0 : ℝ) 1)) :=
  .ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun U ↦ Concept.ofIsExtent _ (supportedOn 1 U)
        (isOrthogonalSubspace_iff_isExtent.1 (isOrthogonalSubspace_iff.2 ⟨U, rfl⟩)))
      fun U V ↦ (Concept.extent_subset_extent_iff.symm.trans supportedOn_subset_iff))
    fun A ↦ by
      obtain ⟨U, hU⟩ := isOrthogonalSubspace_iff.1 A.isOrthogonalSubspace
      exact ⟨U, Concept.ext hU.symm⟩

@[simp] lemma extent_orthogonalSubspaceEquiv (U : Set α) :
    (orthogonalSubspaceEquiv α U).extent = supportedOn 1 U := rfl

omit [Countable α] [Nonempty α] in
lemma ofReal_eventProb (a : Distribution w) (U : Set α) :
    ENNReal.ofReal (eventProb a U) = ∑' i, U.indicator (fun i ↦ ENNReal.ofReal (a i)) i := by
  rw [eventProb, ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ indicator_nonneg (fun i _ ↦ a.nonneg i) i) (hasSum_eventProb a U).summable]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ U <;> simp [hi]

variable (α) in
/-- **The fraction capacity of the discrete classical space is `σ`-additive.** -/
theorem hasSigmaAdditiveCapacity :
    HasSigmaAdditiveCapacity (Distribution (1 : α → Ioc (0 : ℝ) 1)) := by
  intro a A hA
  obtain ⟨U, rfl⟩ : ∃ U : ℕ → Set α, A = fun n ↦ orthogonalSubspaceEquiv α (U n) :=
    ⟨fun n ↦ (orthogonalSubspaceEquiv α).symm (A n), by simp⟩
  have hU : Pairwise fun i k ↦ Disjoint (U i) (U k) := fun i k hik ↦ by
    refine Set.disjoint_left.2 fun x hi hk ↦ ?_
    classical
    exact not_orthogonal_self _ (Concept.le_compl_iff.1 (hA hik) (pointMass x)
      (pointMass_mem_supportedOn hi) (pointMass x) (pointMass_mem_supportedOn hk))
  rw [← map_iSup, iSup_eq_iUnion]
  simp only [extent_orthogonalSubspaceEquiv, fractionCapacity_supportedOn, ofReal_eventProb]
  rw [tsum_comm]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : ∃ n, i ∈ U n
  · obtain ⟨n, hn⟩ := hi
    rw [indicator_of_mem (mem_iUnion.2 ⟨n, hn⟩), tsum_eq_single n, indicator_of_mem hn]
    exact fun k hk ↦ indicator_of_notMem (Set.disjoint_left.1 (hU hk.symm) hn) _
  · push Not at hi
    rw [indicator_of_notMem (by simpa using hi)]
    simp [indicator_of_notMem (hi _)]

variable (α) in
/-- The probabilities of the events determine the distribution. -/
theorem capacitySeparatesPoints :
    CapacitySeparatesPoints (Distribution (1 : α → Ioc (0 : ℝ) 1)) := by
  intro a b h
  refine Distribution.ext fun i ↦ ?_
  have h₁ := h (orthogonalSubspaceEquiv α {i})
  have h₂ (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) : eventProb a {i} = a i := by
    rw [eventProb, tsum_eq_single i fun k hk ↦ indicator_of_notMem (by simpa using hk) _]
    simp
  rw [extent_orthogonalSubspaceEquiv, fractionCapacity_supportedOn, fractionCapacity_supportedOn,
    ENNReal.ofReal_eq_ofReal_iff (eventProb_nonneg a _) (eventProb_nonneg b _), h₂, h₂] at h₁
  exact h₁

end Shannon

end EnsembleSpace.DiscreteClassical
