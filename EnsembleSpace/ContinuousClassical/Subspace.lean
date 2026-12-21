/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Capacity
public import EnsembleSpace.ProbabilityRepresentation

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The subspaces of the continuous classical ensemble spaces are the events

The orthogonal subspaces of the space of the probability densities of finite entropy are the sets of
the densities that vanish outside of `U`, where `U` is a measurable set. Two measurable sets give
the same subspace if and only if they differ by a set of volume zero. Orthogonality is
separateness, so these are also the separate subspaces.

To find `U` for a subspace `A`, take a countable dense subset of `A` and let `U` be the set where
some element of this subset does not vanish. The set of the densities that vanish outside of `U` is
closed, since it is an orthogonal complement, so it contains `A`.

The fraction capacity of a subspace is the probability of the event. So this space satisfies the
assumptions of the representation by probability measures,
`EnsembleSpace.HasSigmaAdditiveCapacity.exists_probabilityMeasure`.

## Main results

* `EnsembleSpace.ContinuousClassical.orthogonalSet_supportedOn`: the complement of `U` is `Uᶜ`;
* `EnsembleSpace.ContinuousClassical.isOrthogonalSubspace_iff`,
  `EnsembleSpace.ContinuousClassical.isSeparateSubspace_iff`;
* `EnsembleSpace.ContinuousClassical.supportedOn_subset_iff`,
  `EnsembleSpace.ContinuousClassical.supportedOn_eq_iff`;
* `EnsembleSpace.ContinuousClassical.hasSigmaAdditiveCapacity`,
  `EnsembleSpace.ContinuousClassical.capacitySeparatesPoints`.
-/

@[expose] public section

open Convexity MeasureTheory Order Real Set TopologicalSpace unitInterval
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Set Ω}

/-- The complement of the event `U`, for separateness, is the event `Uᶜ`. -/
lemma separateSet_supportedOn (hU : MeasurableSet U) :
    separateSet (supportedOn μ U) = supportedOn μ Uᶜ := by
  ext b
  refine ⟨fun h ↦ ?_, fun h a ha ↦ separate_iff.2 ?_⟩
  · -- otherwise the part of `b` on `U` is a common component
    have hf : Integrable (U.indicator b) μ := b.integrable.indicator hU
    have h₀ : 0 ≤ᵐ[μ] U.indicator b := by
      filter_upwards [b.nonneg] with x hx using indicator_nonneg (fun _ _ ↦ hx) x
    have hle : U.indicator b ≤ᵐ[μ] b := by
      filter_upwards [b.nonneg] with x hx using indicator_le_self' (fun _ _ ↦ hx) x
    have hm : ∫ x, U.indicator b x ∂μ = 0 := by
      by_contra hm
      obtain ⟨c, hc, hcb⟩ := exists_isComponent b hf h₀ hle
        ((integral_nonneg_of_ae h₀).lt_of_ne' hm)
      refine h c ?_ (hcb.hasCommonComponent)
      filter_upwards [hc] with x hx hxU
      rw [hx, indicator_of_notMem hxU, mul_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h₀ hf).1 hm] with x hx hxU
    rwa [indicator_of_mem (not_not.1 hxU)] at hx
  · filter_upwards [ha, h] with x h₁ h₂
    by_cases hx : x ∈ U
    · exact .inr (h₂ (not_not.2 hx))
    · exact .inl (h₁ hx)

/-- The densities that vanish outside of `U` also vanish outside of `V` if and only if `U \ V` has
the volume zero. -/
theorem supportedOn_subset_iff [SigmaFinite μ] (hU : MeasurableSet U) (hV : MeasurableSet V) :
    supportedOn μ U ⊆ supportedOn μ V ↔ U ≤ᵐ[μ] V := by
  refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · refine ae_subset.2 (not_not.1 fun h₀ ↦ ?_)
    -- the uniform distribution on a part of `U \ V`
    obtain ⟨s, hs, hsU, hs₀, hT⟩ :=
      Measure.exists_subset_measure_lt_top (MeasurableSet.diff hU hV) (pos_iff_ne_zero.2 h₀)
    have h₁ : uniform s hs hs₀.ne' hT.ne ∈ supportedOn μ U := by
      filter_upwards [uniform_ae hs hs₀.ne' hT.ne] with x hx hxU
      rw [hx, indicator_of_notMem fun h ↦ hxU (hsU h).1]
    have h₂ : ∀ᵐ x ∂μ, x ∉ s := by
      filter_upwards [uniform_ae hs hs₀.ne' hT.ne, h h₁] with x hx hx' hxs
      rw [hx, indicator_of_mem hxs] at hx'
      exact (inv_pos.2 (ENNReal.toReal_pos hs₀.ne' hT.ne)).ne' (hx' (hsU hxs).2)
    exact hs₀.ne' (by simpa [ae_iff] using h₂)
  · filter_upwards [ha, h] with x h₁ h₂ hxV
    exact h₁ fun hxU ↦ hxV (h₂ hxU)

/-- **Two events give the same subspace if and only if they differ by a set of volume zero.** -/
theorem supportedOn_eq_iff [SigmaFinite μ] (hU : MeasurableSet U) (hV : MeasurableSet V) :
    supportedOn μ U = supportedOn μ V ↔ U =ᵐ[μ] V := by
  rw [Subset.antisymm_iff, supportedOn_subset_iff hU hV, supportedOn_subset_iff hV hU]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [h.1, h.2] with x h₁ h₂ using ⟨h₁, h₂⟩
  · filter_upwards [h] with x hx using hx.1
  · filter_upwards [h] with x hx using hx.2

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- Orthogonality is separateness. -/
lemma orthogonal_eq_separate : (Orthogonal : Density μ → Density μ → Prop) = Separate := by
  ext a b
  rw [orthogonal_iff, separate_iff]

/-- **The orthogonal complement of the event `U` is the event `Uᶜ`.** -/
lemma orthogonalSet_supportedOn (hU : MeasurableSet U) :
    orthogonalSet (supportedOn μ U) = supportedOn μ Uᶜ := by
  rw [← separateSet_supportedOn hU, orthogonalSet_eq_upperPolar, orthogonal_eq_separate]
  rfl

/-- The densities that vanish outside of a measurable set are an orthogonal subspace. -/
lemma isOrthogonalSubspace_supportedOn (hU : MeasurableSet U) :
    IsOrthogonalSubspace (supportedOn μ U) := by
  rw [IsOrthogonalSubspace, orthogonalSet_supportedOn hU, orthogonalSet_supportedOn hU.compl,
    compl_compl]

/-- For every set `A` of densities there is a smallest event `U` that carries all of them: the
densities orthogonal to `A` are those that vanish on `U`. -/
lemma exists_orthogonalSet_eq (A : Set (Density μ)) :
    ∃ U : Set Ω, MeasurableSet U ∧ A ⊆ supportedOn μ U ∧ orthogonalSet A = supportedOn μ Uᶜ := by
  obtain ⟨D, hD, hDA, hAD⟩ := exists_countable_dense_subset A
  set U : Set Ω := ⋃ a ∈ D, {x | a x ≠ 0} with hUdef
  have hU : MeasurableSet U := .biUnion hD fun a _ ↦
    ((Lp.stronglyMeasurable a.toL1).measurable (measurableSet_singleton 0)).compl
  have hDU : D ⊆ supportedOn μ U := fun a ha ↦ by
    have h (x : Ω) (hx : x ∉ U) : a x = 0 := not_not.1 fun hax ↦ hx <|
      mem_biUnion (t := fun a : Density μ ↦ {x | a x ≠ 0}) ha hax
    exact show ∀ᵐ x ∂μ, x ∉ U → a x = 0 from .of_forall h
  have hAU : A ⊆ supportedOn μ U :=
    hAD.trans (closure_minimal hDU (isOrthogonalSubspace_supportedOn hU).isClosed)
  refine ⟨U, hU, hAU, Subset.antisymm (fun b hb ↦ ?_) ?_⟩
  · have h : ∀ᵐ x ∂μ, ∀ a ∈ D, a x = 0 ∨ b x = 0 :=
      (ae_ball_iff hD).2 fun a ha ↦ orthogonal_iff.1 (hb a (hDA ha))
    filter_upwards [h] with x hx hxU
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.1 (not_not.1 hxU)
    exact (hx a ha).resolve_left hax
  · rw [← orthogonalSet_supportedOn hU]
    exact orthogonalSet_anti hAU

/-- **The orthogonal subspaces are the events.** -/
theorem isOrthogonalSubspace_iff {A : Set (Density μ)} :
    IsOrthogonalSubspace A ↔ ∃ U : Set Ω, MeasurableSet U ∧ A = supportedOn μ U := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨U, hU, -, hA⟩ := exists_orthogonalSet_eq (orthogonalSet A)
    exact ⟨Uᶜ, hU.compl, h.symm.trans hA⟩
  · rintro ⟨U, hU, rfl⟩
    exact isOrthogonalSubspace_supportedOn hU

/-- **The separate subspaces are the events.** -/
theorem isSeparateSubspace_iff {A : Set (Density μ)} :
    IsSeparateSubspace A ↔ ∃ U : Set Ω, MeasurableSet U ∧ A = supportedOn μ U := by
  rw [isSeparateSubspace_iff_isExtent, ← orthogonal_eq_separate,
    ← isOrthogonalSubspace_iff_isExtent, isOrthogonalSubspace_iff]

/-- The densities in a subspace are those for which the event has the probability one. -/
lemma mem_supportedOn_iff_toMeasure {a : Density μ} (hU : MeasurableSet U) :
    a ∈ supportedOn μ U ↔ a.toMeasure U = 1 := by
  rw [← fractionCapacity_supportedOn a hU,
    (isOrthogonalSubspace_supportedOn hU).fractionCapacity_eq_one_iff]

variable (μ) in
/-- **The fraction capacity of the continuous classical space is `σ`-additive.** -/
theorem hasSigmaAdditiveCapacity : HasSigmaAdditiveCapacity (Density μ) := by
  intro a A hA
  choose U hU hAU using fun n ↦ isOrthogonalSubspace_iff.1 (A n).isOrthogonalSubspace
  -- the join of the subspaces is the union of the events
  have hsup : (⨆ n, A n).extent = supportedOn μ (⋃ n, U n) := by
    have h (n : ℕ) : (A n).intent = supportedOn μ (U n)ᶜ := by
      rw [← orthogonalSet_supportedOn (hU n), ← hAU n]
      exact (A n).upperPolar_extent.symm
    have h' : ⋂ n, supportedOn μ (U n)ᶜ = supportedOn μ (⋃ n, U n)ᶜ := by
      ext b
      simp only [supportedOn, mem_iInter, mem_ofPred_eq, mem_compl_iff, not_not, mem_iUnion]
      rw [← ae_all_iff]
      exact Filter.eventually_congr (.of_forall fun x ↦ by simp)
    rw [Concept.extent_iSup, lowerPolar_eq_upperPolar, ← orthogonalSet_eq_upperPolar]
    simp only [h]
    rw [h', orthogonalSet_supportedOn (MeasurableSet.iUnion hU).compl, compl_compl]
  have hd : Pairwise fun i k ↦ AEDisjoint a.toMeasure (U i) (U k) := fun i k hik ↦ by
    -- the elements of `A i` vanish on `U k`
    have h : supportedOn μ (U i) ⊆ supportedOn μ (U k)ᶜ := by
      rw [← orthogonalSet_supportedOn (hU k), ← hAU i, ← hAU k]
      exact fun x hx b hb ↦ (Concept.le_compl_iff.1 (hA hik) x hx b hb).symm
    have h' := ae_subset.1 ((supportedOn_subset_iff (hU i) (hU k).compl).1 h)
    rw [sdiff_compl] at h'
    exact withDensity_absolutelyContinuous _ _ h'
  rw [hsup, fractionCapacity_supportedOn a (.iUnion hU),
    measure_iUnion₀ hd fun n ↦ (hU n).nullMeasurableSet]
  refine tsum_congr fun n ↦ ?_
  rw [hAU n, fractionCapacity_supportedOn a (hU n)]

variable (μ) in
/-- The probabilities of the events determine the density. -/
theorem capacitySeparatesPoints : CapacitySeparatesPoints (Density μ) := by
  intro a b h
  have h₁ : a.toMeasure = b.toMeasure := Measure.ext fun U hU ↦ by
    have := h (.ofIsExtent _ _ (isOrthogonalSubspace_iff_isExtent.1
      (isOrthogonalSubspace_supportedOn hU)))
    rwa [Concept.extent_ofIsExtent, fractionCapacity_supportedOn a hU,
      fractionCapacity_supportedOn b hU] at this
  have hm (a : Density μ) : Measurable fun x ↦ ENNReal.ofReal (a x) :=
    (Lp.stronglyMeasurable a.toL1).measurable.ennreal_ofReal
  refine Density.ext ?_
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (hm a).aemeasurable (hm b).aemeasurable).1 h₁,
    a.nonneg, b.nonneg] with x hx ha hb
  exact (ENNReal.ofReal_eq_ofReal_iff ha hb).1 hx

end EnsembleSpace.ContinuousClassical
