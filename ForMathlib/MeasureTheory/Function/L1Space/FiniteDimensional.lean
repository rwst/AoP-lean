/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.MeasureTheory.Measure.DisjointSeq
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# `L¹(μ)` is finite-dimensional iff `μ` has no disjoint sequence

A measure `μ` has a disjoint sequence (`MeasureTheory.Measure.HasDisjointSeq`) if there are
pairwise disjoint measurable sets `Aₙ`, `n ∈ ℕ`, with `0 < μ Aₙ < ∞`. Their indicators are
linearly independent in `L¹(μ)`. Conversely, without a disjoint sequence, finitely many disjoint
atom sets contain almost all of every set of finite measure; an integrable function is a.e.
constant on each of them and a.e. zero outside their union, so their indicators span `L¹(μ)`.

## Main statements

* `MeasureTheory.Measure.IsAtomSet.exists_ae_eq_const`: a measurable function into a countably
  separated space is a.e. constant on an atom set.
* `MeasureTheory.Measure.exists_finset_isAtomSet`: without a disjoint sequence, finitely many
  pairwise disjoint atom sets contain almost all of every set of finite measure.
* `MeasureTheory.Measure.hasDisjointSeq_iff_not_finiteDimensional`: `μ` has a disjoint sequence
  iff `L¹(μ)` is infinite-dimensional.
-/

@[expose] public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A measurable function into a countably separated space is a.e. constant on an atom set:
the preimage of a measurable set meets the atom set in a null set or in almost all of it. -/
theorem IsAtomSet.exists_ae_eq_const {β : Type*} [MeasurableSpace β] [Nonempty β]
    [MeasurableSpace.CountablySeparated β] {A : Set α} (hA : IsAtomSet μ A) {f : α → β}
    (hf : Measurable f) : ∃ c, ∀ᵐ x ∂μ.restrict A, f x = c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hB : MeasurableSet (A ∩ f ⁻¹' U) := hA.1.inter (hf hU)
  rcases hA.2.2.2 _ inter_subset_left hB with h0 | hfull
  · right
    rw [ae_iff]
    simp only [not_not]
    rw [show {x | f x ∈ U} = f ⁻¹' U from rfl, restrict_apply (hf hU), inter_comm]
    exact h0
  · left
    rw [ae_iff, restrict_apply' hA.1]
    have : {x | f x ∉ U} ∩ A = A \ (A ∩ f ⁻¹' U) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage]
      tauto
    rw [this, measure_sdiff inter_subset_left hB.nullMeasurableSet
      (ne_top_of_le_ne_top hA.2.2.1 (measure_mono inter_subset_left)), hfull, tsub_self]

/-- Without a disjoint sequence, finitely many pairwise disjoint atom sets contain almost all of
every set of finite measure. Otherwise each finite family can be continued by an atom set of
the remainder of some set of finite measure, which gives a disjoint sequence. -/
theorem exists_finset_isAtomSet (h : ¬ HasDisjointSeq μ) :
    ∃ s : Finset (Set α), (∀ A ∈ s, IsAtomSet μ A) ∧ (s : Set (Set α)).PairwiseDisjoint id ∧
      ∀ E, MeasurableSet E → μ E ≠ ∞ → μ (E \ ⋃₀ (s : Set (Set α))) = 0 := by
  classical
  by_contra! hno
  refine h (hasDisjointSeq_of_forall_exists (P := fun V => ∃ s : Finset (Set α),
    (∀ A ∈ s, IsAtomSet μ A) ∧ (s : Set (Set α)).PairwiseDisjoint id ∧
      V = ⋃₀ (s : Set (Set α))) ⟨∅, by simp, by simp, by simp⟩ ?_)
  rintro V ⟨s, hs, hd, rfl⟩
  obtain ⟨E, hE, hEtop, hE0⟩ := hno s hs hd
  have hsm : MeasurableSet (⋃₀ (s : Set (Set α))) :=
    MeasurableSet.sUnion s.countable_toSet fun A hA => (hs A hA).1
  obtain ⟨D, hDE, hD⟩ := exists_isAtomSet_subset h (hE.diff hsm) hE0
    (ne_top_of_le_ne_top hEtop (measure_mono sdiff_subset))
  have hDdisj : Disjoint D (⋃₀ (s : Set (Set α))) :=
    disjoint_of_subset_left hDE disjoint_sdiff_left
  refine ⟨D, hD.1, hD.2.1, hD.2.2.1, hDdisj, insert D s, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨hD, hs⟩
  · rw [Finset.coe_insert]
    exact hd.insert fun A hA _ => hDdisj.mono_right (subset_sUnion_of_mem hA)
  · rw [Finset.coe_insert, sUnion_insert, union_comm]

/-- An integrable function vanishes a.e. outside a set `V` that contains almost all of every
set of finite measure: `{f ≠ 0}` is a countable union of sets of finite measure. -/
theorem ae_eq_zero_of_forall_measure_sdiff_eq_zero {E : Type*} [NormedAddCommGroup E]
    {V : Set α} (hV : ∀ F, MeasurableSet F → μ F ≠ ∞ → μ (F \ V) = 0) {f : α → E}
    (hf : Integrable f μ) : ∀ᵐ x ∂μ, x ∉ V → f x = 0 := by
  have hk : ∀ k : ℕ, μ ({x | 1 / ((k : ℝ) + 1) ≤ ‖f x‖} \ V) = 0 := fun k => by
    set T := {x | 1 / ((k : ℝ) + 1) ≤ ‖f x‖}
    have hT : μ T ≠ ∞ := (hf.measure_norm_ge_lt_top (by positivity)).ne
    refine measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μ T)) ?_
    exact hV _ (measurableSet_toMeasurable μ T) (by rwa [measure_toMeasurable])
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hk)
  simp only [mem_ofPred_eq, not_imp] at hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx.2)
  exact mem_iUnion.2 ⟨k, hk.le, hx.1⟩

/-- Without a disjoint sequence, `L¹(μ)` is finite-dimensional: it is spanned by the indicators
of the atom sets of `exists_finset_isAtomSet`. -/
theorem finiteDimensional_of_not_hasDisjointSeq (h : ¬ HasDisjointSeq μ) :
    FiniteDimensional ℝ (α →₁[μ] ℝ) := by
  classical
  obtain ⟨s, hs, hd, hcov⟩ := exists_finset_isAtomSet h
  let v : s → α →₁[μ] ℝ := fun A =>
    indicatorConstLp 1 (hs A A.2).1 (hs A A.2).2.2.1 (1 : ℝ)
  have hspan : Submodule.span ℝ (range v) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    choose c hc using fun A : s =>
      (hs A A.2).exists_ae_eq_const (Lp.stronglyMeasurable f).measurable
    have hc' : ∀ᵐ x ∂μ, ∀ A : s, x ∈ (A : Set α) → f x = c A :=
      ae_all_iff.2 fun A => (ae_restrict_iff' (hs A A.2).1).1 (hc A)
    have hv : ∀ᵐ x ∂μ, ∀ A : s,
        (c A • v A : α →₁[μ] ℝ) x = c A * (A : Set α).indicator (fun _ => (1 : ℝ)) x :=
      ae_all_iff.2 fun A => by
        filter_upwards [Lp.coeFn_smul (c A) (v A), show ⇑(v A) =ᵐ[μ]
          (A : Set α).indicator fun _ => (1 : ℝ) from indicatorConstLp_coeFn] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    have h0 := ae_eq_zero_of_forall_measure_sdiff_eq_zero (E := ℝ) hcov (L1.integrable_coeFn f)
    have hf : f = ∑ A : s, c A • v A := by
      refine Lp.ext ?_
      filter_upwards [hc', hv, h0, Lp.coeFn_finsetSum Finset.univ fun A => c A • v A]
        with x hcx hvx h0x hsum
      rw [hsum, Finset.sum_apply]
      simp only [hvx]
      by_cases hx : ∃ A : s, x ∈ (A : Set α)
      · obtain ⟨A, hA⟩ := hx
        rw [Finset.sum_eq_single A, indicator_of_mem hA, mul_one, hcx A hA]
        · intro B _ hBA
          have hxB : x ∉ (B : Set α) := fun hB => Set.disjoint_left.1
            (hd B.2 A.2 fun h => hBA (Subtype.ext h)) hB hA
          rw [indicator_of_notMem hxB, mul_zero]
        · exact fun h => absurd (Finset.mem_univ A) h
      · push Not at hx
        have hxs : x ∉ ⋃₀ (s : Set (Set α)) := fun h => by
          obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 h
          exact hx ⟨A, hA⟩ hxA
        rw [h0x hxs]
        exact (Finset.sum_eq_zero fun A _ => by
          rw [indicator_of_notMem (hx A), mul_zero]).symm
    rw [hf]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩)
  exact Module.finite_def.2 ⟨(finite_range v).toFinset, by rw [Finite.coe_toFinset, hspan]⟩

/-- `μ` has a disjoint sequence iff `L¹(μ)` is infinite-dimensional. -/
theorem hasDisjointSeq_iff_not_finiteDimensional :
    HasDisjointSeq μ ↔ ¬ FiniteDimensional ℝ (α →₁[μ] ℝ) := by
  refine ⟨fun ⟨A, hdisj, hA⟩ hfin => ?_, fun hfd => by_contra fun h =>
    hfd (finiteDimensional_of_not_hasDisjointSeq h)⟩
  let v : ℕ → α →₁[μ] ℝ := fun n => indicatorConstLp 1 (hA n).1 (hA n).2.2 (1 : ℝ)
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ) v ?_
  rw [linearIndependent_iff']
  intro s g hsum j hj
  have hv : ∀ᵐ x ∂μ, ∀ i,
      (g i • v i : α →₁[μ] ℝ) x = g i * (A i).indicator (fun _ => (1 : ℝ)) x :=
    ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (g i) (v i), show ⇑(v i) =ᵐ[μ]
        (A i).indicator fun _ => (1 : ℝ) from indicatorConstLp_coeFn] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hae : ∀ᵐ x ∂μ, ∑ i ∈ s, g i * (A i).indicator (fun _ => (1 : ℝ)) x = 0 := by
    filter_upwards [hv, Lp.coeFn_finsetSum s fun i => g i • v i, Lp.coeFn_zero ℝ 1 μ]
      with x hvx hsx h0x
    rw [hsum, h0x, Pi.zero_apply, Finset.sum_apply] at hsx
    simp only [hvx] at hsx
    exact hsx.symm
  obtain ⟨x, hxj, hx⟩ := exists_mem_of_measure_ne_zero_of_ae (hA j).2.1 (ae_restrict_of_ae hae)
  rw [Finset.sum_eq_single j, indicator_of_mem hxj, mul_one] at hx
  · exact hx
  · intro i _ hij
    rw [indicator_of_notMem (Set.disjoint_right.1 (hdisj hij) hxj), mul_zero]
  · exact fun h => absurd hj h

end MeasureTheory.Measure
