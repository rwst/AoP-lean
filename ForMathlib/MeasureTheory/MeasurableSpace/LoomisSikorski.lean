/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Order.PrimeSeparator
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The Loomis–Sikorski theorem

A Boolean algebra `B` in which every sequence has a least upper bound is the image of a `σ`-algebra
under a map that respects complements and countable joins.

The proof is the classical one. Let `Ω` be the Stone space of `B`: the homomorphisms from `B` to
`Bool`, a compact Hausdorff space. The sets `[b] = {f | f b = true}` are open and closed, and they
are a basis of the topology. For a sequence `bₙ` with the join `b` the set `[b] \ ⋃ₙ [bₙ]` is closed
and has no interior point, so it is meagre. The `σ`-algebra consists of the sets that differ from
some `[b]` by a meagre set. By Baire's theorem `b` is unique.

## Main results

* `BooleanAlgebra.exists_measurableSpace_surjective`: the **Loomis–Sikorski theorem**.
-/

public section

open Filter Set Topology

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

variable (B) in
/-- The Stone space of `B`: the homomorphisms from `B` to `Bool`. -/
private def StoneSpace : Type _ :=
  {f : B → Bool | (∀ a, f aᶜ = !f a) ∧ ∀ a b, f (a ⊓ b) = (f a && f b)}

namespace StoneSpace

private instance : TopologicalSpace (StoneSpace B) := instTopologicalSpaceSubtype

private instance : T2Space (StoneSpace B) := inferInstanceAs (T2Space (Subtype _))

private instance : CompactSpace (StoneSpace B) := isCompact_iff_compactSpace.1 <| by
  refine IsClosed.isCompact ?_
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun a ↦ ?_).inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_)
  · exact isClosed_eq (continuous_apply _)
      (continuous_of_discreteTopology.comp (continuous_apply a))
  · have h : Continuous fun p : Bool × Bool ↦ p.1 && p.2 := continuous_of_discreteTopology
    exact isClosed_eq (continuous_apply _) (h.comp
      ((continuous_apply a).prodMk (continuous_apply b) : Continuous fun f : B → Bool ↦ (f a, f b)))

/-- The set `[b]` of the homomorphisms that are true on `b`. -/
private def basic (b : B) : Set (StoneSpace B) := {f | f.1 b = true}

private lemma mem_basic {b : B} {f : StoneSpace B} : f ∈ basic b ↔ f.1 b = true := Iff.rfl

private lemma isOpen_basic (b : B) : IsOpen (basic b) :=
  (isOpen_discrete {true}).preimage
    ((continuous_apply (A := fun _ : B ↦ Bool) b).comp continuous_subtypeVal)

private lemma basic_compl (b : B) : basic bᶜ = (basic b)ᶜ := by
  ext f
  simp [mem_basic, f.2.1]

private lemma basic_inf (a b : B) : basic (a ⊓ b) = basic a ∩ basic b := by
  ext f
  simp [mem_basic, f.2.2]

private lemma basic_bot : basic (⊥ : B) = ∅ := by
  rw [← inf_compl_eq_bot (a := (⊥ : B)), basic_inf, basic_compl, inter_compl_self]

private lemma nonempty_basic {b : B} (hb : b ≠ ⊥) : (basic b).Nonempty := by
  classical
  obtain ⟨J, hJ, -, hJb⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal
    (F := Order.PFilter.principal b) (I := Order.Ideal.principal ⊥) <| by
      refine Set.disjoint_left.2 fun x (hx : b ≤ x) (hx' : x ≤ ⊥) ↦ hb (le_bot_iff.1 (hx.trans hx'))
  have hJ' := hJ.toIsProper
  refine ⟨⟨fun a ↦ decide (a ∉ J), fun a ↦ ?_, fun a c ↦ ?_⟩, ?_⟩
  · by_cases ha : a ∈ J
    · simpa [ha] using hJ'.notMem_of_compl_mem (by simpa using ha)
    · simpa [ha] using hJ.compl_mem_of_notMem ha
  · by_cases ha : a ∈ J
    · simpa [ha] using J.lower inf_le_left ha
    by_cases hc : c ∈ J
    · simpa [hc] using J.lower inf_le_right hc
    · simpa [ha, hc] using fun h ↦ (hJ.mem_or_mem h).elim ha hc
  · exact decide_eq_true (Set.disjoint_left.1 hJb (show b ≤ b from le_rfl))

private lemma basic_subset_basic {a b : B} (h : basic a ⊆ basic b) : a ≤ b := by
  by_contra hab
  obtain ⟨f, hf⟩ := nonempty_basic (b := a ⊓ bᶜ) fun h' ↦ hab (by
    rwa [← sdiff_eq, sdiff_eq_bot_iff] at h')
  rw [basic_inf, basic_compl] at hf
  exact hf.2 (h hf.1)

/-- The sets `[b]` are a basis. -/
private lemma exists_basic_subset {V : Set (StoneSpace B)} (hV : IsOpen V) {f : StoneSpace B}
    (hf : f ∈ V) : ∃ b, f ∈ basic b ∧ basic b ⊆ V := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.1 hW f.1 hf
  have key (s : Finset B) : ∃ b, f ∈ basic b ∧ ∀ g ∈ basic b, ∀ a ∈ s, g.1 a = f.1 a := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤, ?_, by simp⟩
      rw [← compl_bot, basic_compl, basic_bot]
      simp
    | insert a s _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      by_cases ha : f.1 a = true
      · refine ⟨a ⊓ b, by rw [basic_inf]; exact ⟨ha, hb⟩, fun g hg c hc ↦ ?_⟩
        rw [basic_inf] at hg
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact (mem_basic.1 hg.1).trans ha.symm
        · exact h g hg.2 c hc
      · refine ⟨aᶜ ⊓ b, by rw [basic_inf, basic_compl]; exact ⟨ha, hb⟩, fun g hg c hc ↦ ?_⟩
        rw [basic_inf, basic_compl] at hg
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact (Bool.eq_false_iff.2 hg.1).trans (Bool.eq_false_iff.2 ha).symm
        · exact h g hg.2 c hc
  obtain ⟨b, hb, h⟩ := key s
  exact ⟨b, hb, fun g hg ↦ hs fun a ha ↦ by rw [h g hg a ha]; exact (hu a ha).2⟩

/-- For a sequence `aₙ` with the join `a` the set `[a]` is the union of the sets `[aₙ]`, up to a
meagre set. -/
private lemma iUnion_basic {a : ℕ → B} {b : B} (h : IsLUB (range a) b) :
    ⋃ n, basic (a n) =ᶠ[residual (StoneSpace B)] basic b := by
  have hsub : ⋃ n, basic (a n) ⊆ basic b := iUnion_subset fun n f hf ↦ by
    have := basic_inf (a n) b
    rw [inf_eq_left.2 (h.1 (mem_range_self n))] at this
    exact (this ▸ hf).2
  have hnd : IsNowhereDense (basic b \ ⋃ n, basic (a n)) := by
    have hcl : IsClosed (basic b \ ⋃ n, basic (a n)) := by
      rw [sdiff_eq, ← compl_compl (basic b), ← basic_compl]
      exact (isOpen_basic _).isClosed_compl.inter
        (isOpen_iUnion fun n ↦ isOpen_basic _).isClosed_compl
    rw [IsNowhereDense, hcl.closure_eq]
    refine eq_empty_of_forall_notMem fun f hf ↦ ?_
    obtain ⟨c, hc, hcV⟩ := exists_basic_subset isOpen_interior hf
    have hcV' := hcV.trans interior_subset
    have h₁ : c ≤ b := basic_subset_basic (hcV'.trans sdiff_subset)
    have h₂ : b ≤ cᶜ := h.2 <| by
      rintro _ ⟨n, rfl⟩
      refine basic_subset_basic fun g hg ↦ ?_
      rw [basic_compl]
      exact fun hgc ↦ (hcV' hgc).2 (mem_iUnion.2 ⟨n, hg⟩)
    have h₃ : c = ⊥ := by simpa using h₁.trans h₂
    rw [h₃, basic_bot] at hc
    exact hc
  have hres := hnd.isMeagre
  rw [IsMeagre] at hres
  filter_upwards [hres] with f hf
  exact ⟨fun h ↦ hsub h, fun h ↦ not_not.1 fun h' ↦ hf ⟨h, h'⟩⟩

private lemma basic_injective_residual {a b : B}
    (h : basic a =ᶠ[residual (StoneSpace B)] basic b) : a = b := by
  have key {a b : B} (h : basic a =ᶠ[residual (StoneSpace B)] basic b) : a ≤ b := by
    by_contra hab
    have hne : (basic (a ⊓ bᶜ)).Nonempty := nonempty_basic fun h' ↦ hab (by
      rwa [← sdiff_eq, sdiff_eq_bot_iff] at h')
    refine not_isMeagre_of_isOpen (isOpen_basic _) hne ?_
    rw [IsMeagre]
    filter_upwards [h] with f hf
    rw [basic_inf, basic_compl]
    exact fun hf' ↦ hf'.2 (hf.mp hf'.1)
  exact (key h).antisymm (key h.symm)

end StoneSpace

open StoneSpace

universe u in
/-- **The Loomis–Sikorski theorem.** Let `B` be a Boolean algebra in which every sequence has a
least upper bound. Then there are a `σ`-algebra on a set `Ω` and a map `q` from it onto `B` that
respects complements and countable joins. -/
theorem exists_measurableSpace_surjective {B : Type u} [BooleanAlgebra B]
    (hB : ∀ a : ℕ → B, ∃ b, IsLUB (range a) b) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (q : Set Ω → B),
      (∀ b, ∃ U, MeasurableSet U ∧ q U = b) ∧ q univ = ⊤ ∧
      (∀ U, MeasurableSet U → q Uᶜ = (q U)ᶜ) ∧
      ∀ U : ℕ → Set Ω, (∀ n, MeasurableSet (U n)) →
        IsLUB (range fun n ↦ q (U n)) (q (⋃ n, U n)) := by
  classical
  have hU {a : ℕ → B} {U : ℕ → Set (StoneSpace B)}
      (h : ∀ n, U n =ᶠ[residual (StoneSpace B)] basic (a n)) {b : B} (hb : IsLUB (range a) b) :
      ⋃ n, U n =ᶠ[residual (StoneSpace B)] basic b :=
    (EventuallyEqSet.countable_iUnion h).trans (iUnion_basic hb)
  let m : MeasurableSpace (StoneSpace B) :=
    { MeasurableSet' := fun U ↦ ∃ b, U =ᶠ[residual (StoneSpace B)] basic b
      measurableSet_empty := ⟨⊥, by rw [basic_bot]⟩
      measurableSet_compl := fun U ⟨b, h⟩ ↦ ⟨bᶜ, by rw [basic_compl]; exact h.compl⟩
      measurableSet_iUnion := fun U h ↦ by
        choose a ha using h
        obtain ⟨b, hb⟩ := hB a
        exact ⟨b, hU ha hb⟩ }
  let q (U : Set (StoneSpace B)) : B :=
    if h : ∃ b, U =ᶠ[residual (StoneSpace B)] basic b then h.choose else ⊥
  have hq {U : Set (StoneSpace B)} (h : MeasurableSet U) :
      U =ᶠ[residual (StoneSpace B)] basic (q U) := by
    have h' : ∃ b, U =ᶠ[residual (StoneSpace B)] basic b := h
    simp only [q, dite_eq_left h']
    exact h'.choose_spec
  have hq' {U : Set (StoneSpace B)} {b : B} (h : U =ᶠ[residual (StoneSpace B)] basic b) :
      q U = b := basic_injective_residual ((hq (U := U) ⟨b, h⟩).symm.trans h)
  refine ⟨StoneSpace B, m, q, fun b ↦ ⟨basic b, ⟨b, .rfl⟩, hq' .rfl⟩, hq' ?_,
    fun U h ↦ hq' ?_, fun U h ↦ ?_⟩
  · rw [← compl_bot, basic_compl, basic_bot, compl_empty]
  · rw [basic_compl]
    exact (hq h).compl
  · obtain ⟨b, hb⟩ := hB fun n ↦ q (U n)
    rwa [hq' (hU (fun n ↦ hq (h n)) hb)]

end BooleanAlgebra
