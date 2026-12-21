/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Hull

/-!
# The convex supremum

The book's section *Convex supremum* (chapter *Ensemble spaces*): the convex supremum of a function
`f` of the ensembles is the function of the sets `A` of ensembles whose value is the supremum of `f`
over the convex hull of `A`. The state capacity and the fraction capacity are of this form.

The book takes a real function `f`, values `[-∞, ∞]`, and a number `f₀ ≤ inf f` as the value of the
empty set. We let `f` and `f₀` have values in a complete lattice. The book's case is
`EReal`, with `f` composed with the coercion.

## Main definitions

* `EnsembleSpace.convexSupremum f f₀ A`: the supremum of `f₀` and of the values of `f` on the convex
  hull of `A`.

## Main results

* `EnsembleSpace.convexSupremum_mem_Icc`, `EnsembleSpace.monotone_convexSupremum`,
  `EnsembleSpace.convexSupremum_iUnion`, `EnsembleSpace.tendsto_convexSupremum`: range,
  monotonicity, and continuity from below;
* `EnsembleSpace.convexSupremum_sigmaHull`, `EnsembleSpace.convexSupremum_closedHull`: for a
  continuous `f` the convex supremum of `A` is that of its `σ`-hull and of its closed hull;
* `EnsembleSpace.convexSupremum_iUnion_le_tsum`: a subadditive convex supremum is countably
  subadditive;
* `EnsembleSpace.convexSupremum_nonneg_iff`: the convex supremum is nonnegative if and only if `f`
  and `f₀` are.
-/

@[expose] public section

open Convexity Filter Set Topology
open scoped ENNReal

namespace EnsembleSpace

variable {X α : Type*} [ConvexSpace ℝ X] {A B : Set X}

section CompleteLattice

variable [CompleteLattice α] {f : X → α} {f₀ : α}

/-- **The convex supremum** of `f`: the supremum of the values of `f` on the convex hull of `A`, and
of the value `f₀` for the empty set. -/
def convexSupremum (f : X → α) (f₀ : α) (A : Set X) : α := f₀ ⊔ ⨆ e ∈ convexHull ℝ A, f e

lemma convexSupremum_le_iff {c : α} :
    convexSupremum f f₀ A ≤ c ↔ f₀ ≤ c ∧ ∀ e ∈ convexHull ℝ A, f e ≤ c := by
  simp [convexSupremum]

lemma le_convexSupremum {e : X} (he : e ∈ convexHull ℝ A) : f e ≤ convexSupremum f f₀ A :=
  (convexSupremum_le_iff.1 le_rfl).2 e he

lemma left_le_convexSupremum : f₀ ≤ convexSupremum f f₀ A := le_sup_left

@[simp] lemma convexSupremum_empty : convexSupremum f f₀ (∅ : Set X) = f₀ := by
  simp [convexSupremum]

/-- For a nonempty set the value `f₀ ≤ inf f` does not matter. -/
lemma convexSupremum_of_nonempty (h₀ : ∀ e, f₀ ≤ f e) (hA : A.Nonempty) :
    convexSupremum f f₀ A = ⨆ e ∈ convexHull ℝ A, f e := by
  obtain ⟨a, ha⟩ := hA
  exact sup_eq_right.2 ((h₀ a).trans (le_iSup₂ (f := fun e _ ↦ f e) a (subset_convexHull_self ha)))

/-- **The range of the convex supremum** is between `f₀` and the supremum of `f`. -/
theorem convexSupremum_mem_Icc [Nonempty X] (h₀ : ∀ e, f₀ ≤ f e) (A : Set X) :
    convexSupremum f f₀ A ∈ Icc f₀ (⨆ e, f e) := by
  obtain ⟨e⟩ := ‹Nonempty X›
  exact ⟨left_le_convexSupremum,
    convexSupremum_le_iff.2 ⟨(h₀ e).trans (le_iSup f e), fun e _ ↦ le_iSup f e⟩⟩

/-- The convex supremum of the convex hull is that of the set. -/
@[simp] lemma convexSupremum_convexHull (A : Set X) :
    convexSupremum f f₀ (convexHull ℝ A) = convexSupremum f f₀ A := by
  rw [convexSupremum, IsConvexSet.convexHull_eq_self .convexHull, convexSupremum]

/-- **The convex supremum is increasing.** -/
theorem monotone_convexSupremum : Monotone (convexSupremum f f₀) := fun _ _ h ↦
  convexSupremum_le_iff.2 ⟨left_le_convexSupremum, fun _ he ↦
    le_convexSupremum (convexHull_mono h he)⟩

/-- **The convex supremum is continuous from below**: for an increasing sequence of sets the value
of the union is the supremum of the values. -/
theorem convexSupremum_iUnion {A : ℕ → Set X} (hA : Monotone A) :
    convexSupremum f f₀ (⋃ i, A i) = ⨆ i, convexSupremum f f₀ (A i) := by
  refine le_antisymm (convexSupremum_le_iff.2 ⟨?_, fun e he ↦ ?_⟩)
    (iSup_le fun i ↦ monotone_convexSupremum (subset_iUnion A i))
  · exact left_le_convexSupremum.trans (le_iSup (fun i ↦ convexSupremum f f₀ (A i)) 0)
  · rw [convexHull_iUnion_of_monotone hA] at he
    obtain ⟨i, hi⟩ := mem_iUnion.1 he
    exact (le_convexSupremum hi).trans (le_iSup (fun i ↦ convexSupremum f f₀ (A i)) i)

/-- The convex supremum is continuous from below, with a limit. -/
theorem tendsto_convexSupremum [TopologicalSpace α] [SupConvergenceClass α] {A : ℕ → Set X}
    (hA : Monotone A) :
    Tendsto (fun i ↦ convexSupremum f f₀ (A i)) atTop (𝓝 (convexSupremum f f₀ (⋃ i, A i))) := by
  rw [convexSupremum_iUnion hA]
  exact tendsto_atTop_iSup fun _ _ h ↦ monotone_convexSupremum (hA h)

/-- **The convex supremum is nonnegative** if and only if `f` and `f₀` are. Because of `f₀ ≤ f` it
is enough that `f₀` is. -/
theorem convexSupremum_nonneg_iff [Zero α] (h₀ : ∀ e, f₀ ≤ f e) :
    (∀ A, 0 ≤ convexSupremum f f₀ A) ↔ (∀ e, 0 ≤ f e) ∧ 0 ≤ f₀ := by
  refine ⟨fun h ↦ ?_, fun h A ↦ h.2.trans left_le_convexSupremum⟩
  have h1 : 0 ≤ f₀ := by simpa using h ∅
  exact ⟨fun e ↦ h1.trans (h₀ e), h1⟩

end CompleteLattice

/-- A subadditive convex supremum with values in `[0, ∞]` is countably subadditive, because it is
continuous from below. -/
theorem convexSupremum_iUnion_le_tsum {f : X → ℝ≥0∞} (h : ∀ A B : Set X,
    convexSupremum f 0 (A ∪ B) ≤ convexSupremum f 0 A + convexSupremum f 0 B) (A : ℕ → Set X) :
    convexSupremum f 0 (⋃ i, A i) ≤ ∑' i, convexSupremum f 0 (A i) := by
  rw [← iUnion_accumulate, convexSupremum_iUnion monotone_accumulate]
  refine iSup_le fun n ↦ le_trans ?_ (sum_le_tsum (Finset.range (n + 1)))
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate_succ, Finset.sum_range_succ]
    exact (h _ _).trans (by gcongr)

section Topology

variable [TopologicalSpace X] [EnsembleSpace X] [CompleteLattice α] [TopologicalSpace α]
  [ClosedIicTopology α] {f : X → α} {f₀ : α}

/-- **The convex supremum of the closed hull** is that of the set, if `f` is continuous. -/
theorem convexSupremum_closedHull (hf : Continuous f) (A : Set X) :
    convexSupremum f f₀ (closedHull A) = convexSupremum f f₀ A := by
  refine le_antisymm (convexSupremum_le_iff.2 ⟨left_le_convexSupremum, fun e he ↦ ?_⟩)
    (monotone_convexSupremum (subset_closedHull A))
  rw [(isConvexSet_closedHull A).convexHull_eq_self, closedHull_eq_closure] at he
  exact closure_minimal (fun _ ↦ le_convexSupremum) (isClosed_Iic.preimage hf) he

/-- **The convex supremum of the `σ`-hull** is that of the set, if `f` is continuous. -/
theorem convexSupremum_sigmaHull (hf : Continuous f) (A : Set X) :
    convexSupremum f f₀ (sigmaHull A) = convexSupremum f f₀ A :=
  le_antisymm ((monotone_convexSupremum (sigmaHull_subset_closedHull A)).trans_eq
    (convexSupremum_closedHull hf A)) (monotone_convexSupremum (subset_sigmaHull A))

/-- The book's case: a continuous real function, with values of the convex supremum in
`[-∞, ∞]`. -/
theorem convexSupremum_coe_ereal {f : X → ℝ} (hf : Continuous f) (f₀ : EReal) (A : Set X) :
    convexSupremum (fun e ↦ (f e : EReal)) f₀ (sigmaHull A) =
        convexSupremum (fun e ↦ (f e : EReal)) f₀ A ∧
      convexSupremum (fun e ↦ (f e : EReal)) f₀ (closedHull A) =
        convexSupremum (fun e ↦ (f e : EReal)) f₀ A :=
  ⟨convexSupremum_sigmaHull (continuous_coe_real_ereal.comp hf) A,
    convexSupremum_closedHull (continuous_coe_real_ereal.comp hf) A⟩

end Topology

end EnsembleSpace
