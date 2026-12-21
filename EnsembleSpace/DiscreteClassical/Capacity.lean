/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Separate
public import EnsembleSpace.FractionCapacity
public import EnsembleSpace.StateCapacity
import Mathlib.Algebra.Order.Group.Indicator

/-!
# State capacity and fraction capacity in the discrete classical ensemble spaces

An event `U`, a set of outcomes, corresponds to the set of the distributions whose support is in
`U`. For the Shannon entropy the state capacity of this set is the number of the outcomes in `U`.
Its fraction capacity with respect to a distribution `a` is the probability `a(U)`, for every weight
of the entropy.

**Proofs.** The point masses `δᵢ`, `i ∈ U`, are pairwise orthogonal, and each has one state. So the
state capacity of the set of these point masses is their number. If `U` is finite, the distributions
on `U` are the mixtures of these `δᵢ`. For the fraction capacity, `a` is the mixture of its
restrictions to `U` and to the complement of `U`, with the weights `a(U)` and `1 - a(U)`. The weight
cannot be larger, because `a ↦ a(U)` is nonnegative, respects mixing, and is one on the
distributions on `U`.

## Main definitions

* `EnsembleSpace.DiscreteClassical.supportedOn w U`: the distributions with support in `U`;
* `EnsembleSpace.DiscreteClassical.eventProb a U`: the probability `a(U)`.

## Main results

* `EnsembleSpace.DiscreteClassical.stateCapacity_supportedOn`;
* `EnsembleSpace.DiscreteClassical.fractionCapacity_supportedOn`.
-/

@[expose] public noncomputable section

open Convexity Real Set unitInterval
open scoped ENNReal Function

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

variable (w) in
/-- The distributions whose support is contained in `U`. -/
def supportedOn (U : Set α) : Set (Distribution w) := {a | ∀ i ∉ U, a i = 0}

lemma pointMass_mem_supportedOn [DecidableEq α] {U : Set α} {i : α} (hi : i ∈ U) :
    pointMass i ∈ supportedOn w U := fun k hk ↦ by
  rw [pointMass_apply, ite_eq_right]
  rintro rfl
  exact hk hi

/-- A distribution on a finite set of outcomes is a mixture of the point masses. -/
lemma mem_convexHull_pointMass [DecidableEq α] (s : Finset α) (a : Distribution w)
    (ha : a ∈ supportedOn w s) : a ∈ convexHull ℝ (pointMass '' (s : Set α)) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have h := a.hasSum
    rw [show ⇑a = fun _ ↦ 0 from funext fun i ↦ ha i (by simp)] at h
    exact absurd (hasSum_zero.unique h) zero_ne_one
  | insert i s hi ih =>
    have h₁ : pointMass (w := w) i ∈ convexHull ℝ (pointMass '' (insert i s : Finset α)) :=
      subset_convexHull_self (mem_image_of_mem _ (by simp))
    rcases (a.le_one i).eq_or_lt with h | h
    · exact eq_pointMass h ▸ h₁
    obtain ⟨c, hc, hac⟩ := exists_eq_mix_pointMass a h
    refine hac ▸ isConvexSet_iff_mix_mem.1 .convexHull _ _ h₁ _
      (convexHull_mono (image_mono (by simp)) (ih c fun k hk ↦ ?_))
    rcases eq_or_ne k i with rfl | hki
    · exact hc
    · refine apply_eq_zero_of_isComponent (a := a) ?_ (ha k (by simpa [hki] using hk))
      rw [hac]
      exact isComponent_mix_right (p := ⟨a i, _⟩) h _ _

/-! ### State capacity -/

section StateCapacity

variable [Countable α] [Nonempty α]

lemma stateCapacity_image_pointMass [DecidableEq α] (s : Finset α) :
    stateCapacity (pointMass (w := 1) '' (s : Set α)) = s.card := by
  have h : pointMass (w := 1) '' (s : Set α) = ⋃ i ∈ s, {pointMass i} := by
    ext a
    simp [eq_comm]
  rw [h, stateCapacity_biUnion_finset]
  · simp [stateCount]
  · rintro i - k - hik _ rfl _ rfl
    exact (orthogonal_pointMass_iff hik).2 ⟨rfl, rfl⟩

/-- **The state capacity of an event is the number of its outcomes**, for the Shannon entropy. -/
theorem stateCapacity_supportedOn (U : Set α) :
    stateCapacity (supportedOn (1 : α → Ioc (0 : ℝ) 1) U) = U.encard := by
  classical
  have h (s : Finset α) (hs : (s : Set α) ⊆ U) :
      (s.card : ℝ≥0∞) ≤ stateCapacity (supportedOn (1 : α → Ioc (0 : ℝ) 1) U) := by
    rw [← stateCapacity_image_pointMass]
    exact monotone_stateCapacity (by
      rintro _ ⟨i, hi, rfl⟩
      exact pointMass_mem_supportedOn (hs hi))
  rcases U.finite_or_infinite with hU | hU
  · lift U to Finset α using hU
    rw [encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    refine le_antisymm ?_ (h U subset_rfl)
    rw [← stateCapacity_image_pointMass, ← stateCapacity_convexHull (pointMass '' _)]
    exact monotone_stateCapacity (mem_convexHull_pointMass U)
  · rw [hU.encard_eq, ENat.toENNReal_top]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    obtain ⟨s, hs, hsn⟩ := hU.exists_subset_card_eq n
    exact (by exact_mod_cast hn : (r : ℝ≥0∞) ≤ n).trans (hsn ▸ h s hs)

end StateCapacity

/-! ### Fraction capacity -/

/-- The probability `a(U)` of the event `U`. -/
def eventProb (a : Distribution w) (U : Set α) : ℝ := ∑' i, U.indicator a i

lemma hasSum_eventProb (a : Distribution w) (U : Set α) : HasSum (U.indicator a) (eventProb a U) :=
  (a.hasSum.summable.indicator U).hasSum

lemma eventProb_nonneg (a : Distribution w) (U : Set α) : 0 ≤ eventProb a U :=
  tsum_nonneg fun i ↦ indicator_nonneg (fun i _ ↦ a.nonneg i) i

lemma eventProb_add_compl (a : Distribution w) (U : Set α) :
    eventProb a U + eventProb a Uᶜ = 1 := by
  refine ((hasSum_eventProb a U).add (hasSum_eventProb a Uᶜ)).unique ?_
  simpa only [indicator_self_add_compl_apply] using a.hasSum

lemma eventProb_mix (p : I) (a b : Distribution w) (U : Set α) :
    eventProb (mix p a b) U = p * eventProb a U + σ p * eventProb b U := by
  refine (hasSum_eventProb _ U).unique ?_
  convert ((hasSum_eventProb a U).mul_left (p : ℝ)).add
    ((hasSum_eventProb b U).mul_left (σ p : ℝ)) using 2 with i
  by_cases hi : i ∈ U <;> simp [hi, mix_apply]

lemma eventProb_eq_one_iff {a : Distribution w} {U : Set α} :
    eventProb a U = 1 ↔ a ∈ supportedOn w U := by
  have h := eventProb_add_compl a U
  rw [show eventProb a U = 1 ↔ eventProb a Uᶜ = 0 by constructor <;> intro <;> linarith]
  have h₀ (i : α) : 0 ≤ Uᶜ.indicator a i := indicator_nonneg (fun i _ ↦ a.nonneg i) i
  have h₁ : HasSum (Uᶜ.indicator a) 0 ↔ _ := hasSum_zero_iff_of_nonneg h₀
  have h₂ : eventProb a Uᶜ = 0 ↔ HasSum (Uᶜ.indicator a) 0 :=
    ⟨fun h ↦ h ▸ hasSum_eventProb a Uᶜ, (hasSum_eventProb a Uᶜ).unique⟩
  rw [h₂, h₁, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp

/-- The restriction of `a` to an event of positive probability, normalized. -/
lemma exists_restrict (a : Distribution w) {U : Set α} (h : 0 < eventProb a U) :
    ∃ c ∈ supportedOn w U, ∀ i, eventProb a U * c i = U.indicator a i := by
  have h₀ (i : α) : 0 ≤ U.indicator a i := indicator_nonneg (fun i _ ↦ a.nonneg i) i
  have hS : Summable fun i ↦ (w i : ℝ) * negMulLog (U.indicator a i) := by
    refine (a.summable.indicator U).congr fun i ↦ ?_
    by_cases hi : i ∈ U <;> simp [hi]
  refine ⟨.ofFun (fun i ↦ (eventProb a U)⁻¹ * U.indicator a i)
    (fun i ↦ mul_nonneg (inv_nonneg.2 h.le) (h₀ i))
    (by simpa [h.ne'] using (hasSum_eventProb a U).mul_left (eventProb a U)⁻¹)
    (summable_negMulLog_mul _ h₀ (hasSum_eventProb a U).summable hS), fun i hi ↦ by simp [hi],
    fun i ↦ by rw [Distribution.ofFun_apply, mul_inv_cancel_left₀ h.ne']⟩

variable (w) in
/-- **The fraction capacity of an event is its probability.** It holds for every weight `w` of the
entropy, and needs only the convex structure. -/
theorem fractionCapacity_supportedOn (a : Distribution w) (U : Set α) :
    fractionCapacity a (supportedOn w U) = ENNReal.ofReal (eventProb a U) := by
  refine le_antisymm (fractionCapacity_le_of_affine (F := fun a ↦ eventProb a U)
    (fun p a b ↦ eventProb_mix p a b U) (fun a ↦ eventProb_nonneg a U)
    (fun a ha ↦ eventProb_eq_one_iff.2 ha) a) ?_
  have h := eventProb_add_compl a U
  rcases (eventProb_nonneg a U).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rcases (eventProb_nonneg a Uᶜ).eq_or_lt with h₁ | h₁
  · rw [fractionCapacity_eq_one (subset_convexHull_self (eventProb_eq_one_iff.1 (by linarith)))]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  obtain ⟨c, hc, hc'⟩ := exists_restrict a h₀
  obtain ⟨d, -, hd'⟩ := exists_restrict a h₁
  refine le_fractionCapacity (b := d) (subset_convexHull_self hc)
    ⟨eventProb a U, h₀.le, by linarith⟩ (Distribution.ext fun i ↦ ?_)
  rw [mix_apply, coe_symm_eq]
  change a i = eventProb a U * c i + (1 - eventProb a U) * d i
  rw [← eq_sub_of_add_eq' h, hc', hd', indicator_self_add_compl_apply]

end EnsembleSpace.DiscreteClassical
