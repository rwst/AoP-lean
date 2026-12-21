/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.FinerTopology
public import EnsembleSpace.FractionCapacity
public import EnsembleSpace.StateCapacity
import EnsembleSpace.FiniteQuantum.Separate
import EnsembleSpace.HullExamples
import EnsembleSpace.Segment

/-!
# What the capacities do not satisfy

The remarks of the book's sections *State capacity* and *Fraction capacity* (chapter *Ensemble
spaces*).

* In every ensemble space with at least two ensembles, neither the state capacity nor the fraction
  capacity is continuous from above. The sets consist of the tails of a sequence of distinct
  mixtures of two ensembles.
* The fraction is not continuous, and the fraction capacity of the closed hull of a set can be `1`
  if that of the set is `0`. Both happen at every extreme point `b` of a space with more than one
  ensemble: the mixtures `p a + p̄ b` with `p > 0` converge to `b`, but none of them is a component
  of `b`.
* The book's example for these facts is the Bloch ball. There the fraction is discontinuous also in
  its first argument: pure states that converge to a pure state have the fraction `0`.

## Main results

* `EnsembleSpace.exists_stateCapacity_iInter_lt`, `EnsembleSpace.exists_fractionCapacity_iInter_lt`;
* `EnsembleSpace.IsExtremePoint.not_continuous_fraction`,
  `EnsembleSpace.IsExtremePoint.exists_fractionCapacity_closedHull_ne`;
* `EnsembleSpace.FiniteQuantum.not_continuous_fraction_left`,
  `EnsembleSpace.FiniteQuantum.not_continuous_fraction_right`.
-/

public section

open Convexity Filter Set Topology unitInterval
open scoped ENNReal

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### No continuity from above -/

/-- The weights `1 / (i + 1)`. -/
private noncomputable def weight (i : ℕ) : I := toI (1 / ((i : ℝ) + 1))

private lemma coe_weight (i : ℕ) : (weight i : ℝ) = 1 / ((i : ℝ) + 1) :=
  coe_toI (by positivity) ((div_le_one (by positivity)).2 (by simp))

private lemma weight_pos (i : ℕ) : 0 < (weight i : ℝ) := by
  rw [coe_weight]
  positivity

private lemma tendsto_weight : Tendsto weight atTop (𝓝 0) := by
  refine tendsto_subtype_rng.2 ?_
  simp only [coe_weight]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The mixtures `p a + p̄ b` with the weights `p = 1 / (k + 1)`, `k ≥ i`. -/
private noncomputable def tails (a b : X) (i : ℕ) : Set X := (fun k ↦ mix (weight k) a b) '' Ici i

omit [TopologicalSpace X] [EnsembleSpace X] in
private lemma antitone_tails (a b : X) : Antitone (tails a b) :=
  fun _ _ h ↦ image_mono (Ici_subset_Ici.2 h)

omit [TopologicalSpace X] [EnsembleSpace X] in
private lemma nonempty_tails (a b : X) (i : ℕ) : (tails a b i).Nonempty :=
  (nonempty_Ici).image _

private lemma iInter_tails {a b : X} (hab : a ≠ b) : ⋂ i, tails a b i = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨k, -, hk⟩ := mem_iInter.1 hx 0
  obtain ⟨l, hl, hl'⟩ := mem_iInter.1 hx (k + 1)
  have h := congrArg Subtype.val (mix_left_injective hab (hk.trans hl'.symm))
  rw [coe_weight, coe_weight, one_div, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
  exact absurd (mem_Ici.1 hl) (by omega)

/-- **The state capacity is not continuous from above.** The capacities of the sets are all at least
the smaller one of the counts of states of `a` and `b`, but the intersection of the sets is
empty. -/
theorem exists_stateCapacity_iInter_lt [Nontrivial X] : ∃ A : ℕ → Set X, Antitone A ∧
    stateCapacity (⋂ i, A i) < ⨅ i, stateCapacity (A i) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨tails a b, antitone_tails a b, convexSupremum_iInter_lt
    (c := ENNReal.ofReal (Real.exp (min (entropy a) (entropy b))))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (antitone_tails a b) (nonempty_tails a b)
    (iInter_tails hab) ?_⟩
  rintro _ ⟨k, -, rfl⟩
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans ?_ (entropy_mix_ge _ a b)))
  set p := weight k
  calc min (entropy a) (entropy b)
      = p * min (entropy a) (entropy b) + σ p * min (entropy a) (entropy b) := by
        rw [← add_mul, coe_add_coe_symm, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) p.2.1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (σ p).2.1)

/-- **The fraction capacity is not continuous from above.** With respect to `e = ½ a + ½ b`, every
mixture of `a` and `b` has at least the fraction `½`, because `e` is also the equal mixture of
`p a + p̄ b` and `p̄ a + p b`. -/
theorem exists_fractionCapacity_iInter_lt [Nontrivial X] : ∃ (e : X) (A : ℕ → Set X), Antitone A ∧
    fractionCapacity e (⋂ i, A i) < ⨅ i, fractionCapacity e (A i) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨mix half a b, tails a b, antitone_tails a b, convexSupremum_iInter_lt
    (c := ENNReal.ofReal (half : ℝ)) (ENNReal.ofReal_pos.2 (by norm_num)) (antitone_tails a b)
    (nonempty_tails a b) (iInter_tails hab) ?_⟩
  rintro _ ⟨k, -, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h : mix half a b = mix half (mix (weight k) a b) (mix (σ (weight k)) a b) := by
    refine LinearExtension.of_injective (R := ℝ) ?_
    simp only [of_mix, coe_symm_eq, coe_half]
    module
  dsimp only
  rw [h]
  exact le_fraction half _ _

/-! ### Extreme points -/

namespace IsExtremePoint

variable {a b : X}

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- An extreme point has no component but itself, so the fractions of all others are zero. -/
lemma fraction_eq_zero (hb : IsExtremePoint b) (hab : a ≠ b) : fraction b a = 0 :=
  fraction_eq_zero_iff.2 fun h ↦ hab (hb a h)

private lemma tendsto_mix_weight (a b : X) :
    Tendsto (fun i ↦ mix (weight i) a b) atTop (𝓝 b) := by
  have h := ((continuous_mix_left a b).tendsto 0).comp tendsto_weight
  rwa [mix_zero] at h

private lemma mix_weight_ne (hab : a ≠ b) (i : ℕ) : mix (weight i) a b ≠ b := fun h ↦
  (mix_eq_right_iff.1 h).elim hab fun h ↦ (weight_pos i).ne' (congrArg Subtype.val h)

/-- **The fraction is not continuous** in its second argument at an extreme point, if there is
another ensemble. -/
theorem not_continuous_fraction (hb : IsExtremePoint b) (hab : a ≠ b) :
    ¬ ContinuousAt (fraction b) b := fun h ↦ by
  have h₁ := h.tendsto.comp (tendsto_mix_weight a b)
  have h₂ : fraction b ∘ (fun i ↦ mix (weight i) a b) = fun _ ↦ 0 :=
    funext fun i ↦ hb.fraction_eq_zero (mix_weight_ne hab i)
  rw [h₂, fraction_self] at h₁
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h₁)

/-- **The closed hull can have a larger fraction capacity.** For an extreme point `b` and the set
`A` of all other mixtures of `a` and `b`, the fraction capacity of `A` with respect to `b` is `0`,
and that of the closed hull is `1`. -/
theorem exists_fractionCapacity_closedHull_ne (hb : IsExtremePoint b) (hab : a ≠ b) :
    ∃ A : Set X, fractionCapacity b A = 0 ∧ fractionCapacity b (closedHull A) = 1 := by
  refine ⟨{x | x ≠ b}, fractionCapacity_eq_zero_iff.2 fun x hx h ↦ ?_,
    fractionCapacity_eq_one (subset_convexHull_self ?_)⟩
  · -- the other ensembles form a convex set
    have hconv : IsConvexSet ℝ {x : X | x ≠ b} := isConvexSet_iff_mix_mem.2 fun p x hx y hy hxy ↦ by
      rcases p.2.1.eq_or_lt with hp | hp
      · obtain rfl : p = 0 := Subtype.ext hp.symm
        exact hy (by simpa using hxy)
      · exact hx (hb x ⟨p, hp, y, hxy.symm⟩)
    rw [hconv.convexHull_eq_self] at hx
    exact hx (hb x h)
  · exact (isClosed_closedHull _).mem_of_tendsto (tendsto_mix_weight a b)
      (.of_forall fun i ↦ subset_closedHull _ (mix_weight_ne hab i))

end IsExtremePoint

/-! ### Pure states -/

namespace FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] [DecidableEq n] [Nonempty n] {i j : n}

/-- Two different pure states have the fraction `0`. -/
private lemma fraction_rotated (hij : i ≠ j) {θ θ' : ℝ} (h : Real.sin θ ^ 2 ≠ Real.sin θ' ^ 2) :
    fraction (rotated 𝕜 hij θ) (rotated 𝕜 hij θ') = 0 :=
  (isExtremePoint_of_isIdempotentElem (isIdempotentElem_rotated hij θ)).fraction_eq_zero
    fun h' ↦ h (by rw [← missProb_rotated (𝕜 := 𝕜) hij, ← h', missProb_rotated])

private lemma eventually_sin_ne : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sin θ ^ 2 ≠ 0 := by
  have h : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ∈ Ioo (-Real.pi) Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [h, self_mem_nhdsWithin] with θ hθ hθ₀
  exact pow_ne_zero 2 ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).not.2 hθ₀)

omit [Nonempty n] in
private lemma tendsto_rotated (hij : i ≠ j) :
    Tendsto (rotated 𝕜 hij) (𝓝[≠] 0) (𝓝 (rotated 𝕜 hij 0)) :=
  ((continuous_rotated hij).tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The fraction is not continuous in its first argument** on the density matrices of dimension at
least two: pure states that converge to the pure state `ψ` do not contain `ψ`. -/
theorem not_continuous_fraction_left (hij : i ≠ j) :
    ¬ ContinuousAt (fun ρ ↦ fraction ρ (rotated 𝕜 hij 0)) (rotated 𝕜 hij 0) := fun h ↦ by
  have h₁ := h.tendsto.comp (tendsto_rotated hij)
  rw [fraction_self] at h₁
  refine zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₁)
  filter_upwards [eventually_sin_ne] with θ hθ
  exact (fraction_rotated hij (by simpa using hθ)).symm

/-- The same for the second argument. -/
theorem not_continuous_fraction_right (hij : i ≠ j) :
    ¬ ContinuousAt (fraction (rotated 𝕜 hij 0)) (rotated 𝕜 hij 0) := fun h ↦ by
  have h₁ := h.tendsto.comp (tendsto_rotated hij)
  rw [fraction_self] at h₁
  refine zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₁)
  filter_upwards [eventually_sin_ne] with θ hθ
  exact (fraction_rotated hij (by simpa using hθ.symm)).symm

end FiniteQuantum

end EnsembleSpace
