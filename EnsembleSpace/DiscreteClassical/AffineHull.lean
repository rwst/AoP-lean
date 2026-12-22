/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.AffineHull
public import EnsembleSpace.DiscreteClassical.Basic

/-!
# The closure of an affine set need not be affine

The example `pm-es-closureAffineCounterexample` of the chapter *Ensemble spaces* of *Assumptions of
Physics*. Let `A` be the set of the distributions on `ℕ` with mean one. It is affine. The
distributions `(1 - 1/k) δ₀ + (1/k) δₖ` are in `A` and converge to `δ₀`, so `δ₀` is in the closure,
and so is `(δ₀ + δ₂)/2`, which is in `A`. But `δ₂ = 2 (δ₀ + δ₂)/2 - δ₀` is not, because
`a₂ ≤ 1/2` for `a ∈ A`, and this is a closed condition. So the closure of `A` is not affine, and it
is smaller than the closed affine hull.

The book takes all distributions with the topology of `ℓ¹`. Here only those of finite entropy are
ensembles, and the topology also makes the entropy continuous. The example works because the entropy
of `(1 - 1/k) δ₀ + (1/k) δₖ` tends to zero.

## Main results

* `EnsembleSpace.DiscreteClassical.isAffineSet_meanOne`;
* `EnsembleSpace.DiscreteClassical.not_isAffineSet_closure_meanOne`;
* `EnsembleSpace.DiscreteClassical.closure_affineHull_ne`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Set Topology Filter

namespace EnsembleSpace.DiscreteClassical

local notation "j" => LinearExtension.of ℝ

section

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-- The probabilities of an affine combination are the affine combinations of the probabilities. -/
lemma apply_of_affine {r : ℝ} {a b e : Distribution w} (h : r • j a + (1 - r) • j b = j e) (i : α) :
    e i = r * a i + (1 - r) * b i := by
  have hF (p : I) (a b : Distribution w) : mix p a b i = (p : ℝ) • a i + (σ p : ℝ) • b i :=
    mix_apply p a b i
  have h' := congrArg (extendLinear (fun a : Distribution w ↦ a i) hF) h
  rw [map_add, map_smul, map_smul] at h'
  simp only [extendLinear_of (F := fun a : Distribution w ↦ a i) hF] at h'
  exact h'.symm

end

variable {w : ℕ → Ioc (0 : ℝ) 1}

variable (w) in
/-- The distributions on `ℕ` with mean one. -/
def meanOne : Set (Distribution w) := {a | HasSum (fun i : ℕ ↦ (i : ℝ) * a i) 1}

variable (w) in
/-- The distributions with mean one form an affine set. -/
theorem isAffineSet_meanOne : IsAffineSet (meanOne w) := by
  intro r a ha b hb e he
  have h := (ha.mul_left r).add (hb.mul_left (1 - r))
  rw [mul_one, mul_one, add_sub_cancel] at h
  change HasSum _ _
  convert h using 2 with i
  rw [apply_of_affine he]
  ring

/-- The mixture `(1/(k+1)) δ_{k+1} + (1 - 1/(k+1)) δ₀` has mean one. -/
lemma mix_pointMass_mem_meanOne (k : ℕ) :
    mix (toI (1 / (k + 1))) (pointMass (k + 1)) (pointMass 0) ∈ meanOne w := by
  have hp : (toI (1 / (k + 1)) : ℝ) = 1 / (k + 1) :=
    coe_toI (by positivity) ((div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)]))
  have h : (fun i : ℕ ↦ (i : ℝ) * mix (toI (1 / (k + 1))) (pointMass (w := w) (k + 1))
      (pointMass 0) i) = Pi.single (k + 1) 1 := by
    funext i
    rw [mix_apply, pointMass_apply, pointMass_apply, hp, Pi.single_apply]
    rcases eq_or_ne i (k + 1) with rfl | hi
    · simp
      field_simp
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [hi, hi0]
  rw [meanOne, mem_ofPred_eq, h]
  exact hasSum_pi_single (k + 1) 1

/-- The certain outcome `0` is a limit of distributions of mean one. -/
lemma pointMass_zero_mem_closure : pointMass 0 ∈ closure (meanOne w) := by
  have hlim : Tendsto (fun k : ℕ ↦ toI (1 / (k + 1))) atTop (𝓝 0) := by
    have h := ((continuous_projIcc (h := zero_le_one)).tendsto (0 : ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [projIcc_left] at h
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun k : ℕ ↦ mix (toI (1 / (k + 1))) (pointMass (k + 1)) (pointMass 0)) ?_
    (Eventually.of_forall mix_pointMass_mem_meanOne)
  refine isEmbedding_toProd.isInducing.tendsto_nhds_iff.2
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_) ?_)
  · -- the probability of `i` is `(1 - 1/(k+1)) δ₀(i)` for `k ≥ i`
    have h : Tendsto (fun k : ℕ ↦ (1 - toI (1 / (k + 1)) : ℝ) * pointMass (w := w) 0 i) atTop
        (𝓝 (pointMass (w := w) 0 i)) := by
      have hc : Continuous fun p : I ↦ (1 - p : ℝ) * pointMass (w := w) 0 i := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hlim
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    rw [mix_apply, pointMass_apply (k + 1), ite_eq_right (by omega), mul_zero, zero_add,
      coe_symm_eq]
  · -- the entropy is at most `binEntropy (1/(k+1))`
    rw [weightedEntropy_pointMass]
    have h : Tendsto (fun k : ℕ ↦ binEntropy (toI (1 / (k + 1)) : ℝ)) atTop (𝓝 0) := by
      have hc : Continuous fun p : I ↦ binEntropy (p : ℝ) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hlim
    refine squeeze_zero (fun k ↦ weightedEntropy_nonneg _) (fun k ↦ ?_) h
    simpa using weightedEntropy_mix_le (toI (1 / (k + 1))) (pointMass (w := w) (k + 1))
      (pointMass 0)

variable (w) in
/-- **The closure of an affine set need not be affine.** -/
theorem not_isAffineSet_closure_meanOne : ¬ IsAffineSet (closure (meanOne w)) := by
  intro h
  have h2 : pointMass 2 ∈ closure (meanOne w) := by
    refine h 2 _ (subset_closure (mix_pointMass_mem_meanOne 1)) _ pointMass_zero_mem_closure _ ?_
    rw [of_mix, coe_symm_eq, coe_toI (by positivity) (by norm_num)]
    norm_num
    module
  have hcl : closure (meanOne w) ⊆ {a | a 2 ≤ 1 / 2} := by
    refine closure_minimal (fun a ha ↦ ?_) (isClosed_le (continuous_apply 2) continuous_const)
    have := le_hasSum (show HasSum _ _ from ha) 2 fun i _ ↦
      mul_nonneg i.cast_nonneg (a.nonneg i)
    change a 2 ≤ 1 / 2
    push_cast at this
    linarith
  have := hcl h2
  rw [mem_ofPred_eq, pointMass_apply] at this
  norm_num at this

variable (w) in
/-- **The closed affine hull can be larger than the closure of the affine hull.** -/
theorem closure_affineHull_ne :
    closure (affineHull (meanOne w)) ≠ closedAffineHull (meanOne w) := by
  rw [affineHull_eq_self.2 (isAffineSet_meanOne w)]
  exact fun h ↦ not_isAffineSet_closure_meanOne w (h ▸ isAffineSet_closedAffineHull _)

end EnsembleSpace.DiscreteClassical
