/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Completion
public import EnsembleSpace.Differences
public import EnsembleSpace.MixtureComplete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import EnsembleSpace.EntropyDilution
import EnsembleSpace.MixingDistanceContinuity
import EnsembleSpace.MixtureEntropy
import ForMathlib.Analysis.Convex.Tsum
import Mathlib.Analysis.Convex.Integral

/-!
# Convex integrals of ensembles

Results of the note on convex integrals of ensembles (`book-problems/ES3/ES3.tex`, Section 3),
which hold in every ensemble space.

A probability measure `μ` on the ensemble space describes a preparation that selects a
preparation procedure at random and runs it. For a countable measurable partition `{Aᵢ}` with
representatives `aᵢ ∈ Aᵢ`, the approximation `Σᵢ μ(Aᵢ) aᵢ` is an infinite mixture in the
completion `Ê` of `(E, D)`. Under assumption (C') of the note, `(E, D)` separable and `D`
measurable, partitions whose cells have small `D`-diameter exist (Lemma 1), and the
approximations converge, as the mesh tends to zero, to a limit `∫ e dμ` that depends neither on
the partitions nor on the representatives (Theorem 5).

The countable mixtures satisfy the weight bound `D(Σᵢ wᵢ aᵢ, Σᵢ vᵢ aᵢ) ≤ ½ Σᵢ |wᵢ - vᵢ|`
(Proposition 2) and the pairing bound `D(Σᵢ pᵢ aᵢ, Σⱼ qⱼ bⱼ) ≤ Σᵢⱼ rᵢⱼ D(aᵢ, bⱼ)` (Theorem 3).

## Main definitions

* `EnsembleSpace.hatEmbed`: the isometric embedding of `Ê` into the Banach space `V̂`, the
  completion of the space of differences of `ES4`, Proposition 7.
* `EnsembleSpace.hatSum w u`: the countable mixture `Σᵢ wᵢ uᵢ` in `Ê`.
* `EnsembleSpace.MixingSeparable X`: assumption (C').
* `EnsembleSpace.MeasurablePartition X`, `EnsembleSpace.IsRepresentative`,
  `EnsembleSpace.IsMeshLE`, `EnsembleSpace.approx`: partitions, representatives, the mesh
  `δ_D` and the approximations.
* `EnsembleSpace.convexIntegral μ`: the convex integral, Definition 4.
* `EnsembleSpace.discreteMeasure w e`: the measure `Σᵢ wᵢ δ_{eᵢ}`.
* `EnsembleSpace.extendQuantity F`: a quantity extended to `Ê` by continuity.

## Main results

* `EnsembleSpace.dist_hatSum_hatSum_le`: Proposition 2.
* `EnsembleSpace.dist_hatSum_hatSum_le_tsum`: Theorem 3, the pairing bound.
* `EnsembleSpace.mixingSeparable_of_continuous`: (C) implies (C').
* `EnsembleSpace.MixingSeparable.measurableSet_ball`,
  `EnsembleSpace.MixingSeparable.exists_refinement`: Lemma 1.
* `EnsembleSpace.MixingSeparable.dist_approx_approx_le`: Theorem 5(a).
* `EnsembleSpace.MixingSeparable.dist_approx_convexIntegral_le`,
  `EnsembleSpace.MixingSeparable.tendsto_approx`: Theorem 5(b).
* `EnsembleSpace.MixingSeparable.toCompletion_eq_convexIntegral` (under (C)) and
  `EnsembleSpace.MixingSeparable.eq_of_convexIntegral_eq` (integral in `E`): Theorem 5(c);
  `EnsembleSpace.Weights.toCompletion_eq_hatMixture` identifies limits for the topology with
  limits in `Ê` in a mixture complete space with entropy bounded below.
* `EnsembleSpace.MixingSeparable.convexIntegral_dirac`,
  `EnsembleSpace.MixingSeparable.convexIntegral_discreteMeasure_eq_hatMixture`,
  `EnsembleSpace.MixingSeparable.convexIntegral_mix`,
  `EnsembleSpace.MixingSeparable.convexIntegral_eq_hatSum_cond`: Theorem 5(d).
* `EnsembleSpace.MixingSeparable.extendQuantity_convexIntegral`: Theorem 5(e).
* `EnsembleSpace.MixingSeparable.dist_convexIntegral_le`: Theorem 5(f).

## Implementation notes

The proofs work in the Banach space `V̂`. By `ES4`, Proposition 7, `(E, D)` is isometric to a
convex subset of the normed space `V` of differences, by `a ↦ a - x₀`; the completion `Ê` is
then isometric to a closed convex subset of `V̂` of diameter at most one, on which mixing is the
convex combination. Countable mixtures are convergent series in `V̂`, and the integral is defined
as the Bochner integral of the embedding; Theorem 5(b) shows that it is the limit of the
approximations of the note's Definition 4. This replaces the note's proofs of Proposition 2 and
Theorem 5, which argue with common components and with the pairing bound, by estimates of
norms.

Assumption (C') asks that `D` be measurable for the product σ-algebra on `E × E`. An ensemble
space is second countable, so for the Borel σ-algebra of `E` this is the Borel σ-algebra of
`E × E`, as in the note. The mesh is bounded by `δ` through the predicate `IsMeshLE`, and
`W_D(μ, ν) = inf_π ∫ D dπ` of Theorem 5(f) through a bound for every coupling `π`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology UniformSpace MeasureTheory

namespace EnsembleSpace

open MixingMetric Differences

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### The completion as a closed convex subset of a Banach space -/

variable (X) in
/-- The completion of the normed space `V` of differences, a Banach space. -/
abbrev DiffCompletion : Type _ := Completion (Differences X)

/-- The isometric embedding of the completion `Ê` into the Banach space `V̂` that extends
`a ↦ a - x₀`, for a fixed base point `x₀`. -/
def hatEmbed : MixingCompletion X → DiffCompletion X :=
  Completion.map (embed (Classical.arbitrary X) ∘ (toMixingMetric : X ≃ MixingMetric X).symm)

theorem isometry_hatEmbed : Isometry (hatEmbed : MixingCompletion X → DiffCompletion X) :=
  (isometry_embed _).completion_map

lemma hatEmbed_injective : Function.Injective (hatEmbed : MixingCompletion X → DiffCompletion X) :=
  isometry_hatEmbed.injective

lemma continuous_hatEmbed : Continuous (hatEmbed : MixingCompletion X → DiffCompletion X) :=
  isometry_hatEmbed.continuous

lemma hatEmbed_toCompletion (a : X) :
    hatEmbed (toCompletion a) = (embed (Classical.arbitrary X) a : DiffCompletion X) :=
  Completion.map_coe (isometry_embed _).uniformContinuous _

lemma dist_hatEmbed (u v : MixingCompletion X) : dist (hatEmbed u) (hatEmbed v) = dist u v :=
  isometry_hatEmbed.dist_eq u v

/-- The embedding sends mixtures to convex combinations. -/
theorem hatEmbed_hatMix (p : I) (u v : MixingCompletion X) :
    hatEmbed (hatMix p u v) = (p : ℝ) • hatEmbed u + (σ p : ℝ) • hatEmbed v := by
  refine Completion.induction_on₂ u v ?_ fun a b ↦ ?_
  · exact isClosed_eq (continuous_hatEmbed.comp (continuous_hatMix p))
      (((continuous_hatEmbed.comp continuous_fst).const_smul (p : ℝ)).add
        ((continuous_hatEmbed.comp continuous_snd).const_smul (σ p : ℝ)) :
        Continuous fun x : MixingCompletion X × MixingCompletion X ↦
          (p : ℝ) • hatEmbed x.1 + (σ p : ℝ) • hatEmbed x.2)
  · change hatEmbed (hatMix p (toCompletion (toMixingMetric.symm a))
      (toCompletion (toMixingMetric.symm b))) =
      (p : ℝ) • hatEmbed (toCompletion (toMixingMetric.symm a)) +
        (σ p : ℝ) • hatEmbed (toCompletion (toMixingMetric.symm b))
    rw [hatMix_toCompletion, hatEmbed_toCompletion, hatEmbed_toCompletion, hatEmbed_toCompletion,
      embed_mix, Completion.coe_add, Completion.coe_smul, Completion.coe_smul]

/-- The completion has diameter at most one. -/
lemma dist_le_one (u v : MixingCompletion X) : dist u v ≤ 1 := by
  refine Completion.induction_on₂ u v (isClosed_le continuous_dist continuous_const)
    fun a b ↦ ?_
  rw [Completion.dist_eq]
  exact mixingDistance_le_one _ _

lemma norm_hatEmbed_le_one (u : MixingCompletion X) : ‖hatEmbed u‖ ≤ 1 := by
  have h0 : hatEmbed (toCompletion (Classical.arbitrary X)) = 0 := by
    rw [hatEmbed_toCompletion, embed, diff_self, Completion.coe_zero]
  rw [← dist_zero_right, ← h0, dist_hatEmbed]
  exact dist_le_one _ _

lemma isClosed_range_hatEmbed : IsClosed (range (hatEmbed : MixingCompletion X → _)) :=
  isometry_hatEmbed.isClosedEmbedding.isClosed_range

lemma convex_range_hatEmbed : Convex ℝ (range (hatEmbed : MixingCompletion X → _)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ s t hs ht hst
  have hs1 : s ≤ 1 := by linarith
  refine ⟨hatMix (toI s) u v, ?_⟩
  rw [hatEmbed_hatMix, coe_symm_eq, coe_toI hs hs1, show t = 1 - s by linarith]

/-- The point of `Ê` with a given image, if there is one. -/
def ofEmbed (v : DiffCompletion X) : MixingCompletion X := Function.invFun hatEmbed v

lemma hatEmbed_ofEmbed {v : DiffCompletion X} (h : v ∈ range hatEmbed) :
    hatEmbed (ofEmbed v) = v :=
  Function.invFun_eq h

@[simp] lemma ofEmbed_hatEmbed (u : MixingCompletion X) : ofEmbed (hatEmbed u) = u :=
  Function.leftInverse_invFun hatEmbed_injective u

/-! ### Countable mixtures in the completion -/

/-- The countable mixture `Σᵢ wᵢ uᵢ` of points of `Ê`, for weights `wᵢ ≥ 0` with `Σᵢ wᵢ = 1`.
Zero weights are allowed. -/
def hatSum (w : ℕ → ℝ) (u : ℕ → MixingCompletion X) : MixingCompletion X :=
  ofEmbed (∑' i, w i • hatEmbed (u i))

lemma summable_smul_hatEmbed {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : Summable w)
    (u : ℕ → MixingCompletion X) : Summable fun i ↦ w i • hatEmbed (u i) :=
  Summable.of_norm_bounded hw fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hw₀ i)]
    exact mul_le_of_le_one_right (hw₀ i) (norm_hatEmbed_le_one _)

lemma tsum_smul_hatEmbed_mem {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (u : ℕ → MixingCompletion X) : ∑' i, w i • hatEmbed (u i) ∈ range hatEmbed :=
  convex_range_hatEmbed.tsum_mem isClosed_range_hatEmbed hw₀ hw (fun i ↦ ⟨u i, rfl⟩)
    (summable_smul_hatEmbed hw₀ hw.summable u)

theorem hatEmbed_hatSum {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (u : ℕ → MixingCompletion X) :
    hatEmbed (hatSum w u) = ∑' i, w i • hatEmbed (u i) :=
  hatEmbed_ofEmbed (tsum_smul_hatEmbed_mem hw₀ hw u)

/-- Proposition 2 of the note: changing the weights of a countable mixture by `w - v` moves it by
at most half the total variation, `D(Σᵢ wᵢ aᵢ, Σᵢ vᵢ aᵢ) ≤ ½ Σᵢ |wᵢ - vᵢ|`. -/
theorem dist_hatSum_hatSum_le {w v : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (hv₀ : ∀ i, 0 ≤ v i) (hv : HasSum v 1) (u : ℕ → MixingCompletion X) :
    dist (hatSum w u) (hatSum v u) ≤ (∑' i, |w i - v i|) / 2 := by
  set y := fun i ↦ hatEmbed (u i)
  -- positive and negative parts of `w - v`
  set dp : ℕ → ℝ := fun i ↦ max (w i - v i) 0
  set dm : ℕ → ℝ := fun i ↦ max (v i - w i) 0
  have hp₀ : ∀ i, 0 ≤ dp i := fun i ↦ le_max_right _ _
  have hm₀ : ∀ i, 0 ≤ dm i := fun i ↦ le_max_right _ _
  have hsp : Summable dp := hw.summable.of_nonneg_of_le hp₀ fun i ↦
    max_le (by linarith [hv₀ i]) (hw₀ i)
  have hsm : Summable dm := hv.summable.of_nonneg_of_le hm₀ fun i ↦
    max_le (by linarith [hw₀ i]) (hv₀ i)
  have hsub : ∀ i, dp i - dm i = w i - v i := fun i ↦ by
    simp only [dp, dm]
    rcases le_total (w i) (v i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have habs : ∀ i, |w i - v i| = dp i + dm i := fun i ↦ by
    simp only [dp, dm]
    rcases le_total (w i) (v i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  -- `Σ dp = Σ dm = T`
  set T := ∑' i, dp i
  have hT : ∑' i, dm i = T := by
    have h2 : HasSum (fun i ↦ dp i - dm i) (1 - 1) := by simpa only [hsub] using hw.sub hv
    have := (hsp.hasSum.sub hsm.hasSum).unique h2
    linarith
  have hT₀ : 0 ≤ T := tsum_nonneg hp₀
  have hhalf : (∑' i, |w i - v i|) / 2 = T := by
    rw [tsum_congr habs, hsp.tsum_add hsm, hT]; ring
  rw [hhalf, ← dist_hatEmbed, hatEmbed_hatSum hw₀ hw, hatEmbed_hatSum hv₀ hv, dist_eq_norm,
    ← (summable_smul_hatEmbed hw₀ hw.summable u).tsum_sub
      (summable_smul_hatEmbed hv₀ hv.summable u)]
  simp_rw [← sub_smul, ← hsub, sub_smul]
  rw [(summable_smul_hatEmbed hp₀ hsp u).tsum_sub (summable_smul_hatEmbed hm₀ hsm u)]
  rcases hT₀.eq_or_lt with hT0 | hTpos
  · -- `T = 0`: the weights agree
    have hdp : dp = 0 := (hasSum_zero_iff_of_nonneg hp₀).1 (by
      have := hsp.hasSum; rwa [show ∑' i, dp i = 0 from hT0.symm] at this)
    have hdm : dm = 0 := (hasSum_zero_iff_of_nonneg hm₀).1 (by
      have := hsm.hasSum; rwa [hT, ← hT0] at this)
    simp [hdp, hdm, hT₀]
  · -- normalize: `Σ dp y = T mp`, `Σ dm y = T mm` with `mp, mm` in the image
    have hm : ∀ d : ℕ → ℝ, (∀ i, 0 ≤ d i) → HasSum d T →
        ∃ m, ∑' i, d i • hatEmbed (u i) = T • hatEmbed m := by
      intro d hd₀ hd
      have hn : HasSum (fun i ↦ T⁻¹ * d i) 1 := by
        simpa [inv_mul_cancel₀ hTpos.ne'] using hd.mul_left T⁻¹
      obtain ⟨m, hm⟩ := tsum_smul_hatEmbed_mem (fun i ↦ mul_nonneg (inv_nonneg.2 hT₀) (hd₀ i)) hn u
      refine ⟨m, ?_⟩
      rw [hm, ← tsum_const_smul'' T]
      simp only [smul_smul, ← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul]
    obtain ⟨mp, hmp⟩ := hm dp hp₀ hsp.hasSum
    obtain ⟨mm, hmm⟩ := hm dm hm₀ (hT ▸ hsm.hasSum)
    rw [hmp, hmm, ← smul_sub, norm_smul, Real.norm_of_nonneg hT₀, ← dist_eq_norm,
      dist_hatEmbed]
    exact mul_le_of_le_one_right hT₀ (dist_le_one _ _)

/-- Theorem 3 of the note (pairing bound): if `rᵢⱼ ≥ 0` has row sums `pᵢ`, column sums `qⱼ` and
total `1`, then `D(Σᵢ pᵢ aᵢ, Σⱼ qⱼ bⱼ) ≤ Σᵢⱼ rᵢⱼ D(aᵢ, bⱼ)`. -/
theorem dist_hatSum_hatSum_le_tsum {r : ℕ × ℕ → ℝ} (hr₀ : ∀ ij, 0 ≤ r ij) (hr : HasSum r 1)
    {p q : ℕ → ℝ} (hp : ∀ i, HasSum (fun j ↦ r (i, j)) (p i))
    (hq : ∀ j, HasSum (fun i ↦ r (i, j)) (q j)) (u v : ℕ → MixingCompletion X) :
    dist (hatSum p u) (hatSum q v) ≤ ∑' ij, r ij * dist (u ij.1) (v ij.2) := by
  have hp₀ : ∀ i, 0 ≤ p i := fun i ↦ (hp i).nonneg fun j ↦ hr₀ _
  have hq₀ : ∀ j, 0 ≤ q j := fun j ↦ (hq j).nonneg fun i ↦ hr₀ _
  have hr' : HasSum (fun ji : ℕ × ℕ ↦ r (ji.2, ji.1)) 1 :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := r)).2 hr
  have hP : HasSum p 1 := hr.prod_fiberwise hp
  have hQ : HasSum q 1 := hr'.prod_fiberwise hq
  -- the two mixtures as sums over pairs
  have hs : ∀ y : ℕ × ℕ → DiffCompletion X, (∀ ij, ‖y ij‖ ≤ 1) →
      Summable fun ij ↦ r ij • y ij := fun y hy ↦
    Summable.of_norm_bounded hr.summable fun ij ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hr₀ ij)]
      exact mul_le_of_le_one_right (hr₀ ij) (hy ij)
  have hf := hs (fun ij ↦ hatEmbed (u ij.1)) fun _ ↦ norm_hatEmbed_le_one _
  have hg := hs (fun ij ↦ hatEmbed (v ij.2)) fun _ ↦ norm_hatEmbed_le_one _
  have hA : ∑' i, p i • hatEmbed (u i) = ∑' ij, r ij • hatEmbed (u ij.1) :=
    (HasSum.prod_fiberwise (f := fun ij : ℕ × ℕ ↦ r ij • hatEmbed (u ij.1))
      (g := fun i ↦ p i • hatEmbed (u i)) hf.hasSum
      fun i ↦ (hp i).smul_const (hatEmbed (u i))).tsum_eq
  have hB : ∑' j, q j • hatEmbed (v j) = ∑' ij, r ij • hatEmbed (v ij.2) := by
    have h1 : HasSum (fun ji : ℕ × ℕ ↦ r (ji.2, ji.1) • hatEmbed (v ji.1))
        (∑' ij, r ij • hatEmbed (v ij.2)) :=
      ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := fun ij ↦ r ij • hatEmbed (v ij.2))).2 hg.hasSum
    exact (HasSum.prod_fiberwise (f := fun ji : ℕ × ℕ ↦ r (ji.2, ji.1) • hatEmbed (v ji.1))
      (g := fun j ↦ q j • hatEmbed (v j)) h1
      fun j ↦ (hq j).smul_const (hatEmbed (v j))).tsum_eq
  have hD : Summable fun ij ↦ r ij * dist (u ij.1) (v ij.2) :=
    hr.summable.of_nonneg_of_le (fun ij ↦ mul_nonneg (hr₀ ij) dist_nonneg)
      fun ij ↦ mul_le_of_le_one_right (hr₀ ij) (dist_le_one _ _)
  rw [← dist_hatEmbed, hatEmbed_hatSum hp₀ hP, hatEmbed_hatSum hq₀ hQ, hA, hB, dist_eq_norm,
    ← hf.tsum_sub hg]
  refine tsum_of_norm_bounded hD.hasSum fun ij ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hr₀ ij), ← dist_eq_norm, dist_hatEmbed]

/-- The ensembles as points of the Banach space `V̂`. -/
def ensEmbed (x : X) : DiffCompletion X := hatEmbed (toCompletion x)

lemma dist_ensEmbed (a b : X) : dist (ensEmbed a) (ensEmbed b) = mixingDistance a b := by
  rw [ensEmbed, ensEmbed, dist_hatEmbed, dist_toCompletion]

lemma norm_ensEmbed_le_one (a : X) : ‖ensEmbed a‖ ≤ 1 := norm_hatEmbed_le_one _

/-! ### Finite and infinite mixtures in the Banach space -/

omit [TopologicalSpace X] [EnsembleSpace X] in
lemma embed_finMix {ι : Type*} (x₀ : X) (p : ι → ℝ) (e : ι → X) (s : Finset ι)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i) :
    embed x₀ (finMix p e s hp hs) = ∑ i ∈ s, (p i / ∑ j ∈ s, p j) • embed x₀ (e i) := by
  apply val_injective
  rw [embed, val_diff, of_finMix, map_sum]
  simp only [map_smul, embed, val_diff, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← Finset.sum_div, div_self hs.ne', one_smul]

lemma ensEmbed_finMix {ι : Type*} (p : ι → ℝ) (e : ι → X) (s : Finset ι)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i) :
    ensEmbed (finMix p e s hp hs) = ∑ i ∈ s, (p i / ∑ j ∈ s, p j) • ensEmbed (e i) := by
  have hc : ∀ v : Differences X,
      (v : DiffCompletion X) = (Completion.toComplL : Differences X →L[ℝ] DiffCompletion X) v :=
    fun _ ↦ rfl
  simp only [ensEmbed, hatEmbed_toCompletion, embed_finMix]
  rw [hc, map_sum]
  simp only [map_smul]
  rfl

namespace Weights

/-- The infinite mixture `Σᵢ pᵢ eᵢ` of the completion (Theorem 9 of `ES4`) is the countable
mixture of the Banach space. -/
theorem hatMixture_eq_hatSum (p : Weights) (e : ℕ → X) :
    p.hatMixture e = hatSum p fun i ↦ toCompletion (e i) := by
  refine hatEmbed_injective (tendsto_nhds_unique
    (f := fun n ↦ hatEmbed (toCompletion (p.partialMix e n)))
    ((continuous_hatEmbed.tendsto _).comp (p.tendsto_hatMixture e)) ?_)
  rw [hatEmbed_hatSum (fun i ↦ (p.pos i).le) p.hasSum]
  have hpm : ∀ n, hatEmbed (toCompletion (p.partialMix e n)) =
      (p.P n)⁻¹ • ∑ i ∈ Finset.range (n + 1), p i • ensEmbed (e i) := fun n ↦ by
    rw [partialMix_eq_finMix]
    change ensEmbed _ = _
    rw [ensEmbed_finMix, Finset.smul_sum]
    simp only [smul_smul, div_eq_inv_mul]
    rfl
  have h1 : Tendsto (fun n ↦ (p.P n)⁻¹) atTop (𝓝 1) := by
    simpa using p.tendsto_P.inv₀ one_ne_zero
  have h2 := ((summable_smul_hatEmbed (fun i ↦ (p.pos i).le) p.hasSum.summable
    fun i ↦ toCompletion (e i)).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have := h1.smul h2
  rw [one_smul] at this
  exact this.congr fun n ↦ (hpm n).symm

/-- In a mixture complete ensemble space with entropy bounded below, an infinite mixture that
converges for the topology converges to the same point in the completion (Theorem 15(e) of
`ES4`). -/
theorem toCompletion_eq_hatMixture (p : Weights) (hX : MixtureComplete X) {s₀ : ℝ}
    (hs₀ : ∀ x : X, s₀ ≤ entropy x) {e : ℕ → X} {m : X} (h : p.HasMixture e m) :
    toCompletion m = p.hatMixture e := by
  refine (p.hatMixture_eq_of_tendsto (squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
    (fun n ↦ p.mixingDistance_partialMix_le_of_hasMixture hX hs₀ h n) ?_)).symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub p.tendsto_P

end Weights

/-! ### Assumption (C') and measurability -/

instance : MeasurableSpace (MixingMetric X) := borel _

instance : BorelSpace (MixingMetric X) := ⟨rfl⟩

variable (X) in
/-- Assumption (C') of the note: `(E, D)` is separable, and the mixing distance is measurable on
`E × E`. -/
structure MixingSeparable [MeasurableSpace X] : Prop where
  separableSpace : TopologicalSpace.SeparableSpace (MixingMetric X)
  measurable_mixingDistance : Measurable fun q : X × X ↦ mixingDistance q.1 q.2

variable [MeasurableSpace X]

/-- Assumption (C), continuity of `D` for the topology, implies (C'). -/
theorem mixingSeparable_of_continuous [BorelSpace X]
    (hD : Continuous (toMixingMetric : X → MixingMetric X)) : MixingSeparable X where
  separableSpace := separableSpace_mixingMetric hD
  measurable_mixingDistance :=
    (continuous_dist.comp (hD.prodMap hD)).measurable

/-- Lemma 1 of the note, first part: under (C'), the `D`-balls are measurable. -/
lemma MixingSeparable.measurableSet_ball (h : MixingSeparable X) (q : X) (r : ℝ) :
    MeasurableSet {x | mixingDistance x q < r} := by
  have hm : Measurable fun x : X ↦ mixingDistance x q :=
    h.measurable_mixingDistance.comp (f := fun x : X ↦ (x, q))
      (measurable_id.prodMk measurable_const)
  exact measurableSet_lt hm measurable_const

/-- Under (C'), the identity of `X` is measurable into `(E, D)` with its Borel sets. -/
lemma MixingSeparable.measurable_toMixingMetric (h : MixingSeparable X) :
    Measurable (toMixingMetric : X → MixingMetric X) := by
  have := h.separableSpace
  refine measurable_of_isOpen fun U hU ↦ ?_
  choose ε hε hball using fun x : U ↦ Metric.isOpen_iff.1 hU x x.2
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ Metric.ball (x : MixingMetric X) (ε x)) fun _ ↦ Metric.isOpen_ball
  have hU : U = ⋃ x ∈ T, Metric.ball (x : MixingMetric X) (ε x) := by
    rw [hT]
    ext y
    refine ⟨fun hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hε _)⟩, fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact hball x hx
  rw [hU, preimage_iUnion₂]
  exact MeasurableSet.biUnion hTc fun x _ ↦ h.measurableSet_ball _ _

lemma MixingSeparable.stronglyMeasurable_ensEmbed (h : MixingSeparable X) :
    StronglyMeasurable (ensEmbed : X → DiffCompletion X) := by
  have := h.separableSpace
  exact (continuous_hatEmbed.comp (Completion.continuous_coe _)).comp_stronglyMeasurable
    h.measurable_toMixingMetric.stronglyMeasurable

lemma MixingSeparable.integrable_ensEmbed (h : MixingSeparable X) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable (ensEmbed : X → DiffCompletion X) μ :=
  .of_bound h.stronglyMeasurable_ensEmbed.aestronglyMeasurable 1
    (ae_of_all _ norm_ensEmbed_le_one)

/-! ### Partitions and approximations -/

variable (X) in
/-- A countable measurable partition of `X`, indexed by `ℕ`. Cells may be empty, so finite
partitions are included. -/
structure MeasurablePartition where
  /-- The cells. -/
  cell : ℕ → Set X
  measurableSet_cell : ∀ i, MeasurableSet (cell i)
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  iUnion_cell : ⋃ i, cell i = univ

/-- `a` chooses a representative in every cell of positive probability. -/
def IsRepresentative (μ : Measure X) (P : MeasurablePartition X) (a : ℕ → X) : Prop :=
  ∀ i, μ (P.cell i) ≠ 0 → a i ∈ P.cell i

/-- The cells of positive probability have `D`-diameter at most `δ`: the mesh `δ_D` is at
most `δ`. -/
def IsMeshLE (μ : Measure X) (P : MeasurablePartition X) (δ : ℝ) : Prop :=
  ∀ i, μ (P.cell i) ≠ 0 → ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, mixingDistance x y ≤ δ

/-- The approximation `Σᵢ μ(Aᵢ) aᵢ` of `μ` over the partition with representatives `aᵢ`, as a
point of the completion `Ê`. -/
def approx (μ : Measure X) (P : MeasurablePartition X) (a : ℕ → X) : MixingCompletion X :=
  hatSum (fun i ↦ μ.real (P.cell i)) fun i ↦ toCompletion (a i)

omit [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] in
lemma MeasurablePartition.hasSum_measureReal (P : MeasurablePartition X) (μ : Measure X)
    [IsProbabilityMeasure μ] : HasSum (fun i ↦ μ.real (P.cell i)) 1 := by
  have := hasSum_integral_iUnion (f := fun _ ↦ (1 : ℝ)) (μ := μ) P.measurableSet_cell
    P.pairwise_disjoint (integrableOn_const (by simp))
  simpa [P.iUnion_cell] using this

omit [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] in
/-- `∫ f dμ = Σᵢ ∫_{Aᵢ} f dμ`. -/
lemma MeasurablePartition.hasSum_setIntegral (P : MeasurablePartition X) {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) :
    HasSum (fun i ↦ ∫ x in P.cell i, f x ∂μ) (∫ x, f x ∂μ) := by
  have := hasSum_integral_iUnion P.measurableSet_cell P.pairwise_disjoint (hf.integrableOn)
  rwa [P.iUnion_cell, Measure.restrict_univ] at this

lemma hatEmbed_approx (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasurablePartition X)
    (a : ℕ → X) : hatEmbed (approx μ P a) = ∑' i, μ.real (P.cell i) • ensEmbed (a i) :=
  hatEmbed_hatSum (fun _ ↦ measureReal_nonneg) (P.hasSum_measureReal μ) _

/-- Lemma 1 of the note: under (C'), every countable measurable partition has a refinement whose
cells have `D`-diameter less than `δ`. -/
theorem MixingSeparable.exists_refinement (h : MixingSeparable X) {δ : ℝ} (hδ : 0 < δ)
    (P₀ : MeasurablePartition X) : ∃ P : MeasurablePartition X,
      (∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, mixingDistance x y < δ) ∧
        ∀ i, ∃ j, P.cell i ⊆ P₀.cell j := by
  have := h.separableSpace
  have : Nonempty (MixingMetric X) := ⟨toMixingMetric (Classical.arbitrary X)⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (MixingMetric X)
  set B : ℕ → Set X := fun j ↦ {x | mixingDistance x (toMixingMetric.symm (q j)) < δ / 2}
  have hB : ∀ j, MeasurableSet (B j) := fun j ↦ h.measurableSet_ball _ _
  have hcov : ∀ x, ∃ j, x ∈ B j := fun x ↦ by
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hq (toMixingMetric x) (δ / 2) (by positivity)
    exact ⟨j, hj⟩
  set C := disjointed B
  refine ⟨⟨fun n ↦ C (Nat.unpair n).1 ∩ P₀.cell (Nat.unpair n).2,
    fun n ↦ (MeasurableSet.disjointed hB _).inter (P₀.measurableSet_cell _), ?_, ?_⟩, ?_, ?_⟩
  · intro n m hnm
    have hne : Nat.unpair n ≠ Nat.unpair m := fun he ↦ hnm (by
      rw [← Nat.pair_unpair n, ← Nat.pair_unpair m, he])
    by_cases h1 : (Nat.unpair n).1 = (Nat.unpair m).1
    · have h2 : (Nat.unpair n).2 ≠ (Nat.unpair m).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (P₀.pairwise_disjoint h2).mono inter_subset_right inter_subset_right
    · exact (disjoint_disjointed B h1).mono inter_subset_left inter_subset_left
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_disjointed (f := B)).symm ▸
      mem_iUnion.2 (hcov x) : x ∈ ⋃ j, C j)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (P₀.iUnion_cell ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Nat.pair j k, by simpa [Nat.unpair_pair, hk] using hj⟩
  · intro n x hx y hy
    have hx' := disjointed_subset B _ hx.1
    have hy' := disjointed_subset B _ hy.1
    simp only [B, mem_ofPred_eq] at hx' hy'
    calc mixingDistance x y
        ≤ mixingDistance x (toMixingMetric.symm (q (Nat.unpair n).1)) +
          mixingDistance (toMixingMetric.symm (q (Nat.unpair n).1)) y :=
          mixingDistance_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hx' (by rwa [mixingDistance_comm])
      _ = δ := add_halves δ
  · exact fun n ↦ ⟨_, inter_subset_right⟩

/-! ### The convex integral -/

/-- Definition 4 of the note: the convex integral `∫ e dμ` of a probability measure on `X`, a
point of the completion `Ê`. It is defined as the Bochner integral of the embedding into the
Banach space `V̂`; Theorem 5(b) shows that it is the limit of the approximations. -/
def convexIntegral (μ : Measure X) : MixingCompletion X := ofEmbed (∫ x, ensEmbed x ∂μ)

theorem MixingSeparable.hatEmbed_convexIntegral (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] : hatEmbed (convexIntegral μ) = ∫ x, ensEmbed x ∂μ :=
  hatEmbed_ofEmbed (convex_range_hatEmbed.integral_mem isClosed_range_hatEmbed
    (ae_of_all _ fun _ ↦ ⟨_, rfl⟩) (h.integrable_ensEmbed μ))

/-- Theorem 5(b) of the note: an approximation of mesh at most `δ` is within `δ` of the
integral, for any representatives. -/
theorem MixingSeparable.dist_approx_convexIntegral_le (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] {P : MeasurablePartition X} {a : ℕ → X}
    (ha : IsRepresentative μ P a) {δ : ℝ} (hδ : IsMeshLE μ P δ) :
    dist (approx μ P a) (convexIntegral μ) ≤ δ := by
  have hG := h.integrable_ensEmbed μ
  rw [← dist_hatEmbed, hatEmbed_approx, h.hatEmbed_convexIntegral, dist_eq_norm]
  have hsum : HasSum (fun i ↦ μ.real (P.cell i) • ensEmbed (a i) - ∫ x in P.cell i, ensEmbed x ∂μ)
      (∑' i, μ.real (P.cell i) • ensEmbed (a i) - ∫ x, ensEmbed x ∂μ) :=
    (summable_smul_hatEmbed (fun _ ↦ measureReal_nonneg)
      (P.hasSum_measureReal μ).summable fun i ↦ toCompletion (a i)).hasSum.sub
      (P.hasSum_setIntegral hG)
  rw [← hsum.tsum_eq]
  have hδsum : HasSum (fun i ↦ δ * μ.real (P.cell i)) δ := by
    simpa using (P.hasSum_measureReal μ).mul_left δ
  refine tsum_of_norm_bounded hδsum fun i ↦ ?_
  by_cases hi : μ (P.cell i) = 0
  · simp [Measure.real, hi, setIntegral_measure_zero _ hi]
  rw [show μ.real (P.cell i) • ensEmbed (a i) = ∫ x in P.cell i, ensEmbed (a i) ∂μ by
      rw [setIntegral_const], ← integral_sub (integrableOn_const (by simp)) hG.integrableOn]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ ?_
  rw [← dist_eq_norm, dist_ensEmbed]
  exact hδ i hi _ (ha i hi) _ hx

/-- Theorem 5(a) of the note: approximations of mesh `δ` and `δ'` are within `δ + δ'`. -/
theorem MixingSeparable.dist_approx_approx_le (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] {P P' : MeasurablePartition X} {a a' : ℕ → X}
    (ha : IsRepresentative μ P a) (ha' : IsRepresentative μ P' a') {δ δ' : ℝ}
    (hδ : IsMeshLE μ P δ) (hδ' : IsMeshLE μ P' δ') :
    dist (approx μ P a) (approx μ P' a') ≤ δ + δ' :=
  (dist_triangle_right _ _ _).trans
    (add_le_add (h.dist_approx_convexIntegral_le μ ha hδ)
      (h.dist_approx_convexIntegral_le μ ha' hδ'))

/-- Theorem 5(b) of the note: along any sequence of partitions whose mesh tends to zero, and for
any representatives, the approximations converge to the integral. -/
theorem MixingSeparable.tendsto_approx (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] {P : ℕ → MeasurablePartition X} {a : ℕ → ℕ → X}
    (ha : ∀ n, IsRepresentative μ (P n) (a n)) {δ : ℕ → ℝ} (hδ : ∀ n, IsMeshLE μ (P n) (δ n))
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ approx μ (P n) (a n)) atTop (𝓝 (convexIntegral μ)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ h.dist_approx_convexIntegral_le μ (ha n) (hδ n)) hδ0)

/-- Theorem 5(c) of the note, under (C): if approximations of vanishing mesh exist in `X` and
converge for the topology, the limit is the integral. -/
theorem MixingSeparable.toCompletion_eq_convexIntegral (h : MixingSeparable X)
    (hD : Continuous (toMixingMetric : X → MixingMetric X)) (μ : Measure X)
    [IsProbabilityMeasure μ] {P : ℕ → MeasurablePartition X} {a : ℕ → ℕ → X}
    (ha : ∀ n, IsRepresentative μ (P n) (a n)) {δ : ℕ → ℝ} (hδ : ∀ n, IsMeshLE μ (P n) (δ n))
    (hδ0 : Tendsto δ atTop (𝓝 0)) {x : ℕ → X} (hx : ∀ n, toCompletion (x n) = approx μ (P n) (a n))
    {m : X} (hm : Tendsto x atTop (𝓝 m)) : toCompletion m = convexIntegral μ := by
  refine tendsto_nhds_unique ?_ (h.tendsto_approx μ ha hδ hδ0)
  have := (((Completion.continuous_coe _).comp hD).tendsto m).comp hm
  exact this.congr fun n ↦ hx n

/-- Theorem 5(c) of the note, without (C): if the integral is an ensemble `y` and approximations of
vanishing mesh exist in `X` and converge for the topology to `m`, then `m = y`. The limits for
the topology and for `D` agree (Proposition 1 of `ES4-op1`). -/
theorem MixingSeparable.eq_of_convexIntegral_eq (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] {P : ℕ → MeasurablePartition X} {a : ℕ → ℕ → X}
    (ha : ∀ n, IsRepresentative μ (P n) (a n)) {δ : ℕ → ℝ} (hδ : ∀ n, IsMeshLE μ (P n) (δ n))
    (hδ0 : Tendsto δ atTop (𝓝 0)) {x : ℕ → X} (hx : ∀ n, toCompletion (x n) = approx μ (P n) (a n))
    {y : X} (hy : convexIntegral μ = toCompletion y) {m : X} (hm : Tendsto x atTop (𝓝 m)) :
    m = y := by
  refine eq_of_tendsto_of_tendsto_mixingDistance' hm (squeeze_zero
    (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ ?_) hδ0)
  rw [← dist_toCompletion, hx, ← hy]
  exact h.dist_approx_convexIntegral_le μ (ha n) (hδ n)

/-! ### Theorem 5(d): point masses, discrete measures, mixtures, regrouping -/

/-- `∫ e dδₓ = x`. -/
theorem MixingSeparable.convexIntegral_dirac (h : MixingSeparable X) (x : X) :
    convexIntegral (Measure.dirac x) = toCompletion x :=
  hatEmbed_injective (by
    rw [h.hatEmbed_convexIntegral, integral_dirac' _ _ h.stronglyMeasurable_ensEmbed]
    rfl)

/-- The discrete measure `Σᵢ wᵢ δ_{eᵢ}`. -/
def discreteMeasure (w : ℕ → ℝ) (e : ℕ → X) : Measure X :=
  Measure.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (e i)

omit [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] in
lemma isProbabilityMeasure_discreteMeasure {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (e : ℕ → X) : IsProbabilityMeasure (discreteMeasure w e) := by
  refine ⟨?_⟩
  rw [discreteMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw₀ hw.summable, hw.tsum_eq, ENNReal.ofReal_one]

/-- The integral of a discrete measure is the countable mixture. -/
theorem MixingSeparable.convexIntegral_discreteMeasure (h : MixingSeparable X) {w : ℕ → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1) (e : ℕ → X) :
    convexIntegral (discreteMeasure w e) = hatSum w fun i ↦ toCompletion (e i) := by
  have := isProbabilityMeasure_discreteMeasure hw₀ hw e
  have hi := h.integrable_ensEmbed (discreteMeasure w e)
  refine hatEmbed_injective ?_
  rw [h.hatEmbed_convexIntegral, hatEmbed_hatSum hw₀ hw, discreteMeasure] at *
  rw [integral_sum_measure hi]
  refine tsum_congr fun i ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ h.stronglyMeasurable_ensEmbed,
    ENNReal.toReal_ofReal (hw₀ i)]
  rfl

/-- `∫ e d(λμ + λ̄ν) = λ ∫ e dμ + λ̄ ∫ e dν`. -/
theorem MixingSeparable.convexIntegral_mix (h : MixingSeparable X) (t : I) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    convexIntegral (ENNReal.ofReal t • μ + ENNReal.ofReal (σ t) • ν) =
      hatMix t (convexIntegral μ) (convexIntegral ν) := by
  have : IsProbabilityMeasure (ENNReal.ofReal t • μ + ENNReal.ofReal (σ t) • ν) := ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (σ t).2.1, coe_add_coe_symm, ENNReal.ofReal_one]⟩
  refine hatEmbed_injective ?_
  have hG := h.integrable_ensEmbed
  rw [h.hatEmbed_convexIntegral, hatEmbed_hatMix, h.hatEmbed_convexIntegral,
    h.hatEmbed_convexIntegral, integral_add_measure ((hG μ).smul_measure ENNReal.ofReal_ne_top)
      ((hG ν).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (σ t).2.1]

/-- Regrouping: for a countable measurable partition `{Bₖ}`,
`∫ e dμ = Σₖ μ(Bₖ) ∫ e dμ_{Bₖ}` with the conditional measures `μ_{Bₖ}`. -/
theorem MixingSeparable.convexIntegral_eq_hatSum_cond (h : MixingSeparable X) (μ : Measure X)
    [IsProbabilityMeasure μ] (P : MeasurablePartition X) :
    convexIntegral μ =
      hatSum (fun k ↦ μ.real (P.cell k))
        fun k ↦ convexIntegral (ProbabilityTheory.cond μ (P.cell k)) := by
  refine hatEmbed_injective ?_
  have hG := h.integrable_ensEmbed μ
  rw [hatEmbed_hatSum (fun _ ↦ measureReal_nonneg) (P.hasSum_measureReal μ),
    h.hatEmbed_convexIntegral, ← (P.hasSum_setIntegral hG).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : μ (P.cell k) = 0
  · simp [Measure.real, hk, setIntegral_measure_zero _ hk]
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hk
  rw [h.hatEmbed_convexIntegral, ProbabilityTheory.cond, integral_smul_measure, smul_smul,
    ENNReal.toReal_inv, Measure.real, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2
      ⟨hk, measure_ne_top _ _⟩), one_smul]

/-! ### Theorem 5(e): bounded statistical quantities -/

/-- The continuous extension of a quantity `F` on `X` to the completion. -/
def extendQuantity (F : X → ℝ) : MixingCompletion X → ℝ :=
  Completion.extension (F ∘ (toMixingMetric : X ≃ MixingMetric X).symm)

omit [MeasurableSpace X] in
lemma extendQuantity_toCompletion {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) (a : X) :
    extendQuantity F (toCompletion a) = F a := by
  have hL : LipschitzWith (hi - lo).toNNReal (F ∘ (toMixingMetric : X ≃ MixingMetric X).symm) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal _ (by linarith [hlo a, hhi a]), Real.dist_eq]
      exact abs_sub_le_mul_mixingDistance hF hlo hhi _ _
  exact Completion.extension_coe hL.uniformContinuous _

/-- Theorem 5(e) of the note: every bounded statistical quantity takes the `μ`-average of its
values at the integral, `F(∫ e dμ) = ∫ F dμ`. -/
theorem MixingSeparable.extendQuantity_convexIntegral (h : MixingSeparable X) {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) (μ : Measure X) [IsProbabilityMeasure μ] :
    extendQuantity F (convexIntegral μ) = ∫ x, F x ∂μ := by
  obtain ⟨f, -, hf⟩ := Differences.exists_continuousLinearMap hF hlo hhi
  set g := f.extend (Completion.toComplL : Differences X →L[ℝ] DiffCompletion X)
  have hg : ∀ v : Differences X, g v = f v := fun v ↦
    f.extend_eq (e := Completion.toComplL) Completion.denseRange_coe
      (Completion.isUniformInducing_coe _) v
  set x₀ := Classical.arbitrary X
  have key : ∀ u, extendQuantity F u = g (hatEmbed u) + F x₀ := fun u ↦ by
    refine Completion.induction_on u (isClosed_eq Completion.continuous_extension
      ((g.continuous.comp continuous_hatEmbed).add continuous_const)) fun a ↦ ?_
    change extendQuantity F (toCompletion (toMixingMetric.symm a)) =
      g (hatEmbed (toCompletion (toMixingMetric.symm a))) + F x₀
    rw [extendQuantity_toCompletion hF hlo hhi, hatEmbed_toCompletion, hg, embed, hf]
    ring
  have hG := h.integrable_ensEmbed μ
  have hFx : ∀ x, F x = g (ensEmbed x) + F x₀ := fun x ↦ by
    rw [← extendQuantity_toCompletion hF hlo hhi, key]
    rfl
  rw [key, h.hatEmbed_convexIntegral, ← g.integral_comp_comm hG,
    integral_congr_ae (ae_of_all _ hFx), integral_add (g.integrable_comp hG) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-! ### Theorem 5(f): the pairing bound for measures -/

/-- Theorem 5(f) of the note: for every coupling `π` of `μ` and `ν`,
`D(∫ e dμ, ∫ e dν) ≤ ∫ D dπ`. Hence `D(∫ e dμ, ∫ e dν) ≤ W_D(μ, ν)`. -/
theorem MixingSeparable.dist_convexIntegral_le (h : MixingSeparable X) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (π : Measure (X × X))
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = ν) :
    dist (convexIntegral μ) (convexIntegral ν) ≤ ∫ z, mixingDistance z.1 z.2 ∂π := by
  have hG := h.stronglyMeasurable_ensEmbed
  have i₁ : Integrable (fun z : X × X ↦ ensEmbed z.1) π :=
    (h₁ ▸ h.integrable_ensEmbed μ).comp_measurable measurable_fst
  have i₂ : Integrable (fun z : X × X ↦ ensEmbed z.2) π :=
    (h₂ ▸ h.integrable_ensEmbed ν).comp_measurable measurable_snd
  have I₁ : ∫ x, ensEmbed x ∂μ = ∫ z, ensEmbed z.1 ∂π := by
    rw [← h₁, integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable]
  have I₂ : ∫ x, ensEmbed x ∂ν = ∫ z, ensEmbed z.2 ∂π := by
    rw [← h₂, integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
  rw [← dist_hatEmbed, h.hatEmbed_convexIntegral, h.hatEmbed_convexIntegral, I₁, I₂,
    dist_eq_norm, ← integral_sub i₁ i₂]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun z ↦ ?_)))
  change ‖ensEmbed z.1 - ensEmbed z.2‖ = mixingDistance z.1 z.2
  rw [← dist_eq_norm, dist_ensEmbed]

/-- Theorem 5(d) of the note: the infinite mixture `Σᵢ pᵢ eᵢ` of `ES4` is the integral of the
discrete measure `Σᵢ pᵢ δ_{eᵢ}`. -/
theorem MixingSeparable.convexIntegral_discreteMeasure_eq_hatMixture (h : MixingSeparable X)
    (p : Weights) (e : ℕ → X) : convexIntegral (discreteMeasure p e) = p.hatMixture e := by
  rw [h.convexIntegral_discreteMeasure (fun i ↦ (p.pos i).le) p.hasSum,
    Weights.hatMixture_eq_hatSum]

/-- In a mixture complete ensemble space with entropy bounded below, an infinite mixture that
converges for the topology is the integral of the discrete measure. -/
theorem MixingSeparable.convexIntegral_discreteMeasure_eq (h : MixingSeparable X)
    (hX : MixtureComplete X) {s₀ : ℝ} (hs₀ : ∀ x : X, s₀ ≤ entropy x) (p : Weights)
    {e : ℕ → X} {m : X} (hm : p.HasMixture e m) :
    convexIntegral (discreteMeasure p e) = toCompletion m := by
  rw [h.convexIntegral_discreteMeasure_eq_hatMixture, p.toCompletion_eq_hatMixture hX hs₀ hm]

end EnsembleSpace
