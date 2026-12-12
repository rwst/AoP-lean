/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.HilbertBall.Basic
public import EnsembleSpace.MixingDistanceContinuity
public import EnsembleSpace.Tests
import ForMathlib.Analysis.Convex.AffineOnBall
import ForMathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The mixing distance of the ball of `ℓ²`

Remark 8 of the note `book-problems/ES4/ES4-op1.tex`. Proposition 7 of the note says that if the
mixing distance `D` of an ensemble space is continuous, then (i) every bounded affine map is
continuous, and (ii) the space is separable for `D`. The ball of `ℓ²` with the topology of the
coordinates (`EnsembleSpace.HilbertBall.Basic`) shows that (i) and (ii) together do not give the
continuity of `D`, not even in a compact ensemble space:

* `D(a, b) = ‖a - b‖`, the distance of `ℓ²`. If `a + k c = b + k d` then `‖a - b‖ = k ‖d - c‖ ≤ k`,
  and for `k = ‖a - b‖ > 0` the points `c = (b - a) / (2 k)` and `d = (a - b) / (2 k)` of the ball
  hide the difference. So (ii) holds, because `ℓ²` is separable.
* A bounded affine map is `x ↦ ⟪y, x⟫ + c` with `y ∈ ℓ²`: it extends to a bounded linear functional
  on `ℓ²`, which has this form by Riesz's theorem. It is continuous for the topology of the
  coordinates, because it is the uniform limit on the ball of its finite partial sums. So (i) holds.
* For the unit sequences `eₙ`, `½ eₙ → 0` in the topology of the coordinates, and
  `D(½ eₙ, 0) = ½`. The tests `Fₙ(x) = xₙ + ½` are continuous one by one, not uniformly:
  `Fₙ(½ eₙ) - Fₙ(0) = ½` for all `n`.

The points `½ eₙ` are also separate: points of norm `½` are extreme in the ball, so two different
ones have no common component. They are not orthogonal, so the space is not reducible.

## Main definitions

* `EnsembleSpace.HilbertBall.halfUnit`: the point `½ eₙ`.
* `EnsembleSpace.HilbertBall.coordTest`: the test `Fₙ(x) = xₙ + ½`.

## Main results

* `EnsembleSpace.HilbertBall.mixingDistance_eq_norm`: `D(a, b) = ‖a - b‖`;
* `EnsembleSpace.HilbertBall.exists_eq_inner`: the bounded affine maps;
* `EnsembleSpace.HilbertBall.continuous_of_bounded_affine`: they are continuous;
* `EnsembleSpace.HilbertBall.instSeparableSpaceMixingMetric`: the space is separable for `D`;
* `EnsembleSpace.HilbertBall.not_continuous_toMixingMetric`,
  `EnsembleSpace.HilbertBall.not_continuous_mixingDistance`: `D` is not continuous;
* `EnsembleSpace.HilbertBall.exists_not_continuous_toMixingMetric`: Remark 8 in one statement.
-/

@[expose] public noncomputable section

open Convexity Filter Metric Real Set Topology unitInterval
open scoped RealInnerProductSpace

namespace EnsembleSpace.HilbertBall

open MixingMetric

/-! ### The mixing distance -/

/-- Diluting in terms of sequences. -/
lemma toSeq_dilute {k : ℝ} (hk : 0 ≤ k) (a c : Ball) :
    (dilute k a c).toSeq = (1 + k)⁻¹ • (a.toSeq + k • c.toSeq) := by
  have h1k : (1 + k) ≠ 0 := by positivity
  rw [dilute, toSeq_mix, coe_symm_eq, coe_toI_inv hk, smul_add, smul_smul]
  congr 2
  field_simp
  ring

lemma norm_sub_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : Ball} (h : Hides k a b) :
    ‖a.toSeq - b.toSeq‖ ≤ k := by
  obtain ⟨c, d, h⟩ := h
  have h' := congrArg Ball.toSeq h
  rw [toSeq_dilute hk, toSeq_dilute hk] at h'
  have h'' := smul_right_injective Seq (inv_ne_zero (by positivity : (1 + k) ≠ 0)) h'
  have : a.toSeq - b.toSeq = k • (d.toSeq - c.toSeq) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, h'', add_comm]
  rw [this, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_of_le_one_right hk (d.norm_sub_le c)

/-- The distance `k = ‖a - b‖` hides the difference, by `a + k (b - a) / (2 k) = (a + b) / 2`. -/
lemma hides_norm (a b : Ball) : Hides ‖a.toSeq - b.toSeq‖ a b := by
  rcases (norm_nonneg (a.toSeq - b.toSeq)).eq_or_lt with hk | hk
  · rw [← hk, Ball.toSeq_injective (sub_eq_zero.1 (norm_eq_zero.1 hk.symm))]
    exact hides_zero_self b
  set k := ‖a.toSeq - b.toSeq‖ with hk_def
  have hn (v : Seq) (hv : ‖v‖ = k) : ‖(2 * k)⁻¹ • v‖ ≤ 2⁻¹ := by
    rw [norm_smul, hv, norm_inv, Real.norm_of_nonneg (by positivity), mul_inv,
      inv_mul_cancel_right₀ hk.ne']
  refine ⟨.ofSeq ((2 * k)⁻¹ • (b.toSeq - a.toSeq)) (hn _ (norm_sub_rev _ _)),
    .ofSeq ((2 * k)⁻¹ • (a.toSeq - b.toSeq)) (hn _ rfl), Ball.toSeq_injective ?_⟩
  have h2 : k * (2 * k)⁻¹ = 2⁻¹ := by field_simp
  rw [toSeq_dilute hk.le, toSeq_dilute hk.le, Ball.toSeq_ofSeq, Ball.toSeq_ofSeq, smul_smul,
    smul_smul, h2]
  congr 1
  module

/-- The mixing distance of the ball is the distance of `ℓ²`. -/
theorem mixingDistance_eq_norm (a b : Ball) : mixingDistance a b = ‖a.toSeq - b.toSeq‖ :=
  le_antisymm (mixingDistance_le_of_hides (norm_nonneg _) (hides_norm a b))
    (le_csInf (nonempty_hides a b) fun _ hk ↦ norm_sub_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained. -/
lemma hides_mixingDistance (a b : Ball) : Hides (mixingDistance a b) a b := by
  rw [mixingDistance_eq_norm]
  exact hides_norm a b

/-- With the mixing distance the ball is isometric to the ball of `ℓ²`. -/
lemma isometry_toSeq : Isometry fun a : MixingMetric Ball ↦ (toMixingMetric.symm a).toSeq :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← mixingDistance_eq_norm]
    rfl

/-- The ball is separable for the mixing distance. -/
instance instSeparableSpaceMixingMetric :
    TopologicalSpace.SeparableSpace (MixingMetric Ball) := by
  have := UniformSpace.secondCountable_of_separable Seq
  have := isometry_toSeq.isEmbedding.secondCountableTopology
  infer_instance

/-! ### Bounded affine maps -/

/-- The inner product with a fixed `y ∈ ℓ²` is continuous for the topology of the coordinates: on
the ball it is the uniform limit of its finite partial sums. -/
lemma continuous_inner (y : Seq) : Continuous fun x : Ball ↦ ⟪y, x.toSeq⟫ := by
  classical
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.1
    (lp.hasSum_single (p := 2) (by norm_num) y)) ε hε).exists
  refine ⟨fun x ↦ ⟪∑ i ∈ s, lp.single 2 i (y i), x.toSeq⟫, ?_, fun x ↦ hu ?_⟩
  · simp only [sum_inner, lp.inner_single_left]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner (continuous_apply i)
  · rw [dist_comm, dist_eq_norm] at hs
    rw [Real.dist_eq, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt hs)
    linarith [x.norm_le]

/-- A bounded affine map on the ball is `x ↦ ⟪y, x⟫ + c` with `y ∈ ℓ²` (Riesz). -/
theorem exists_eq_inner {F : Ball → ℝ}
    (hF : ∀ (p : I) (a b : Ball), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) :
    ∃ y : Seq, ∀ x : Ball, F x = ⟪y, x.toSeq⟫ + F 0 := by
  classical
  have hhalf {v : Seq} (hv : ‖v‖ ≤ 1) : ‖(2⁻¹ : ℝ) • v‖ ≤ 2⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  -- `f v = F (v / 2)` on the unit ball
  let f (v : Seq) : ℝ := if hv : ‖v‖ ≤ 1 then F (.ofSeq ((2⁻¹ : ℝ) • v) (hhalf hv)) else 0
  have hf {v : Seq} (hv : ‖v‖ ≤ 1) : f v = F (.ofSeq ((2⁻¹ : ℝ) • v) (hhalf hv)) :=
    dite_eq_left hv
  obtain ⟨L, hL⟩ := exists_linearMap_eq_of_chord (f := f) fun x y hx hy t ht₀ ht₁ ↦ by
    have hm : ‖t • x + (1 - t) • y‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (convex_closedBall (0 : Seq) 1
        (mem_closedBall_zero_iff.2 hx.le) (mem_closedBall_zero_iff.2 hy.le) ht₀
        (sub_nonneg.2 ht₁) (add_sub_cancel t 1))
    have h := hF ⟨t, ht₀, ht₁⟩ (.ofSeq ((2⁻¹ : ℝ) • x) (hhalf hx.le))
      (.ofSeq ((2⁻¹ : ℝ) • y) (hhalf hy.le))
    rw [coe_symm_eq] at h
    rw [hf hm, hf hx.le, hf hy.le, ← h]
    refine congrArg F (Ball.toSeq_injective ?_)
    rw [toSeq_mix, Ball.toSeq_ofSeq, Ball.toSeq_ofSeq, Ball.toSeq_ofSeq, coe_symm_eq]
    module
  have hf0 : f 0 = F 0 := by
    rw [hf (by simp)]
    exact congrArg F (Ball.toSeq_injective (by simp))
  -- `L` is bounded on the unit ball, hence continuous
  have hLb (v : Seq) (hv : ‖v‖ ≤ 1) : ‖L v‖ ≤ hi - lo := by
    have h := hL v hv
    rw [hf hv, hf0] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hlo 0, hhi 0, hlo (.ofSeq ((2⁻¹ : ℝ) • v) (hhalf hv)),
      hhi (.ofSeq ((2⁻¹ : ℝ) • v) (hhalf hv))]
  have hLc (v : Seq) : ‖L v‖ ≤ (hi - lo) / 1 * ‖v‖ :=
    LinearMap.bound_of_ball_bound' one_pos (hi - lo) L
      (fun z hz ↦ hLb z (mem_closedBall_zero_iff.1 hz)) v
  let L' : StrongDual ℝ Seq := L.mkContinuous _ hLc
  refine ⟨(2 : ℝ) • (InnerProductSpace.toDual ℝ Seq).symm L', fun x ↦ ?_⟩
  have hx : ‖(2 : ℝ) • x.toSeq‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [x.norm_le]
  have h := hL _ hx
  rw [hf hx, hf0] at h
  have hx' : Ball.ofSeq ((2⁻¹ : ℝ) • (2 : ℝ) • x.toSeq) (hhalf hx) = x :=
    Ball.toSeq_injective (by rw [Ball.toSeq_ofSeq, inv_smul_smul₀ two_ne_zero])
  rw [hx', map_smul] at h
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, h, add_comm]
  rfl

/-- Property (i) of Proposition 7 of `ES4-op1` holds for the ball: every bounded affine map is
continuous for the topology of the coordinates. -/
theorem continuous_of_bounded_affine {F : Ball → ℝ}
    (hF : ∀ (p : I) (a b : Ball), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) : Continuous F := by
  obtain ⟨y, hy⟩ := exists_eq_inner hF hlo hhi
  rw [funext hy]
  exact (continuous_inner y).add continuous_const

/-! ### The mixing distance is not continuous -/

/-- The point `½ eₙ` of the ball, where `eₙ` is the `n`-th unit sequence. -/
def halfUnit (n : ℕ) : Ball := .ofSeq (lp.single 2 n (2⁻¹ : ℝ)) (by simp [lp.norm_single])

lemma halfUnit_apply (n i : ℕ) : halfUnit n i = if i = n then 2⁻¹ else 0 := by
  rw [← Ball.toSeq_apply, halfUnit, Ball.toSeq_ofSeq, lp.single_apply]
  exact Pi.single_apply _ _ _

@[simp] lemma norm_halfUnit (n : ℕ) : ‖(halfUnit n).toSeq‖ = 2⁻¹ := by
  simp [halfUnit, lp.norm_single]

/-- `½ eₙ → 0` in the topology of the coordinates. -/
lemma tendsto_halfUnit : Tendsto halfUnit atTop (𝓝 0) := by
  refine tendsto_iff.2 fun i ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [halfUnit_apply, ite_eq_right hn.ne, Ball.zero_apply]

/-- `D(½ eₙ, 0) = ½` for every `n`. -/
@[simp] lemma mixingDistance_halfUnit_zero (n : ℕ) : mixingDistance (halfUnit n) 0 = 2⁻¹ := by
  rw [mixingDistance_eq_norm, Ball.toSeq_zero, sub_zero, norm_halfUnit]

/-- The topology of the mixing distance is not coarser than the topology of the ensemble space. -/
theorem not_continuous_toMixingMetric :
    ¬ Continuous (toMixingMetric : Ball → MixingMetric Ball) := fun h ↦ by
  have := tendsto_iff_dist_tendsto_zero.1 ((h.tendsto 0).comp tendsto_halfUnit)
  simp only [Function.comp_apply, dist_toMixingMetric, mixingDistance_halfUnit_zero] at this
  exact (by norm_num : (2⁻¹ : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds this)

/-- The mixing distance of the ball is not continuous. Since the ball is compact, it is lower
semicontinuous (`EnsembleSpace.lowerSemicontinuous_mixingDistance`). -/
theorem not_continuous_mixingDistance :
    ¬ Continuous fun q : Ball × Ball ↦ mixingDistance q.1 q.2 :=
  fun h ↦ not_continuous_toMixingMetric (continuous_mixingDistance_iff.1 h)

/-- **Remark 8** of `ES4-op1`: the two consequences (i), (ii) of the continuity of the mixing
distance in Proposition 7 do not imply it. There is a compact ensemble space in which every bounded
affine map is continuous and which is separable for the mixing distance, but whose mixing distance
is not continuous. -/
theorem exists_not_continuous_toMixingMetric :
    ∃ (X : Type) (_ : ConvexSpace ℝ X) (_ : TopologicalSpace X) (_ : EnsembleSpace X),
      CompactSpace X ∧
      (∀ F : X → ℝ, (∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) →
        (∃ lo hi : ℝ, ∀ x, F x ∈ Icc lo hi) → Continuous F) ∧
      TopologicalSpace.SeparableSpace (MixingMetric X) ∧
      ¬ Continuous (toMixingMetric : X → MixingMetric X) :=
  ⟨Ball, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ hF ⟨_, _, h⟩ ↦ continuous_of_bounded_affine hF (fun x ↦ (h x).1) fun x ↦ (h x).2,
    inferInstance, not_continuous_toMixingMetric⟩

/-! ### The tests `Fₙ(x) = xₙ + ½` -/

/-- The test `Fₙ(x) = xₙ + ½`. -/
def coordTest (n : ℕ) (x : Ball) : ℝ := x n + 2⁻¹

lemma isTest_coordTest (n : ℕ) : IsTest (coordTest n) := by
  refine ⟨fun p a b ↦ ?_, fun x ↦ ?_⟩
  · simp only [coordTest, mix_apply, coe_symm_eq]
    ring
  · have h := abs_le.1 ((lp.norm_apply_le_norm two_ne_zero x.toSeq n).trans x.norm_le)
    rw [Ball.toSeq_apply] at h
    constructor <;> rw [coordTest] <;> linarith [h.1, h.2]

lemma continuous_coordTest (n : ℕ) : Continuous (coordTest n) :=
  (continuous_apply n).add continuous_const

/-- The tests `Fₙ` are not uniformly continuous at `0`: `Fₙ` separates `½ eₙ` from `0` by `½`,
which is their mixing distance. -/
lemma coordTest_halfUnit_sub (n : ℕ) : coordTest n (halfUnit n) - coordTest n 0 = 2⁻¹ := by
  simp [coordTest, halfUnit_apply]

/-! ### Separate ensembles that are not orthogonal -/

/-- A point of norm `½` is extreme: its only component is itself. -/
lemma eq_of_mix_eq_of_norm_eq {μ : I} (hμ : 0 < (μ : ℝ)) {a c a' : Ball} (h : a = mix μ c a')
    (ha : ‖a.toSeq‖ = 2⁻¹) : c = a := by
  rcases μ.2.2.eq_or_lt with hμ₁ | hμ₁
  · obtain rfl : μ = 1 := Subtype.ext hμ₁
    rw [h, mix_one]
  by_contra hne
  have hca : c.toSeq ≠ a'.toSeq := fun h' ↦ by
    rw [Ball.toSeq_injective h', mix_self] at h
    exact hne (by rw [Ball.toSeq_injective h', h])
  have := norm_combo_lt_of_ne c.norm_le a'.norm_le hca hμ
    (by rw [coe_symm_eq]; linarith : 0 < (σ μ : ℝ)) (coe_add_coe_symm μ)
  rw [← toSeq_mix, ← h, ha] at this
  exact lt_irrefl _ this

/-- Two different points of norm `½` are separate: they have no common component. -/
theorem not_hasCommonComponent {a b : Ball} (ha : ‖a.toSeq‖ = 2⁻¹) (hb : ‖b.toSeq‖ = 2⁻¹)
    (hab : a ≠ b) : ¬ HasCommonComponent a b := by
  rintro ⟨c, μ, ν, hμ, hν, a', b', h, h'⟩
  exact hab ((eq_of_mix_eq_of_norm_eq hμ h ha).symm.trans (eq_of_mix_eq_of_norm_eq hν h' hb))

/-- For `m ≠ n` the ensembles `½ eₘ` and `½ eₙ` are separate and not orthogonal, so the space is not
reducible. -/
theorem halfUnit_separate_not_orthogonal {m n : ℕ} (h : m ≠ n) :
    ¬ HasCommonComponent (halfUnit m) (halfUnit n) ∧ ¬ Orthogonal (halfUnit m) (halfUnit n) := by
  refine ⟨not_hasCommonComponent (norm_halfUnit m) (norm_halfUnit n) fun h' ↦ ?_,
    not_orthogonal _ _⟩
  have := DFunLike.congr_fun h' m
  simp [halfUnit_apply, h] at this

end EnsembleSpace.HilbertBall
