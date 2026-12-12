/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Cancellative
public import EnsembleSpace.MixingDistanceEntropy

import ForMathlib.Geometry.Convex.ConvexSpace.AffineMap

/-!
# The normed space of differences

Proposition 7 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`). The
space `V` of differences of the open problem `pm-es-affineLinearExtensions` consists of the
classes `[r (b - c)]`, `r ≥ 0`, of formal differences of ensembles. We realize it inside the
linear extension `LinearExtension ℝ X` of the convex space (`ForMathlib`, Stone's embedding):
`V` is the span of the differences `of a - of b`, and every element of it has the form
`r • (of b - of c)` with `r ≥ 0`. The *base norm* is

  `‖v‖ = inf {r ≥ 0 | v = r (b - c) for some b, c}`.

In a cancellative convex space, `a - b = k (d - c)` holds in `V` exactly when
`a ⊕ₖ c = b ⊕ₖ d`, so `‖a - b‖` is the mixing distance `D(a, b)`.

## Main definitions

* `EnsembleSpace.Differences X`: the space `V` of differences.
* `EnsembleSpace.diff a b`: the difference `a - b` as an element of `V`.
* `EnsembleSpace.Differences.embed x₀`: the embedding `a ↦ a - x₀` of the ensemble space into `V`.
* `EnsembleSpace.diffFunctional F hF`: a quantity that respects mixing, as a linear functional on
  `V`.

## Main results (Proposition 7 of the note)

* (a) `Differences.seminormedSpaceCore`: the base norm is a seminorm on `V`, in every convex space;
  `Differences.norm_diff`: `‖a - b‖ = D(a, b)` in every cancellative convex space.
* (b) `Differences.eq_zero_of_norm_eq_zero`: in an ensemble space it is a norm, and `V` is a real
  normed space (instances `Differences.instNormedAddCommGroup`, `Differences.instNormedSpace`).
  `Differences.isometry_embed`, `Differences.convex_range_embed`,
  `Differences.diam_range_embed_le`: the ensemble space, with the mixing distance, is isometric to
  a convex subset of `V` of diameter at most one. `Differences.isometry_embedProd`: it lies in the
  hyperplane `t = 1` of the normed space `V × ℝ`.
* (c) `Differences.exists_continuousLinearMap`: a quantity that respects mixing and takes values
  in `[lo, hi]` extends to a continuous linear functional on `V` of norm at most `hi - lo`.

## Implementation notes

The note's `W = V ⊕ ℝ` carries the norm `‖v‖ + |t|`; we use `V × ℝ` with Mathlib's norm
`max ‖v‖ |t|`, which is equivalent and agrees with it on the hyperplane differences `(v, 0)`.
Normed spaces are locally convex, so the local convexity of the note is automatic.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-! ### Mixtures in the linear extension -/

/-- The linear extension sends mixtures to weighted sums. -/
lemma of_mix (p : I) (a b : X) :
    LinearExtension.of ℝ (mix p a b) =
      (p : ℝ) • LinearExtension.of ℝ a + (σ p : ℝ) • LinearExtension.of ℝ b := by
  rw [mix, (LinearExtension.isAffineMap_of (R := ℝ) (X := X)).map_convexCombPair,
    convexCombPair_eq_sum]

/-- `(1 + k) (a ⊕ₖ c) = a + k c` in the linear extension. -/
lemma smul_of_dilute {k : ℝ} (hk : 0 ≤ k) (a c : X) :
    (1 + k) • LinearExtension.of ℝ (dilute k a c) =
      LinearExtension.of ℝ a + k • LinearExtension.of ℝ c := by
  have h1k : (1 + k) ≠ 0 := by positivity
  have h : (1 + k) * (1 - (1 + k)⁻¹) = k := by field_simp; ring
  rw [dilute, of_mix, coe_symm_eq, coe_toI_inv hk, smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ h1k, one_smul, h]

/-- A quantity that respects mixing respects all finite mixtures. -/
lemma map_sConvexComb_of_mix {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) (w : StdSimplex ℝ X) :
    F w.sConvexComb = w.weights.sum fun x r ↦ r • F x := by
  have hA : IsAffineMap ℝ F := IsAffineMap.of_convexCombPair fun s t hs ht hst x y ↦ by
    rw [mix_eq_convexCombPair, hF, convexCombPair_eq_sum, coe_symm_eq]
    simp only [smul_eq_mul]
    rw [show t = 1 - s by linarith]
  simpa [iConvexComb_eq_sum] using hA.map_iConvexComb w id

/-! ### The space of differences -/

variable (X) in
/-- The span of the differences `of a - of b` in the linear extension. -/
def diffSubmodule : Submodule ℝ (LinearExtension ℝ X) :=
  Submodule.span ℝ (range fun q : X × X ↦ LinearExtension.of ℝ q.1 - LinearExtension.of ℝ q.2)

variable (X) in
/-- The space `V` of differences of ensembles. -/
def Differences : Type _ := diffSubmodule X

namespace Differences

instance : AddCommGroup (Differences X) := inferInstanceAs (AddCommGroup (diffSubmodule X))

instance : Module ℝ (Differences X) := inferInstanceAs (Module ℝ (diffSubmodule X))

/-- The inclusion of `V` into the linear extension. -/
def val : Differences X →ₗ[ℝ] LinearExtension ℝ X := (diffSubmodule X).subtype

lemma val_injective : Function.Injective (val : Differences X → LinearExtension ℝ X) :=
  Subtype.val_injective

lemma val_mem (v : Differences X) : val v ∈ diffSubmodule X :=
  (show diffSubmodule X from v).2

end Differences

open Differences

/-- The difference `a - b` as an element of `V`. -/
def diff (a b : X) : Differences X :=
  (⟨LinearExtension.of ℝ a - LinearExtension.of ℝ b,
    Submodule.subset_span ⟨(a, b), rfl⟩⟩ : diffSubmodule X)

@[simp] lemma val_diff (a b : X) :
    val (diff a b) = LinearExtension.of ℝ a - LinearExtension.of ℝ b := rfl

@[simp] lemma diff_self (a : X) : diff a a = 0 :=
  val_injective (by simp)

lemma neg_diff (a b : X) : -diff a b = diff b a :=
  val_injective (by simp)

lemma diff_sub_diff (a b c : X) : diff a c - diff b c = diff a b :=
  val_injective (by simp)

lemma diff_mix_left (p : I) (a b c : X) :
    diff (mix p a b) c = (p : ℝ) • diff a c + (σ p : ℝ) • diff b c := by
  apply val_injective
  simp only [val_diff, map_add, map_smul, of_mix, coe_symm_eq]
  module

/-- Two weighted differences combine into one: `r (b - c) + s (b' - c') = (r + s) (m - m')` with
`m, m'` the mixtures in the proportion `r : s`. -/
lemma smul_sub_add_smul_sub {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s)
    (b c b' c' : X) :
    r • (LinearExtension.of ℝ b - LinearExtension.of ℝ c) +
        s • (LinearExtension.of ℝ b' - LinearExtension.of ℝ c') =
      (r + s) • (LinearExtension.of ℝ (mix (toI (r / (r + s))) b b') -
        LinearExtension.of ℝ (mix (toI (r / (r + s))) c c')) := by
  have h1 : r / (r + s) ≤ 1 := (div_le_one hrs).2 (by linarith)
  have e1 : (r + s) * (r / (r + s)) = r := by field_simp
  have e2 : (r + s) * (1 - r / (r + s)) = s := by field_simp; ring
  rw [of_mix, of_mix, coe_symm_eq, coe_toI (div_nonneg hr hrs.le) h1]
  simp only [smul_sub, smul_add, smul_smul, e1, e2]
  abel

lemma smul_diff_add_smul_diff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s)
    (b c b' c' : X) :
    r • diff b c + s • diff b' c' =
      (r + s) • diff (mix (toI (r / (r + s))) b b') (mix (toI (r / (r + s))) c c') := by
  apply val_injective
  simpa using smul_sub_add_smul_sub hr hs hrs b c b' c'

/-- A scalar multiple of a weighted difference is a weighted difference. -/
lemma exists_smul_smul_diff (t r : ℝ) (b c : X) :
    ∃ b' c' : X, t • r • diff b c = (|t| * r) • diff b' c' := by
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨b, c, by rw [abs_of_nonneg ht, smul_smul]⟩
  · refine ⟨c, b, ?_⟩
    rw [abs_of_neg ht, smul_smul, ← neg_diff, smul_neg, ← neg_smul]
    ring_nf

variable [Nonempty X]

/-- Every element of `V` is a difference with a non-negative weight. -/
lemma exists_eq_smul_diff (v : Differences X) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ b c : X, v = r • diff b c := by
  have key : ∀ u ∈ diffSubmodule X, ∃ r : ℝ, 0 ≤ r ∧ ∃ b c : X,
      u = r • (LinearExtension.of ℝ b - LinearExtension.of ℝ c) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact ⟨1, zero_le_one, a, b, (one_smul _ _).symm⟩
    | zero =>
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨0, le_rfl, x, x, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, b, c, rfl⟩ := hx
      obtain ⟨s, hs, b', c', rfl⟩ := hy
      rcases (add_nonneg hr hs).eq_or_lt with h | h
      · have hr0 : r = 0 := by linarith
        have hs0 : s = 0 := by linarith
        exact ⟨0, le_rfl, b, c, by simp [hr0, hs0]⟩
      · exact ⟨r + s, h.le, _, _, smul_sub_add_smul_sub hr hs h b c b' c'⟩
    | smul t x _ hx =>
      obtain ⟨r, hr, b, c, rfl⟩ := hx
      rcases le_or_gt 0 t with ht | ht
      · exact ⟨t * r, mul_nonneg ht hr, b, c, by rw [smul_smul]⟩
      · refine ⟨-t * r, mul_nonneg (by linarith) hr, c, b, ?_⟩
        rw [smul_smul]
        module
  obtain ⟨r, hr, b, c, h⟩ := key (val v) (val_mem v)
  exact ⟨r, hr, b, c, val_injective (by simpa using h)⟩

/-! ### The base norm -/

namespace Differences

/-- The base norm `‖v‖ = inf {r ≥ 0 | v = r (b - c)}`. -/
instance : Norm (Differences X) :=
  ⟨fun v ↦ sInf {r : ℝ | 0 ≤ r ∧ ∃ b c : X, v = r • diff b c}⟩

omit [Nonempty X] in
lemma norm_def (v : Differences X) :
    ‖v‖ = sInf {r : ℝ | 0 ≤ r ∧ ∃ b c : X, v = r • diff b c} := rfl

omit [Nonempty X] in
lemma norm_nonneg' (v : Differences X) : 0 ≤ ‖v‖ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

omit [Nonempty X] in
lemma norm_le {v : Differences X} {r : ℝ} (hr : 0 ≤ r) {b c : X} (h : v = r • diff b c) :
    ‖v‖ ≤ r :=
  csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨hr, b, c, h⟩

lemma le_norm {v : Differences X} {t : ℝ}
    (H : ∀ r : ℝ, 0 ≤ r → ∀ b c : X, v = r • diff b c → t ≤ r) : t ≤ ‖v‖ := by
  obtain ⟨r, hr, b, c, h⟩ := exists_eq_smul_diff v
  exact le_csInf ⟨r, hr, b, c, h⟩ fun r ⟨hr, b, c, h⟩ ↦ H r hr b c h

@[simp] lemma norm_zero' : ‖(0 : Differences X)‖ = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact le_antisymm (norm_le le_rfl (b := x) (c := x) (by simp)) (norm_nonneg' 0)

lemma norm_smul_le' (t : ℝ) (v : Differences X) : ‖t • v‖ ≤ |t| * ‖v‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : 0 < |t| := abs_pos.2 ht
  rw [← div_le_iff₀' ht']
  refine le_norm fun r hr b c h ↦ ?_
  obtain ⟨b', c', h'⟩ := exists_smul_smul_diff t r b c
  rw [div_le_iff₀' ht']
  exact norm_le (mul_nonneg ht'.le hr) (by rw [h, h'])

lemma norm_smul' (t : ℝ) (v : Differences X) : ‖t • v‖ = |t| * ‖v‖ := by
  refine le_antisymm (norm_smul_le' t v) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := norm_smul_le' t⁻¹ (t • v)
  rw [smul_smul, inv_mul_cancel₀ ht, one_smul, abs_inv] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' (abs_pos.2 ht)] at h

lemma norm_add_le' (u v : Differences X) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  have H : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ b c b' c' : X, u = r • diff b c →
      v = s • diff b' c' → ‖u + v‖ ≤ r + s := by
    intro r s hr hs b c b' c' hu hv
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · have hr0 : r = 0 := by linarith
      have hs0 : s = 0 := by linarith
      simp [hu, hv, hr0, hs0]
    · rw [hu, hv, smul_diff_add_smul_diff hr hs h]
      exact norm_le h.le rfl
  have : ‖u + v‖ - ‖v‖ ≤ ‖u‖ := le_norm fun r hr b c hu ↦ by
    have : ‖u + v‖ - r ≤ ‖v‖ := le_norm fun s hs b' c' hv ↦ by
      linarith [H r s hr hs b c b' c' hu hv]
    linarith
  linarith

/-- Proposition 7(a): the base norm is a seminorm, in every convex space. -/
theorem seminormedSpaceCore : SeminormedSpace.Core ℝ (Differences X) where
  norm_nonneg := norm_nonneg'
  norm_smul t v := by rw [Real.norm_eq_abs]; exact norm_smul' t v
  norm_triangle := norm_add_le'

end Differences

/-! ### The norm of a difference is the mixing distance -/

section Cancellative

variable [IsCancellativeConvexSpace ℝ X]

omit [Nonempty X] in
/-- `a - b = k (d - c)` in `V` if and only if `a ⊕ₖ c = b ⊕ₖ d`. -/
theorem diff_eq_smul_diff_iff {k : ℝ} (hk : 0 ≤ k) {a b c d : X} :
    diff a b = k • diff d c ↔ dilute k a c = dilute k b d := by
  have h1k : (1 + k) ≠ 0 := by positivity
  have key : val (diff a b) = val (k • diff d c) ↔
      (1 + k) • LinearExtension.of ℝ (dilute k a c) =
        (1 + k) • LinearExtension.of ℝ (dilute k b d) := by
    rw [smul_of_dilute hk, smul_of_dilute hk, map_smul, val_diff, val_diff]
    constructor <;> intro h <;> linear_combination (norm := module) h
  rw [← val_injective.eq_iff, key, smul_right_inj h1k]
  exact LinearExtension.of_injective.eq_iff

namespace Differences

/-- Proposition 7(a): `‖a - b‖ = D(a, b)`. -/
theorem norm_diff (a b : X) : ‖diff a b‖ = mixingDistance a b := by
  apply le_antisymm
  · refine le_csInf (nonempty_hides a b) ?_
    rintro k ⟨⟨hk, -⟩, c, d, h⟩
    exact norm_le hk ((diff_eq_smul_diff_iff hk).2 h)
  · exact le_norm fun r hr d c h ↦
      mixingDistance_le_of_hides hr ⟨c, d, (diff_eq_smul_diff_iff hr).1 h⟩

lemma norm_smul_diff {r : ℝ} (hr : 0 ≤ r) (b c : X) :
    ‖r • diff b c‖ = r * mixingDistance b c := by
  rw [norm_smul', abs_of_nonneg hr, norm_diff]

end Differences

/-! ### Quantities that respect mixing are linear functionals -/

/-- A quantity that respects mixing, as a linear functional on `V`:
`F̃ (r (b - c)) = r (F b - F c)`. -/
def diffFunctional (F : X → ℝ) (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) :
    Differences X →ₗ[ℝ] ℝ :=
  (LinearExtension.lift F (map_sConvexComb_of_mix hF)).comp val

omit [Nonempty X] [IsCancellativeConvexSpace ℝ X] in
@[simp] lemma diffFunctional_diff {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) (a b : X) :
    diffFunctional F hF (diff a b) = F a - F b := by
  simp [diffFunctional]

/-- A quantity with values in `[lo, hi]` gives a functional bounded by `hi - lo`. -/
lemma abs_diffFunctional_le {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) (v : Differences X) :
    |diffFunctional F hF v| ≤ (hi - lo) * ‖v‖ := by
  obtain ⟨r, hr, b, c, rfl⟩ := exists_eq_smul_diff v
  rw [map_smul, diffFunctional_diff, smul_eq_mul, abs_mul, abs_of_nonneg hr,
    Differences.norm_smul_diff hr, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_mul_mixingDistance hF hlo hhi b c) hr

end Cancellative

end Convex

/-! ### Ensemble spaces: `V` is a normed space -/

section Ensemble

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

open MixingMetric

namespace Differences

/-- Proposition 7(b): in an ensemble space the base norm is a norm. -/
theorem eq_zero_of_norm_eq_zero {v : Differences X} (h : ‖v‖ = 0) : v = 0 := by
  obtain ⟨r, hr, b, c, rfl⟩ := exists_eq_smul_diff v
  rw [norm_smul_diff hr] at h
  rcases mul_eq_zero.1 h with h | h
  · simp [h]
  · simp [eq_of_mixingDistance_eq_zero h]

theorem normedSpaceCore : NormedSpace.Core ℝ (Differences X) where
  toCore := seminormedSpaceCore
  norm_eq_zero_iff _ := ⟨eq_zero_of_norm_eq_zero, by rintro rfl; exact norm_zero'⟩

instance instNormedAddCommGroup : NormedAddCommGroup (Differences X) :=
  .ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ (Differences X) := .ofCore normedSpaceCore

/-- The embedding `a ↦ a - x₀` of the ensemble space into `V`. -/
def embed (x₀ a : X) : Differences X := diff a x₀

omit [TopologicalSpace X] [EnsembleSpace X] in
lemma embed_sub_embed (x₀ a b : X) : embed x₀ a - embed x₀ b = diff a b :=
  diff_sub_diff a b x₀

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- The embedding sends mixtures to weighted sums. -/
lemma embed_mix (x₀ : X) (p : I) (a b : X) :
    embed x₀ (mix p a b) = (p : ℝ) • embed x₀ a + (σ p : ℝ) • embed x₀ b :=
  diff_mix_left p a b x₀

theorem dist_embed (x₀ a b : X) : dist (embed x₀ a) (embed x₀ b) = mixingDistance a b := by
  rw [dist_eq_norm, embed_sub_embed, norm_diff]

/-- Proposition 7(b): the ensemble space with the mixing distance is isometric to its image in
`V`. -/
theorem isometry_embed (x₀ : X) :
    Isometry (embed x₀ ∘ (toMixingMetric : X ≃ MixingMetric X).symm) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [Function.comp_apply, Function.comp_apply, dist_embed]
    rfl

lemma embed_injective (x₀ : X) : Function.Injective (embed x₀) :=
  (isometry_embed x₀).injective.comp (toMixingMetric : X ≃ MixingMetric X).symm.symm.injective

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- The image of the ensemble space in `V` is convex. -/
theorem convex_range_embed (x₀ : X) : Convex ℝ (range (embed x₀)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s t hs ht hst
  have ht' : t = 1 - s := by linarith
  have hs1 : s ≤ 1 := by linarith
  refine ⟨mix (toI s) a b, ?_⟩
  rw [embed_mix, coe_symm_eq, coe_toI hs hs1, ht']

/-- The image of the ensemble space in `V` has diameter at most one. -/
theorem diam_range_embed_le (x₀ : X) : Metric.diam (range (embed x₀)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one <| by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [dist_embed]
    exact mixingDistance_le_one a b

/-- The embedding into the hyperplane `t = 1` of `V × ℝ`. -/
def embedProd (x₀ a : X) : Differences X × ℝ := (embed x₀ a, 1)

omit [TopologicalSpace X] [EnsembleSpace X] in
lemma embedProd_mix (x₀ : X) (p : I) (a b : X) :
    embedProd x₀ (mix p a b) = (p : ℝ) • embedProd x₀ a + (σ p : ℝ) • embedProd x₀ b := by
  simp only [embedProd, embed_mix, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one,
    coe_add_coe_symm]

theorem isometry_embedProd (x₀ : X) :
    Isometry (embedProd x₀ ∘ (toMixingMetric : X ≃ MixingMetric X).symm) :=
  Isometry.of_dist_eq fun a b ↦ by
    simp only [Function.comp_apply, embedProd, Prod.dist_eq, dist_self, dist_embed]
    rw [max_eq_left (mixingDistance_nonneg _ _)]
    rfl

end Differences

/-- Proposition 7(c): a quantity that respects mixing and takes values in `[lo, hi]` extends to a
continuous linear functional on `V` of norm at most `hi - lo`. Continuity of the quantity is not
needed. -/
theorem Differences.exists_continuousLinearMap {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) :
    ∃ f : Differences X →L[ℝ] ℝ, ‖f‖ ≤ hi - lo ∧ ∀ a b : X, f (diff a b) = F a - F b := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hr : 0 ≤ hi - lo := by linarith [hlo x, hhi x]
  refine ⟨(diffFunctional F hF).mkContinuous (hi - lo) fun v ↦ ?_,
    LinearMap.mkContinuous_norm_le _ hr _, fun a b ↦ by simp⟩
  rw [Real.norm_eq_abs]
  exact abs_diffFunctional_le hF hlo hhi v

end Ensemble

end EnsembleSpace
