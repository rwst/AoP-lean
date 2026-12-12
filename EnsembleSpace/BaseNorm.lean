/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.LinearExtension
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.Convex.Join

/-!
# The base norm and the weak topology on the linear extension

Section 7.1 of the note *Affine and linear extensions of ensemble spaces*
(`book-problems/ES1/ES1.tex`).

The *base norm* of `w ∈ W` is `β(w) = inf {r + s | w = r j(b) - s j(c), r, s ≥ 0}`: the least total
weight with which `w` can be written as a difference of weighted ensembles. It is a seminorm in
every convex space and a norm in every ensemble space; on differences of ensembles it is twice
the mixing distance (Proposition 10). The bounded statistical quantities define a locally convex
topology on `W`, for which the embedding is continuous and which is Hausdorff exactly when the
quantities separate ensembles (Proposition 11).

## Main definitions

* `EnsembleSpace.baseNorm`: the base norm `β`.
* `EnsembleSpace.BaseNormed X`: the linear extension with the base norm, a real normed space.
* `EnsembleSpace.BoundedQuantity X`: continuous bounded quantities that respect mixing.
* `EnsembleSpace.WeakExtension X`: the linear extension with the topology of the seminorms `|F̃|`.

## Main results

* Proposition 10(a): `baseNorm_add_le`, `baseNorm_smul`, `abs_mass_le_baseNorm`,
  `eq_zero_of_baseNorm_eq_zero` (in an ensemble space), `baseNormedSpaceCore`,
  `baseNorm_eq_gauge` (the Minkowski functional of the convex hull of `j(E) ∪ -j(E)`).
* Proposition 10(b): `baseNorm_of_sub_of` (`β(j a - j b) = 2 D(a, b)`), `baseNorm_val`
  (`β = 2 ‖·‖` on `V`), `baseNorm_originEquiv_symm_le`, `le_baseNorm_originEquiv_symm`.
* Proposition 10(c): `abs_extendLinear_le`.
* Proposition 11: `WeakExtension.withSeminorms`, `WeakExtension.locallyConvexSpace`,
  `WeakExtension.continuous_of`, `WeakExtension.t2Space_iff`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology Pointwise

namespace EnsembleSpace

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

open WeightedEnsemble Differences

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

/-- The base norm `β(w) = inf {r + s | w = r j(b) - s j(c), r, s ≥ 0}`. -/
def baseNorm (w : LinearExtension ℝ X) : ℝ :=
  sInf {t | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = t ∧ ∃ b c : X, w = r • j b - s • j c}

lemma bddBelow_baseNorm (w : LinearExtension ℝ X) :
    BddBelow {t | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = t ∧ ∃ b c : X, w = r • j b - s • j c} :=
  ⟨0, fun _ ⟨_, _, hr, hs, h, _⟩ ↦ h ▸ add_nonneg hr hs⟩

lemma baseNorm_nonneg (w : LinearExtension ℝ X) : 0 ≤ baseNorm w :=
  Real.sInf_nonneg fun _ ⟨_, _, hr, hs, h, _⟩ ↦ h ▸ add_nonneg hr hs

lemma baseNorm_le {w : LinearExtension ℝ X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {b c : X}
    (h : w = r • j b - s • j c) : baseNorm w ≤ r + s :=
  csInf_le (bddBelow_baseNorm w) ⟨r, s, hr, hs, rfl, b, c, h⟩

lemma le_baseNorm [Nonempty X] {w : LinearExtension ℝ X} {t : ℝ}
    (H : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ b c : X, w = r • j b - s • j c → t ≤ r + s) :
    t ≤ baseNorm w := by
  obtain ⟨r, s, hr, hs, b, c, h⟩ := exists_eq_smul_of_sub_smul_of w
  exact le_csInf ⟨r + s, r, s, hr, hs, rfl, b, c, h⟩ fun _ ⟨r, s, hr, hs, h, b, c, hw⟩ ↦
    h ▸ H r s hr hs b c hw

/-- A variant of `le_baseNorm` with a factor `M ≥ 0`. -/
lemma le_mul_baseNorm [Nonempty X] {w : LinearExtension ℝ X} {t M : ℝ} (hM : 0 ≤ M)
    (H : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ b c : X, w = r • j b - s • j c → t ≤ M * (r + s)) :
    t ≤ M * baseNorm w := by
  rcases hM.eq_or_lt with rfl | hM
  · obtain ⟨r, s, hr, hs, b, c, h⟩ := exists_eq_smul_of_sub_smul_of w
    simpa using H r s hr hs b c h
  · rw [← div_le_iff₀' hM]
    exact le_baseNorm fun r s hr hs b c h ↦ (div_le_iff₀' hM).2 (H r s hr hs b c h)

/-- Two weighted ensembles pool into one. -/
lemma exists_smul_of_add_smul_of {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (b b' : X) :
    ∃ b'' : X, r • j b + r' • j b' = (r + r') • j b'' := by
  rcases (add_nonneg hr hr').eq_or_lt with h | h
  · have h1 : r = 0 := by linarith
    have h2 : r' = 0 := by linarith
    exact ⟨b, by simp [h1, h2]⟩
  · exact ⟨_, smul_of_add_smul_of hr hr' h b b'⟩

/-- A nonzero element of the linear extension needs an ensemble. -/
lemma nonempty_of_ne_zero {w : LinearExtension ℝ X} (hw : w ≠ 0) : Nonempty X := by
  obtain ⟨x, y, rfl⟩ := exists_eq_toW_sub_toW w
  cases x with
  | pos r hr b => exact ⟨b⟩
  | zero =>
    cases y with
    | pos s hs c => exact ⟨c⟩
    | zero => simp at hw

variable [Nonempty X]

@[simp] lemma baseNorm_zero : baseNorm (0 : LinearExtension ℝ X) = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := baseNorm_le (w := (0 : LinearExtension ℝ X)) le_rfl le_rfl (b := x) (c := x)
    (by simp)
  exact le_antisymm (by simpa using h) (baseNorm_nonneg 0)

/-- Proposition 10(a): the base norm is subadditive. -/
lemma baseNorm_add_le (u v : LinearExtension ℝ X) :
    baseNorm (u + v) ≤ baseNorm u + baseNorm v := by
  have H : ∀ r s r' s' : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ r' → 0 ≤ s' → ∀ b c b' c' : X,
      u = r • j b - s • j c → v = r' • j b' - s' • j c' → baseNorm (u + v) ≤ r + s + (r' + s') := by
    intro r s r' s' hr hs hr' hs' b c b' c' hu hv
    obtain ⟨b'', hb⟩ := exists_smul_of_add_smul_of hr hr' b b'
    obtain ⟨c'', hc⟩ := exists_smul_of_add_smul_of hs hs' c c'
    have : u + v = (r + r') • j b'' - (s + s') • j c'' := by
      rw [hu, hv, ← hb, ← hc]; abel
    calc baseNorm (u + v) ≤ r + r' + (s + s') := baseNorm_le (by positivity) (by positivity) this
      _ = r + s + (r' + s') := by ring
  have : baseNorm (u + v) - baseNorm v ≤ baseNorm u := le_baseNorm fun r s hr hs b c hu ↦ by
    have : baseNorm (u + v) - (r + s) ≤ baseNorm v := le_baseNorm fun r' s' hr' hs' b' c' hv ↦ by
      linarith [H r s r' s' hr hs hr' hs' b c b' c' hu hv]
    linarith
  linarith

lemma baseNorm_smul_le (t : ℝ) (w : LinearExtension ℝ X) :
    baseNorm (t • w) ≤ |t| * baseNorm w := by
  refine le_mul_baseNorm (abs_nonneg t) fun r s hr hs b c h ↦ ?_
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, mul_add]
    exact baseNorm_le (mul_nonneg ht hr) (mul_nonneg ht hs) (by rw [h, smul_sub, smul_smul,
      smul_smul])
  · rw [abs_of_neg ht, mul_add, add_comm]
    have ht' : 0 ≤ -t := by linarith
    exact baseNorm_le (mul_nonneg ht' hs) (mul_nonneg ht' hr) (by
      rw [h, smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_smul]; abel)

/-- Proposition 10(a): the base norm is absolutely homogeneous. -/
lemma baseNorm_smul (t : ℝ) (w : LinearExtension ℝ X) : baseNorm (t • w) = |t| * baseNorm w := by
  refine le_antisymm (baseNorm_smul_le t w) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := baseNorm_smul_le t⁻¹ (t • w)
  rw [smul_smul, inv_mul_cancel₀ ht, one_smul, abs_inv] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' (abs_pos.2 ht)] at h

lemma baseNorm_neg (w : LinearExtension ℝ X) : baseNorm (-w) = baseNorm w := by
  rw [← neg_one_smul ℝ w, baseNorm_smul, abs_neg, abs_one, one_mul]

/-- Proposition 10(a): `|m(w)| ≤ β(w)`. -/
lemma abs_mass_le_baseNorm (w : LinearExtension ℝ X) : |m w| ≤ baseNorm w :=
  le_baseNorm fun r s hr hs b c h ↦ by
    rw [h, mass_smul_of_sub_smul_of]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

@[simp] lemma baseNorm_of (a : X) : baseNorm (j a) = 1 := by
  refine le_antisymm ?_ ?_
  · have h := baseNorm_le (w := j a) zero_le_one le_rfl (b := a) (c := a) (by simp)
    simpa using h
  · simpa using abs_mass_le_baseNorm (j a)

/-- Proposition 10(b): on `V` the base norm is twice the norm of differences. -/
theorem baseNorm_val (v : Differences X) : baseNorm (val v) = 2 * ‖v‖ := by
  apply le_antisymm
  · rw [← div_le_iff₀' (two_pos : (0 : ℝ) < 2)]
    exact le_norm fun r hr b c h ↦ by
      rw [div_le_iff₀' (two_pos : (0 : ℝ) < 2)]
      exact (baseNorm_le hr hr (b := b) (c := c) (by simp [h, smul_sub])).trans_eq (by ring)
  · refine le_baseNorm fun r s hr hs b c h ↦ ?_
    have hm := congrArg m h
    rw [mass_val, mass_smul_of_sub_smul_of] at hm
    have hrs : s = r := by linarith
    subst hrs
    have hv : v = s • diff b c := val_injective (by simp [h, smul_sub])
    linarith [norm_le hr hv]

/-- Proposition 10(b): for each origin `a`, `β(θ_a⁻¹(v, t)) ≤ 2 (‖v‖ + |t|)`. -/
theorem baseNorm_originEquiv_symm_le (a : X) (v : Differences X) (t : ℝ) :
    baseNorm ((originEquiv a).symm (v, t)) ≤ 2 * (‖v‖ + |t|) := by
  rw [originEquiv_symm_apply]
  calc baseNorm (val v + t • j a) ≤ baseNorm (val v) + baseNorm (t • j a) := baseNorm_add_le _ _
    _ = 2 * ‖v‖ + |t| := by rw [baseNorm_val, baseNorm_smul, baseNorm_of, mul_one]
    _ ≤ 2 * (‖v‖ + |t|) := by linarith [abs_nonneg t]

/-- Proposition 10(b): for each origin `a`, `(‖v‖ + |t|) / 2 ≤ β(θ_a⁻¹(v, t))`. -/
theorem le_baseNorm_originEquiv_symm (a : X) (v : Differences X) (t : ℝ) :
    (‖v‖ + |t|) / 2 ≤ baseNorm ((originEquiv a).symm (v, t)) := by
  set w := (originEquiv a).symm (v, t)
  have ht : |t| ≤ baseNorm w := by
    simpa [w] using abs_mass_le_baseNorm w
  have hv : 2 * ‖v‖ ≤ baseNorm w + |t| := by
    have : val v = w - t • j a := by simp [w]
    rw [← baseNorm_val, this, sub_eq_add_neg, ← neg_smul]
    calc baseNorm (w + (-t) • j a) ≤ baseNorm w + baseNorm ((-t) • j a) := baseNorm_add_le _ _
      _ = baseNorm w + |t| := by rw [baseNorm_smul, baseNorm_of, mul_one, abs_neg]
  linarith

/-- Proposition 10(c): a quantity with `|F| ≤ M` extends to `F̃` with `|F̃(w)| ≤ M β(w)`. -/
theorem abs_extendLinear_le {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (w : LinearExtension ℝ X) :
    |extendLinear F hF w| ≤ M * baseNorm w := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_mul_baseNorm ((abs_nonneg _).trans (hM x₀)) fun r s hr hs b c h ↦ ?_
  rw [h, extendLinear_smul_of_sub_smul_of, smul_eq_mul, smul_eq_mul]
  calc |r * F b - s * F c| ≤ |r * F b| + |s * F c| := abs_sub _ _
    _ = r * |F b| + s * |F c| := by rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
    _ ≤ r * M + s * M := add_le_add (mul_le_mul_of_nonneg_left (hM b) hr)
        (mul_le_mul_of_nonneg_left (hM c) hs)
    _ = M * (r + s) := by ring

/-! ### The Minkowski functional -/

omit [Nonempty X] in
lemma convex_range_of : Convex ℝ (range (j : X → LinearExtension ℝ X)) := by
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ α β hα hβ hαβ
  refine ⟨mix (toI α) b c, ?_⟩
  rw [of_mix, coe_symm_eq, coe_toI hα (by linarith)]
  congr 2
  linarith

omit [Nonempty X] in
/-- The convex hull of `j(E) ∪ -j(E)` consists of the elements `λ j(b) - (1 - λ) j(c)`. -/
lemma mem_convexHull_iff {u : LinearExtension ℝ X} :
    u ∈ convexHull ℝ (range (j : X → LinearExtension ℝ X) ∪ -range j) ↔
      ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ b c : X, u = l • j b - (1 - l) • j c := by
  obtain ⟨x⟩ | h := isEmpty_or_nonempty X |>.symm
  · rw [convex_range_of.convexHull_union convex_range_of.neg (range_nonempty _)
      (by simpa using range_nonempty _), mem_convexJoin]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, _, ⟨c, hc⟩, l', l, hl', hl, hll, rfl⟩
      rw [← neg_eq_iff_eq_neg] at hc
      refine ⟨l', hl', by linarith, b, c, ?_⟩
      rw [show l = 1 - l' by linarith, ← hc]
      simp [sub_eq_add_neg]
    · rintro ⟨l, hl0, hl1, b, c, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, -j c, ⟨c, by simp⟩, l, 1 - l, hl0, by linarith, by ring, by
        simp [sub_eq_add_neg]⟩
  · simp [range_eq_empty]

/-- Proposition 10(a): the base norm is the Minkowski functional of the convex hull of
`j(E) ∪ -j(E)`. -/
theorem baseNorm_eq_gauge (w : LinearExtension ℝ X) :
    baseNorm w = gauge (convexHull ℝ (range (j : X → LinearExtension ℝ X) ∪ -range j)) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [gauge_zero]
  rw [gauge_def', baseNorm]
  congr 1
  ext t
  simp only [mem_ofPred_eq, mem_Ioi, mem_convexHull_iff]
  constructor
  · rintro ⟨r, s, hr, hs, rfl, b, c, rfl⟩
    have ht : 0 < r + s := by
      rcases (add_nonneg hr hs).eq_or_lt with h | h
      · exact absurd (by simp [show r = 0 by linarith, show s = 0 by linarith]) hw
      · exact h
    refine ⟨ht, r / (r + s), div_nonneg hr ht.le, (div_le_one ht).2 (by linarith), b, c, ?_⟩
    have e : 1 - r / (r + s) = s / (r + s) := by field_simp; ring
    rw [e, smul_sub, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv, mul_comm r,
      mul_comm s]
  · rintro ⟨ht, l, hl0, hl1, b, c, h⟩
    refine ⟨t * l, t * (1 - l), mul_nonneg ht.le hl0, mul_nonneg ht.le (by linarith), by ring,
      b, c, ?_⟩
    have : w = t • (t⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [this, h, smul_sub, smul_smul, smul_smul]

variable [IsCancellativeConvexSpace ℝ X]

/-- Proposition 10(b): `β(j(a) - j(b)) = 2 D(a, b)`. -/
theorem baseNorm_of_sub_of (a b : X) : baseNorm (j a - j b) = 2 * mixingDistance a b := by
  rw [← val_diff, baseNorm_val, norm_diff]

end Convex

/-! ### The base norm in an ensemble space -/

section Ensemble

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

open Differences

/-- Proposition 10(a): in an ensemble space the base norm is a norm. -/
theorem eq_zero_of_baseNorm_eq_zero {w : LinearExtension ℝ X} (h : baseNorm w = 0) : w = 0 := by
  have hm : LinearExtension.mass ℝ X w = 0 :=
    abs_eq_zero.1 (le_antisymm (h ▸ abs_mass_le_baseNorm w) (abs_nonneg _))
  have hw : w = val (Differences.mk' w hm) := rfl
  rw [hw, baseNorm_val] at h
  rw [hw, Differences.eq_zero_of_norm_eq_zero (by linarith : ‖Differences.mk' w hm‖ = 0),
    map_zero]

variable (X) in
/-- The linear extension with the base norm. -/
def BaseNormed : Type _ := LinearExtension ℝ X

namespace BaseNormed

instance : AddCommGroup (BaseNormed X) := inferInstanceAs (AddCommGroup (LinearExtension ℝ X))

instance : Module ℝ (BaseNormed X) := inferInstanceAs (Module ℝ (LinearExtension ℝ X))

/-- The identity of the linear extension, onto the normed copy. -/
def ofW : LinearExtension ℝ X ≃ₗ[ℝ] BaseNormed X := LinearEquiv.refl _ _

instance : Norm (BaseNormed X) := ⟨fun w ↦ baseNorm (ofW.symm w)⟩

omit [TopologicalSpace X] [EnsembleSpace X] in
@[simp] lemma norm_ofW (w : LinearExtension ℝ X) : ‖ofW w‖ = baseNorm w := rfl

/-- Proposition 10(a): the base norm makes the linear extension a normed space. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (BaseNormed X) where
  norm_nonneg _ := baseNorm_nonneg _
  norm_smul t w := by rw [Real.norm_eq_abs]; exact baseNorm_smul t (ofW.symm w)
  norm_triangle u v := baseNorm_add_le (ofW.symm u) (ofW.symm v)
  norm_eq_zero_iff w := ⟨eq_zero_of_baseNorm_eq_zero, fun h ↦ h ▸ baseNorm_zero⟩

instance : NormedAddCommGroup (BaseNormed X) := .ofCore normedSpaceCore

instance : NormedSpace ℝ (BaseNormed X) := .ofCore normedSpaceCore

/-- Proposition 10(b): the embedding is isometric for `2 D`. -/
theorem dist_ofW_of (a b : X) :
    dist (ofW (LinearExtension.of ℝ a)) (ofW (LinearExtension.of ℝ b)) =
      2 * mixingDistance a b := by
  rw [dist_eq_norm, ← map_sub, norm_ofW, baseNorm_of_sub_of]

end BaseNormed

end Ensemble

/-! ### The weak topology (Proposition 11) -/

section Weak

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]

variable (X) in
/-- A bounded statistical quantity: a continuous bounded function that respects mixing. -/
structure BoundedQuantity where
  /-- The values of the quantity. -/
  toFun : X → ℝ
  map_mix (p : I) (a b : X) : toFun (mix p a b) = p * toFun a + σ p * toFun b
  bounded : ∃ M, ∀ x, |toFun x| ≤ M
  continuous : Continuous toFun

namespace BoundedQuantity

instance : CoeFun (BoundedQuantity X) fun _ ↦ X → ℝ := ⟨toFun⟩

lemma map_mix' (F : BoundedQuantity X) (p : I) (a b : X) :
    F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b := F.map_mix p a b

/-- The constant quantity. -/
def const (c : ℝ) : BoundedQuantity X where
  toFun _ := c
  map_mix p _ _ := by rw [← add_mul, coe_add_coe_symm, one_mul]
  bounded := ⟨|c|, fun _ ↦ le_rfl⟩
  continuous := continuous_const

@[simp] lemma const_apply (c : ℝ) (x : X) : const c x = c := rfl

/-- The linear extension `F̃` of a bounded quantity. -/
def extend (F : BoundedQuantity X) : LinearExtension ℝ X →ₗ[ℝ] ℝ := extendLinear F F.map_mix'

@[simp] lemma extend_of (F : BoundedQuantity X) (a : X) :
    F.extend (LinearExtension.of ℝ a) = F a := extendLinear_of _ a

lemma extend_const_one : (const 1 : BoundedQuantity X).extend = LinearExtension.mass ℝ X :=
  (eq_extendLinear _ fun _ ↦ by simp).symm

end BoundedQuantity

variable (X) in
/-- The linear extension with the topology of the seminorms `|F̃|`, `F` a bounded quantity. -/
def WeakExtension : Type _ := LinearExtension ℝ X

namespace WeakExtension

instance : AddCommGroup (WeakExtension X) := inferInstanceAs (AddCommGroup (LinearExtension ℝ X))

instance : Module ℝ (WeakExtension X) := inferInstanceAs (Module ℝ (LinearExtension ℝ X))

/-- The identity of the linear extension, onto the copy with the weak topology. -/
def ofW : LinearExtension ℝ X ≃ₗ[ℝ] WeakExtension X := LinearEquiv.refl _ _

variable (X) in
/-- The seminorms `|F̃|`. -/
def seminormFamily : SeminormFamily ℝ (WeakExtension X) (BoundedQuantity X) :=
  fun F ↦ (normSeminorm ℝ ℝ).comp (F.extend ∘ₗ ofW.symm.toLinearMap)

lemma seminormFamily_apply (F : BoundedQuantity X) (w : LinearExtension ℝ X) :
    seminormFamily X F (ofW w) = |F.extend w| := rfl

instance : TopologicalSpace (WeakExtension X) := (seminormFamily X).moduleFilterBasis.topology

/-- Proposition 11: the weak topology is the topology of the seminorms `|F̃|`. -/
theorem withSeminorms : WithSeminorms (seminormFamily X) := ⟨rfl⟩

instance : IsTopologicalAddGroup (WeakExtension X) := withSeminorms.isTopologicalAddGroup

instance : ContinuousSMul ℝ (WeakExtension X) := withSeminorms.continuousSMul

/-- Proposition 11: the weak topology is locally convex. -/
instance locallyConvexSpace : LocallyConvexSpace ℝ (WeakExtension X) :=
  withSeminorms.toLocallyConvexSpace

/-- Proposition 11: the embedding `j` is continuous for the weak topology, whatever the topology
of the ensemble space. -/
theorem continuous_of : Continuous fun a : X ↦ ofW (LinearExtension.of ℝ a) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  intro F ε hε
  filter_upwards [Metric.tendsto_nhds.1 (F.continuous.tendsto a) ε hε] with x hx
  rw [← map_sub, seminormFamily_apply, map_sub, BoundedQuantity.extend_of,
    BoundedQuantity.extend_of]
  exact hx

variable [IsCancellativeConvexSpace ℝ X]

/-- Proposition 11: the weak topology is Hausdorff if and only if the bounded quantities separate
ensembles. -/
theorem t2Space_iff :
    T2Space (WeakExtension X) ↔ ∀ a b : X, (∀ F : BoundedQuantity X, F a = F b) → a = b := by
  constructor
  · intro _ a b hab
    by_contra hne
    have hx : ofW (LinearExtension.of ℝ a - LinearExtension.of ℝ b) ≠ 0 := by
      rw [ne_eq, LinearEquiv.map_eq_zero_iff, sub_eq_zero, LinearExtension.of_injective.eq_iff]
      exact hne
    obtain ⟨F, hF⟩ := withSeminorms.separating_of_T1 _ hx
    apply hF
    rw [seminormFamily_apply, map_sub, BoundedQuantity.extend_of, BoundedQuantity.extend_of, hab F,
      sub_self, abs_zero]
  · intro hsep
    suffices h : ∀ x : WeakExtension X, x ≠ 0 → ∃ F, seminormFamily X F x ≠ 0 by
      have := withSeminorms.T1_of_separating h
      infer_instance
    intro x hx
    by_contra! H
    obtain ⟨w, rfl⟩ := ofW.surjective x
    have hw0 : w ≠ 0 := fun h ↦ hx (by rw [h, map_zero])
    have : Nonempty X := nonempty_of_ne_zero hw0
    have hm : LinearExtension.mass ℝ X w = 0 := by
      have := H (BoundedQuantity.const 1)
      rwa [seminormFamily_apply, BoundedQuantity.extend_const_one, abs_eq_zero] at this
    obtain ⟨r, hr, b, c, hv⟩ := exists_eq_smul_diff (Differences.mk' w hm)
    have hw : w = r • (LinearExtension.of ℝ b - LinearExtension.of ℝ c) := by
      simpa using congrArg Differences.val hv
    rcases hr.eq_or_lt with rfl | hr
    · exact hw0 (by simp [hw])
    · have hbc : b = c := hsep b c fun F ↦ by
        have := H F
        rw [seminormFamily_apply, hw, map_smul, map_sub, BoundedQuantity.extend_of,
          BoundedQuantity.extend_of, abs_eq_zero, smul_eq_mul, mul_eq_zero] at this
        rcases this with h | h
        · exact absurd h hr.ne'
        · linarith
      exact hw0 (by simp [hw, hbc])

end WeakExtension

end Weak

end EnsembleSpace
