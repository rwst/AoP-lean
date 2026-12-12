/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Differences
public import EnsembleSpace.FiniteMixture
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import EnsembleSpace.EntropyDilution
import ForMathlib.Geometry.Convex.ConvexSpace.AffineMap

/-!
# Weighted ensembles and the linear extension

Sections 3–5 of the note *Affine and linear extensions of ensemble spaces*
(`book-problems/ES1/ES1.tex`), on the open problem `pm-es-affineLinearExtensions`.

A *weighted ensemble* `r · b` is the preparation `b` run on a relative amount `r > 0` of the
trials. Weighted ensembles are pooled, `r · b + s · c = (r + s) · (r/(r+s) b + s/(r+s) c)`, and
rescaled. They form a cancellative commutative monoid (Lemma 2), and the linear extension `W` is
its Grothendieck group (Theorem 3). We realize `W` as `LinearExtension ℝ X` (Stone's embedding,
`ForMathlib`), with the map `toW : r · b ↦ r • of b`, and prove that this map has exactly the
properties of the Grothendieck construction: it is additive and injective, every element of `W`
is `toW x - toW y`, and `toW x - toW y = toW x' - toW y'` if and only if `x + y' = x' + y`.

The mass `m` is the linear functional that is `1` on ensembles; the space of differences
`V = Differences X` is its kernel (Theorem 4), the affine extension is `m⁻¹(1)` and the ensembles
are its elements in the cone (Proposition 5). An ensemble `a` gives coordinates `W ≃ V × ℝ`
(Proposition 6); affine maps extend uniquely (Proposition 7); the cone of directions at `a` is
all of `V` exactly at internal points (Proposition 8).

## Main definitions

* `EnsembleSpace.WeightedEnsemble X`: weighted ensembles, with pooling `+`, rescaling by `ℝ≥0` and
  the weight `WeightedEnsemble.weight` (Definition 1).
* `EnsembleSpace.WeightedEnsemble.toW`: weighted ensembles as elements of the linear extension.
* `EnsembleSpace.originEquiv a`: the coordinates `θ_a : W ≃ V × ℝ` given by an origin `a`.
* `EnsembleSpace.extendLinear F hF`: the linear extension `F̃` of an affine map `F`.
* `EnsembleSpace.rootedCone a`: the cone `K_a` of differences rooted at `a`.
* `EnsembleSpace.IsInternal a`: every ensemble is a component of `a`.

## Main results

* Lemma 2: `WeightedEnsemble` is an `AddCancelCommMonoid` and a `Module ℝ≥0`;
  `WeightedEnsemble.weight_add`, `WeightedEnsemble.weight_eq_zero_iff`.
* Theorem 3: `WeightedEnsemble.toW_injective`, `WeightedEnsemble.exists_eq_toW_sub_toW`,
  `WeightedEnsemble.toW_sub_toW_eq_iff`, `WeightedEnsemble.grothendieckEquiv` (`W` is the
  Grothendieck group of the weighted ensembles), `WeightedEnsemble.mass_toW`.
* Theorem 4: `diffSubmodule_eq_ker_mass` (`V = ker m`), `smul_diff_eq_smul_diff_iff` (the book's
  relation), `smul_diff_add_smul_diff` (the book's addition).
* Proposition 5: `exists_eq_smul_of_sub_smul_of`, `mass_eq_one_iff`, `sum_smul_of_eq_finMix`,
  `smul_of_sub_smul_of_eq_of_iff`, `smul_of_sub_smul_of_mem_range_iff`, `range_of_eq`.
* Proposition 6: `originEquiv_of`, `originEquiv_val`, `originEquiv_snd`,
  `originEquiv_symm_trans`.
* Proposition 7: `extendLinear_of`, `eq_extendLinear`, `extendLinear_smul_of_sub_smul_of`,
  `mass_eq_extendLinear`, `mapW`, `mass_mapW`, `eq_mapW`.
* Proposition 8: `mem_rootedCone_iff`, `span_rootedCone`, `rootedCone_eq_top_iff`.

## Implementation notes

The monoid structure of the weighted ensembles is transported from the linear extension along
the injective map `toW` instead of being verified from the mixing axioms directly; this uses
cancellativity, which every ensemble space has.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set NNReal

namespace EnsembleSpace

/-- A weighted ensemble (Definition 1): `0` or `r · b` with `r > 0`, the preparation `b` run on
a relative amount `r` of the trials. -/
inductive WeightedEnsemble (X : Type*) where
  | zero : WeightedEnsemble X
  | pos (r : ℝ) (hr : 0 < r) (b : X) : WeightedEnsemble X

namespace WeightedEnsemble

section Basic

variable {X : Type*}

/-- The weight (amount) of a weighted ensemble. -/
def weight : WeightedEnsemble X → ℝ
  | zero => 0
  | pos r _ _ => r

instance : Zero (WeightedEnsemble X) := ⟨zero⟩

@[simp] lemma zero_def : (zero : WeightedEnsemble X) = 0 := rfl

@[simp] lemma weight_zero : weight (0 : WeightedEnsemble X) = 0 := rfl

@[simp] lemma weight_pos (r : ℝ) (hr : 0 < r) (b : X) : weight (pos r hr b) = r := rfl

lemma weight_nonneg (x : WeightedEnsemble X) : 0 ≤ x.weight := by
  cases x with
  | zero => exact le_rfl
  | pos r hr b => exact hr.le

/-- Lemma 2: only `0` has weight zero. -/
lemma weight_eq_zero_iff {x : WeightedEnsemble X} : x.weight = 0 ↔ x = 0 := by
  cases x with
  | zero => simp
  | pos r hr b => exact ⟨fun h ↦ absurd h hr.ne', fun h ↦ nomatch h⟩

end Basic

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

/-- Pooling: `r · b + s · c = (r + s) · (r/(r+s) b + s/(r+s) c)`. -/
protected def add : WeightedEnsemble X → WeightedEnsemble X → WeightedEnsemble X
  | zero, y => y
  | pos r hr b, zero => pos r hr b
  | pos r hr b, pos s hs c => pos (r + s) (add_pos hr hs) (mix (toI (r / (r + s))) b c)

instance : Add (WeightedEnsemble X) := ⟨WeightedEnsemble.add⟩

/-- Rescaling: `t (r · b) = (t r) · b`. -/
protected def smul (t : ℝ≥0) : WeightedEnsemble X → WeightedEnsemble X
  | zero => zero
  | pos r hr b =>
    if ht : (t : ℝ) = 0 then zero else pos (t * r) (mul_pos (lt_of_le_of_ne t.2 (Ne.symm ht)) hr) b

instance : SMul ℝ≥0 (WeightedEnsemble X) := ⟨WeightedEnsemble.smul⟩

instance : SMul ℕ (WeightedEnsemble X) := ⟨fun n x ↦ (n : ℝ≥0) • x⟩

lemma pos_add_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (b c : X) :
    pos r hr b + pos s hs c = pos (r + s) (add_pos hr hs) (mix (toI (r / (r + s))) b c) := rfl

/-- A weighted ensemble as an element of the linear extension: `r · b ↦ r • of b`. -/
def toW : WeightedEnsemble X → LinearExtension ℝ X
  | zero => 0
  | pos r _ b => r • LinearExtension.of ℝ b

@[simp] lemma toW_zero : toW (0 : WeightedEnsemble X) = 0 := rfl

@[simp] lemma toW_pos (r : ℝ) (hr : 0 < r) (b : X) :
    toW (pos r hr b) = r • LinearExtension.of ℝ b := rfl

/-- Pooling is addition in the linear extension. -/
lemma smul_of_add_smul_of {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s) (b c : X) :
    r • LinearExtension.of ℝ b + s • LinearExtension.of ℝ c =
      (r + s) • LinearExtension.of ℝ (mix (toI (r / (r + s))) b c) := by
  have h1 : r / (r + s) ≤ 1 := (div_le_one hrs).2 (by linarith)
  have e1 : (r + s) * (r / (r + s)) = r := by field_simp
  have e2 : (r + s) * (1 - r / (r + s)) = s := by field_simp; ring
  rw [of_mix, coe_symm_eq, coe_toI (div_nonneg hr hrs.le) h1, smul_add, smul_smul, smul_smul,
    e1, e2]

lemma toW_add (x y : WeightedEnsemble X) : toW (x + y) = toW x + toW y := by
  cases x with
  | zero => exact (zero_add _).symm
  | pos r hr b =>
    cases y with
    | zero => exact (add_zero _).symm
    | pos s hs c =>
      rw [pos_add_pos, toW_pos, toW_pos, toW_pos,
        smul_of_add_smul_of hr.le hs.le (add_pos hr hs)]

lemma toW_smul (t : ℝ≥0) (x : WeightedEnsemble X) : toW (t • x) = t • toW x := by
  cases x with
  | zero => exact (smul_zero t).symm
  | pos r hr b =>
    change toW (WeightedEnsemble.smul t (pos r hr b)) = _
    rw [WeightedEnsemble.smul, NNReal.smul_def]
    split_ifs with ht
    · simp [ht]
    · simp [smul_smul]

lemma toW_nsmul (n : ℕ) (x : WeightedEnsemble X) : toW (n • x) = n • toW x := by
  change toW ((n : ℝ≥0) • x) = _
  rw [toW_smul, NNReal.smul_def, NNReal.coe_natCast, Nat.cast_smul_eq_nsmul]

/-- The mass of a weighted ensemble is its weight. -/
@[simp] lemma mass_toW (x : WeightedEnsemble X) :
    LinearExtension.mass ℝ X (toW x) = x.weight := by
  cases x with
  | zero => simp
  | pos r hr b => simp

lemma toW_pos_one (b : X) : toW (pos 1 one_pos b) = LinearExtension.of ℝ b := one_smul _ _

/-- Lemma 2: the weight is additive. -/
lemma weight_add (x y : WeightedEnsemble X) : (x + y).weight = x.weight + y.weight := by
  rw [← mass_toW, toW_add, map_add, mass_toW, mass_toW]

lemma weight_smul (t : ℝ≥0) (x : WeightedEnsemble X) : (t • x).weight = t * x.weight := by
  rw [← mass_toW, toW_smul, NNReal.smul_def, map_smul, mass_toW, smul_eq_mul]

variable [IsCancellativeConvexSpace ℝ X]

/-- Weighted ensembles embed in the linear extension. -/
theorem toW_injective : Function.Injective (toW : WeightedEnsemble X → LinearExtension ℝ X) := by
  intro x y h
  have hm := congrArg (LinearExtension.mass ℝ X) h
  simp only [mass_toW] at hm
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | pos s hs c => exact absurd hm.symm hs.ne'
  | pos r hr b =>
    cases y with
    | zero => exact absurd hm hr.ne'
    | pos s hs c =>
      simp only [weight_pos] at hm
      subst hm
      simp only [toW_pos] at h
      rw [LinearExtension.of_injective (smul_right_injective _ hr.ne' h)]

/-- Lemma 2: pooling makes the weighted ensembles a cancellative commutative monoid. -/
instance : AddCancelCommMonoid (WeightedEnsemble X) :=
  toW_injective.addCancelCommMonoid _ toW_zero toW_add fun x n ↦ toW_nsmul n x

/-- The embedding of the weighted ensembles as an additive monoid homomorphism. -/
def toWHom : WeightedEnsemble X →+ LinearExtension ℝ X where
  toFun := toW
  map_zero' := toW_zero
  map_add' := toW_add

/-- Lemma 2: rescaling satisfies the module laws. -/
instance : Module ℝ≥0 (WeightedEnsemble X) :=
  toW_injective.module ℝ≥0 toWHom toW_smul

/-! ### The linear extension (Theorem 3) -/

omit [IsCancellativeConvexSpace ℝ X] in
/-- The image of the weighted ensembles is closed under nonnegative scalar multiplication. -/
lemma exists_toW_eq_smul {t : ℝ} (ht : 0 ≤ t) (x : WeightedEnsemble X) :
    ∃ y : WeightedEnsemble X, toW y = t • toW x :=
  ⟨t.toNNReal • x, by rw [toW_smul, NNReal.smul_def, Real.coe_toNNReal _ ht]⟩

omit [IsCancellativeConvexSpace ℝ X] in
/-- Theorem 3: every element of the linear extension is a difference `x - y` of weighted
ensembles. -/
theorem exists_eq_toW_sub_toW (w : LinearExtension ℝ X) :
    ∃ x y : WeightedEnsemble X, w = toW x - toW y := by
  have : w ∈ Submodule.span ℝ (range (LinearExtension.of ℝ : X → LinearExtension ℝ X)) := by
    rw [LinearExtension.span_range_of]; trivial
  induction this using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, rfl⟩ := hw
    exact ⟨pos 1 one_pos b, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨x, y, rfl⟩ := hu
    obtain ⟨x', y', rfl⟩ := hv
    exact ⟨x + x', y + y', by rw [toW_add, toW_add]; abel⟩
  | smul t u _ hu =>
    obtain ⟨x, y, rfl⟩ := hu
    rcases le_or_gt 0 t with ht | ht
    · obtain ⟨x', hx'⟩ := exists_toW_eq_smul ht x
      obtain ⟨y', hy'⟩ := exists_toW_eq_smul ht y
      exact ⟨x', y', by rw [hx', hy', smul_sub]⟩
    · obtain ⟨x', hx'⟩ := exists_toW_eq_smul (neg_nonneg.2 ht.le) x
      obtain ⟨y', hy'⟩ := exists_toW_eq_smul (neg_nonneg.2 ht.le) y
      exact ⟨y', x', by rw [hx', hy', neg_smul, neg_smul, smul_sub]; abel⟩

/-- Theorem 3: two differences of weighted ensembles agree in the linear extension if and only if
they are related by the Grothendieck relation `x + y' = x' + y`. -/
theorem toW_sub_toW_eq_iff {x y x' y' : WeightedEnsemble X} :
    toW x - toW y = toW x' - toW y' ↔ x + y' = x' + y := by
  rw [sub_eq_sub_iff_add_eq_add, ← toW_add, ← toW_add, toW_injective.eq_iff]

lemma lift_toWHom_of (x : WeightedEnsemble X) :
    Algebra.GrothendieckAddGroup.lift toWHom (Algebra.GrothendieckAddGroup.of x) = toW x := by
  have := DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply toWHom) x
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact this

lemma grothendieck_of_sub_of (x y : WeightedEnsemble X) :
    Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y =
      (AddLocalization.mk x ⟨y, AddSubmonoid.mem_top y⟩ :
        Algebra.GrothendieckAddGroup (WeightedEnsemble X)) := by
  simp [Algebra.GrothendieckAddGroup.of, ← AddLocalization.mk_zero_eq_addMonoidOf_mk]

/-- Theorem 3: the linear extension is the Grothendieck group of the weighted ensembles. -/
def grothendieckEquiv :
    Algebra.GrothendieckAddGroup (WeightedEnsemble X) ≃+ LinearExtension ℝ X :=
  AddEquiv.ofBijective (Algebra.GrothendieckAddGroup.lift toWHom) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun g hg ↦ ?_, fun w ↦ ?_⟩
    · induction g using AddLocalization.ind with
      | H m =>
        obtain ⟨x, y, hy⟩ := m
        rw [← grothendieck_of_sub_of, map_sub, lift_toWHom_of, lift_toWHom_of, sub_eq_zero,
          toW_injective.eq_iff] at hg
        dsimp only at hg ⊢
        subst hg
        rw [← grothendieck_of_sub_of, sub_self]
    · obtain ⟨x, y, rfl⟩ := exists_eq_toW_sub_toW w
      exact ⟨Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y, by
        rw [map_sub, lift_toWHom_of, lift_toWHom_of]⟩

@[simp] lemma grothendieckEquiv_of (x : WeightedEnsemble X) :
    grothendieckEquiv (Algebra.GrothendieckAddGroup.of x) = toW x :=
  lift_toWHom_of x

end Convex

end WeightedEnsemble

section Convex

variable {X : Type*} [ConvexSpace ℝ X]

open WeightedEnsemble Differences

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

/-! ### Normal forms (Proposition 5, first part) -/

/-- Proposition 5: every element of the linear extension is `r j(b) - s j(c)` with `r, s ≥ 0`. -/
theorem exists_eq_smul_of_sub_smul_of [Nonempty X] (w : LinearExtension ℝ X) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ ∃ b c : X, w = r • j b - s • j c := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, rfl⟩ := exists_eq_toW_sub_toW w
  cases x with
  | zero =>
    cases y with
    | zero => exact ⟨0, 0, le_rfl, le_rfl, x₀, x₀, by simp⟩
    | pos s hs c => exact ⟨0, s, le_rfl, hs.le, x₀, c, by simp⟩
  | pos r hr b =>
    cases y with
    | zero => exact ⟨r, 0, hr.le, le_rfl, b, x₀, by simp⟩
    | pos s hs c => exact ⟨r, s, hr.le, hs.le, b, c, by simp⟩

/-- Proposition 5: the mass of `r j(b) - s j(c)` is `r - s`. -/
@[simp] lemma mass_smul_of_sub_smul_of (r s : ℝ) (b c : X) : m (r • j b - s • j c) = r - s := by
  simp

/-! ### The space of differences is the kernel of the mass (Theorem 4) -/

lemma diffSubmodule_le_ker_mass : diffSubmodule X ≤ LinearMap.ker m := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp

/-- Theorem 4: the space of differences `V` is the kernel of the mass. -/
theorem diffSubmodule_eq_ker_mass [Nonempty X] : diffSubmodule X = LinearMap.ker m := by
  refine le_antisymm diffSubmodule_le_ker_mass fun w hw ↦ ?_
  obtain ⟨r, s, -, -, b, c, rfl⟩ := exists_eq_smul_of_sub_smul_of w
  rw [LinearMap.mem_ker, mass_smul_of_sub_smul_of, sub_eq_zero] at hw
  subst hw
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, c), rfl⟩)

lemma mem_diffSubmodule_iff [Nonempty X] {w : LinearExtension ℝ X} :
    w ∈ diffSubmodule X ↔ m w = 0 := by
  rw [diffSubmodule_eq_ker_mass, LinearMap.mem_ker]

@[simp] lemma mass_val (v : Differences X) : m (val v) = 0 :=
  diffSubmodule_le_ker_mass (val_mem v)

/-- An element of mass zero as an element of `V`. -/
def Differences.mk' [Nonempty X] (w : LinearExtension ℝ X) (hw : m w = 0) : Differences X :=
  (⟨w, mem_diffSubmodule_iff.2 hw⟩ : diffSubmodule X)

@[simp] lemma Differences.val_mk' [Nonempty X] (w : LinearExtension ℝ X) (hw : m w = 0) :
    val (Differences.mk' w hw) = w := rfl

variable [IsCancellativeConvexSpace ℝ X]

/-- Theorem 4(a): `r (b - c) = s (d - e)` in `V` if and only if the book's relation
`r/(r+s) b + s/(r+s) e = s/(r+s) d + r/(r+s) c` holds. -/
theorem smul_diff_eq_smul_diff_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s)
    {b c d e : X} :
    r • diff b c = s • diff d e ↔
      mix (toI (r / (r + s))) b e = mix (toI (r / (r + s))) c d := by
  have key : r • (j b - j c) = s • (j d - j e) ↔
      (r + s) • j (mix (toI (r / (r + s))) b e) = (r + s) • j (mix (toI (r / (r + s))) c d) := by
    rw [← smul_of_add_smul_of hr hs hrs, ← smul_of_add_smul_of hr hs hrs]
    constructor <;> intro h <;> linear_combination (norm := module) h
  rw [← val_injective.eq_iff, map_smul, map_smul, val_diff, val_diff, key,
    smul_right_inj hrs.ne', LinearExtension.of_injective.eq_iff]

/-! ### Normal forms (Proposition 5, continued) -/

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 5: the affine extension `m⁻¹(1)` consists of the elements
`(1 + s) j(b) - s j(c)`, `s ≥ 0`. -/
theorem mass_eq_one_iff [Nonempty X] {w : LinearExtension ℝ X} :
    m w = 1 ↔ ∃ s : ℝ, 0 ≤ s ∧ ∃ b c : X, w = (1 + s) • j b - s • j c := by
  constructor
  · intro hw
    obtain ⟨r, s, -, hs, b, c, rfl⟩ := exists_eq_smul_of_sub_smul_of w
    rw [mass_smul_of_sub_smul_of] at hw
    exact ⟨s, hs, b, c, by rw [show r = 1 + s by linarith]⟩
  · rintro ⟨s, -, b, c, rfl⟩
    simp

/-- Proposition 5: `(1 + s) j(b) - s j(c) = j(a)` if and only if `b = a ⊕ₛ c`, that is, `c` is a
component of `b` with weight `s/(1+s)` and `a` is what remains. -/
theorem smul_of_sub_smul_of_eq_of_iff {s : ℝ} (hs : 0 ≤ s) {a b c : X} :
    (1 + s) • j b - s • j c = j a ↔ b = dilute s a c := by
  rw [sub_eq_iff_eq_add, ← smul_of_dilute hs, smul_right_inj (by positivity : (1 + s) ≠ 0),
    LinearExtension.of_injective.eq_iff]

/-- Proposition 5: `(1 + s) j(b) - s j(c)` is an ensemble if and only if `c` is a component of
`b` with weight `s/(1+s)`. -/
theorem smul_of_sub_smul_of_mem_range_iff {s : ℝ} (hs : 0 ≤ s) {b c : X} :
    (1 + s) • j b - s • j c ∈ range j ↔ ∃ a, b = dilute s a c := by
  simp only [mem_range, eq_comm (b := (1 + s) • j b - s • j c),
    smul_of_sub_smul_of_eq_of_iff hs]

omit [IsCancellativeConvexSpace ℝ X] in
/-- Splitting a sum into its positive and negative parts. -/
lemma sum_smul_eq_sub {ι M : Type*} [AddCommGroup M] [Module ℝ M] (t : Finset ι) (r : ι → ℝ)
    (g : ι → M) :
    ∑ i ∈ t, r i • g i = ∑ i ∈ t with 0 < r i, r i • g i - ∑ i ∈ t with r i < 0, (-r i) • g i := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · linarith
  · simp
  · simp
  · rw [le_antisymm (not_lt.1 h1) (not_lt.1 h2)]; simp

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 5: a formal affine combination `Σᵢ rᵢ j(eᵢ)`, `Σᵢ rᵢ = 1`, with a negative
coefficient is `(1 + s) j(b) - s j(c)`, with `s = Σ_{rᵢ < 0} |rᵢ|`, `b` the mixture of the `eᵢ`
with `rᵢ > 0` and `c` the mixture of the others. -/
theorem sum_smul_of_eq_finMix {ι : Type*} {t : Finset ι} {r : ι → ℝ} (e : ι → X)
    (h1 : ∑ i ∈ t, r i = 1) (hneg : ∃ i ∈ t, r i < 0) :
    ∃ (hP : 0 < ∑ i ∈ t with 0 < r i, r i) (hN : 0 < ∑ i ∈ t with r i < 0, -r i),
      ∑ i ∈ t, r i • j (e i) =
        (1 + ∑ i ∈ t with r i < 0, -r i) •
            j (finMix r e {i ∈ t | 0 < r i} (fun i hi ↦ (Finset.mem_filter.1 hi).2.le) hP) -
          (∑ i ∈ t with r i < 0, -r i) •
            j (finMix (fun i ↦ -r i) e {i ∈ t | r i < 0}
              (fun i hi ↦ by linarith [(Finset.mem_filter.1 hi).2]) hN) := by
  have hsum : ∑ i ∈ t with 0 < r i, r i = 1 + ∑ i ∈ t with r i < 0, -r i := by
    have := sum_smul_eq_sub t r (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    linarith
  obtain ⟨i₀, hi₀, hr₀⟩ := hneg
  have hN : 0 < ∑ i ∈ t with r i < 0, -r i :=
    Finset.sum_pos' (fun i hi ↦ by linarith [(Finset.mem_filter.1 hi).2])
      ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hr₀⟩, by linarith⟩
  have hP : 0 < ∑ i ∈ t with 0 < r i, r i := by linarith
  refine ⟨hP, hN, ?_⟩
  rw [of_finMix, of_finMix, ← hsum, Finset.smul_sum, Finset.smul_sum, sum_smul_eq_sub t r]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> rw [smul_smul] <;> congr 1 <;>
    field_simp

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 5: the ensembles are the elements of mass one that are weighted ensembles. -/
theorem range_of_eq : range j = {w | m w = 1} ∩ range (toW : WeightedEnsemble X → _) := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨by simp, pos 1 one_pos a, toW_pos_one a⟩
  · rintro ⟨hw, x, rfl⟩
    rw [mem_ofPred_eq, mass_toW] at hw
    cases x with
    | zero => exact absurd hw (by simp)
    | pos r hr b =>
      rw [weight_pos] at hw
      subst hw
      exact ⟨b, (toW_pos_one b).symm⟩

/-! ### Origins as coordinates (Proposition 6) -/

omit [IsCancellativeConvexSpace ℝ X] in
lemma mass_sub_mass_smul_of (a : X) (w : LinearExtension ℝ X) : m (w - m w • j a) = 0 := by
  simp

/-- Proposition 6: an origin `a` gives the coordinates
`θ_a(w) = (w - m(w) j(a), m(w)) : W ≃ V × ℝ`. -/
def originEquiv (a : X) : LinearExtension ℝ X ≃ₗ[ℝ] Differences X × ℝ :=
  have : Nonempty X := ⟨a⟩
  { toFun w := (Differences.mk' (w - m w • j a) (mass_sub_mass_smul_of a w), m w)
    invFun p := val p.1 + p.2 • j a
    map_add' w w' := Prod.ext (val_injective (by simp [add_smul]; abel)) (map_add _ _ _)
    map_smul' t w := Prod.ext (val_injective (by simp [smul_sub, smul_smul])) (map_smul _ _ _)
    left_inv w := by simp
    right_inv p := Prod.ext (val_injective (by simp)) (by simp) }

omit [IsCancellativeConvexSpace ℝ X] in
@[simp] lemma originEquiv_snd (a : X) (w : LinearExtension ℝ X) :
    (originEquiv a w).2 = m w := rfl

omit [IsCancellativeConvexSpace ℝ X] in
lemma val_originEquiv_fst (a : X) (w : LinearExtension ℝ X) :
    val (originEquiv a w).1 = w - m w • j a := rfl

omit [IsCancellativeConvexSpace ℝ X] in
@[simp] lemma originEquiv_symm_apply (a : X) (v : Differences X) (t : ℝ) :
    (originEquiv a).symm (v, t) = val v + t • j a := rfl

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 6: `θ_a ∘ j = j_a`, the book's embedding `b ↦ (ι_a(b), 1)`, with
`ι_a(b) = b - a`. -/
@[simp] lemma originEquiv_of (a b : X) : originEquiv a (j b) = (diff b a, 1) :=
  Prod.ext (val_injective (by simp [val_originEquiv_fst])) (by simp)

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 6: `θ_a` maps `V` onto `V × {0}`. -/
@[simp] lemma originEquiv_val (a : X) (v : Differences X) : originEquiv a (val v) = (v, 0) :=
  Prod.ext (val_injective (by simp [val_originEquiv_fst])) (by simp)

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 6: `θ_a` maps the affine extension `m⁻¹(1)` onto `V × {1}`. -/
lemma originEquiv_mem_iff (a : X) (w : LinearExtension ℝ X) :
    m w = 1 ↔ (originEquiv a w).2 = 1 := Iff.rfl

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 6: a change of origin is `θ_b ∘ θ_a⁻¹ (v, t) = (v + t ι_b(a), t)`. -/
theorem originEquiv_symm_trans (a b : X) (v : Differences X) (t : ℝ) :
    originEquiv b ((originEquiv a).symm (v, t)) = (v + t • diff a b, t) := by
  refine Prod.ext (val_injective ?_) (by simp)
  simp

/-! ### The universal property (Proposition 7) -/

omit [IsCancellativeConvexSpace ℝ X] in
/-- A map into a module that respects mixing respects all finite convex combinations. -/
lemma map_sConvexComb_of_mix' {M : Type*} [AddCommGroup M] [Module ℝ M] {F : X → M}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
    (w : StdSimplex ℝ X) : F w.sConvexComb = w.weights.sum fun x r ↦ r • F x := by
  let : ConvexSpace ℝ M := .ofModule
  have : IsModuleConvexSpace ℝ M := .of_module
  have hA : IsAffineMap ℝ F := IsAffineMap.of_convexCombPair fun s t hs ht hst x y ↦ by
    rw [mix_eq_convexCombPair, hF, convexCombPair_eq_sum, coe_symm_eq]
    congr 2
    change 1 - s = t
    linarith
  simpa [iConvexComb_eq_sum] using hA.map_iConvexComb w id

section Universal

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Proposition 7: the linear extension `F̃ : W → M` of a map `F` that respects mixing. -/
def extendLinear (F : X → M)
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b) :
    LinearExtension ℝ X →ₗ[ℝ] M :=
  LinearExtension.lift F (map_sConvexComb_of_mix' hF)

variable {F : X → M} (hF : ∀ (p : I) (a b : X), F (mix p a b) = (p : ℝ) • F a + (σ p : ℝ) • F b)
include hF

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 7: `F̃ ∘ j = F`. -/
@[simp] lemma extendLinear_of (b : X) : extendLinear F hF (j b) = F b :=
  LinearExtension.lift_of _ _ b

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 7: `F̃(r j(b) - s j(c)) = r F(b) - s F(c)`. -/
lemma extendLinear_smul_of_sub_smul_of (r s : ℝ) (b c : X) :
    extendLinear F hF (r • j b - s • j c) = r • F b - s • F c := by
  simp

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 7: the linear extension is unique. -/
theorem eq_extendLinear {g : LinearExtension ℝ X →ₗ[ℝ] M} (hg : ∀ b, g (j b) = F b) :
    g = extendLinear F hF :=
  LinearExtension.eq_lift _ _ hg

end Universal

omit [IsCancellativeConvexSpace ℝ X] in
/-- The mass is the linear extension of the constant quantity `1`. -/
lemma mass_eq_extendLinear :
    m = extendLinear (fun _ : X ↦ (1 : ℝ)) (fun p _ _ ↦ by simp) :=
  eq_extendLinear _ fun b ↦ by simp

section Map

variable {Y : Type*} [ConvexSpace ℝ Y] {T : X → Y}
  (hT : ∀ (p : I) (a b : X), T (mix p a b) = mix p (T a) (T b))

omit [IsCancellativeConvexSpace ℝ X] in
include hT in
lemma of_comp_mix (p : I) (a b : X) :
    j (T (mix p a b)) = (p : ℝ) • j (T a) + (σ p : ℝ) • j (T b) := by
  rw [hT, of_mix]

/-- Proposition 7: a map that preserves mixtures extends to a linear map `W → W'`. -/
def mapW : LinearExtension ℝ X →ₗ[ℝ] LinearExtension ℝ Y :=
  extendLinear (fun a ↦ LinearExtension.of ℝ (T a)) (of_comp_mix hT)

omit [IsCancellativeConvexSpace ℝ X] in
@[simp] lemma mapW_of (b : X) : mapW hT (j b) = LinearExtension.of ℝ (T b) :=
  extendLinear_of _ b

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 7: the extension of a mixture preserving map preserves the mass. -/
theorem mass_mapW (w : LinearExtension ℝ X) :
    LinearExtension.mass ℝ Y (mapW hT w) = m w := by
  have : (LinearExtension.mass ℝ Y).comp (mapW hT) = m :=
    LinearExtension.linearMap_ext fun b ↦ by simp
  exact DFunLike.congr_fun this w

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 7: the extension of a mixture preserving map is unique. -/
theorem eq_mapW {g : LinearExtension ℝ X →ₗ[ℝ] LinearExtension ℝ Y}
    (hg : ∀ b, g (j b) = LinearExtension.of ℝ (T b)) : g = mapW hT :=
  eq_extendLinear _ hg

end Map

/-! ### Rooted differences (Proposition 8) -/

/-- The cone `K_a = {r (b - a) | r ≥ 0}` of differences rooted at `a`. -/
def rootedCone (a : X) : Set (Differences X) := {v | ∃ r : ℝ, 0 ≤ r ∧ ∃ b, v = r • diff b a}

/-- `a` is an internal point: every ensemble is a component of `a`. -/
def IsInternal (a : X) : Prop := ∀ c : X, ∃ p : I, 0 < (p : ℝ) ∧ ∃ d : X, a = mix p c d

omit [IsCancellativeConvexSpace ℝ X] in
lemma zero_mem_rootedCone (a : X) : (0 : Differences X) ∈ rootedCone a :=
  ⟨0, le_rfl, a, by simp⟩

omit [IsCancellativeConvexSpace ℝ X] in
lemma smul_mem_rootedCone {a : X} {t : ℝ} (ht : 0 ≤ t) {v : Differences X}
    (hv : v ∈ rootedCone a) : t • v ∈ rootedCone a := by
  obtain ⟨r, hr, b, rfl⟩ := hv
  exact ⟨t * r, mul_nonneg ht hr, b, by rw [smul_smul]⟩

omit [IsCancellativeConvexSpace ℝ X] in
lemma add_mem_rootedCone {a : X} {u v : Differences X} (hu : u ∈ rootedCone a)
    (hv : v ∈ rootedCone a) : u + v ∈ rootedCone a := by
  obtain ⟨r, hr, b, rfl⟩ := hu
  obtain ⟨s, hs, c, rfl⟩ := hv
  rcases (add_nonneg hr hs).eq_or_lt with h | h
  · have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    simpa [hr0, hs0] using zero_mem_rootedCone a
  · refine ⟨r + s, h.le, mix (toI (r / (r + s))) b c, ?_⟩
    rw [smul_diff_add_smul_diff hr hs h, mix_self]

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 8(b): `K_a` is a convex cone. -/
theorem convex_rootedCone (a : X) : Convex ℝ (rootedCone a) :=
  fun _ hu _ hv _ _ hα hβ _ ↦ add_mem_rootedCone (smul_mem_rootedCone hα hu)
    (smul_mem_rootedCone hβ hv)

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 8(b): `K_a` spans `V`. -/
theorem span_rootedCone (a : X) : Submodule.span ℝ (rootedCone a) = ⊤ := by
  have : Nonempty X := ⟨a⟩
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨r, hr, b, c, rfl⟩ := exists_eq_smul_diff v
  rw [← diff_sub_diff b c a, smul_sub]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨r, hr, b, rfl⟩)
    (Submodule.subset_span ⟨r, hr, c, rfl⟩)

omit [IsCancellativeConvexSpace ℝ X] in
/-- Proposition 8(a): `v ∈ K_a` if and only if `j(a) + ε v` is an ensemble for some `ε > 0`. -/
theorem mem_rootedCone_iff {a : X} {v : Differences X} :
    v ∈ rootedCone a ↔ ∃ ε : ℝ, 0 < ε ∧ j a + ε • val v ∈ range j := by
  constructor
  · rintro ⟨r, hr, b, rfl⟩
    have h1r : (0 : ℝ) < 1 + r := by linarith
    have h1 : r / (1 + r) ≤ 1 := (div_le_one h1r).2 (by linarith)
    refine ⟨(1 + r)⁻¹, inv_pos.2 h1r, mix (toI (r / (1 + r))) b a, ?_⟩
    rw [of_mix, coe_symm_eq, coe_toI (div_nonneg hr h1r.le) h1, map_smul, val_diff, smul_smul,
      div_eq_inv_mul]
    module
  · rintro ⟨ε, hε, b, hb⟩
    refine ⟨ε⁻¹, (inv_pos.2 hε).le, b, val_injective ?_⟩
    rw [map_smul, val_diff, hb, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

/-- Proposition 8(c): `K_a = V` if and only if `a` is an internal point. -/
theorem rootedCone_eq_univ_iff {a : X} : rootedCone a = univ ↔ IsInternal a := by
  constructor
  · intro h c
    obtain ⟨r, hr, d, hd⟩ : diff a c ∈ rootedCone a := by rw [h]; trivial
    rw [diff_eq_smul_diff_iff hr] at hd
    refine ⟨toI (1 + r)⁻¹, by rw [coe_toI_inv hr]; positivity, d, ?_⟩
    have : dilute r a a = a := by rw [dilute, mix_self]
    rw [← dilute, ← hd, this]
  · intro h
    have : Nonempty X := ⟨a⟩
    have key : ∀ c, diff a c ∈ rootedCone a := fun c ↦ by
      obtain ⟨p, hp, d, hd⟩ := h c
      refine ⟨(1 - (p : ℝ)) / p, div_nonneg (by linarith [p.2.2]) hp.le, d, val_injective ?_⟩
      have ht : (1 - (p : ℝ)) / p * p = 1 - p := by field_simp
      have ha := congrArg j hd
      rw [of_mix, coe_symm_eq] at ha
      rw [map_smul, val_diff, val_diff, ha]
      generalize (1 - (p : ℝ)) / p = t at ht ⊢
      linear_combination (norm := module) (-ht) • (j d - j c)
    refine eq_univ_iff_forall.2 fun v ↦ ?_
    obtain ⟨r, hr, b, c, rfl⟩ := exists_eq_smul_diff v
    rw [← diff_sub_diff b c a, smul_sub, sub_eq_add_neg, ← smul_neg, neg_diff]
    exact add_mem_rootedCone ⟨r, hr, b, rfl⟩ (smul_mem_rootedCone hr (key c))

end Convex

end EnsembleSpace
