/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Cancellative convex spaces embed into vector spaces

A convex space `X` over an ordered field `R` is *cancellative* if `s • x + t • z = s • y + t • z`
with `s > 0` forces `x = y`. We show that this is exactly the condition for `X` to embed into an
`R`-module by a map that sends convex combinations to the corresponding weighted sums
(Stone, 1949).

The module is the *linear extension* `LinearExtension R X`: the free module `X →₀ R` modulo the
differences `c • (w - v)`, `c > 0`, of two finitely supported probability distributions `w`, `v`
on `X` with the same convex combination. These differences form a submodule, so no closure under
linear combinations is needed, and an equation `single x 1 - single y 1 = c • (w - v)` can be
read directly as an equation between two convex combinations, which cancellation reduces to
`x = y`.

## Main definitions

* `Convexity.IsCancellativeConvexSpace R X`: the cancellation property.
* `Convexity.LinearExtension R X`: the linear extension of a convex space.
* `Convexity.LinearExtension.of`: the canonical map `X → LinearExtension R X`.
* `Convexity.LinearExtension.lift`: the linear map induced by a map into a module that respects
  convex combinations.
* `Convexity.LinearExtension.mass`: the linear functional that is `1` on `X`.

## Main results

* `Convexity.LinearExtension.of_sConvexComb`: `of` sends convex combinations to weighted sums.
* `Convexity.LinearExtension.of_injective`: `of` is injective if `X` is cancellative.
* `Convexity.LinearExtension.span_range_of`, `Convexity.LinearExtension.eq_lift`: `X` spans the
  linear extension, so `lift f` is the only linear map extending `f`.
* `Convexity.isCancellativeConvexSpace_iff_exists_injective`: a convex space is cancellative if
  and only if it embeds into a module in a way that respects convex combinations.

## References

* M. H. Stone, *Postulates for the barycentric calculus*, Ann. Mat. Pura Appl. 29 (1949)
  25–30, Theorem 2.
* V. Capraro, T. Fritz, *On the axiomatization of convex subsets of Banach spaces*,
  Proc. Amer. Math. Soc. 141 (2013) 2127–2135, arXiv:1105.1270.
-/

@[expose] public noncomputable section

universe u v w

open Finsupp

namespace Convexity

section Def

variable (R : Type u) (X : Type v) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
  [ConvexSpace R X]

/-- A convex space is cancellative if a common component can be cancelled from two binary
convex combinations: `s • x + t • z = s • y + t • z` with `s > 0` implies `x = y`. -/
class IsCancellativeConvexSpace : Prop where
  cancel {s t : R} (hs : 0 < s) (ht : 0 ≤ t) (hst : s + t = 1) {x y z : X} :
    convexCombPair s t hs.le ht hst x z = convexCombPair s t hs.le ht hst y z → x = y

end Def

variable {R : Type u} {X : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [ConvexSpace R X]

namespace LinearExtension

variable (R X) in
/-- The differences `c • (w - v)`, `c > 0`, of two probability distributions with the same convex
combination, together with `0`. They form a submodule of `X →₀ R`. -/
def kernel : Submodule R (X →₀ R) where
  carrier := {f | f = 0 ∨ ∃ (w v : StdSimplex R X) (c : R),
    0 < c ∧ w.sConvexComb = v.sConvexComb ∧ f = c • (w.weights - v.weights)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro f g (rfl | ⟨w₁, v₁, c₁, hc₁, h₁, rfl⟩) (rfl | ⟨w₂, v₂, c₂, hc₂, h₂, rfl⟩)
    · simp
    · simpa using Or.inr ⟨w₂, v₂, c₂, hc₂, h₂, rfl⟩
    · simpa using Or.inr ⟨w₁, v₁, c₁, hc₁, h₁, rfl⟩
    · right
      have hc : 0 < c₁ + c₂ := add_pos hc₁ hc₂
      have hst : c₁ / (c₁ + c₂) + c₂ / (c₁ + c₂) = 1 := by field_simp
      have hs : 0 ≤ c₁ / (c₁ + c₂) := div_nonneg hc₁.le hc.le
      have ht : 0 ≤ c₂ / (c₁ + c₂) := div_nonneg hc₂.le hc.le
      refine ⟨convexCombPair _ _ hs ht hst w₁ w₂, convexCombPair _ _ hs ht hst v₁ v₂, c₁ + c₂,
        hc, by simp [sConvexComb_convexCombPair, h₁, h₂], ?_⟩
      have h₁' : (c₁ + c₂) * (c₁ / (c₁ + c₂)) = c₁ := by field_simp
      have h₂' : (c₁ + c₂) * (c₂ / (c₁ + c₂)) = c₂ := by field_simp
      simp only [StdSimplex.weights_convexCombPair, smul_sub, smul_add, smul_smul, h₁', h₂']
      module
  smul_mem' := by
    rintro a f (rfl | ⟨w, v, c, hc, h, rfl⟩)
    · simp
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact Or.inr ⟨v, w, -a * c, mul_pos (neg_pos.2 ha) hc, h.symm, by
        simp only [smul_smul, smul_sub]; module⟩
    · simp
    · exact Or.inr ⟨w, v, a * c, mul_pos ha hc, h, by simp [smul_smul]⟩

lemma single_sub_mem_kernel (w : StdSimplex R X) :
    Finsupp.single w.sConvexComb 1 - w.weights ∈ kernel R X :=
  Or.inr ⟨.single w.sConvexComb, w, 1, one_pos, by simp, by simp⟩

end LinearExtension

variable (R X) in
/-- The linear extension of a convex space: the free module on `X` modulo the relations that
identify a point with each of its representations as a convex combination. -/
abbrev LinearExtension : Type (max u v) := (X →₀ R) ⧸ LinearExtension.kernel R X

namespace LinearExtension

/-- The linear extension carries the convex structure of weighted sums. -/
instance : ConvexSpace R (LinearExtension R X) := .ofModule

instance : IsModuleConvexSpace R (LinearExtension R X) := .of_module

variable (R) in
/-- The canonical map of a convex space into its linear extension. -/
def of (x : X) : LinearExtension R X :=
  Submodule.Quotient.mk (p := kernel R X) (Finsupp.single x 1)

lemma mk_eq_sum (f : X →₀ R) :
    (Submodule.Quotient.mk (p := kernel R X) f : LinearExtension R X) =
      f.sum fun x r ↦ r • of R x := by
  conv_lhs => rw [← f.sum_single]
  rw [← Submodule.mkQ_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  rw [of, ← Submodule.mkQ_apply, ← map_smul, Finsupp.smul_single_one]

/-- `of` sends a convex combination to the corresponding weighted sum. -/
lemma of_sConvexComb (w : StdSimplex R X) :
    of R w.sConvexComb = w.weights.sum fun x r ↦ r • of R x := by
  rw [← mk_eq_sum]
  exact (Submodule.Quotient.eq _).2 (single_sub_mem_kernel w)

lemma isAffineMap_of : IsAffineMap R (of R : X → LinearExtension R X) where
  map_sConvexComb w := by
    rw [of_sConvexComb, sConvexComb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]

/-- In a cancellative convex space the canonical map into the linear extension is injective. -/
theorem of_injective [IsCancellativeConvexSpace R X] :
    Function.Injective (of R : X → LinearExtension R X) := by
  intro x y hxy
  rcases (Submodule.Quotient.eq _).1 hxy with h | ⟨w, v, c, hc, hwv, h⟩
  · exact (Finsupp.single_left_inj one_ne_zero).1 (sub_eq_zero.1 h)
  -- `single x + c • v = single y + c • w`: normalize and take convex combinations.
  have h1c : 0 < 1 + c := by linarith
  have hs : 0 < (1 + c)⁻¹ := inv_pos.2 h1c
  have ht : 0 ≤ c * (1 + c)⁻¹ := mul_nonneg hc.le hs.le
  have hst : (1 + c)⁻¹ + c * (1 + c)⁻¹ = 1 := by field_simp
  have key : convexCombPair _ _ hs.le ht hst (StdSimplex.single x) v =
      convexCombPair _ _ hs.le ht hst (StdSimplex.single y) w := by
    rw [← StdSimplex.weights_inj]
    simp only [StdSimplex.weights_convexCombPair, StdSimplex.weights_single]
    linear_combination (norm := module) (1 + c)⁻¹ • h
  have := congrArg sConvexComb key
  simp only [sConvexComb_convexCombPair, sConvexComb_single, hwv] at this
  exact IsCancellativeConvexSpace.cancel hs ht hst this

section lift

variable {M : Type w} [AddCommGroup M] [Module R M]

/-- A map into a module that sends convex combinations to weighted sums factors linearly through
the linear extension. -/
def lift (f : X → M)
    (hf : ∀ w : StdSimplex R X, f w.sConvexComb = w.weights.sum fun x r ↦ r • f x) :
    LinearExtension R X →ₗ[R] M :=
  (kernel R X).liftQ (Finsupp.linearCombination R f) <| by
    rintro g (rfl | ⟨w, v, c, -, h, rfl⟩)
    · simp
    · rw [LinearMap.mem_ker, map_smul, map_sub, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply, ← hf, ← hf, h, sub_self, smul_zero]

@[simp]
lemma lift_of (f : X → M)
    (hf : ∀ w : StdSimplex R X, f w.sConvexComb = w.weights.sum fun x r ↦ r • f x) (x : X) :
    lift f hf (of R x) = f x := by
  simp [lift, of, Submodule.liftQ_apply]

variable (R X) in
/-- The image of `of` spans the linear extension. -/
lemma span_range_of : Submodule.span R (Set.range (of R : X → LinearExtension R X)) = ⊤ := by
  refine eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [mk_eq_sum]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Two linear maps on the linear extension that agree on `X` are equal. -/
@[ext]
lemma linearMap_ext {f g : LinearExtension R X →ₗ[R] M} (h : ∀ x, f (of R x) = g (of R x)) :
    f = g :=
  LinearMap.ext_on_range (span_range_of R X) h

/-- The universal property: `lift f hf` is the only linear map that restricts to `f`. -/
lemma eq_lift (f : X → M)
    (hf : ∀ w : StdSimplex R X, f w.sConvexComb = w.weights.sum fun x r ↦ r • f x)
    {g : LinearExtension R X →ₗ[R] M} (hg : ∀ x, g (of R x) = f x) : g = lift f hf :=
  linearMap_ext fun x ↦ by rw [hg, lift_of]

end lift

variable (R X) in
/-- The *mass* of an element of the linear extension: the linear functional that is `1` on
`X`. -/
def mass : LinearExtension R X →ₗ[R] R :=
  lift (fun _ ↦ 1) fun w ↦ by simp [w.total]

@[simp]
lemma mass_of (x : X) : mass R X (of R x) = 1 := lift_of _ _ x

end LinearExtension

/-- A convex space is cancellative if and only if it embeds into a module by a map that sends
convex combinations to weighted sums (Stone, 1949). -/
theorem isCancellativeConvexSpace_iff_exists_injective :
    IsCancellativeConvexSpace R X ↔
      ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module R V) (f : X → V),
        Function.Injective f ∧
          ∀ w : StdSimplex R X, f w.sConvexComb = w.weights.sum fun x r ↦ r • f x := by
  refine ⟨fun _ ↦ ⟨LinearExtension R X, inferInstance, inferInstance, LinearExtension.of R,
    LinearExtension.of_injective, LinearExtension.of_sConvexComb⟩, ?_⟩
  rintro ⟨V, _, _, f, hinj, hf⟩
  refine ⟨fun {s t} hs ht hst x y z h ↦ hinj ?_⟩
  have hpair : ∀ a b : X, f (convexCombPair s t hs.le ht hst a b) = s • f a + t • f b := by
    intro a b
    classical
    simp [convexCombPair, hf, Finsupp.sum_add_index', add_smul]
  have := congrArg f h
  rw [hpair, hpair, add_left_inj] at this
  simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using congrArg (s⁻¹ • ·) this

end Convexity
