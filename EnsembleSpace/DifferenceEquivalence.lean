/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Differences
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Equivalence of ensemble differences

The chapter *Ensemble spaces* of *Assumptions of Physics* builds the vector space of an ensemble
space from formal differences `r (b - a)`, with a fixed origin `a` and a real coefficient `r`. Two
differences are equivalent, `r (b - a) ∼ s (c - a)`, if for some `k` the affine combinations

`1/(r + s + k) (r b + s a + k a)` and `1/(r + s + k) (s c + r a + k a)`

are the same ensemble. We show that this is the equality `r (b - a) = s (c - a)` in the space `V` of
differences (`EnsembleSpace.Differences`), so the book's vector space is `V`, and derive the book's
properties of the relation (`pm-es-ensDiffProps`).

## Main definitions

* `EnsembleSpace.DiffAgree a r b s c k`: the condition for one `k`;
* `EnsembleSpace.DiffEquiv a r b s c`: the equivalence `r (b - a) ∼ s (c - a)`.

## Main results

* `EnsembleSpace.diffEquiv_iff`: `r (b - a) ∼ s (c - a)` if and only if they are equal in `V`;
* `EnsembleSpace.DiffAgree.of_exists`: the condition does not depend on `k`;
* `EnsembleSpace.equivalence_diffEquiv`: an equivalence relation;
* `EnsembleSpace.DiffEquiv.collinear`, `EnsembleSpace.diffEquiv_iff_exists`,
  `EnsembleSpace.diffEquiv_zero_iff`, `EnsembleSpace.diffEquiv_mix`,
  `EnsembleSpace.DiffEquiv.mul_right`: the five properties.

## Implementation notes

The book takes an internal point as the origin `a`. This is not needed here: for `r ≠ 0` the choice
`k = -s` gives the affine combination `b`, which always exists.
-/

@[expose] public noncomputable section

open Convexity unitInterval

namespace EnsembleSpace

local notation "j" => LinearExtension.of ℝ

variable {X : Type*} [ConvexSpace ℝ X] {a b c d : X} {r s t k : ℝ}

/-- The book's condition for `r (b - a) ∼ s (c - a)` with the number `k`: the affine combinations
`1/(r + s + k) (r b + s a + k a)` and `1/(r + s + k) (s c + r a + k a)` exist and are equal. -/
def DiffAgree (a : X) (r : ℝ) (b : X) (s : ℝ) (c : X) (k : ℝ) : Prop :=
  r + s + k ≠ 0 ∧ ∃ e : X, (r + s + k)⁻¹ • (r • j b + s • j a + k • j a) = j e ∧
    (r + s + k)⁻¹ • (s • j c + r • j a + k • j a) = j e

/-- The equivalence `r (b - a) ∼ s (c - a)` of ensemble differences with the origin `a`. -/
def DiffEquiv (a : X) (r : ℝ) (b : X) (s : ℝ) (c : X) : Prop := ∃ k, DiffAgree a r b s c k

lemma smul_diff_eq_iff :
    r • diff b a = s • diff c a ↔ r • (j b - j a) = s • (j c - j a) := by
  rw [← Differences.val_injective.eq_iff, map_smul, map_smul, val_diff, val_diff]

lemma DiffAgree.smul_diff_eq (h : DiffAgree a r b s c k) : r • diff b a = s • diff c a := by
  obtain ⟨hk, e, h₁, h₂⟩ := h
  have h := (smul_right_injective _ (inv_ne_zero hk)) (h₁.trans h₂.symm)
  rw [smul_diff_eq_iff]
  linear_combination (norm := module) h

/-- For equal differences the condition holds for all `k ≠ -(r + s)` for which the first affine
combination exists. -/
lemma diffAgree_of_smul_diff_eq (h : r • diff b a = s • diff c a) (hk : r + s + k ≠ 0)
    (he : ∃ e : X, (r + s + k)⁻¹ • (r • j b + s • j a + k • j a) = j e) :
    DiffAgree a r b s c k := by
  obtain ⟨e, he⟩ := he
  refine ⟨hk, e, he, ?_⟩
  rw [smul_diff_eq_iff] at h
  rw [← he]
  congr 1
  linear_combination (norm := module) -h

/-- **The choice of `k`.** If the condition holds for some `k`, it holds for all `k' ≠ -(r + s)` for
which the affine combination exists. -/
theorem DiffAgree.of_exists (h : DiffAgree a r b s c k) {k' : ℝ} (hk : r + s + k' ≠ 0)
    (he : ∃ e : X, (r + s + k')⁻¹ • (r • j b + s • j a + k' • j a) = j e) :
    DiffAgree a r b s c k' :=
  diffAgree_of_smul_diff_eq h.smul_diff_eq hk he

/-- **The book's equivalence is equality in the space of differences.** -/
theorem diffEquiv_iff : DiffEquiv a r b s c ↔ r • diff b a = s • diff c a := by
  refine ⟨fun ⟨_, h⟩ ↦ h.smul_diff_eq, fun h ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨1 - s, diffAgree_of_smul_diff_eq h (by simp) ⟨a, ?_⟩⟩
    rw [show 0 + s + (1 - s) = 1 by ring, inv_one]
    module
  · refine ⟨-s, diffAgree_of_smul_diff_eq h (by simpa) ⟨b, ?_⟩⟩
    rw [show r + s + -s = r by ring, neg_smul, add_neg_cancel_right, inv_smul_smul₀ hr]

/-- **Difference equivalence is an equivalence relation** on the pairs `(r, b)`, which stand for
`r (b - a)`. -/
theorem equivalence_diffEquiv (a : X) :
    Equivalence fun u v : ℝ × X ↦ DiffEquiv a u.1 u.2 v.1 v.2 := by
  simp only [diffEquiv_iff]
  exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-! ### Properties of the equivalence -/

/-- **Property 1**: if `r (b - a) ∼ s (c - a)` with `r, s ≠ 0`, then `a`, `b` and `c` are on the
same line. -/
theorem DiffEquiv.collinear (h : DiffEquiv a r b s c) (hr : r ≠ 0) :
    Collinear ℝ {j a, j b, j c} := by
  rw [diffEquiv_iff, smul_diff_eq_iff] at h
  rw [collinear_iff_of_mem (p₀ := j a) (by simp)]
  refine ⟨j c - j a, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    vadd_eq_add]
  refine ⟨⟨0, by simp⟩, ⟨r⁻¹ * s, ?_⟩, ⟨1, by simp⟩⟩
  rw [mul_smul, ← h, inv_smul_smul₀ hr, sub_add_cancel]

variable [IsCancellativeConvexSpace ℝ X]

/-- **Property 2**: for `r ≠ 0` and `a ≠ b`, the differences equivalent to `r (b - a)` are the
`(r + l) (c - a)` where `c` is the affine combination `r/(r + l) b + l/(r + l) a`. -/
theorem diffEquiv_iff_exists (hr : r ≠ 0) (hab : a ≠ b) :
    DiffEquiv a r b s c ↔
      ∃ l, r + l ≠ 0 ∧ s = r + l ∧ (r / (r + l)) • j b + (l / (r + l)) • j a = j c := by
  rw [diffEquiv_iff, smul_diff_eq_iff]
  constructor
  · intro h
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_smul, smul_eq_zero, sub_eq_zero] at h
      exact h.elim hr fun h ↦ hab (LinearExtension.of_injective (R := ℝ) h).symm
    refine ⟨s - r, by simpa, by ring, ?_⟩
    rw [add_sub_cancel]
    refine smul_right_injective _ hs ?_
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs]
    linear_combination (norm := module) h
  · rintro ⟨l, hl, rfl, h⟩
    rw [← h, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hl,
      mul_div_cancel₀ _ hl]
    module

/-- **Property 3**: the differences equivalent to `0 (b - a)` are the `0 (e - a)` and the
`r (a - a)`. -/
theorem diffEquiv_zero_iff : DiffEquiv a 0 b s c ↔ s = 0 ∨ c = a := by
  rw [diffEquiv_iff, smul_diff_eq_iff, zero_smul, eq_comm, smul_eq_zero, sub_eq_zero,
    (LinearExtension.of_injective (R := ℝ)).eq_iff]

omit [IsCancellativeConvexSpace ℝ X] in
/-- **Property 4**: `r (b - a) ∼ r/p ((p b + p̄ a) - a)` for `p ∈ (0, 1]`. -/
theorem diffEquiv_mix {p : I} (hp : 0 < (p : ℝ)) : DiffEquiv a r b (r / p) (mix p b a) := by
  rw [diffEquiv_iff, diff_mix_left, diff_self, smul_zero, add_zero, smul_smul,
    div_mul_cancel₀ _ hp.ne']

omit [IsCancellativeConvexSpace ℝ X] in
/-- **Property 5**: scalar multiplication respects the equivalence. -/
theorem DiffEquiv.mul_right (h : DiffEquiv a r b s c) (t : ℝ) :
    DiffEquiv a (r * t) b (s * t) c := by
  rw [diffEquiv_iff] at h ⊢
  rw [mul_comm r, mul_comm s, mul_smul, mul_smul, h]

end EnsembleSpace
