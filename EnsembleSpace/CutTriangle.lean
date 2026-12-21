/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.Submodel
public import EnsembleSpace.SubspaceLattice

/-!
# The subspaces of the cut triangle

The *cut triangle* of the book (chapter *Ensemble spaces*, `pm-es-cutTriangle`) is the set of the
probability distributions on three outcomes in which the first outcome has at most the probability
one half. It is a trapezoid with the vertices `e₂`, `e₃`, `a = (e₁ + e₂) / 2` and
`b = (e₁ + e₃) / 2`. It is an ensemble space, as a convex subset of a classical space. The book uses
it as a counterexample in the section *Orthogonal and separate subspaces*:

* the lattice of the orthogonal subspaces is not orthomodular: the subspace `{e₃}` is contained in
  the side `B3` from `e₃` to `b`, but the only orthogonal subspace in `B3 ∩ {e₃}ᗮ` is empty;
* a separate subspace need not be convex: `{a, e₃}` is one.

## Main definitions

* `EnsembleSpace.CutTriangle`: the ensemble space.

## Main results

* `EnsembleSpace.CutTriangle.orthogonal_iff`;
* `EnsembleSpace.CutTriangle.not_isOrthomodular`;
* `EnsembleSpace.CutTriangle.isSeparateSubspace_diagonal`,
  `EnsembleSpace.CutTriangle.not_isConvexSet_diagonal`.
-/

@[expose] public noncomputable section

open Convexity Set unitInterval

namespace EnsembleSpace

/-- The distributions on three outcomes in which the outcome `0` has at most the probability
one half. -/
def cutTriangle : Set (StdSimplex ℝ (Fin 3)) := {x | x.weights 0 ≤ 1 / 2}

lemma isConvexSet_cutTriangle : IsConvexSet ℝ cutTriangle :=
  isConvexSet_iff_mix_mem.2 fun p x (hx : x.weights 0 ≤ 1 / 2) y (hy : y.weights 0 ≤ 1 / 2) ↦ by
    change (mix p x y).weights 0 ≤ 1 / 2
    rw [FiniteClassical.weights_mix_apply]
    nlinarith [p.2.1, (σ p).2.1, coe_add_coe_symm p]

/-- **The cut triangle.** -/
def CutTriangle : Type := cutTriangle

namespace CutTriangle

instance : ConvexSpace ℝ CutTriangle := ConvexSpace.subtype _ isConvexSet_cutTriangle

instance : TopologicalSpace CutTriangle := instTopologicalSpaceSubtype

/-- The probability of the outcome `i`. -/
def prob (x : CutTriangle) (i : Fin 3) : ℝ := x.1.weights i

/-- The point with the probabilities `u`, `v`, `w`. -/
def mk (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1) (hu' : u ≤ 1 / 2) :
    CutTriangle :=
  ⟨FiniteClassical.ofFun ![u, v, w] (by intro i; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using h), by
      change (FiniteClassical.ofFun _ _ _).weights 0 ≤ 1 / 2
      simpa using hu'⟩

section mk

variable {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1) (hu' : u ≤ 1 / 2)

@[simp] lemma prob_mk_zero : prob (mk u v w hu hv hw h hu') 0 = u := by simp [prob, mk]

@[simp] lemma prob_mk_one : prob (mk u v w hu hv hw h hu') 1 = v := by simp [prob, mk]

@[simp] lemma prob_mk_two : prob (mk u v w hu hv hw h hu') 2 = w := by simp [prob, mk]

end mk

/-- The vertex `e₂`. -/
def e₂ : CutTriangle := mk 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

/-- The vertex `e₃`. -/
def e₃ : CutTriangle := mk 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

/-- The vertex `a = (e₁ + e₂) / 2`. -/
def a : CutTriangle := mk (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

/-- The vertex `b = (e₁ + e₃) / 2`. -/
def b : CutTriangle := mk (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

instance : Nonempty CutTriangle := ⟨e₂⟩

instance : EnsembleSpace CutTriangle :=
  have : Nonempty cutTriangle := inferInstanceAs (Nonempty CutTriangle)
  EnsembleSpace.subtype _ isConvexSet_cutTriangle

lemma ext {x y : CutTriangle} (h : ∀ i, prob x i = prob y i) : x = y :=
  Subtype.ext (StdSimplex.ext (Finsupp.ext h))

lemma prob_nonneg (x : CutTriangle) (i : Fin 3) : 0 ≤ prob x i := x.1.weights_nonneg i

lemma prob_zero_le (x : CutTriangle) : prob x 0 ≤ 1 / 2 := x.2

lemma prob_sum (x : CutTriangle) : prob x 0 + prob x 1 + prob x 2 = 1 := by
  have := x.1.total_of_fintype
  rwa [Fin.sum_univ_three] at this

lemma prob_mix (p : I) (x y : CutTriangle) (i : Fin 3) :
    prob (mix p x y) i = p * prob x i + σ p * prob y i := by
  have : (mix p x y).1 = mix p x.1 y.1 := val_mix_subtype _ isConvexSet_cutTriangle p x y
  rw [prob, this, FiniteClassical.weights_mix_apply]
  rfl

/-- Two points are orthogonal if and only if their supports are disjoint. -/
theorem orthogonal_iff {x y : CutTriangle} :
    Orthogonal x y ↔ ∀ i, prob x i = 0 ∨ prob y i = 0 := by
  have : Nonempty cutTriangle := inferInstanceAs (Nonempty CutTriangle)
  exact (orthogonal_subtype_iff _ isConvexSet_cutTriangle x y).trans FiniteClassical.orthogonal_iff

/-! ### The orthogonal subspaces -/

/-- **The orthogonal subspaces of the cut triangle do not form an orthomodular lattice.** The
subspace `U = {e₃}` is contained in the side `W = B3`, but `W ∩ Uᗮ` is empty. -/
theorem not_isOrthomodular : ¬ IsOrthomodular CutTriangle := by
  have hU : orthogonalSet ({e₃} : Set CutTriangle) = {x | prob x 2 = 0} := by
    ext x
    simp [mem_orthogonalSet, orthogonal_iff, Fin.forall_fin_succ, e₃]
  have hU' : orthogonalSet {x : CutTriangle | prob x 2 = 0} = {e₃} := by
    ext x
    rw [mem_orthogonalSet, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h₁ := (orthogonal_iff.1 (h a (by simp [a]))) 0
      have h₂ := (orthogonal_iff.1 (h a (by simp [a]))) 1
      simp only [a, prob_mk_zero, prob_mk_one, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at h₁ h₂
      have := prob_sum x
      refine ext fun i ↦ ?_
      fin_cases i <;> simp [e₃] <;> linarith
    · rintro rfl y (hy : prob y 2 = 0)
      refine orthogonal_iff.2 fun i ↦ ?_
      fin_cases i <;> simp [e₃, hy]
  have hW : orthogonalSet {x : CutTriangle | prob x 1 = 0} = {e₂} := by
    ext x
    rw [mem_orthogonalSet, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h₁ := (orthogonal_iff.1 (h b (by simp [b]))) 0
      have h₂ := (orthogonal_iff.1 (h b (by simp [b]))) 2
      simp only [b, prob_mk_zero, prob_mk_two, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at h₁ h₂
      have := prob_sum x
      refine ext fun i ↦ ?_
      fin_cases i <;> simp [e₂] <;> linarith
    · rintro rfl y (hy : prob y 1 = 0)
      refine orthogonal_iff.2 fun i ↦ ?_
      fin_cases i <;> simp [e₂, hy]
  have hW' : orthogonalSet ({e₂} : Set CutTriangle) = {x | prob x 1 = 0} := by
    ext x
    simp [mem_orthogonalSet, orthogonal_iff, Fin.forall_fin_succ, e₂]
  intro h
  have h₁ := h {e₃} {x | prob x 1 = 0} (by rw [IsOrthogonalSubspace, hU, hU'])
    (by rw [IsOrthogonalSubspace, hW, hW']) (by simp [e₃])
  have h₂ : {x : CutTriangle | prob x 1 = 0} ∩ orthogonalSet {e₃} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨(hx : prob x 1 = 0), hx'⟩ ↦ ?_
    rw [hU] at hx'
    have hx'' : prob x 2 = 0 := hx'
    linarith [prob_sum x, prob_zero_le x]
  rw [h₂, union_empty, hU, hU'] at h₁
  have h₃ : b ∈ ({e₃} : Set CutTriangle) := h₁ ▸ (by simp [b])
  have := congrArg (prob · 0) (mem_singleton_iff.1 h₃)
  simp [b, e₃] at this

/-! ### A separate subspace that is not convex -/

/-- `c` is a component of `x` if a positive multiple of `c` can be subtracted from `x`. -/
lemma isComponent_of_le {c x : CutTriangle} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : ∀ i, t * prob c i ≤ prob x i) (h' : prob x 0 - t * prob c 0 ≤ (1 - t) / 2) :
    IsComponent c x := by
  have h1 : 0 < 1 - t := by linarith
  have hx := prob_sum x
  have hc := prob_sum c
  refine ⟨⟨t, ht₀.le, ht₁.le⟩, ht₀, mk ((prob x 0 - t * prob c 0) / (1 - t))
    ((prob x 1 - t * prob c 1) / (1 - t)) ((prob x 2 - t * prob c 2) / (1 - t))
    (div_nonneg (sub_nonneg.2 (h 0)) h1.le) (div_nonneg (sub_nonneg.2 (h 1)) h1.le)
    (div_nonneg (sub_nonneg.2 (h 2)) h1.le) ?_ ?_, ext fun i ↦ ?_⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq h1.ne']
    linear_combination hx - t * hc
  · rw [div_le_iff₀ h1]
    linarith
  · rw [prob_mix, coe_symm_eq]
    change prob x i = t * prob c i + (1 - t) * _
    fin_cases i <;> simp <;> field_simp <;> ring

/-- A component vanishes where the point vanishes. -/
lemma prob_eq_zero_of_isComponent {c x : CutTriangle} (h : IsComponent c x) {i : Fin 3}
    (hi : prob x i = 0) : prob c i = 0 := by
  obtain ⟨p, hp, y, rfl⟩ := h
  rw [prob_mix] at hi
  nlinarith [mul_nonneg p.2.1 (prob_nonneg c i), mul_nonneg (σ p).2.1 (prob_nonneg y i),
    prob_nonneg c i]

/-- A component of a point on the side `AB` is on this side. -/
lemma prob_zero_eq_of_isComponent {c x : CutTriangle} (h : IsComponent c x)
    (hx : prob x 0 = 1 / 2) : prob c 0 = 1 / 2 := by
  obtain ⟨p, hp, y, rfl⟩ := h
  rw [prob_mix] at hx
  nlinarith [mul_nonneg p.2.1 (sub_nonneg.2 (prob_zero_le c)),
    mul_nonneg (σ p).2.1 (sub_nonneg.2 (prob_zero_le y)), coe_add_coe_symm p, prob_zero_le c]

/-- **The two opposite vertices `a` and `e₃` form a separate subspace.** -/
theorem isSeparateSubspace_diagonal : IsSeparateSubspace ({a, e₃} : Set CutTriangle) := by
  -- `e₂` and `b` are separate from `a` and `e₃`
  have key {x y : CutTriangle} (h : ∀ c, IsComponent c x → IsComponent c y → False) :
      Separate x y := fun hxy ↦ by
    obtain ⟨c, h₁, h₂⟩ := hasCommonComponent_iff.1 hxy
    exact h c h₁ h₂
  have he₂ : e₂ ∈ separateSet ({a, e₃} : Set CutTriangle) := by
    rintro x (rfl | rfl)
    · refine key fun c h₁ h₂ ↦ ?_
      have h₃ := prob_zero_eq_of_isComponent h₁ (by simp [a])
      have h₄ := prob_eq_zero_of_isComponent h₂ (i := 0) (by simp [e₂])
      linarith
    · refine key fun c h₁ h₂ ↦ ?_
      have h₃ := prob_eq_zero_of_isComponent h₁ (i := 1) (by simp [e₃])
      have h₄ := prob_eq_zero_of_isComponent h₂ (i := 0) (by simp [e₂])
      have h₅ := prob_eq_zero_of_isComponent h₂ (i := 2) (by simp [e₂])
      linarith [prob_sum c]
  have hb : b ∈ separateSet ({a, e₃} : Set CutTriangle) := by
    rintro x (rfl | rfl)
    · refine key fun c h₁ h₂ ↦ ?_
      have h₃ := prob_eq_zero_of_isComponent h₁ (i := 2) (by simp [a])
      have h₄ := prob_eq_zero_of_isComponent h₂ (i := 1) (by simp [b])
      linarith [prob_sum c, prob_zero_le c]
    · refine key fun c h₁ h₂ ↦ ?_
      have h₃ := prob_eq_zero_of_isComponent h₁ (i := 0) (by simp [e₃])
      have h₄ := prob_zero_eq_of_isComponent h₂ (by simp [b])
      linarith
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ (hy x hx).symm)
  have hs := prob_sum x
  have h₀ := prob_nonneg x 0
  have h₁ := prob_nonneg x 1
  have h₂ := prob_nonneg x 2
  have h₃ := prob_zero_le x
  -- `e₂` is not a component of `x`, nor is `b`
  have hx₁ : prob x 1 = 0 ∨ prob x 0 = 1 / 2 := by
    by_contra! h
    have h₁' := h₁.lt_of_ne' h.1
    have h₃' := h₃.lt_of_ne h.2
    obtain ⟨t, ht₀, ht₁, ht₂⟩ : ∃ t, 0 < t ∧ t ≤ prob x 1 / 2 ∧ t ≤ 1 / 2 - prob x 0 :=
      ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    refine hx e₂ he₂ (IsComponent.hasCommonComponent
      (isComponent_of_le ht₀ (by linarith) (fun i ↦ ?_) ?_))
    · fin_cases i <;> simp [e₂] <;> linarith
    · simp only [e₂, prob_mk_zero]
      linarith
  have hx₂ : prob x 2 = 0 ∨ prob x 0 = 0 := by
    by_contra! h
    have h₂' := h₂.lt_of_ne' h.1
    have h₀' := h₀.lt_of_ne' h.2
    obtain ⟨t, ht₀, ht₁, ht₂⟩ : ∃ t, 0 < t ∧ t ≤ prob x 2 ∧ t ≤ prob x 0 :=
      ⟨_, lt_min h₂' h₀', min_le_left _ _, min_le_right _ _⟩
    refine hx b hb (IsComponent.hasCommonComponent
      (isComponent_of_le ht₀ (by linarith) (fun i ↦ ?_) ?_))
    · fin_cases i <;> simp [b] <;> linarith
    · simp only [b, prob_mk_zero]
      linarith
  rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
  · linarith
  · refine .inr (ext fun i ↦ ?_)
    fin_cases i <;> simp [e₃] <;> linarith
  · refine .inl (ext fun i ↦ ?_)
    fin_cases i <;> simp [a] <;> linarith
  · linarith

/-- **This separate subspace is not convex.** -/
theorem not_isConvexSet_diagonal : ¬ IsConvexSet ℝ ({a, e₃} : Set CutTriangle) := fun h ↦ by
  rcases isConvexSet_iff_mix_mem.1 h half a (by simp) e₃ (by simp) with h | h
  · have := congrArg (prob · 0) h
    simp only [prob_mix, a, e₃, prob_mk_zero, coe_half, coe_symm_half] at this
    norm_num at this
  · have := congrArg (prob · 0) (mem_singleton_iff.1 h)
    simp only [prob_mix, a, e₃, prob_mk_zero, coe_half, coe_symm_half] at this
    norm_num at this

end CutTriangle

end EnsembleSpace
