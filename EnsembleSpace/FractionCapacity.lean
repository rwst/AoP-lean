/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ConvexSupremum
public import EnsembleSpace.Fraction
public import EnsembleSpace.MixtureComplete
public import EnsembleSpace.OrthogonalHull
import EnsembleSpace.SigmaHull

/-!
# Fraction capacity

The book's section *Fraction capacity* (chapter *Ensemble spaces*). The *fraction capacity* of a set
`A` of ensembles with respect to an ensemble `e` is the largest part of `e` that can be prepared
with mixtures of elements of `A`. It is the supremum of the weights `p` in `e = p a + p̄ b` with `a`
in the convex hull of `A` and any ensemble `b`. In a classical space, and for the ensembles that a
measurement leaves in a quantum space, it is the probability of an event.

The fraction capacity is increasing, continuous from below and subadditive, but not additive over
disjoint sets. It is additive over orthogonal sets that are parts of a decomposition of `e`. The
reason is that a component `p a` of `e = p a + p̄ b` with `b ⊥ A` is the largest part of `e` that
`A` can give. Suppose that `e = q c + q̄ d` with `c` in the hull of `A`. Mix a small amount `t` of
`e` into `b`. For small `t` the entropy gained by adding the amounts `t p` and `t q` of something
orthogonal to `b` is `- t p log t` and `- t q log t`, up to terms of order `t`. By concavity the
first is not smaller than the second, so `q ≤ p`.

In some cases there is a shorter proof. If a nonnegative function `F` of the ensembles respects
mixing and is one on `A`, then the fraction capacity of `A` with respect to `e` is at most `F(e)`.

## Main definitions

* `EnsembleSpace.fractionCapacity e A`: the fraction capacity, with values in `[0, ∞]`.

## Main results

* `EnsembleSpace.fraction_eq_one_iff`, `EnsembleSpace.fraction_eq_zero_iff`;
* `EnsembleSpace.fractionCapacity_injective`: the fraction capacity determines the ensemble;
* `EnsembleSpace.fractionCapacity_le_one`, `EnsembleSpace.monotone_fractionCapacity`,
  `EnsembleSpace.fractionCapacity_union_le`, `EnsembleSpace.tendsto_fractionCapacity`,
  `EnsembleSpace.fractionCapacity_iUnion_le`;
* `EnsembleSpace.fractionCapacity_eq_of_orthogonal`: maximality of orthogonal components;
* `EnsembleSpace.OrthogonalSets.fractionCapacity_add_eq_one`,
  `EnsembleSpace.OrthogonalSets.fractionCapacity_union`: additivity over orthogonal sets;
* `EnsembleSpace.fractionCapacity_le_of_affine`: the bound by an affine function;
* `EnsembleSpace.fractionCapacity_sigmaHull`: in a mixture complete space whose entropy is bounded
  below, a set and its `σ`-hull have the same fraction capacity.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval
open scoped ENNReal

namespace EnsembleSpace

/-! ### The fraction capacity -/

section Convex

variable {X : Type*} [ConvexSpace ℝ X] {e a b : X} {A B : Set X}

/-- The fraction of `a` with respect to `e` is zero if and only if `a` is not a component of `e`. -/
theorem fraction_eq_zero_iff : fraction e a = 0 ↔ ¬ IsComponent a e := by
  refine ⟨fun h ⟨p, hp, b, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := le_fraction p a b
    rw [← hb, h] at this
    exact hp.not_ge this
  · refine le_antisymm (not_lt.1 fun h₀ ↦ h ?_) (fraction_nonneg e a)
    obtain ⟨p, hp, b, hb⟩ := exists_of_lt_fraction h₀
    exact ⟨p, hp, b, hb⟩

/-- **The fraction capacity** of a set `A` of ensembles with respect to `e`: the supremum of the
fractions, with respect to `e`, of the elements of the convex hull of `A`, and `0` for the empty
set. It is a convex supremum. -/
def fractionCapacity (e : X) (A : Set X) : ℝ≥0∞ :=
  convexSupremum (fun a ↦ ENNReal.ofReal (fraction e a)) 0 A

/-- The fraction capacity is the supremum of the weights with which the elements of the hull of `A`
are components of `e`. -/
lemma fractionCapacity_le_iff {c : ℝ≥0∞} : fractionCapacity e A ≤ c ↔
    ∀ a ∈ convexHull ℝ A, ∀ (p : I) (b : X), e = mix p a b → ENNReal.ofReal p ≤ c := by
  rw [fractionCapacity, convexSupremum_le_iff, and_iff_right zero_le]
  refine forall₂_congr fun a _ ↦ ⟨fun h p b hb ↦ ?_, fun h ↦ ?_⟩
  · refine (ENNReal.ofReal_le_ofReal ?_).trans h
    rw [hb]
    exact le_fraction p a b
  · refine le_of_forall_lt fun r hr ↦ ?_
    have hr' : r ≠ ∞ := (hr.trans ENNReal.ofReal_lt_top).ne
    rw [ENNReal.lt_ofReal_iff_toReal_lt hr'] at hr
    obtain ⟨p, hp, b, hb⟩ := exists_of_lt_fraction hr
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hr').2 hp).trans_le (h p b hb)

lemma le_fractionCapacity (ha : a ∈ convexHull ℝ A) (p : I) (h : e = mix p a b) :
    ENNReal.ofReal p ≤ fractionCapacity e A := fractionCapacity_le_iff.1 le_rfl a ha p b h

lemma fraction_le_fractionCapacity (ha : a ∈ convexHull ℝ A) :
    ENNReal.ofReal (fraction e a) ≤ fractionCapacity e A :=
  le_convexSupremum (f := fun a ↦ ENNReal.ofReal (fraction e a)) ha

@[simp] lemma fractionCapacity_empty : fractionCapacity e ∅ = 0 := convexSupremum_empty

@[simp] lemma fractionCapacity_singleton :
    fractionCapacity e {a} = ENNReal.ofReal (fraction e a) := by
  refine le_antisymm (convexSupremum_le_iff.2 ⟨zero_le, fun x hx ↦ ?_⟩)
    (fraction_le_fractionCapacity (subset_convexHull_self rfl))
  rw [convexHull_singleton, mem_singleton_iff] at hx
  rw [hx]

@[simp] lemma fractionCapacity_convexHull :
    fractionCapacity e (convexHull ℝ A) = fractionCapacity e A := convexSupremum_convexHull A

/-- **The fraction capacity is at most one.** -/
theorem fractionCapacity_le_one : fractionCapacity e A ≤ 1 :=
  fractionCapacity_le_iff.2 fun _ _ p _ _ ↦ ENNReal.ofReal_le_one.2 p.2.2

/-- An ensemble in the hull of `A` can be prepared entirely with elements of `A`. -/
lemma fractionCapacity_eq_one (h : e ∈ convexHull ℝ A) : fractionCapacity e A = 1 :=
  le_antisymm fractionCapacity_le_one (by simpa using le_fractionCapacity h 1 (mix_one e e).symm)

/-- The fraction capacity of `A` is zero if and only if no mixture of elements of `A` is a component
of `e`. -/
lemma fractionCapacity_eq_zero_iff :
    fractionCapacity e A = 0 ↔ ∀ a ∈ convexHull ℝ A, ¬ IsComponent a e := by
  rw [← nonpos_iff_eq_zero, fractionCapacity_le_iff]
  refine forall₂_congr fun a _ ↦ ⟨fun h ⟨p, hp, b, hb⟩ ↦ ?_, fun h p b hb ↦ ?_⟩
  · exact (ENNReal.ofReal_pos.2 hp).not_ge (h p b hb)
  · rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    exact not_lt.1 fun hp ↦ h ⟨p, hp, b, hb⟩

/-- **The fraction capacity is increasing.** -/
theorem monotone_fractionCapacity (e : X) : Monotone (fractionCapacity e) :=
  monotone_convexSupremum

/-- **The fraction capacity is continuous from below.** -/
theorem tendsto_fractionCapacity (e : X) {A : ℕ → Set X} (hA : Monotone A) :
    Tendsto (fun i ↦ fractionCapacity e (A i)) atTop (𝓝 (fractionCapacity e (⋃ i, A i))) :=
  tendsto_convexSupremum hA

/-- A bound for the fraction capacity: `F` respects mixing, is nonnegative, and is one on `A`. -/
theorem fractionCapacity_le_of_affine {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) (h₀ : ∀ x, 0 ≤ F x)
    (hA : ∀ a ∈ A, F a = 1) (e : X) : fractionCapacity e A ≤ ENNReal.ofReal (F e) := by
  have hconv : convexHull ℝ A ⊆ {a | F a = 1} :=
    convexHull_min hA <| isConvexSet_iff_mix_mem.2 fun p a (ha : F a = 1) b (hb : F b = 1) ↦ by
      rw [mem_ofPred_eq, hF, ha, hb, mul_one, mul_one, coe_add_coe_symm]
  refine fractionCapacity_le_iff.2 fun a ha p b hb ↦ ENNReal.ofReal_le_ofReal ?_
  rw [hb, hF, show F a = 1 from hconv ha, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (σ p).2.1 (h₀ b))

variable [IsCancellativeConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ

/-- If `a` has the weight `q` in `x` and `x` has the weight `p` in `e`, then `a` has the weight
`p q` in `e`. The rest is made of the other parts. -/
lemma exists_mix_mix_eq (p q : I) (a c b : X) :
    ∃ r : I, mix p (mix q a c) b = mix (p * q) a (mix r c b) := by
  have hp₀ := p.2.1
  have hp₁ := p.2.2
  have hq₀ := q.2.1
  have hq₁ := q.2.2
  have hpq : (p : ℝ) * q ≤ 1 := (p * q).2.2
  rcases hpq.eq_or_lt with h | h
  · have h1 : (p : ℝ) = 1 := by nlinarith
    have h2 : (q : ℝ) = 1 := by nlinarith
    obtain rfl : p = 1 := Subtype.ext h1
    obtain rfl : q = 1 := Subtype.ext h2
    exact ⟨1, by simp⟩
  · have h' : 0 < 1 - (p : ℝ) * q := by linarith
    have hr : (toI (p * (1 - q) / (1 - p * q)) : ℝ) = p * (1 - q) / (1 - p * q) :=
      coe_toI (div_nonneg (mul_nonneg hp₀ (by linarith)) h'.le)
        ((div_le_one h').2 (by nlinarith))
    refine ⟨toI (p * (1 - q) / (1 - p * q)), LinearExtension.of_injective (R := ℝ) ?_⟩
    simp only [of_mix, coe_symm_eq, hr, Set.Icc.coe_mul]
    match_scalars <;> field_simp
    ring

/-- **The fraction capacity is subadditive.** -/
theorem fractionCapacity_union_le (e : X) (A B : Set X) :
    fractionCapacity e (A ∪ B) ≤ fractionCapacity e A + fractionCapacity e B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  refine fractionCapacity_le_iff.2 fun x hx p y he ↦ ?_
  obtain ⟨q, a, ha, b, hb, rfl⟩ := (mem_convexHull_union_iff_mix hA hB).1 hx
  obtain ⟨r, h₁⟩ := exists_mix_mix_eq p q a b y
  obtain ⟨s, h₂⟩ := exists_mix_mix_eq p (σ q) b a y
  rw [← mix_symm] at h₂
  calc ENNReal.ofReal p
      = ENNReal.ofReal ((p * q : I) : ℝ) + ENNReal.ofReal ((p * σ q : I) : ℝ) := by
        rw [← ENNReal.ofReal_add (p * q : I).2.1 (p * σ q : I).2.1, Set.Icc.coe_mul,
          Set.Icc.coe_mul, ← mul_add, coe_add_coe_symm, mul_one]
    _ ≤ _ := add_le_add (le_fractionCapacity ha _ (he.trans h₁))
        (le_fractionCapacity hb _ (he.trans h₂))

/-- **The fraction capacity is countably subadditive.** So it is an outer measure on the set of
ensembles. -/
theorem fractionCapacity_iUnion_le (e : X) (A : ℕ → Set X) :
    fractionCapacity e (⋃ i, A i) ≤ ∑' i, fractionCapacity e (A i) :=
  convexSupremum_iUnion_le_tsum (fractionCapacity_union_le e) A

end Convex

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {e a b : X}
  {A B C : Set X}

/-- **The fraction of `a` with respect to `e` is one if and only if `e = a`.** A component of weight
`p` has at most the mixing distance `1 - p` from `e`. -/
theorem fraction_eq_one_iff : fraction e a = 1 ↔ e = a := by
  refine ⟨fun h ↦ (eq_of_mixingDistance_eq_zero (le_antisymm ?_ (mixingDistance_nonneg _ _))).symm,
    by rintro rfl; simp⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨p, hp, b, rfl⟩ := exists_of_lt_fraction (h ▸ sub_lt_self 1 hε)
  refine (mixingDistance_mix_self_le p a b).trans_lt ?_
  rw [coe_symm_eq]
  linarith

/-- **The fraction capacity determines the ensemble.** -/
theorem fractionCapacity_injective : Function.Injective (fractionCapacity (X := X)) := by
  intro a b h
  have := congrFun h {a}
  rw [fractionCapacity_singleton, fractionCapacity_singleton, fraction_self, ENNReal.ofReal_one,
    eq_comm, ENNReal.ofReal_eq_one, fraction_eq_one_iff] at this
  exact this.symm

/-! ### Orthogonal components -/

/-- The estimate behind the maximality of orthogonal components: for small `t` the binary entropy of
`t p` is `- t p log t` up to terms of order `t`. -/
private lemma le_of_forall_binEntropy_le {p q K : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, q * binEntropy t + t * K ≤ binEntropy (t * p)) : q ≤ p := by
  have hlog {u : ℝ} (hu : u < 1) : 0 ≤ u → negMulLog (1 - u) ≤ u := fun _ ↦ by
    have := one_sub_inv_le_log_of_pos (sub_pos.2 hu)
    rw [negMulLog]
    nlinarith [mul_inv_cancel₀ (sub_pos.2 hu).ne', sub_pos.2 hu]
  -- the inequality for `t = exp (-M)`, divided by `t`
  have key (M : ℝ) (hM : 0 < M) : (q - p) * M ≤ negMulLog p + p - K := by
    have ht₀ := exp_pos (-M)
    have ht₁ : exp (-M) < 1 := exp_lt_one_iff.2 (by linarith)
    have htp : exp (-M) * p < 1 := by nlinarith
    have h₁ := h _ ⟨ht₀, ht₁⟩
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_mul] at h₁
    have h₂ : negMulLog (exp (-M)) = exp (-M) * M := by simp [negMulLog]
    have h₃ := hlog htp (by positivity)
    have h₄ : 0 ≤ q * negMulLog (1 - exp (-M)) :=
      mul_nonneg hq (negMulLog_nonneg (by linarith) (by linarith))
    rw [h₂] at h₁
    refine le_of_mul_le_mul_left ?_ ht₀
    nlinarith
  by_contra! hpq
  have hd : 0 < q - p := sub_pos.2 hpq
  have h₁ := key ((|negMulLog p + p - K| + 1) / (q - p)) (by positivity)
  rw [mul_div_cancel₀ _ hd.ne'] at h₁
  linarith [le_abs_self (negMulLog p + p - K)]

/-- If `e = p a + p̄ b = q c + q̄ d` and `b` is orthogonal to `a` and `c`, then `q ≤ p`. -/
theorem le_of_mix_eq_mix {c d : X} {p q : I} (h : mix p a b = mix q c d) (hab : Orthogonal a b)
    (hcb : Orthogonal c b) : (q : ℝ) ≤ p := by
  refine le_of_forall_binEntropy_le p.2.1 p.2.2 q.2.1 (K := q * entropy c + σ q * entropy d -
    p * entropy a - σ p * entropy b) fun t ht ↦ ?_
  lift t to I using ⟨ht.1.le, ht.2.le⟩
  -- mix the amount `t` of `e` into `b`, in the two ways
  have h₁ : mix (t * p) a b = mix q (mix t c b) (mix t d b) := by
    have h' := congrArg (LinearExtension.of ℝ) h
    refine LinearExtension.of_injective (R := ℝ) ?_
    simp only [of_mix, coe_symm_eq, Set.Icc.coe_mul] at h' ⊢
    linear_combination (norm := module) (t : ℝ) • h'
  have h₂ := entropy_mix_ge q (mix t c b) (mix t d b)
  rw [← h₁, hab, hcb] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (entropy_mix_ge t d b) (σ q).2.1
  simp only [coe_symm_eq, Set.Icc.coe_mul] at h₂ h₃ ⊢
  linarith

/-- **Maximality of orthogonal components**: if `e = p a + p̄ b` with `a` in the hull of `A` and `b`
orthogonal to `A`, then `p` is the fraction capacity of `A`. -/
theorem fractionCapacity_eq_of_orthogonal {p : I} (ha : a ∈ convexHull ℝ A)
    (hb : ∀ x ∈ A, Orthogonal x b) (he : e = mix p a b) :
    fractionCapacity e A = ENNReal.ofReal p := by
  have h : ∀ x ∈ convexHull ℝ A, Orthogonal x b := fun x hx ↦
    OrthogonalSets.convexHull (B := {b}) (fun x hx _ hy ↦ hy ▸ hb x hx) x hx b
      (subset_convexHull_self rfl)
  exact le_antisymm (fractionCapacity_le_iff.2 fun c hc q d hd ↦
    ENNReal.ofReal_le_ofReal (le_of_mix_eq_mix (he.symm.trans hd) (h a ha) (h c hc)))
    (le_fractionCapacity ha p he)

private lemma ofReal_add_ofReal_symm (p : I) : ENNReal.ofReal p + ENNReal.ofReal (σ p) = 1 := by
  rw [← ENNReal.ofReal_add p.2.1 (σ p).2.1, coe_add_coe_symm, ENNReal.ofReal_one]

/-- **Additivity over two orthogonal sets** that together give `e`. -/
theorem OrthogonalSets.fractionCapacity_add_eq_one (h : OrthogonalSets A B)
    (he : e ∈ Convexity.convexHull ℝ (A ∪ B)) :
    fractionCapacity e A + fractionCapacity e B = 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [empty_union] at he
    rw [fractionCapacity_empty, zero_add, fractionCapacity_eq_one he]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [union_empty] at he
    rw [fractionCapacity_empty, add_zero, fractionCapacity_eq_one he]
  obtain ⟨p, a, ha, b, hb, rfl⟩ := (mem_convexHull_union_iff_mix hA hB).1 he
  have h' := h.convexHull
  rw [fractionCapacity_eq_of_orthogonal ha (fun x hx ↦ h' x (subset_convexHull_self hx) b hb) rfl,
    fractionCapacity_eq_of_orthogonal hb
      (fun x hx ↦ h'.symm x (subset_convexHull_self hx) a ha) (mix_symm p a b),
    ofReal_add_ofReal_symm]

/-- **Additivity over orthogonal sets**: for three pairwise orthogonal sets `A`, `B`, `C` that
together give `e`, the fraction capacity of `A ∪ B` is the sum of those of `A` and `B`. With `C = ∅`
this is the case of two sets, where all is equal to one. -/
theorem OrthogonalSets.fractionCapacity_union (hAB : OrthogonalSets A B) (hAC : OrthogonalSets A C)
    (hBC : OrthogonalSets B C) (he : e ∈ Convexity.convexHull ℝ (A ∪ B ∪ C)) :
    fractionCapacity e (A ∪ B) = fractionCapacity e A + fractionCapacity e B := by
  refine le_antisymm (fractionCapacity_union_le e A B) ?_
  -- `cap A + cap (B ∪ C) = 1`, `cap B + cap (A ∪ C) = 1`, `cap C + cap (A ∪ B) = 1`
  have hC : fractionCapacity e (A ∪ B) + fractionCapacity e C = 1 :=
    OrthogonalSets.fractionCapacity_add_eq_one
      (fun x hx c hc ↦ hx.elim (fun h ↦ hAC x h c hc) fun h ↦ hBC x h c hc) he
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  rcases C.eq_empty_or_nonempty with rfl | hC'
  · rw [fractionCapacity_empty, add_zero] at hC
    rw [union_empty] at he
    rw [hC, hAB.fractionCapacity_add_eq_one he]
  obtain ⟨p, x, hx, c, hc, rfl⟩ :=
    (mem_convexHull_union_iff_mix (hA.mono subset_union_left) hC').1 he
  obtain ⟨q, a, ha, b, hb, rfl⟩ := (mem_convexHull_union_iff_mix hA hB).1 hx
  have h₁ {S T : Set X} (h : OrthogonalSets S T) {s t : X} (hs : s ∈ S)
      (ht : t ∈ Convexity.convexHull ℝ T) : Orthogonal s t :=
    h.convexHull s (subset_convexHull_self hs) t ht
  have h₂ {s t u : X} (r : I) (ht : Orthogonal s t) (hu : Orthogonal s u) :
      Orthogonal s (mix r t u) :=
    isConvexSet_iff_mix_mem.1 (isConvexSet_orthogonalSet {s}) r _ (by simpa [mem_orthogonalSet]) _
      (by simpa [mem_orthogonalSet]) s rfl
  obtain ⟨r, h₃⟩ := exists_mix_mix_eq p q a b c
  obtain ⟨s, h₄⟩ := exists_mix_mix_eq p (σ q) b a c
  rw [← mix_symm] at h₄
  rw [fractionCapacity_eq_of_orthogonal ha
      (fun x hx ↦ h₂ r (h₁ hAB hx hb) (h₁ hAC hx hc)) h₃,
    fractionCapacity_eq_of_orthogonal hb
      (fun x hx ↦ h₂ s (h₁ hAB.symm hx ha) (h₁ hBC hx hc)) h₄,
    ← ENNReal.ofReal_add (p * q : I).2.1 (p * σ q : I).2.1, Set.Icc.coe_mul,
    Set.Icc.coe_mul, ← mul_add, coe_add_coe_symm, mul_one]
  exact le_fractionCapacity hx p rfl

/-! ### The `σ`-hull -/

/-- **In a mixture complete space whose entropy is bounded below, a set and its `σ`-hull have the
same fraction capacity.** The rest of an infinite mixture after finitely many terms converges in
such a space. So the infinite mixture contains its partial mixtures with weights that tend to
one. -/
theorem fractionCapacity_sigmaHull (hX : MixtureComplete X) {s₀ : ℝ} (hs₀ : ∀ x : X, s₀ ≤ entropy x)
    (e : X) (A : Set X) : fractionCapacity e (sigmaHull A) = fractionCapacity e A := by
  refine le_antisymm (fractionCapacity_le_iff.2 fun m hm p b he ↦ ?_)
    (monotone_fractionCapacity e (subset_sigmaHull A))
  rw [(isSigmaConvex_sigmaHull A).isConvexSet.convexHull_eq_self, sigmaHull_eq] at hm
  obtain ⟨w, x, hx, hm⟩ := hm
  have h (n : ℕ) : ENNReal.ofReal (p * w.P n) ≤ fractionCapacity e A := by
    obtain ⟨t, ht⟩ := w.exists_hasMixture_comp hX hs₀ hm (addRightEmbedding (n + 1))
    have ht' : (w.rest n).HasMixture (Weights.restEns x n) t := ht.congr fun k ↦ by
      rw [Weights.partialMix_comp, Weights.partialMix_rest]
    have h₁ := w.eq_mix_of_hasMixture_rest hm n ht'
    obtain ⟨r, h₂⟩ := exists_mix_mix_eq p (toI (w.P n)) (w.partialMix x n) t b
    rw [← h₁, ← he] at h₂
    have := le_fractionCapacity (A := A) (finMix_mem .convexHull _ _ fun i _ _ ↦
      subset_convexHull_self (hx i)) _ h₂
    rwa [Set.Icc.coe_mul, coe_toI (w.P_pos n).le (w.P_le_one n)] at this
  refine le_of_tendsto' (x := atTop) ?_ h
  have := (w.tendsto_P.const_mul (p : ℝ))
  rw [mul_one] at this
  exact (ENNReal.continuous_ofReal.tendsto _).comp this

end EnsembleSpace
