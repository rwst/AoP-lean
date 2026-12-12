/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic

/-!
# The mixing distance

The mixing distance of the note on ensemble space completeness
(`book-problems/ES4/ES4.tex`, Definition 1 and Proposition 2). Write
`a ⊕ₖ c = (1/(1+k)) a + (k/(1+k)) c` for the mixture in which `a` and `c` are selected in the
proportion `1 : k`. If `a ⊕ₖ c = b ⊕ₖ d`, the difference between `a` and `b` is hidden by adding
`k` times as many other preparations. The mixing distance is the least such dilution,

  `D(a, b) = inf {k ∈ [0, 1] | a ⊕ₖ c = b ⊕ₖ d for some c, d}`.

Everything in this file uses the convex structure only (the axiom of mixture); the entropy
enters in `EnsembleSpace.MixingDistanceEntropy`, where `D` is shown to be a metric.

## Main definitions

* `EnsembleSpace.dilute k a c`: the mixture `a ⊕ₖ c`.
* `EnsembleSpace.mixingDistance a b`: the mixing distance `D(a, b)`.

## Main results (Proposition 2 of the note)

* (a) `mixingDistance_nonneg`, `mixingDistance_le_one`, `mixingDistance_self`,
  `mixingDistance_comm`;
* (b) `mixingDistance_triangle`;
* (c) `mixingDistance_mix_le`: a common component of weight `p` shrinks the distance by `p̄`;
* (d) `mixingDistance_mix_mix_le`, `mixingDistance_mix_mix_le'`: Lipschitz bounds for mixing,
  including joint convexity;
* (e) `abs_sub_le_mul_mixingDistance`: a bounded quantity that respects mixing changes by at most
  its range times `D`;
* (f) `mixingDistance_map_le`: maps that preserve mixtures do not increase `D`. Item (g) of the
  note, subsets closed under mixing, is the case of the inclusion.

## Implementation notes

Identities between nested mixtures are proved in the convex space `StdSimplex ℝ X` of finitely
supported distributions on `X`, where they are identities between linear combinations of point
masses, and transported to `X` by the affine map `sConvexComb`, which sends the point mass at `x`
to `x`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-! ### Coefficients and transport from distributions -/

/-- A real number as a mixing coefficient, clamped to `[0, 1]`. -/
def toI (r : ℝ) : I := projIcc 0 1 zero_le_one r

lemma coe_toI {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : (toI r : ℝ) = r := by
  rw [toI, projIcc_of_mem _ ⟨h₀, h₁⟩]

/-- The point mass at `x`, as a distribution on `X`. -/
abbrev pt (x : X) : StdSimplex ℝ X := StdSimplex.single x

lemma sConvexComb_mix (p : I) (u v : StdSimplex ℝ X) :
    sConvexComb (mix p u v) = mix p (sConvexComb u) (sConvexComb v) :=
  sConvexComb_convexCombPair _ _ _ _ _ u v

omit [ConvexSpace ℝ X] in
lemma weights_mix (p : I) (u v : StdSimplex ℝ X) :
    (mix p u v).weights = (p : ℝ) • u.weights + (σ p : ℝ) • v.weights :=
  StdSimplex.weights_convexCombPair _ _ _ _ _ _ _

/-! ### Dilution -/

/-- The mixture `a ⊕ₖ c = (1/(1+k)) a + (k/(1+k)) c`, for `k ≥ 0`. -/
def dilute (k : ℝ) (a c : X) : X := mix (toI (1 + k)⁻¹) a c

lemma coe_toI_inv {k : ℝ} (hk : 0 ≤ k) : (toI (1 + k)⁻¹ : ℝ) = (1 + k)⁻¹ :=
  coe_toI (by positivity) (inv_le_one_of_one_le₀ (by linarith))

@[simp] lemma dilute_zero (a c : X) : dilute 0 a c = a := by
  have : toI 1 = 1 := Subtype.ext (by simp [coe_toI])
  simp [dilute, this]

omit [ConvexSpace ℝ X] in
lemma weights_dilute {k : ℝ} (hk : 0 ≤ k) (u v : StdSimplex ℝ X) :
    (dilute k u v).weights = (1 + k)⁻¹ • u.weights + (k * (1 + k)⁻¹) • v.weights := by
  have h1k : (1 + k) ≠ 0 := by positivity
  rw [dilute, weights_mix, coe_symm_eq, coe_toI_inv hk]
  congr 2
  field_simp
  ring

lemma sConvexComb_dilute (k : ℝ) (u v : StdSimplex ℝ X) :
    sConvexComb (dilute k u v) = dilute k (sConvexComb u) (sConvexComb v) :=
  sConvexComb_mix _ u v

/-- `a ⊕₁ b = b ⊕₁ a`. -/
lemma dilute_one_comm (a b : X) : dilute 1 a b = dilute 1 b a := by
  rw [dilute, mix_symm]
  congr 1
  apply Subtype.ext
  rw [coe_symm_eq, coe_toI_inv zero_le_one]
  norm_num

/-! ### Regrouping identities -/

/-- The regrouping of the triangle inequality: selecting `a`, `c`, `e` in the proportions
`1 : k : l` as `a ⊕_{k+l} (k c + l e)/(k + l)` or as `(1+k)/(1+k+l) (a ⊕ₖ c) + l/(1+k+l) e`. -/
lemma dilute_add_mix {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hs : 0 < k + l) (a c e : X) :
    dilute (k + l) a (mix (toI (k / (k + l))) c e) =
      mix (toI ((1 + k) / (1 + (k + l)))) (dilute k a c) e := by
  have hkl : k / (k + l) ≤ 1 := (div_le_one hs).2 (by linarith)
  have h1 : (1 + k) / (1 + (k + l)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have key : dilute (k + l) (pt a)
      (mix (toI (k / (k + l))) (pt c) (pt e)) =
      mix (toI ((1 + k) / (1 + (k + l)))) (dilute k (pt a)
        (pt c)) (pt e) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_dilute (add_nonneg hk hl), weights_dilute hk, weights_mix, coe_symm_eq,
      coe_toI (div_nonneg hk hs.le) hkl, coe_toI (by positivity) h1]
    have : (1 + k) ≠ 0 := by positivity
    have : (1 + (k + l)) ≠ 0 := by positivity
    have : (k + l) ≠ 0 := hs.ne'
    match_scalars <;> field_simp
    ring
  simpa [sConvexComb_mix, sConvexComb_dilute] using congrArg sConvexComb key

/-- The middle step of the triangle inequality: `b`, `d`, `e` in the proportions `1 : k : l`,
grouped as `(b ⊕ₖ d)` and `e`, or as `(b ⊕ₗ e)` and `d`. -/
lemma mix_dilute_comm {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (b d e : X) :
    mix (toI ((1 + k) / (1 + (k + l)))) (dilute k b d) e =
      mix (toI ((1 + l) / (1 + (k + l)))) (dilute l b e) d := by
  have h1 : (1 + k) / (1 + (k + l)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h2 : (1 + l) / (1 + (k + l)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have key : mix (toI ((1 + k) / (1 + (k + l)))) (dilute k (pt b)
      (pt d)) (pt e) =
      mix (toI ((1 + l) / (1 + (k + l)))) (dilute l (pt b)
        (pt e)) (pt d) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_dilute hk, weights_dilute hl, weights_mix, coe_symm_eq,
      coe_toI (by positivity) h1, coe_toI (by positivity) h2]
    have : (1 + k) ≠ 0 := by positivity
    have : (1 + l) ≠ 0 := by positivity
    have : (1 + (k + l)) ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  simpa [sConvexComb_mix, sConvexComb_dilute] using congrArg sConvexComb key

/-- The regrouping of the common-component bound: `(p e + p̄ c) ⊕_{p̄k} x = α e + ᾱ (c ⊕ₖ x)` with
`α = p / (1 + p̄ k)`. -/
lemma dilute_mix_left {k : ℝ} (hk : 0 ≤ k) (p : I) (e c x : X) :
    dilute (σ p * k) (mix p e c) x = mix (toI (p / (1 + σ p * k))) e (dilute k c x) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq : 0 ≤ (σ p : ℝ) * k := mul_nonneg (σ p).2.1 hk
  have hden : 0 < 1 + (σ p : ℝ) * k := by linarith
  have h1 : (p : ℝ) / (1 + σ p * k) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hα : 0 ≤ (p : ℝ) / (1 + σ p * k) := div_nonneg hp0 hden.le
  have key : dilute (σ p * k) (mix p (pt e) (pt c))
      (pt x) = mix (toI (p / (1 + σ p * k))) (pt e)
        (dilute k (pt c) (pt x)) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_dilute hk, weights_dilute hq, weights_mix]
    simp only [coe_symm_eq] at hq hα h1 ⊢
    rw [coe_toI hα h1]
    have : (1 + k) ≠ 0 := by positivity
    have : (1 + (1 - (p : ℝ)) * k) ≠ 0 := by linarith
    match_scalars <;> field_simp <;> ring
  simpa [sConvexComb_mix, sConvexComb_dilute] using congrArg sConvexComb key

/-- Two mixtures of `a` and `b` share the component `z = (q a + p̄ b)/(1 - (p - q))`, `q ≤ p`:
`p a + p̄ b = w z + w̄ a` with `w = 1 - (p - q)`. -/
lemma mix_eq_mix_mix_self_left {p q : I} (hqp : (q : ℝ) ≤ p) (hw : 0 < 1 - ((p : ℝ) - q))
    (a b : X) :
    mix p a b = mix (toI (1 - (p - q))) (mix (toI (q / (1 - (p - q)))) a b) a := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1 : (q : ℝ) / (1 - (p - q)) ≤ 1 := (div_le_one hw).2 (by linarith)
  have key : mix p (pt a) (pt b) =
      mix (toI (1 - (p - q))) (mix (toI (q / (1 - (p - q)))) (pt a)
        (pt b)) (pt a) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_mix, coe_symm_eq, coe_toI hw.le (by linarith [q.2.1]),
      coe_toI (div_nonneg hq0 hw.le) h1]
    have : (1 - ((p : ℝ) - q)) ≠ 0 := hw.ne'
    match_scalars <;> field_simp <;> ring
  simpa [sConvexComb_mix] using congrArg sConvexComb key

/-- `q a + q̄ b = w z + w̄ b` with the same `z` and `w`. -/
lemma mix_eq_mix_mix_self_right {p q : I} (hqp : (q : ℝ) ≤ p) (hw : 0 < 1 - ((p : ℝ) - q))
    (a b : X) :
    mix q a b = mix (toI (1 - (p - q))) (mix (toI (q / (1 - (p - q)))) a b) b := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1 : (q : ℝ) / (1 - (p - q)) ≤ 1 := (div_le_one hw).2 (by linarith)
  have key : mix q (pt a) (pt b) =
      mix (toI (1 - (p - q))) (mix (toI (q / (1 - (p - q)))) (pt a)
        (pt b)) (pt b) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_mix, coe_symm_eq, coe_toI hw.le (by linarith [q.2.1]),
      coe_toI (div_nonneg hq0 hw.le) h1]
    have : (1 - ((p : ℝ) - q)) ≠ 0 := hw.ne'
    match_scalars <;> field_simp
    ring
  simpa [sConvexComb_mix] using congrArg sConvexComb key

/-! ### The mixing distance -/

/-- `a` and `b` become the same ensemble after a dilution `k`: `a ⊕ₖ c = b ⊕ₖ d` for some
`c`, `d`. -/
def Hides (k : ℝ) (a b : X) : Prop := ∃ c d : X, dilute k a c = dilute k b d

/-- The mixing distance `D(a, b) = inf {k ∈ [0, 1] | a ⊕ₖ c = b ⊕ₖ d for some c, d}`: the least
relative amount of other preparations that makes `a` and `b` the same ensemble. -/
def mixingDistance (a b : X) : ℝ := sInf {k | k ∈ Icc (0 : ℝ) 1 ∧ Hides k a b}

lemma hides_one (a b : X) : Hides 1 a b := ⟨b, a, dilute_one_comm a b⟩

lemma hides_zero_self (a : X) : Hides 0 a a := ⟨a, a, rfl⟩

lemma Hides.symm {k : ℝ} {a b : X} (h : Hides k a b) : Hides k b a :=
  let ⟨c, d, h⟩ := h; ⟨d, c, h.symm⟩

lemma nonempty_hides (a b : X) : {k | k ∈ Icc (0 : ℝ) 1 ∧ Hides k a b}.Nonempty :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, hides_one a b⟩

lemma bddBelow_hides (a b : X) : BddBelow {k | k ∈ Icc (0 : ℝ) 1 ∧ Hides k a b} :=
  ⟨0, fun _ hk ↦ hk.1.1⟩

lemma mixingDistance_nonneg (a b : X) : 0 ≤ mixingDistance a b :=
  le_csInf (nonempty_hides a b) fun _ hk ↦ hk.1.1

lemma mixingDistance_le_one (a b : X) : mixingDistance a b ≤ 1 :=
  csInf_le (bddBelow_hides a b) ⟨⟨zero_le_one, le_rfl⟩, hides_one a b⟩

/-- A dilution `k ≥ 0` that hides the difference bounds the mixing distance. -/
lemma mixingDistance_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : X} (h : Hides k a b) :
    mixingDistance a b ≤ k := by
  rcases le_or_gt k 1 with hk1 | hk1
  · exact csInf_le (bddBelow_hides a b) ⟨⟨hk, hk1⟩, h⟩
  · exact (mixingDistance_le_one a b).trans hk1.le

/-- Dilutions close to the infimum exist. -/
lemma exists_hides_lt {a b : X} {r : ℝ} (h : mixingDistance a b < r) :
    ∃ k ∈ Icc (0 : ℝ) 1, k < r ∧ Hides k a b := by
  obtain ⟨k, ⟨hk, hh⟩, hkr⟩ := exists_lt_of_csInf_lt (nonempty_hides a b) h
  exact ⟨k, hk, hkr, hh⟩

/-- To bound `D(a, b)` it suffices to bound `D(a, b)` by `f k` for every hiding dilution `k`, with
`f` continuous from the right in the appropriate sense: here `f k = c * k + e`. -/
lemma mixingDistance_le_of_forall_hides {a b : X} {c e : ℝ} (hc : 0 ≤ c) {Y : Type*}
    [ConvexSpace ℝ Y] {x y : Y}
    (H : ∀ k ∈ Icc (0 : ℝ) 1, Hides k a b → mixingDistance x y ≤ c * k + e) :
    mixingDistance x y ≤ c * mixingDistance a b + e := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨k, hk, hkr, hh⟩ := exists_hides_lt (lt_add_of_pos_right (mixingDistance a b)
    (div_pos hε hc1))
  calc mixingDistance x y ≤ c * k + e := H k hk hh
    _ ≤ c * (mixingDistance a b + ε / (c + 1)) + e := by gcongr
    _ ≤ c * mixingDistance a b + e + ε := by
        have : c * (ε / (c + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hc1]; nlinarith
        linarith

/-! ### Proposition 2 -/

@[simp] lemma mixingDistance_self (a : X) : mixingDistance a a = 0 :=
  le_antisymm (mixingDistance_le_of_hides le_rfl (hides_zero_self a)) (mixingDistance_nonneg a a)

lemma mixingDistance_comm (a b : X) : mixingDistance a b = mixingDistance b a := by
  simp only [mixingDistance]
  congr 1
  ext k
  exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩

/-- Proposition 2(b): the triangle inequality. -/
theorem mixingDistance_triangle (a b x : X) :
    mixingDistance a x ≤ mixingDistance a b + mixingDistance b x := by
  -- for hiding dilutions `k` of `(a, b)` and `l` of `(b, x)`, `k + l` hides `(a, x)`
  have H : ∀ k ∈ Icc (0 : ℝ) 1, Hides k a b → ∀ l ∈ Icc (0 : ℝ) 1, Hides l b x →
      mixingDistance a x ≤ k + l := by
    rintro k ⟨hk, -⟩ ⟨c, d, h₁⟩ l ⟨hl, -⟩ ⟨e, f, h₂⟩
    rcases (add_nonneg hk hl).eq_or_lt with hs | hs
    · have hk0 : k = 0 := by linarith
      have hl0 : l = 0 := by linarith
      subst hk0 hl0
      simp only [dilute_zero] at h₁ h₂
      simp [h₁, h₂]
    refine mixingDistance_le_of_hides (add_nonneg hk hl) ⟨mix (toI (k / (k + l))) c e,
      mix (toI (l / (l + k))) f d, ?_⟩
    rw [dilute_add_mix hk hl hs, h₁, mix_dilute_comm hk hl, h₂, add_comm k l,
      dilute_add_mix hl hk (by linarith)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk, hkr, hhk⟩ := exists_hides_lt (lt_add_of_pos_right (mixingDistance a b)
    (half_pos hε))
  obtain ⟨l, hl, hlr, hhl⟩ := exists_hides_lt (lt_add_of_pos_right (mixingDistance b x)
    (half_pos hε))
  linarith [H k hk hhk l hl hhl]

/-- Proposition 2(c): a common component `e` of weight `p` shrinks the distance by `p̄`. -/
theorem mixingDistance_mix_le (p : I) (e c d : X) :
    mixingDistance (mix p e c) (mix p e d) ≤ σ p * mixingDistance c d := by
  have := mixingDistance_le_of_forall_hides (a := c) (b := d) (e := 0) (σ p).2.1
    (x := mix p e c) (y := mix p e d) fun k ⟨hk, _⟩ ⟨x, y, h⟩ ↦ by
      refine (mixingDistance_le_of_hides (mul_nonneg (σ p).2.1 hk) ⟨x, y, ?_⟩).trans (by simp)
      rw [dilute_mix_left hk, dilute_mix_left hk, h]
  simpa using this

/-- Proposition 2(c), with the common component on the right. -/
theorem mixingDistance_mix_le' (p : I) (c d e : X) :
    mixingDistance (mix p c e) (mix p d e) ≤ p * mixingDistance c d := by
  rw [mix_symm, mix_symm p d]
  simpa using mixingDistance_mix_le (σ p) e c d

/-- An ensemble is within `p̄` of each mixture in which it has weight `p`. -/
theorem mixingDistance_mix_self_le (p : I) (a b : X) : mixingDistance a (mix p a b) ≤ σ p :=
  calc mixingDistance a (mix p a b) = mixingDistance (mix p a a) (mix p a b) := by rw [mix_self]
    _ ≤ σ p * mixingDistance a b := mixingDistance_mix_le _ _ _ _
    _ ≤ σ p := mul_le_of_le_one_right (σ p).2.1 (mixingDistance_le_one _ _)

/-- Proposition 2(d): `D(p a + p̄ b, q a + q̄ b) ≤ |p - q| D(a, b)`. -/
theorem mixingDistance_mix_mix_le (p q : I) (a b : X) :
    mixingDistance (mix p a b) (mix q a b) ≤ |(p : ℝ) - q| * mixingDistance a b := by
  -- the case `q ≤ p`
  have key : ∀ p q : I, (q : ℝ) ≤ p →
      mixingDistance (mix p a b) (mix q a b) ≤ ((p : ℝ) - q) * mixingDistance a b := by
    intro p q hqp
    rcases (sub_nonneg.2 (show (p : ℝ) - q ≤ 1 by linarith [p.2.2, q.2.1])).eq_or_lt with hw | hw
    · have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hq0 : 0 ≤ (q : ℝ) := q.2.1
      have hp : p = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith)
      have hq : q = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith)
      subst hp hq
      simp
    rw [mix_eq_mix_mix_self_left hqp hw, mix_eq_mix_mix_self_right hqp hw]
    refine (mixingDistance_mix_le _ _ _ _).trans (le_of_eq ?_)
    rw [coe_symm_eq, coe_toI hw.le (by linarith [q.2.1])]
    ring
  rcases le_total (q : ℝ) p with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key p q h
  · rw [mixingDistance_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key q p h

/-- Proposition 2(d), second form:
`D(p a + p̄ b, q a' + q̄ b') ≤ |p - q| + q D(a, a') + q̄ D(b, b')`; for `p = q` this is joint
convexity. -/
theorem mixingDistance_mix_mix_le' (p q : I) (a b a' b' : X) :
    mixingDistance (mix p a b) (mix q a' b') ≤
      |(p : ℝ) - q| + q * mixingDistance a a' + σ q * mixingDistance b b' := by
  have h₁ := mixingDistance_mix_mix_le p q a b
  have h₂ := mixingDistance_mix_le' q a a' b
  have h₃ := mixingDistance_mix_le q a' b b'
  have h₄ := mixingDistance_triangle (mix p a b) (mix q a b) (mix q a' b')
  have h₅ := mixingDistance_triangle (mix q a b) (mix q a' b) (mix q a' b')
  have := mul_le_of_le_one_right (abs_nonneg ((p : ℝ) - q)) (mixingDistance_le_one a b)
  linarith

/-- Proposition 2(e): a quantity `F` that respects mixing and takes values in `[lo, hi]` satisfies
`|F a - F b| ≤ (hi - lo) D(a, b)`. Continuity of `F` is not needed. -/
theorem abs_sub_le_mul_mixingDistance {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) (a b : X) :
    |F a - F b| ≤ (hi - lo) * mixingDistance a b := by
  have hr : 0 ≤ hi - lo := by linarith [hlo a, hhi a]
  -- the bound for each hiding dilution
  have H : ∀ k ∈ Icc (0 : ℝ) 1, Hides k a b → |F a - F b| ≤ (hi - lo) * k := by
    rintro k ⟨hk, -⟩ ⟨c, d, h⟩
    have h1k : 0 < 1 + k := by linarith
    have e := congrArg F h
    simp only [dilute, hF, coe_symm_eq, coe_toI_inv hk] at e
    have : F a - F b = k * (F d - F c) := by
      field_simp at e; linarith
    rw [this, abs_mul, abs_of_nonneg hk, mul_comm]
    gcongr
    rw [abs_le]; constructor <;> linarith [hlo c, hhi c, hlo d, hhi d]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc1 : 0 < (hi - lo) + 1 := by linarith
  obtain ⟨k, hk, hkr, hh⟩ := exists_hides_lt (lt_add_of_pos_right (mixingDistance a b)
    (div_pos hε hc1))
  calc |F a - F b| ≤ (hi - lo) * k := H k hk hh
    _ ≤ (hi - lo) * (mixingDistance a b + ε / ((hi - lo) + 1)) := by gcongr
    _ ≤ (hi - lo) * mixingDistance a b + ε := by
        have : (hi - lo) * (ε / ((hi - lo) + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hc1]; nlinarith
        linarith

/-- Proposition 2(f): a map that preserves mixtures does not increase the mixing distance. Item
(g), a subset closed under mixing has a larger mixing distance, is the case of the inclusion. -/
theorem mixingDistance_map_le {Y : Type*} [ConvexSpace ℝ Y] {T : X → Y}
    (hT : ∀ (p : I) (a b : X), T (mix p a b) = mix p (T a) (T b)) (a b : X) :
    mixingDistance (T a) (T b) ≤ mixingDistance a b := by
  have := mixingDistance_le_of_forall_hides (a := a) (b := b) (e := 0) zero_le_one
    (x := T a) (y := T b) fun k ⟨hk, _⟩ ⟨c, d, h⟩ ↦ by
      refine (mixingDistance_le_of_hides hk ⟨T c, T d, ?_⟩).trans (by simp)
      simpa only [dilute, hT] using congrArg T h
  simpa using this

end EnsembleSpace
