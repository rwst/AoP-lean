/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingEntropy
public import ForMathlib.Geometry.Convex.ConvexSpace.Cancellative

/-!
# Ensemble spaces are cancellative

The theorem `pm-es-ensembleSpaceCancellative` of the chapter *Ensemble spaces* of *Assumptions of
Physics*: if `p a + p̄ e = p b + p̄ e` for some `p ∈ (0, 1)`, then `a = b`. By Stone's theorem an
ensemble space therefore embeds into a real vector space, its linear extension, by a map that
sends mixtures to the corresponding weighted sums.

The proof is the book's. With `r = p / (1 + p)` and `q = 2p / (1 + p) > p` we have
`q a + q̄ e = r a + r̄ (p a + p̄ e)`, and `r a + r̄ (p b + p̄ e) = r b + r̄ (p a + p̄ e)`, since
both sides are the mixture with weights `r, r, 1 - 2r` of `a, b, e`. So the identity for `p` gives
the identity for `q`. Iterating gives coefficients `qₙ → 1`. Mixing is continuous and
`1 a + 0 e = a`, so `a` and `b` are limits of the same sequence, and ensemble spaces are
Hausdorff.

## Main results

* `EnsembleSpace.eq_of_mix_eq`: the cancellation property, for every `p > 0`.
* `EnsembleSpace.isCancellativeConvexSpace_of_continuous_mix`: the entropy is not needed, only
  a Hausdorff topology with continuous mixing;
* `EnsembleSpace.instIsCancellativeConvexSpace`: ensemble spaces are cancellative convex spaces.
* `EnsembleSpace.linearExtension_of_injective`: the canonical map into the linear extension is
  injective.
-/

@[expose] public noncomputable section

open Convexity unitInterval Filter Topology

namespace EnsembleSpace

section Algebra

variable {X : Type*} [ConvexSpace ℝ X]

/-- `q x + q̄ e = r x + r̄ (p x + p̄ e)` when `q = r + r̄ p`. -/
lemma mix_eq_mix_mix {q r p : I} (h : (q : ℝ) = r + σ r * p) (x e : X) :
    mix q x e = mix r x (mix p x e) := by
  rw [mix_eq_sConvexComb, mix_mix_right]
  classical
  refine congrArg _ (StdSimplex.weights_inj.1 (Finsupp.ext fun z ↦ ?_))
  simp only [StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
    StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, coe_symm_eq] at h ⊢
  split_ifs <;> linarith

/-- `r x + r̄ (p y + p̄ e) = r y + r̄ (p x + p̄ e)` when `r = r̄ p`. -/
lemma mix_mix_comm {r p : I} (h : (r : ℝ) = σ r * p) (x y e : X) :
    mix r x (mix p y e) = mix r y (mix p x e) := by
  rw [mix_mix_right, mix_mix_right]
  classical
  refine congrArg _ (StdSimplex.weights_inj.1 (Finsupp.ext fun z ↦ ?_))
  simp only [StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
    StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul] at h ⊢
  split_ifs <;> linarith

/-- One doubling step of the book's proof: the identity for `p ∈ [0, 1]` gives the identity for
`2p / (1 + p)`. -/
lemma exists_mix_eq_of_mix_eq {p : I} {a b e : X} (h : mix p a e = mix p b e) :
    ∃ q : I, (p : ℝ) ≤ q ∧ 1 - (q : ℝ) = (1 - p) / (1 + p) ∧ mix q a e = mix q b e := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1p : 0 < 1 + (p : ℝ) := by linarith
  let r : I := ⟨p / (1 + p), div_nonneg p.2.1 h1p.le, (div_le_one h1p).2 (by linarith)⟩
  let q : I := ⟨2 * p / (1 + p), div_nonneg (by linarith) h1p.le,
    (div_le_one h1p).2 (by linarith)⟩
  have hr : (r : ℝ) = σ r * p := by
    simp only [r, coe_symm_eq]; field_simp; ring
  have hq : (q : ℝ) = r + σ r * p := by
    simp only [r, q, coe_symm_eq]; field_simp; ring
  refine ⟨q, ?_, ?_, ?_⟩
  · simp only [q]; rw [le_div_iff₀ h1p]; nlinarith
  · simp only [q]; field_simp; ring
  · rw [mix_eq_mix_mix hq a, h, mix_mix_comm hr, h, mix_eq_mix_mix hq b]

end Algebra

section Hausdorff

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [T2Space X]

/-- Cancellation needs only the continuity of mixing and a Hausdorff topology, not the entropy. -/
theorem eq_of_mix_eq_of_continuous_mix
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) {p : I} (hp : 0 < (p : ℝ))
    {a b e : X} (h : mix p a e = mix p b e) : a = b := by
  have h1p : 0 < 1 + (p : ℝ) := by linarith
  have hc : 0 ≤ (1 + (p : ℝ))⁻¹ := inv_nonneg.2 h1p.le
  have iter : ∀ n : ℕ, ∃ q : I, (p : ℝ) ≤ q ∧ 1 - (q : ℝ) ≤ (1 - p) * (1 + (p : ℝ))⁻¹ ^ n ∧
      mix q a e = mix q b e := by
    intro n
    induction n with
    | zero => exact ⟨p, le_rfl, by simp, h⟩
    | succ n ih =>
      obtain ⟨q, hpq, hb, hq⟩ := ih
      obtain ⟨q', hqq', h1, hq'⟩ := exists_mix_eq_of_mix_eq hq
      refine ⟨q', hpq.trans hqq', ?_, hq'⟩
      have h1q : 0 ≤ 1 - (q : ℝ) := sub_nonneg.2 q.2.2
      rw [h1, pow_succ, ← mul_assoc]
      calc (1 - (q : ℝ)) / (1 + q) ≤ (1 - q) / (1 + p) :=
            div_le_div_of_nonneg_left h1q h1p (by linarith)
        _ = (1 - q) * (1 + (p : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hb hc
  choose q hpq hbound hq using iter
  have hlim : Tendsto q atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have hgeo : Tendsto (fun n : ℕ ↦ 1 - (1 - (p : ℝ)) * (1 + (p : ℝ))⁻¹ ^ n) atTop
        (𝓝 (1 - (1 - (p : ℝ)) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc
        (inv_lt_one_of_one_lt₀ (by linarith))))
    rw [mul_zero, sub_zero] at hgeo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hgeo tendsto_const_nhds
      (fun n ↦ by linarith [hbound n]) (fun n ↦ (q n).2.2)
  have hc (a : X) : Continuous fun p : I ↦ mix p a e :=
    hmix.comp (continuous_id.prodMk (continuous_const (y := (a, e))))
  have ha := ((hc a).tendsto 1).comp hlim
  have hb := ((hc b).tendsto 1).comp hlim
  rw [mix_one] at ha
  rw [mix_one] at hb
  exact tendsto_nhds_unique ha (by simpa [Function.comp_def, hq] using hb)

/-- A convex space with a Hausdorff topology and continuous mixing is cancellative. -/
theorem isCancellativeConvexSpace_of_continuous_mix
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) :
    IsCancellativeConvexSpace ℝ X where
  cancel {s t} hs ht hst x y z h := by
    rw [mix_eq_convexCombPair, mix_eq_convexCombPair] at h
    exact eq_of_mix_eq_of_continuous_mix hmix hs h

end Hausdorff

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- Ensemble spaces are cancellative (`pm-es-ensembleSpaceCancellative`): if
`p a + p̄ e = p b + p̄ e` with `p > 0`, then `a = b`. -/
theorem eq_of_mix_eq {p : I} (hp : 0 < (p : ℝ)) {a b e : X} (h : mix p a e = mix p b e) :
    a = b :=
  eq_of_mix_eq_of_continuous_mix continuous_mix hp h

instance (priority := 100) instIsCancellativeConvexSpace : IsCancellativeConvexSpace ℝ X :=
  isCancellativeConvexSpace_of_continuous_mix continuous_mix

/-- An ensemble space embeds into its linear extension, a real vector space, by a map that sends
mixtures to weighted sums. -/
theorem linearExtension_of_injective :
    Function.Injective (LinearExtension.of ℝ : X → LinearExtension ℝ X) :=
  LinearExtension.of_injective

end EnsembleSpace
