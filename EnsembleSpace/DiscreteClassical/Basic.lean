/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ForMathlib.Topology.Semicontinuity.Tsum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Discrete classical ensemble spaces with a weighted entropy

Let `α` be a countable set of outcomes, for instance `ℕ`, and `w : α → (0, 1]` a weight for each
outcome. The probability distributions `a` on `α` with finite weighted entropy
`S_w(a) = -∑ᵢ wᵢ aᵢ log aᵢ`, in nats, form an ensemble space. Its topology `τ_S` is the coarsest
one in which the probabilities `aᵢ` and the entropy are continuous;
`EnsembleSpace.DiscreteClassical.MixingDistance` shows that it is the topology of the metric
`D + |ΔS_w|`. Two cases matter:

* `w = 1` is the standard discrete classical space: the distributions of finite Shannon entropy.
  Here the result is Theorem 18 (a) of the note on ensemble space completeness
  (`book-problems/ES4/ES4.tex`), in the discrete classical case;
* `wᵢ → 0` on `ℕ` is the note's Example 23, where the mixing entropy does not control the mixing
  distance; see `EnsembleSpace.DiscreteClassical.Pinsker`.

Write `η(x) = -x log x`, so that `η(p x) = x η(p) + p η(x)`. The gap in the upper variability bound
is the sum over the outcomes of the non-negative terms (`gapTerm`)

`η(p) (1 - wᵢ) aᵢ + η(p̄) (1 - wᵢ) bᵢ + wᵢ (η(p aᵢ) + η(p̄ bᵢ) - η(p aᵢ + p̄ bᵢ))`,

so for `p ∈ (0, 1)` it vanishes exactly when `a` and `b` have disjoint supports on which the weight
is one. The same formula gives the continuity of mixing. The entropy of `p a + p̄ b` and the gap are
both sums of non-negative continuous terms, and their total `I(p) + p S(a) + p̄ S(b)` is
continuous, so each of them is (`continuous_tsum_of_continuous_add`). The note uses a
general argument instead (`EnsembleSpace.MixingContinuity`).

## Main definitions

* `EnsembleSpace.DiscreteClassical.Distribution w`: the distributions of finite weighted entropy,
  with their convex structure and the topology `τ_S`.
* `EnsembleSpace.DiscreteClassical.weightedEntropy`: the entropy `S_w`.
* `EnsembleSpace.DiscreteClassical.instEnsembleSpace`: the ensemble space `Distribution w`.
* `EnsembleSpace.DiscreteClassical.pointMass`: the distribution `δᵢ`.

## Main results

* `EnsembleSpace.DiscreteClassical.hasSum_gapTerm`: the gap in the upper variability bound;
* `EnsembleSpace.DiscreteClassical.weightedEntropy_mix_eq_upper_iff`: its case of equality;
* `EnsembleSpace.DiscreteClassical.orthogonal_iff`: two distributions are orthogonal exactly when
  their supports are disjoint and the weight is one on both;
* `EnsembleSpace.DiscreteClassical.orthogonal_iff_of_one`: for `w = 1`, exactly when their supports
  are disjoint.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Set Topology

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*}

/-! ### The distributions of finite weighted entropy -/

/-- The probability distributions on `α` of finite weighted entropy. -/
def distributions (w : α → Ioc (0 : ℝ) 1) : Set (α → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ HasSum f 1 ∧ Summable fun i ↦ (w i : ℝ) * negMulLog (f i)}

/-- The probability distributions on `α` of finite weighted entropy, as a type. It is not reducible
to a subtype of `α → ℝ`, whose topology is coarser. -/
def Distribution (w : α → Ioc (0 : ℝ) 1) : Type _ := distributions w

variable {w : α → Ioc (0 : ℝ) 1}

namespace Distribution

instance : FunLike (Distribution w) α ℝ where
  coe a := a.1
  coe_injective := Subtype.val_injective

/-- The distribution with the given probabilities. -/
def ofFun (f : α → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : HasSum f 1)
    (hS : Summable fun i ↦ (w i : ℝ) * negMulLog (f i)) : Distribution w :=
  ⟨f, h₀, h₁, hS⟩

@[simp] lemma ofFun_apply (f : α → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : HasSum f 1)
    (hS : Summable fun i ↦ (w i : ℝ) * negMulLog (f i)) (i : α) :
    ofFun f h₀ h₁ hS i = f i := rfl

@[ext] lemma ext {a b : Distribution w} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h

lemma nonneg (a : Distribution w) (i : α) : 0 ≤ a i := a.2.1 i

lemma hasSum (a : Distribution w) : HasSum a 1 := a.2.2.1

lemma le_one (a : Distribution w) (i : α) : a i ≤ 1 :=
  le_hasSum a.hasSum i fun j _ ↦ a.nonneg j

lemma summable (a : Distribution w) : Summable fun i ↦ (w i : ℝ) * negMulLog (a i) := a.2.2.2

end Distribution

lemma weight_pos (i : α) : 0 < (w i : ℝ) := (w i).2.1

lemma weight_le_one (i : α) : (w i : ℝ) ≤ 1 := (w i).2.2

lemma summable_weight_mul {f : α → ℝ} (h₀ : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Summable fun i ↦ (w i : ℝ) * f i :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (weight_pos i).le (h₀ i))
    (fun i ↦ mul_le_of_le_one_left (h₀ i) (weight_le_one i)) hf

/-- If `f ≥ 0` is summable and has finite weighted entropy, so does `c f`, by
`η(c x) = x η(c) + c η(x)`. -/
lemma summable_negMulLog_mul {f : α → ℝ} (c : ℝ) (h₀ : ∀ i, 0 ≤ f i) (hf : Summable f)
    (hS : Summable fun i ↦ (w i : ℝ) * negMulLog (f i)) :
    Summable fun i ↦ (w i : ℝ) * negMulLog (c * f i) := by
  refine (((summable_weight_mul (w := w) h₀ hf).mul_right (negMulLog c)).add
    (hS.mul_left c)).congr fun i ↦ ?_
  rw [negMulLog_mul]
  ring

variable (w) in
lemma isConvexSet_distributions :
    letI := ConvexSpace.ofModule (R := ℝ) (M := α → ℝ)
    IsConvexSet ℝ (distributions w) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := α → ℝ)
  refine .of_convexCombPair_mem fun p q hp hq hpq f hf g hg ↦ ?_
  rw [convexCombPair_eq_sum]
  have h₀ (i : α) : 0 ≤ (p • f + q • g) i :=
    add_nonneg (mul_nonneg hp (hf.1 i)) (mul_nonneg hq (hg.1 i))
  have h₁ : HasSum (p • f + q • g) 1 := by
    have := (hf.2.1.const_smul p).add (hg.2.1.const_smul q)
    rwa [smul_eq_mul, smul_eq_mul, mul_one, mul_one, hpq] at this
  refine ⟨h₀, h₁, .of_nonneg_of_le (fun i ↦ mul_nonneg (weight_pos i).le
    (negMulLog_nonneg (h₀ i) (le_hasSum h₁ i fun j _ ↦ h₀ j))) (fun i ↦ ?_)
    ((summable_negMulLog_mul p hf.1 hf.2.1.summable hf.2.2).add
      (summable_negMulLog_mul q hg.1 hg.2.1.summable hg.2.2))⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (negMulLog_add_le (mul_nonneg hp (hf.1 i)) (mul_nonneg hq (hg.1 i))) (weight_pos i).le

instance : ConvexSpace ℝ (Distribution w) :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := α → ℝ)
  ConvexSpace.subtype _ (isConvexSet_distributions w)

/-- Mixing mixes the probabilities. -/
lemma mix_apply (p : I) (a b : Distribution w) (i : α) :
    mix p a b i = p * a i + σ p * b i := by
  let := ConvexSpace.ofModule (R := ℝ) (M := α → ℝ)
  have : (mix p a b).1 = (p : ℝ) • a.1 + (σ p : ℝ) • b.1 := by
    rw [mix]
    erw [subtypeVal_convexCombPair _ (isConvexSet_distributions w)]
    rw [convexCombPair_eq_sum]
  exact congrFun this i

/-! ### The weighted entropy -/

/-- The weighted entropy `-∑ᵢ wᵢ aᵢ log aᵢ` of a distribution, in nats. -/
def weightedEntropy (a : Distribution w) : ℝ := ∑' i, (w i : ℝ) * negMulLog (a i)

lemma hasSum_weightedEntropy (a : Distribution w) :
    HasSum (fun i ↦ (w i : ℝ) * negMulLog (a i)) (weightedEntropy a) := a.summable.hasSum

lemma entropyTerm_nonneg (a : Distribution w) (i : α) : 0 ≤ (w i : ℝ) * negMulLog (a i) :=
  mul_nonneg (weight_pos i).le (negMulLog_nonneg (a.nonneg i) (a.le_one i))

lemma weightedEntropy_nonneg (a : Distribution w) : 0 ≤ weightedEntropy a :=
  tsum_nonneg (entropyTerm_nonneg a)

/-- Concavity, outcome by outcome. -/
lemma entropyTerm_mix_ge (p : I) (a b : Distribution w) (i : α) :
    p * ((w i : ℝ) * negMulLog (a i)) + σ p * ((w i : ℝ) * negMulLog (b i)) ≤
      (w i : ℝ) * negMulLog (mix p a b i) := by
  have := concaveOn_negMulLog.2 (a.nonneg i) (b.nonneg i) p.2.1 (σ p).2.1 (coe_add_coe_symm p)
  rw [mix_apply]
  simp only [smul_eq_mul] at this
  nlinarith [mul_le_mul_of_nonneg_left this (weight_pos (w := w) i).le]

lemma weightedEntropy_mix_ge (p : I) (a b : Distribution w) :
    p * weightedEntropy a + σ p * weightedEntropy b ≤ weightedEntropy (mix p a b) :=
  hasSum_le (entropyTerm_mix_ge p a b)
    (((hasSum_weightedEntropy a).mul_left _).add ((hasSum_weightedEntropy b).mul_left _))
    (hasSum_weightedEntropy _)

/-- Strict concavity. It uses that every weight is positive. -/
lemma eq_of_weightedEntropy_mix_eq (p : I) (a b : Distribution w)
    (h : weightedEntropy (mix p a b) = p * weightedEntropy a + σ p * weightedEntropy b) :
    a = b ∨ p = 0 ∨ p = 1 := by
  by_contra! hne
  obtain ⟨hab, hp₀, hp₁⟩ := hne
  have hp : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp₀ (Subtype.ext h.symm))
  have hq : (0 : ℝ) < σ p := by
    rw [coe_symm_eq, sub_pos]
    exact lt_of_le_of_ne p.2.2 (fun h ↦ hp₁ (Subtype.ext h))
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (Distribution.ext h)
  refine h.symm.not_lt (hasSum_lt (entropyTerm_mix_ge p a b) (i := i) ?_
    (((hasSum_weightedEntropy a).mul_left _).add ((hasSum_weightedEntropy b).mul_left _))
    (hasSum_weightedEntropy _))
  have := strictConcaveOn_negMulLog.2 (a.nonneg i) (b.nonneg i) hi hp hq (coe_add_coe_symm p)
  rw [mix_apply]
  simp only [smul_eq_mul] at this
  nlinarith [mul_lt_mul_of_pos_left this (weight_pos (w := w) i)]

/-! ### The gap in the upper variability bound -/

/-- The contribution of the outcome `i` to the gap in the upper variability bound. -/
def gapTerm (p : I) (a b : Distribution w) (i : α) : ℝ :=
  negMulLog p * ((1 - w i) * a i) + negMulLog (σ p) * ((1 - w i) * b i) +
    w i * (negMulLog (p * a i) + negMulLog (σ p * b i) - negMulLog (p * a i + σ p * b i))

/-- The gap, written with the probabilities and the entropy terms of `a`, `b` and their mixture. -/
lemma gapTerm_eq (p : I) (a b : Distribution w) (i : α) :
    gapTerm p a b i = a i * negMulLog p + b i * negMulLog (σ p) +
      p * ((w i : ℝ) * negMulLog (a i)) + σ p * ((w i : ℝ) * negMulLog (b i)) -
        (w i : ℝ) * negMulLog (mix p a b i) := by
  rw [gapTerm, mix_apply, negMulLog_mul, negMulLog_mul]
  ring

lemma negMulLog_coe_nonneg (p : I) : 0 ≤ negMulLog (p : ℝ) := negMulLog_nonneg p.2.1 p.2.2

lemma negMulLog_coe_pos {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    0 < negMulLog (p : ℝ) := by
  rw [negMulLog, neg_mul, ← mul_neg]
  exact mul_pos hp₀ (neg_pos.2 (log_neg hp₀ hp₁))

private lemma gapTerm_nonneg₁ (p : I) (a : Distribution w) (i : α) :
    0 ≤ negMulLog p * ((1 - w i) * a i) :=
  mul_nonneg (negMulLog_coe_nonneg p) (mul_nonneg (sub_nonneg.2 (weight_le_one i)) (a.nonneg i))

private lemma gapTerm_nonneg₂ (p : I) (a b : Distribution w) (i : α) :
    0 ≤ (w i : ℝ) *
      (negMulLog (p * a i) + negMulLog (σ p * b i) - negMulLog (p * a i + σ p * b i)) :=
  mul_nonneg (weight_pos i).le (sub_nonneg.2
    (negMulLog_add_le (mul_nonneg p.2.1 (a.nonneg i)) (mul_nonneg (σ p).2.1 (b.nonneg i))))

lemma gapTerm_nonneg (p : I) (a b : Distribution w) (i : α) : 0 ≤ gapTerm p a b i :=
  add_nonneg (add_nonneg (gapTerm_nonneg₁ p a i) (gapTerm_nonneg₁ (σ p) b i))
    (gapTerm_nonneg₂ p a b i)

/-- The gap in the upper variability bound is the sum of the non-negative terms `gapTerm`. -/
lemma hasSum_gapTerm (p : I) (a b : Distribution w) :
    HasSum (gapTerm p a b) (binEntropy p + p * weightedEntropy a + σ p * weightedEntropy b -
      weightedEntropy (mix p a b)) := by
  have h := ((((a.hasSum.mul_right (negMulLog p)).add (b.hasSum.mul_right (negMulLog (σ p)))).add
    ((hasSum_weightedEntropy a).mul_left (p : ℝ))).add
    ((hasSum_weightedEntropy b).mul_left (σ p : ℝ))).sub (hasSum_weightedEntropy (mix p a b))
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← coe_symm_eq]
  simpa only [one_mul, ← gapTerm_eq] using h

/-- Upper variability bound. -/
lemma weightedEntropy_mix_le (p : I) (a b : Distribution w) :
    weightedEntropy (mix p a b) ≤
      binEntropy p + p * weightedEntropy a + σ p * weightedEntropy b :=
  sub_nonneg.1 ((hasSum_gapTerm p a b).nonneg (gapTerm_nonneg p a b))

/-- For `p ∈ (0, 1)` the outcome `i` contributes nothing to the gap exactly when at most one of the
distributions gives it a positive probability, and then only if its weight is one. -/
lemma gapTerm_eq_zero_iff (p : I) (a b : Distribution w) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (i : α) :
    gapTerm p a b i = 0 ↔ (a i = 0 ∨ b i = 0) ∧ (a i ≠ 0 ∨ b i ≠ 0 → (w i : ℝ) = 1) := by
  have hq₀ : 0 < (σ p : ℝ) := by rw [coe_symm_eq]; linarith
  have hq₁ : (σ p : ℝ) < 1 := by rw [coe_symm_eq]; linarith
  rw [gapTerm, add_eq_zero_iff_of_nonneg (add_nonneg (gapTerm_nonneg₁ p a i)
    (gapTerm_nonneg₁ (σ p) b i)) (gapTerm_nonneg₂ p a b i),
    add_eq_zero_iff_of_nonneg (gapTerm_nonneg₁ p a i) (gapTerm_nonneg₁ (σ p) b i),
    mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right (negMulLog_coe_pos hp₀ hp₁).ne', or_iff_right (negMulLog_coe_pos hq₀ hq₁).ne',
    or_iff_right (weight_pos i).ne', sub_eq_zero, sub_eq_zero (a := _ + _), eq_comm (a := _ + _),
    negMulLog_add_eq_iff (mul_nonneg p.2.1 (a.nonneg i)) (mul_nonneg (σ p).2.1 (b.nonneg i)),
    mul_eq_zero, mul_eq_zero, or_iff_right hp₀.ne', or_iff_right hq₀.ne', eq_comm (a := (1 : ℝ))]
  tauto

/-- For `p ∈ (0, 1)` the upper variability bound is attained exactly when the supports are disjoint
and the weight is one on both. The condition does not depend on `p`. -/
lemma weightedEntropy_mix_eq_upper_iff (p : I) (a b : Distribution w) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    weightedEntropy (mix p a b) =
        binEntropy p + p * weightedEntropy a + σ p * weightedEntropy b ↔
      ∀ i, (a i = 0 ∨ b i = 0) ∧ (a i ≠ 0 ∨ b i ≠ 0 → (w i : ℝ) = 1) := by
  have h := hasSum_gapTerm p a b
  rw [← forall_congr' (gapTerm_eq_zero_iff p a b hp₀ hp₁), eq_comm, ← sub_eq_zero]
  refine ⟨fun h₀ ↦ ?_, fun h₀ ↦ ?_⟩
  · rw [h₀, hasSum_zero_iff_of_nonneg (gapTerm_nonneg p a b)] at h
    exact congrFun h
  · rw [show gapTerm p a b = fun _ ↦ 0 from funext h₀] at h
    exact h.unique hasSum_zero

/-- Distributions with disjoint supports of weight one attain the upper variability bound for
every `p`. -/
lemma isOrthogonalFor_of_disjoint {a b : Distribution w}
    (h : ∀ i, (a i = 0 ∨ b i = 0) ∧ (a i ≠ 0 ∨ b i ≠ 0 → (w i : ℝ) = 1)) :
    IsOrthogonalFor weightedEntropy a b := by
  intro p
  rcases p.2.1.eq_or_lt with hp₀ | hp₀
  · obtain rfl : p = 0 := Subtype.ext hp₀.symm
    simp
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · obtain rfl : p = 1 := Subtype.ext hp₁
    simp
  exact (weightedEntropy_mix_eq_upper_iff p a b hp₀ hp₁).2 h

lemma isOrthogonalFor_iff {a b : Distribution w} :
    IsOrthogonalFor weightedEntropy a b ↔
      ∀ i, (a i = 0 ∨ b i = 0) ∧ (a i ≠ 0 ∨ b i ≠ 0 → (w i : ℝ) = 1) := by
  refine ⟨fun h ↦ ?_, isOrthogonalFor_of_disjoint⟩
  have hh : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  exact (weightedEntropy_mix_eq_upper_iff ⟨2⁻¹, by norm_num, by norm_num⟩ a b hh (by norm_num)).1
    (h _)

/-! ### The topology `τ_S` -/

/-- The probabilities of a distribution together with its entropy. -/
def toProd (a : Distribution w) : (α → ℝ) × ℝ := (a, weightedEntropy a)

/-- The topology `τ_S`: the coarsest one in which the probabilities and the entropy are
continuous. -/
instance : TopologicalSpace (Distribution w) := .induced toProd inferInstance

lemma isEmbedding_toProd : IsEmbedding (toProd (w := w)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ DFunLike.coe_injective (congrArg Prod.fst h)⟩

lemma continuous_apply (i : α) : Continuous fun a : Distribution w ↦ a i :=
  (_root_.continuous_apply i).comp (continuous_fst.comp isEmbedding_toProd.continuous)

lemma continuous_weightedEntropy : Continuous (weightedEntropy (w := w)) :=
  continuous_snd.comp isEmbedding_toProd.continuous

/-- Continuity into `Distribution w`: the probabilities and the entropy are continuous. -/
lemma continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Distribution w} :
    Continuous f ↔ (∀ i, Continuous fun y ↦ f y i) ∧ Continuous fun y ↦ weightedEntropy (f y) := by
  rw [isEmbedding_toProd.continuous_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ (_root_.continuous_apply i).comp (continuous_fst.comp h),
    continuous_snd.comp h⟩, fun h ↦ (continuous_pi h.1).prodMk h.2⟩

lemma continuous_mix_apply (i : α) :
    Continuous fun q : I × Distribution w × Distribution w ↦ mix q.1 q.2.1 q.2.2 i := by
  have h₁ : Continuous fun q : I × Distribution w × Distribution w ↦ q.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h₂ : Continuous fun q : I × Distribution w × Distribution w ↦ q.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  simp only [mix_apply]
  fun_prop

/-- The entropy of a mixture is continuous in the coefficient and in both distributions: it and the
gap in the upper variability bound are sums of non-negative continuous terms, with a continuous
total. -/
lemma continuous_weightedEntropy_mix :
    Continuous fun q : I × Distribution w × Distribution w ↦
      weightedEntropy (mix q.1 q.2.1 q.2.2) := by
  have hS (i : α) : Continuous fun q : I × Distribution w × Distribution w ↦
      (w i : ℝ) * negMulLog (mix q.1 q.2.1 q.2.2 i) :=
    continuous_const.mul (continuous_negMulLog.comp (continuous_mix_apply i))
  have h₁ (i : α) : Continuous fun q : I × Distribution w × Distribution w ↦ q.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h₂ (i : α) : Continuous fun q : I × Distribution w × Distribution w ↦ q.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hE₁ : Continuous fun q : I × Distribution w × Distribution w ↦ weightedEntropy q.2.1 :=
    continuous_weightedEntropy.comp (continuous_fst.comp continuous_snd)
  have hE₂ : Continuous fun q : I × Distribution w × Distribution w ↦ weightedEntropy q.2.2 :=
    continuous_weightedEntropy.comp (continuous_snd.comp continuous_snd)
  refine continuous_tsum_of_continuous_add
    (g := fun i (q : I × Distribution w × Distribution w) ↦ gapTerm q.1 q.2.1 q.2.2 i)
    (fun i ↦ (hS i).lowerSemicontinuous) (fun i q ↦ entropyTerm_nonneg _ i)
    (fun q ↦ Distribution.summable _) (fun i ↦ Continuous.lowerSemicontinuous ?_)
    (fun i q ↦ gapTerm_nonneg _ _ _ i) (fun q ↦ (hasSum_gapTerm _ _ _).summable) ?_
  · unfold gapTerm
    fun_prop
  · simp only [(hasSum_gapTerm _ _ _).tsum_eq, (hasSum_weightedEntropy _).tsum_eq, add_sub_cancel]
    fun_prop

/-! ### The ensemble space -/

/-- The distribution `δᵢ` that gives the outcome `i` with certainty. -/
def pointMass [DecidableEq α] (i : α) : Distribution w :=
  .ofFun (Pi.single i 1) (fun j ↦ by by_cases h : j = i <;> simp [h])
    (hasSum_pi_single i 1) <| by
      convert summable_zero (β := α) (α := ℝ) using 2 with j
      by_cases h : j = i <;> simp [h]

lemma pointMass_apply [DecidableEq α] (i j : α) :
    pointMass (w := w) i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

@[simp] lemma weightedEntropy_pointMass [DecidableEq α] (i : α) :
    weightedEntropy (pointMass (w := w) i) = 0 := by
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  rw [pointMass_apply]
  split_ifs <;> simp

/-- The distributions on a countable set of finite weighted entropy, with the topology `τ_S`, form
an ensemble space. -/
instance instEnsembleSpace [Countable α] [Nonempty α] : EnsembleSpace (Distribution w) where
  toT0Space := isEmbedding_toProd.t0Space
  toSecondCountableTopology := isEmbedding_toProd.isInducing.secondCountableTopology
  nonempty := by
    classical exact ⟨pointMass (Classical.arbitrary α)⟩
  continuous_mix := continuous_iff.2 ⟨continuous_mix_apply, continuous_weightedEntropy_mix⟩
  entropy := weightedEntropy
  continuous_entropy := continuous_weightedEntropy
  entropy_mix_ge := weightedEntropy_mix_ge
  eq_of_entropy_mix_eq := eq_of_weightedEntropy_mix_eq
  entropy_mix_le := weightedEntropy_mix_le
  isOrthogonalFor_of_eq p a b hp₀ hp₁ h :=
    isOrthogonalFor_of_disjoint ((weightedEntropy_mix_eq_upper_iff p a b hp₀ hp₁).1 h)
  isOrthogonalFor_mix_iff p a b c hp₀ hp₁ := by
    have hq : (0 : ℝ) < σ p := by rw [coe_symm_eq]; linarith
    simp only [isOrthogonalFor_iff, mix_apply, ← forall_and]
    refine forall_congr' fun i ↦ ?_
    simp only [ne_eq, add_eq_zero_iff_of_nonneg (mul_nonneg p.2.1 (b.nonneg i))
      (mul_nonneg (σ p).2.1 (c.nonneg i)), mul_eq_zero, hp₀.ne', hq.ne', false_or]
    tauto

variable [Countable α] [Nonempty α]

@[simp] lemma entropy_eq_weightedEntropy (a : Distribution w) : entropy a = weightedEntropy a := rfl

/-- Two distributions are orthogonal exactly when their supports are disjoint and the weight is one
on both. -/
lemma orthogonal_iff {a b : Distribution w} :
    Orthogonal a b ↔ ∀ i, (a i = 0 ∨ b i = 0) ∧ (a i ≠ 0 ∨ b i ≠ 0 → (w i : ℝ) = 1) :=
  isOrthogonalFor_iff

/-- For the Shannon entropy, `w = 1`, two distributions are orthogonal exactly when their supports
are disjoint. -/
lemma orthogonal_iff_of_one {a b : Distribution (1 : α → Ioc (0 : ℝ) 1)} :
    Orthogonal a b ↔ ∀ i, a i = 0 ∨ b i = 0 := by
  simp [orthogonal_iff]

/-- Distinct outcomes are orthogonal exactly when both have weight one. -/
lemma orthogonal_pointMass_iff [DecidableEq α] {i j : α} (h : i ≠ j) :
    Orthogonal (pointMass (w := w) i) (pointMass j) ↔ (w i : ℝ) = 1 ∧ (w j : ℝ) = 1 := by
  simp only [orthogonal_iff, pointMass_apply]
  refine ⟨fun H ↦ ⟨(H i).2 (by simp), (H j).2 (by simp)⟩, fun H k ↦ ⟨?_, ?_⟩⟩
  · by_cases hk : k = i
    · simp [hk, h]
    · simp [hk]
  · rintro (hk | hk)
    · obtain rfl : k = i := by simpa using hk
      exact H.1
    · obtain rfl : k = j := by simpa using hk
      exact H.2

end EnsembleSpace.DiscreteClassical
