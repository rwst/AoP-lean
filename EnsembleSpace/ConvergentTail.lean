/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Reducible
public import EnsembleSpace.MixtureComplete
public import EnsembleSpace.Submodel
import EnsembleSpace.DiscreteClassical.MixtureComplete
import EnsembleSpace.DiscreteClassical.Separate
import EnsembleSpace.HalvingMixture
import EnsembleSpace.Orthogonality
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Distributions with a convergent tail

Remark 3 of `book-problems/ES4/ES4-op1-op1.tex`: a simpler reducible ensemble space in which the mixing
distance is not continuous, but which is not mixture complete. The ensembles are the distributions `x`
on `ℕ` of finite entropy for which `2^{i+1} x(i)` converges to a limit `F(x) < 1`, with the entropy and
the topology of the discrete classical space. The outcomes are numbered from `0`, those of the note
from `1`.

`F` respects mixing and has values in `[0, 1)`. A small amount of `δᵢ` can be split off from every
ensemble with `x(i) > 0`, because that multiplies `F` by a factor close to one. So the space is
reducible, and its extreme points are the `δᵢ`. The ensembles

`aₙ = (1 - 2^{-n-1}) δ₀ + 2^{-n-1} ∑_{i ≥ n} 2^{-(i-n+1)} δᵢ`

have `F(aₙ) = ½` and converge to `δ₀`, for which `F = 0`.

## Main definitions

* `EnsembleSpace.ConvergentTail`: the space;
* `EnsembleSpace.ConvergentTail.tail`: the limit `F`.

## Main results

* `EnsembleSpace.ConvergentTail.separate_iff`, `EnsembleSpace.ConvergentTail.orthogonal_iff`;
* `EnsembleSpace.ConvergentTail.isExtremePoint_iff`, `EnsembleSpace.ConvergentTail.isReducible`;
* `EnsembleSpace.ConvergentTail.exists_tendsto_mixingDistance`,
  `EnsembleSpace.ConvergentTail.not_continuous_mixingDistance`;
* `EnsembleSpace.ConvergentTail.not_mixtureComplete`.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace

open DiscreteClassical

/-- The distributions `x` of finite entropy for which `2^{i+1} x(i)` converges to a limit below
one. -/
def convergentTails : Set (Distribution (1 : ℕ → Ioc (0 : ℝ) 1)) :=
  {x | ∃ F : ℝ, F < 1 ∧ Tendsto (fun i ↦ 2 ^ (i + 1) * x i) atTop (𝓝 F)}

/-- The space of Remark 3 of `ES4-op1-op1`. -/
def ConvergentTail : Type := convergentTails

namespace ConvergentTail

/-! ### The space -/

lemma tendsto_mix {x y : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)} {F G : ℝ}
    (hx : Tendsto (fun i ↦ 2 ^ (i + 1) * x i) atTop (𝓝 F))
    (hy : Tendsto (fun i ↦ 2 ^ (i + 1) * y i) atTop (𝓝 G)) (p : I) :
    Tendsto (fun i ↦ 2 ^ (i + 1) * mix p x y i) atTop (𝓝 (p * F + σ p * G)) := by
  refine ((hx.const_mul (p : ℝ)).add (hy.const_mul (σ p : ℝ))).congr fun i ↦ ?_
  rw [mix_apply]
  ring

lemma isConvexSet_convergentTails : IsConvexSet ℝ convergentTails := by
  refine .of_convexCombPair_mem fun s t hs ht hst x ⟨F, hF, hx⟩ y ⟨G, hG, hy⟩ ↦ ?_
  rw [mix_eq_convexCombPair]
  refine ⟨_, ?_, tendsto_mix hx hy _⟩
  rw [coe_symm_eq]
  change s * F + (1 - s) * G < 1
  rcases hs.eq_or_lt with rfl | hs'
  · simpa using hG
  · nlinarith

instance : ConvexSpace ℝ ConvergentTail := ConvexSpace.subtype _ isConvexSet_convergentTails

instance : TopologicalSpace ConvergentTail := instTopologicalSpaceSubtype

/-- The distribution of the outcome. -/
def dist (x : ConvergentTail) : Distribution (1 : ℕ → Ioc (0 : ℝ) 1) := x.1

lemma dist_injective : Function.Injective dist := Subtype.val_injective

lemma isEmbedding_dist : IsEmbedding dist := .subtypeVal

lemma dist_mix (t : I) (x y : ConvergentTail) : dist (mix t x y) = mix t (dist x) (dist y) :=
  val_mix_subtype _ isConvexSet_convergentTails t x y

/-- The limit `F(x)` of `2^{i+1} x(i)`. -/
def tail (x : ConvergentTail) : ℝ := x.2.choose

lemma tail_lt_one (x : ConvergentTail) : tail x < 1 := x.2.choose_spec.1

lemma tendsto_tail (x : ConvergentTail) :
    Tendsto (fun i ↦ 2 ^ (i + 1) * dist x i) atTop (𝓝 (tail x)) := x.2.choose_spec.2

lemma tail_eq {x : ConvergentTail} {F : ℝ}
    (h : Tendsto (fun i ↦ 2 ^ (i + 1) * dist x i) atTop (𝓝 F)) : tail x = F :=
  tendsto_nhds_unique (tendsto_tail x) h

lemma tail_nonneg (x : ConvergentTail) : 0 ≤ tail x :=
  ge_of_tendsto' (tendsto_tail x) fun i ↦ mul_nonneg (by positivity) ((dist x).nonneg i)

/-- `F` respects mixing. -/
lemma tail_mix (t : I) (x y : ConvergentTail) :
    tail (mix t x y) = t * tail x + σ t * tail y :=
  tail_eq (dist_mix t x y ▸ tendsto_mix (tendsto_tail x) (tendsto_tail y) t)

lemma tendsto_pointMass (i : ℕ) : Tendsto (fun k ↦ 2 ^ (k + 1) *
    pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) i k) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with k hk
  rw [pointMass_apply, ite_eq_right hk.ne', mul_zero]

/-- The ensemble `δᵢ`. -/
def point (i : ℕ) : ConvergentTail := ⟨pointMass i, 0, zero_lt_one, tendsto_pointMass i⟩

@[simp] lemma dist_point (i : ℕ) : dist (point i) = pointMass i := rfl

@[simp] lemma tail_point (i : ℕ) : tail (point i) = 0 := tail_eq (tendsto_pointMass i)

instance : Nonempty ConvergentTail := ⟨point 0⟩

instance instEnsembleSpace : EnsembleSpace ConvergentTail :=
  have : Nonempty convergentTails := inferInstanceAs (Nonempty ConvergentTail)
  EnsembleSpace.subtype _ isConvexSet_convergentTails

lemma entropy_eq (x : ConvergentTail) : entropy x = weightedEntropy (dist x) := rfl

lemma entropy_nonneg (x : ConvergentTail) : 0 ≤ entropy x := weightedEntropy_nonneg _

/-- Two ensembles are orthogonal if and only if their supports are disjoint. -/
theorem orthogonal_iff {x y : ConvergentTail} :
    Orthogonal x y ↔ ∀ i, dist x i = 0 ∨ dist y i = 0 := by
  have : Nonempty convergentTails := inferInstanceAs (Nonempty ConvergentTail)
  exact (orthogonal_subtype_iff _ isConvexSet_convergentTails x y).trans orthogonal_iff_of_one

/-! ### Reducibility -/

/-- An amount `κ ≤ a(i)`, `κ < 1`, of `δᵢ` can be split off from a distribution. -/
lemma exists_dist_eq_mix (a : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)) {i : ℕ} {κ : I}
    (h₀ : 0 < (κ : ℝ)) (h₁ : (κ : ℝ) ≤ a i) (h₂ : (κ : ℝ) < 1) :
    ∃ y, a = mix κ (pointMass i) y := by
  rcases (a.le_one i).eq_or_lt with h | h
  · exact ⟨pointMass i, by rw [mix_self, eq_pointMass h]⟩
  · obtain ⟨c, -, hc⟩ := exists_eq_mix_pointMass a h
    have h₃ := mix_eq_mix_mix_of_le (κ := κ) (μ := ⟨a i, a.nonneg i, a.le_one i⟩) h₁ h₂
      (h₀.trans_le h₁) (pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) i) c
    exact ⟨_, hc.trans h₃⟩

lemma tendsto_of_eq_mix {a y : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)} {i : ℕ} {κ : I} {F : ℝ}
    (hκ : (κ : ℝ) < 1) (h : a = mix κ (pointMass i) y)
    (ha : Tendsto (fun k ↦ 2 ^ (k + 1) * a k) atTop (𝓝 F)) :
    Tendsto (fun k ↦ 2 ^ (k + 1) * y k) atTop (𝓝 ((1 - κ : ℝ)⁻¹ * F)) := by
  have h₀ : 1 - (κ : ℝ) ≠ 0 := (sub_pos.2 hκ).ne'
  have := (ha.sub ((tendsto_pointMass i).const_mul (κ : ℝ))).const_mul (1 - κ : ℝ)⁻¹
  rw [mul_zero, sub_zero] at this
  refine this.congr fun k ↦ ?_
  rw [h, mix_apply, coe_symm_eq, inv_mul_eq_iff_eq_mul₀ h₀]
  ring

/-- An amount `κ ≤ x(i)` of `δᵢ` can be split off if `κ < 1 - F(x)`. -/
lemma exists_eq_mix_point (x : ConvergentTail) {i : ℕ} {κ : I} (h₀ : 0 < (κ : ℝ))
    (h₁ : (κ : ℝ) ≤ dist x i) (h₂ : (κ : ℝ) < 1 - tail x) :
    ∃ y : ConvergentTail, x = mix κ (point i) y := by
  have hκ : (κ : ℝ) < 1 := by linarith [tail_nonneg x]
  obtain ⟨y, hy⟩ := exists_dist_eq_mix (dist x) h₀ h₁ hκ
  have hF : (1 - κ : ℝ)⁻¹ * tail x < 1 := by
    rw [inv_mul_lt_iff₀ (sub_pos.2 hκ)]
    linarith
  let z : ConvergentTail := ⟨y, _, hF, tendsto_of_eq_mix hκ hy (tendsto_tail x)⟩
  refine ⟨z, dist_injective ?_⟩
  rw [dist_mix]
  exact hy

/-- `δᵢ` is a component of every ensemble that contains the outcome `i`. -/
lemma isComponent_point {x : ConvergentTail} {i : ℕ} (h : 0 < dist x i) :
    IsComponent (point i) x := by
  have hF := tail_lt_one x
  have hκ : (toI (min (dist x i) ((1 - tail x) / 2)) : ℝ) = min (dist x i) ((1 - tail x) / 2) :=
    coe_toI (le_min h.le (by linarith)) ((min_le_left _ _).trans ((dist x).le_one i))
  have h₀ : 0 < (toI (min (dist x i) ((1 - tail x) / 2)) : ℝ) := by
    rw [hκ]
    exact lt_min h (by linarith)
  obtain ⟨y, hy⟩ := exists_eq_mix_point x h₀ (hκ ▸ min_le_left _ _)
    (by rw [hκ]; exact (min_le_right _ _).trans_lt (by linarith))
  exact ⟨_, h₀, y, hy⟩

lemma isComponent_dist {c x : ConvergentTail} (h : IsComponent c x) :
    IsComponent (dist c) (dist x) := by
  obtain ⟨p, hp, y, rfl⟩ := h
  exact ⟨p, hp, dist y, dist_mix p c y⟩

/-- Two ensembles are separate if and only if their supports are disjoint. -/
theorem separate_iff {x y : ConvergentTail} :
    Separate x y ↔ ∀ i, dist x i = 0 ∨ dist y i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ (orthogonal_iff.2 h).separate⟩
  by_contra! hi
  exact h (hasCommonComponent_iff.2 ⟨point i,
    isComponent_point (((dist x).nonneg i).lt_of_ne' hi.1),
    isComponent_point (((dist y).nonneg i).lt_of_ne' hi.2)⟩)

/-- An ensemble that is not some `δᵢ` has an outcome with `0 < x(i) < 1 - F(x)`. -/
lemma exists_lt_one_sub_tail {x : ConvergentTail} (hx : ∀ i, x ≠ point i) :
    ∃ i, 0 < dist x i ∧ dist x i < 1 - tail x := by
  by_contra! h
  have hF := tail_lt_one x
  -- then only finitely many outcomes are possible, so `F(x) = 0`
  have h₁ : ∀ᶠ i in atTop, dist x i = 0 := by
    have h₂ : Tendsto (dist x) atTop (𝓝 0) := by
      simpa using (dist x).hasSum.summable.tendsto_atTop_zero
    filter_upwards [h₂.eventually_lt_const (show 0 < 1 - tail x by linarith)] with i hi
    exact le_antisymm (not_lt.1 fun h₀ ↦ (h i h₀).not_gt hi) ((dist x).nonneg i)
  have h₂ : tail x = 0 := tail_eq <| tendsto_const_nhds.congr' <| by
    filter_upwards [h₁] with i hi
    rw [hi, mul_zero]
  obtain ⟨i, hi⟩ : ∃ i, 0 < dist x i := by
    by_contra! h₀
    exact zero_ne_one (hasSum_zero.unique ((dist x).hasSum.congr_fun fun i ↦
      (le_antisymm (h₀ i) ((dist x).nonneg i)).symm))
  have h₃ := h i hi
  rw [h₂, sub_zero] at h₃
  exact hx i (dist_injective (eq_pointMass (le_antisymm ((dist x).le_one i) h₃)))

/-- An ensemble that is not some `δᵢ` is a mixture of two orthogonal ensembles. -/
theorem exists_eq_mix_orthogonal {x : ConvergentTail} (hx : ∀ i, x ≠ point i) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : ConvergentTail, Orthogonal a b ∧ x = mix p a b := by
  obtain ⟨i, h₀, h₁⟩ := exists_lt_one_sub_tail hx
  set κ : I := ⟨dist x i, (dist x).nonneg i, (dist x).le_one i⟩ with hκ
  have hκ₁ : (κ : ℝ) < 1 := by linarith [tail_nonneg x]
  obtain ⟨y, hy⟩ := exists_eq_mix_point x (κ := κ) h₀ le_rfl h₁
  refine ⟨κ, h₀, hκ₁, point i, y, orthogonal_iff.2 fun k ↦ ?_, hy⟩
  rw [dist_point, pointMass_apply]
  by_cases hk : k = i
  · refine .inr ?_
    have h₂ := congrArg (fun z ↦ dist z k) hy
    simp only [dist_mix, mix_apply, dist_point, pointMass_apply, hk, ite_true, coe_symm_eq] at h₂
    have h₃ : (1 - (κ : ℝ)) * dist y i = 0 := by
      have : (κ : ℝ) = dist x i := rfl
      linarith
    exact hk ▸ (mul_eq_zero.1 h₃).resolve_left (sub_pos.2 hκ₁).ne'
  · exact .inl (ite_eq_right hk)

lemma isExtremePoint_point (i : ℕ) : IsExtremePoint (point i) := fun c hc ↦ by
  have h (k : ℕ) (hk : k ≠ i) : dist c k = 0 :=
    apply_eq_zero_of_isComponent (isComponent_dist hc) (by
      rw [dist_point, pointMass_apply, ite_eq_right hk])
  exact dist_injective (eq_pointMass ((hasSum_single i h).unique (dist c).hasSum))

/-- The extreme points are the `δᵢ`. -/
theorem isExtremePoint_iff {x : ConvergentTail} : IsExtremePoint x ↔ ∃ i, x = point i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isExtremePoint_point i⟩
  by_contra! hx
  obtain ⟨p, h₀, h₁, a, b, hab, hx⟩ := exists_eq_mix_orthogonal hx
  have ha : a = x := h a (hx ▸ isComponent_mix_left h₀ a b)
  have hb : b = x := h b (hx ▸ isComponent_mix_right h₁ a b)
  exact not_orthogonal_self x (by rwa [ha, hb] at hab)

/-- **Remark 3** of `ES4-op1-op1`: the space is reducible. -/
theorem isReducible : IsReducible ConvergentTail where
  separatelyDecomposable x hx := by
    obtain ⟨p, h₀, h₁, a, b, hab, h⟩ := exists_eq_mix_orthogonal (x := x) fun i hi ↦
      isExtremePoint_iff_not_isDecomposable.1 (isExtremePoint_iff.2 ⟨i, hi⟩) hx
    exact ⟨p, h₀, h₁, a, b, hab.separate, h⟩
  orthogonal_of_separate _ _ h := orthogonal_iff.2 (separate_iff.1 h)

/-! ### The mixing distance -/

lemma hasSum_shift {f : ℕ → ℝ} {s : ℝ} (hf : HasSum f s) (n : ℕ) :
    HasSum (fun i ↦ if n ≤ i then f (i - n) else 0) s := by
  refine ((add_left_injective n).hasSum_iff fun i hi ↦ ite_eq_right fun h ↦
    hi ⟨i - n, Nat.sub_add_cancel h⟩).1 (hf.congr_fun fun i ↦ ?_)
  simp

lemma hasSum_shifted (n : ℕ) :
    HasSum (fun i ↦ if n ≤ i then (1 / 2 : ℝ) ^ (i - n + 1) else 0) 1 := by
  refine hasSum_shift (f := fun i ↦ (1 / 2 : ℝ) ^ (i + 1)) ?_ n
  have h := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  norm_num at h
  exact h.congr_fun fun i ↦ by rw [pow_succ]

lemma hasSum_entropy_shifted (n : ℕ) :
    HasSum (fun i ↦ (((1 : ℕ → Ioc (0 : ℝ) 1) i : Ioc (0 : ℝ) 1) : ℝ) *
      negMulLog (if n ≤ i then (1 / 2 : ℝ) ^ (i - n + 1) else 0)) (2 * log 2) := by
  refine (hasSum_shift hasSum_negMulLog_half_pow n).congr_fun fun i ↦ ?_
  rw [Pi.one_apply, Ioc.coe_one, one_mul]
  split_ifs
  · rfl
  · exact negMulLog_zero

/-- The distribution `∑_{i ≥ n} 2^{-(i-n+1)} δᵢ`. -/
def shifted (n : ℕ) : Distribution (1 : ℕ → Ioc (0 : ℝ) 1) :=
  .ofFun (fun i ↦ if n ≤ i then (1 / 2 : ℝ) ^ (i - n + 1) else 0)
    (fun i ↦ by split_ifs <;> positivity) (hasSum_shifted n) (hasSum_entropy_shifted n).summable

lemma shifted_apply (n i : ℕ) :
    shifted n i = if n ≤ i then (1 / 2 : ℝ) ^ (i - n + 1) else 0 := rfl

lemma weightedEntropy_shifted (n : ℕ) : weightedEntropy (shifted n) = 2 * log 2 :=
  (hasSum_entropy_shifted n).tsum_eq

/-- The coefficient `1 - 2^{-n-1}` of `δ₀` in `aₙ`. -/
def coeff (n : ℕ) : I := σ ⟨(1 / 2) ^ (n + 1), by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

lemma coe_coeff (n : ℕ) : (coeff n : ℝ) = 1 - (1 / 2) ^ (n + 1) := rfl

lemma tendsto_shifted (n : ℕ) : Tendsto (fun i ↦ 2 ^ (i + 1) *
    mix (coeff n) (pointMass 0) (shifted n) i) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0] with i hi hi₀
  rw [mix_apply, pointMass_apply, ite_eq_right hi₀.ne', shifted_apply, ite_eq_left hi, coe_symm_eq,
    coe_coeff]
  have h : (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ (i - n + 1) = (1 / 2) ^ (i + 1) * (1 / 2) := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have h' : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2 : ℝ) ^ (i + 1)) * h - (1 / 2) * h'

/-- The ensemble `aₙ = (1 - 2^{-n-1}) δ₀ + 2^{-n-1} ∑_{i ≥ n} 2^{-(i-n+1)} δᵢ`. -/
def approx (n : ℕ) : ConvergentTail :=
  ⟨mix (coeff n) (pointMass 0) (shifted n), 1 / 2, by norm_num, tendsto_shifted n⟩

lemma tail_approx (n : ℕ) : tail (approx n) = 1 / 2 := tail_eq (tendsto_shifted n)

/-- **Remark 3** of `ES4-op1-op1`: `aₙ → δ₀`. -/
theorem tendsto_approx : Tendsto approx atTop (𝓝 (point 0)) := by
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  rw [isEmbedding_dist.tendsto_nhds_iff, isEmbedding_toProd.tendsto_nhds_iff, toProd,
    nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- the probabilities differ by at most `2^{-n-1}`
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hp
    change |mix (coeff n) (pointMass 0) (shifted n) i - pointMass (w := 1) 0 i| ≤ _
    rw [mix_apply, coe_symm_eq, coe_coeff]
    have h₁ := (pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) 0).nonneg i
    have h₂ := (pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) 0).le_one i
    have h₃ := (shifted n).nonneg i
    have h₄ := (shifted n).le_one i
    have h₅ : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · change Tendsto (fun n ↦ weightedEntropy (mix (coeff n) (pointMass 0) (shifted n))) atTop
      (𝓝 (weightedEntropy (pointMass 0)))
    rw [weightedEntropy_pointMass]
    have hc : Tendsto (fun n ↦ (coeff n : ℝ)) atTop (𝓝 1) := by
      simpa [coe_coeff] using hp.const_sub 1
    have hb : Tendsto (fun n ↦ binEntropy (coeff n) + (1 / 2) ^ (n + 1) * (2 * log 2)) atTop
        (𝓝 0) := by
      simpa using ((binEntropy_continuous.tendsto 1).comp hc).add (hp.mul_const (2 * log 2))
    refine squeeze_zero (fun n ↦ weightedEntropy_nonneg _) (fun n ↦ ?_) hb
    refine (weightedEntropy_mix_le _ _ _).trans_eq ?_
    rw [weightedEntropy_pointMass, weightedEntropy_shifted, coe_symm_eq, coe_coeff]
    ring

/-- **Remark 3** of `ES4-op1-op1`: `D(aₙ, δ₀) ≥ ½`. -/
theorem half_le_mixingDistance (n : ℕ) : 1 / 2 ≤ mixingDistance (approx n) (point 0) := by
  have h := abs_sub_le_mul_mixingDistance tail_mix tail_nonneg (fun x ↦ (tail_lt_one x).le)
    (approx n) (point 0)
  rw [tail_approx, tail_point] at h
  norm_num at h ⊢
  exact h

/-- **Remark 3** of `ES4-op1-op1`: the mixing distance is not continuous. -/
theorem not_continuous_mixingDistance :
    ¬ Continuous fun q : ConvergentTail × ConvergentTail ↦ mixingDistance q.1 q.2 := fun h ↦ by
  have h₁ := (h.tendsto (point 0, point 0)).comp
    (tendsto_approx.prodMk_nhds (tendsto_const_nhds (x := point 0)))
  have h₂ := ge_of_tendsto' h₁ half_le_mixingDistance
  rw [mixingDistance_self] at h₂
  norm_num at h₂

/-! ### The space is not mixture complete -/

/-- **Remark 3** of `ES4-op1-op1`: the space is not mixture complete. The partial mixtures of
`∑ᵢ 2^{-i-1} δᵢ` have at most two bits of entropy, but for the limit `F` would be one. -/
theorem not_mixtureComplete : ¬ MixtureComplete ConvergentTail := fun h ↦ by
  obtain ⟨m, hm⟩ := h .halving point
    ⟨2 * log 2, by
      rintro _ ⟨n, rfl⟩
      exact Weights.entropy_partialMix_halving_le (fun i ↦ weightedEntropy_pointMass i) n⟩
    ⟨0, by rintro _ ⟨n, rfl⟩; exact entropy_nonneg _⟩
  have hd : Weights.halving.HasMixture (fun i ↦ pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) i)
      (dist m) := by
    refine ((isEmbedding_dist.continuous.tendsto m).comp hm).congr fun n ↦ ?_
    refine Distribution.ext fun i ↦ ?_
    rw [Function.comp_apply, partialMix_apply]
    exact map_finMix (F := fun x : ConvergentTail ↦ dist x i)
      (fun t x y ↦ by rw [dist_mix, mix_apply]) point Finset.nonempty_range_add_one
      fun j _ ↦ Weights.halving.pos j
  have hi (i : ℕ) : dist m i = (1 / 2) ^ (i + 1) := by
    rw [DiscreteClassical.hasMixture_iff.1 hd i, mixProb, tsum_eq_single i fun j hj ↦ by
      rw [pointMass_apply, ite_eq_right hj.symm, mul_zero], pointMass_apply, ite_eq_left rfl, mul_one,
      Weights.halving_apply]
  refine (tail_lt_one m).ne (tail_eq (tendsto_const_nhds.congr fun i ↦ ?_))
  rw [hi, ← mul_pow]
  norm_num

end ConvergentTail

end EnsembleSpace
