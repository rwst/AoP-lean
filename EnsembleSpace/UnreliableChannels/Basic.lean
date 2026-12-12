/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.Submodel
import ForMathlib.Analysis.Normed.Group.FunctionSeries
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Unreliable channels

The space of Example 4 of the note `book-problems/ES4/ES4-op1.tex`. A source leaves a particle at
home, outcome `0`, or tries to send it to the site `i ≥ 1`. The attempt succeeds with probability
`εᵢ`, where `∑ᵢ εᵢ < ∞`, and otherwise the particle stays at home. So "attempt `i`" is the
distribution `uᵢ = ε̄ᵢ δ₀ + εᵢ δᵢ` of the outcome, and `u₀ = δ₀`. The ensembles are all mixtures
`x = ∑ᵢ qᵢ uᵢ`, finite or infinite: a set of distributions on `ℕ`, with the Shannon entropy and the
topology `τ_S` of the discrete classical space.

`x` determines the selection probabilities `q`, by `xᵢ = εᵢ qᵢ` for `i ≥ 1`. The entropy is finite
and at most `(2 + ∑_{i ≥ 1} εᵢ) / e`, because
`S(x) = η(x₀) + ∑_{i ≥ 1} εᵢ η(qᵢ) + ∑_{i ≥ 1} qᵢ η(εᵢ)` with `η(t) = -t log t ≤ 1 / e`.

On this set `τ_S` is the topology of convergence of each `qᵢ`, `i ≥ 1`. The tails
`(qᵢ)_{i ≥ 1}` form the compact set of non-negative sequences with sum at most one, and `x` is a
continuous function of the tail: the three parts of `S` are, because `∑ᵢ εᵢ < ∞` and
`η(εᵢ) → 0`. So the space is compact.

The mixing distance is studied in `EnsembleSpace.UnreliableChannels.MixingDistance`.

## Main definitions

* `EnsembleSpace.UnreliableChannels.Channels`: the success probabilities `ε`.
* `EnsembleSpace.UnreliableChannels.Selection`: the mixtures `∑ᵢ qᵢ uᵢ`, an ensemble space as a
  convex subset of the discrete classical space.
* `EnsembleSpace.UnreliableChannels.Selection.dist`: the distribution `x` of the outcome.
* `EnsembleSpace.UnreliableChannels.Selection.coeff`: the selection probabilities `q`.
* `EnsembleSpace.UnreliableChannels.attempt`: the ensembles `uᵢ`.

## Main results

* `EnsembleSpace.UnreliableChannels.mem_selections_iff`: `x` is a selection exactly when
  `∑_{i ≥ 1} xᵢ / εᵢ ≤ 1`;
* `EnsembleSpace.UnreliableChannels.entropy_le`: the bound of the entropy;
* `EnsembleSpace.UnreliableChannels.instCompactSpace`: the space is compact;
* `EnsembleSpace.UnreliableChannels.tendsto_iff`: convergence is convergence of each `qᵢ`,
  `i ≥ 1`;
* `EnsembleSpace.UnreliableChannels.orthogonal_attempt_iff`: which attempts are orthogonal;
* `EnsembleSpace.UnreliableChannels.tendsto_attempt`: `uₙ → u₀`.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace.UnreliableChannels

open DiscreteClassical

/-- The success probabilities `εᵢ ∈ (0, 1]` of the attempts to reach the sites `i ≥ 1`, with
`∑ᵢ εᵢ < ∞`. The value `ε₀` plays no role. The note takes `ε₁ = 1` and `εᵢ < 1` for `i ≥ 2`; this
is assumed where it matters. -/
structure Channels where
  /-- The success probabilities. -/
  prob : ℕ → Ioc (0 : ℝ) 1
  summable : Summable fun i ↦ (prob i : ℝ)

namespace Channels

instance : CoeFun Channels fun _ ↦ ℕ → Ioc (0 : ℝ) 1 := ⟨prob⟩

/-- The success probabilities `εᵢ = 2^{1 - i}` of the note, with `ε₀ = 1`. -/
def halving : Channels where
  prob i := ⟨(1 / 2) ^ (i - 1), by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  summable := (summable_nat_add_iff 1).1 <| by
    simpa using summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

end Channels

variable (ε : Channels)

lemma prob_pos (i : ℕ) : 0 < (ε i : ℝ) := (ε i).2.1

lemma prob_le_one (i : ℕ) : (ε i : ℝ) ≤ 1 := (ε i).2.2

lemma one_sub_prob_nonneg (i : ℕ) : 0 ≤ 1 - (ε i : ℝ) := sub_nonneg.2 (prob_le_one ε i)

/-! ### The distribution of the outcome -/

/-- The probability of the outcome `i` if the attempts are selected with the probabilities `q`: the
attempt `i` succeeds, or, for `i = 0`, some attempt fails. For `i = 0` the sum does not depend on
`ε₀`. -/
def outcomeProb (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ε i * q i + if i = 0 then ∑' j, (1 - (ε j : ℝ)) * q j else 0

@[simp] lemma outcomeProb_succ (q : ℕ → ℝ) (i : ℕ) :
    outcomeProb ε q (i + 1) = ε (i + 1) * q (i + 1) := by simp [outcomeProb]

lemma outcomeProb_of_ne_zero (q : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    outcomeProb ε q i = ε i * q i := by simp [outcomeProb, hi]

variable {ε} {q : ℕ → ℝ}

lemma summable_prob_mul (h₀ : ∀ i, 0 ≤ q i) (h₁ : Summable q) : Summable fun i ↦ (ε i : ℝ) * q i :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (prob_pos ε i).le (h₀ i))
    (fun i ↦ mul_le_of_le_one_left (h₀ i) (prob_le_one ε i)) h₁

lemma summable_one_sub_prob_mul (h₀ : ∀ i, 0 ≤ q i) (h₁ : Summable q) :
    Summable fun i ↦ (1 - (ε i : ℝ)) * q i :=
  (h₁.sub (summable_prob_mul (ε := ε) h₀ h₁)).congr fun i ↦ by ring

lemma outcomeProb_nonneg (h₀ : ∀ i, 0 ≤ q i) (i : ℕ) : 0 ≤ outcomeProb ε q i := by
  refine add_nonneg (mul_nonneg (prob_pos ε i).le (h₀ i)) ?_
  split_ifs
  · exact tsum_nonneg fun j ↦ mul_nonneg (one_sub_prob_nonneg ε j) (h₀ j)
  · exact le_rfl

lemma hasSum_outcomeProb (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) : HasSum (outcomeProb ε q) 1 := by
  have h₂ := summable_prob_mul (ε := ε) h₀ h₁.summable
  have h₃ := summable_one_sub_prob_mul (ε := ε) h₀ h₁.summable
  have h : HasSum (outcomeProb ε q) (∑' i, (ε i : ℝ) * q i + ∑' j, (1 - (ε j : ℝ)) * q j) := by
    refine h₂.hasSum.add ?_
    simpa using hasSum_ite_eq (0 : ℕ) (∑' j, (1 - (ε j : ℝ)) * q j)
  rwa [← h₂.tsum_add h₃, (h₁.congr_fun fun i ↦ by ring).tsum_eq] at h

/-- `x₀ = 1 - ∑_{i ≥ 1} εᵢ qᵢ`. -/
lemma outcomeProb_zero (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) :
    outcomeProb ε q 0 = 1 - ∑' i, (ε (i + 1) : ℝ) * q (i + 1) := by
  have h := hasSum_outcomeProb (ε := ε) h₀ h₁
  have := h.summable.tsum_eq_zero_add
  simp only [h.tsum_eq, outcomeProb_succ] at this
  linarith

lemma le_one_of_hasSum (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) (i : ℕ) : q i ≤ 1 :=
  le_hasSum h₁ i fun j _ ↦ h₀ j

lemma summable_prob_mul_negMulLog (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) :
    Summable fun i ↦ (ε i : ℝ) * negMulLog (q i) :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (prob_pos ε i).le
    (negMulLog_nonneg (h₀ i) (le_one_of_hasSum h₀ h₁ i)))
    (fun i ↦ mul_le_mul_of_nonneg_left (negMulLog_le_exp_neg_one (h₀ i)) (prob_pos ε i).le)
    (ε.summable.mul_right _)

lemma negMulLog_prob_nonneg (i : ℕ) : 0 ≤ negMulLog (ε i : ℝ) :=
  negMulLog_nonneg (prob_pos ε i).le (prob_le_one ε i)

lemma summable_mul_negMulLog_prob (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) :
    Summable fun i ↦ q i * negMulLog (ε i : ℝ) :=
  .of_nonneg_of_le (fun i ↦ mul_nonneg (h₀ i) (negMulLog_prob_nonneg i))
    (fun i ↦ mul_le_mul_of_nonneg_left (negMulLog_le_exp_neg_one (prob_pos ε i).le) (h₀ i))
    (h₁.summable.mul_right _)

/-- The entropy of the outcome: `η(x₀) + ∑_{i ≥ 1} εᵢ η(qᵢ) + ∑_{i ≥ 1} qᵢ η(εᵢ)`. -/
lemma hasSum_negMulLog_outcomeProb (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) :
    HasSum (fun i ↦ negMulLog (outcomeProb ε q i)) (negMulLog (outcomeProb ε q 0) +
      (∑' i, (ε (i + 1) : ℝ) * negMulLog (q (i + 1)) +
        ∑' i, q (i + 1) * negMulLog (ε (i + 1) : ℝ))) := by
  refine HasSum.zero_add ?_
  refine (((summable_nat_add_iff 1).2 (summable_prob_mul_negMulLog (ε := ε) h₀ h₁)).hasSum.add
    ((summable_nat_add_iff 1).2
      (summable_mul_negMulLog_prob (ε := ε) h₀ h₁)).hasSum).congr_fun fun i ↦ ?_
  rw [outcomeProb_succ, negMulLog_mul]
  ring

/-! ### The space -/

variable (ε) in
/-- The mixtures `∑ᵢ qᵢ uᵢ` of the attempts, finite or infinite, as a set of distributions of the
outcome with finite Shannon entropy. -/
def selections : Set (Distribution (1 : ℕ → Ioc (0 : ℝ) 1)) :=
  {x | ∃ q : ℕ → ℝ, (∀ i, 0 ≤ q i) ∧ HasSum q 1 ∧ ∀ i, x i = outcomeProb ε q i}

variable (ε) in
lemma isConvexSet_selections : IsConvexSet ℝ (selections ε) := by
  refine .of_convexCombPair_mem fun p p' hp hp' hpp x hx y hy ↦ ?_
  obtain ⟨q, hq₀, hq₁, hq⟩ := hx
  obtain ⟨r, hr₀, hr₁, hr⟩ := hy
  rw [mix_eq_convexCombPair]
  set t : I := ⟨p, hp, by linarith⟩
  refine ⟨fun i ↦ t * q i + σ t * r i, fun i ↦ add_nonneg (mul_nonneg t.2.1 (hq₀ i))
    (mul_nonneg (σ t).2.1 (hr₀ i)), ?_, fun i ↦ ?_⟩
  · have := (hq₁.mul_left (t : ℝ)).add (hr₁.mul_left (σ t : ℝ))
    rwa [mul_one, mul_one, coe_add_coe_symm] at this
  · have h : ∑' j, (1 - (ε j : ℝ)) * (t * q j + σ t * r j) =
        t * ∑' j, (1 - (ε j : ℝ)) * q j + σ t * ∑' j, (1 - (ε j : ℝ)) * r j := by
      refine (((((summable_one_sub_prob_mul (ε := ε) hq₀ hq₁.summable).hasSum.mul_left
        (t : ℝ)).add ((summable_one_sub_prob_mul (ε := ε) hr₀ hr₁.summable).hasSum.mul_left
          (σ t : ℝ)))).congr_fun fun j ↦ ?_).tsum_eq
      ring
    rw [mix_apply, hq, hr, outcomeProb, outcomeProb, outcomeProb, h]
    split_ifs <;> ring

variable (ε) in
/-- The ensemble space of the unreliable channels: the random selections among the attempts. -/
def Selection : Type := selections ε

instance : ConvexSpace ℝ (Selection ε) := ConvexSpace.subtype _ (isConvexSet_selections ε)

instance : TopologicalSpace (Selection ε) := instTopologicalSpaceSubtype

namespace Selection

/-- The distribution `x` of the outcome. -/
def dist (x : Selection ε) : Distribution (1 : ℕ → Ioc (0 : ℝ) 1) := x.1

lemma dist_injective : Function.Injective (dist (ε := ε)) := Subtype.val_injective

lemma isEmbedding_dist : IsEmbedding (dist (ε := ε)) := .subtypeVal

/-- The probability `qᵢ` that the attempt `i` is selected. -/
def coeff (x : Selection ε) : ℕ → ℝ := x.2.choose

lemma coeff_nonneg (x : Selection ε) (i : ℕ) : 0 ≤ x.coeff i := x.2.choose_spec.1 i

lemma hasSum_coeff (x : Selection ε) : HasSum x.coeff 1 := x.2.choose_spec.2.1

lemma coeff_le_one (x : Selection ε) (i : ℕ) : x.coeff i ≤ 1 :=
  le_one_of_hasSum x.coeff_nonneg x.hasSum_coeff i

lemma dist_apply (x : Selection ε) (i : ℕ) : x.dist i = outcomeProb ε x.coeff i :=
  x.2.choose_spec.2.2 i

/-- `qᵢ = xᵢ / εᵢ` for `i ≥ 1`. -/
lemma coeff_of_ne_zero (x : Selection ε) {i : ℕ} (hi : i ≠ 0) : x.coeff i = x.dist i / ε i := by
  rw [dist_apply, outcomeProb_of_ne_zero ε _ hi, mul_div_cancel_left₀ _ (prob_pos ε i).ne']

/-- `q₀ = 1 - ∑_{i ≥ 1} qᵢ`. -/
lemma coeff_zero (x : Selection ε) : x.coeff 0 = 1 - ∑' i, x.coeff (i + 1) := by
  have := x.hasSum_coeff.summable.tsum_eq_zero_add
  rw [x.hasSum_coeff.tsum_eq] at this
  linarith

/-- A selection is determined by the probabilities `qᵢ`, `i ≥ 1`. -/
lemma ext_coeff_succ {x y : Selection ε} (h : ∀ i, x.coeff (i + 1) = y.coeff (i + 1)) : x = y := by
  have h' (i : ℕ) : x.coeff i = y.coeff i := by
    cases i with
    | zero => rw [coeff_zero, coeff_zero, tsum_congr h]
    | succ i => exact h i
  refine dist_injective (Distribution.ext fun i ↦ ?_)
  rw [dist_apply, dist_apply, funext h']

lemma ext_coeff {x y : Selection ε} (h : ∀ i, x.coeff i = y.coeff i) : x = y :=
  ext_coeff_succ fun i ↦ h (i + 1)

/-- The selection with the probabilities `q`. -/
def ofCoeff (q : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) : Selection ε :=
  ⟨.ofFun (outcomeProb ε q) (outcomeProb_nonneg h₀) (hasSum_outcomeProb h₀ h₁)
    (by simpa using (hasSum_negMulLog_outcomeProb (ε := ε) h₀ h₁).summable),
    q, h₀, h₁, fun _ ↦ rfl⟩

@[simp] lemma coeff_ofCoeff (q : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ q i) (h₁ : HasSum q 1) (i : ℕ) :
    (ofCoeff (ε := ε) q h₀ h₁).coeff i = q i := by
  set x := ofCoeff (ε := ε) q h₀ h₁
  have hs (i : ℕ) : x.coeff (i + 1) = q (i + 1) := by
    rw [coeff_of_ne_zero x i.succ_ne_zero, show x.dist (i + 1) = outcomeProb ε q (i + 1) from rfl,
      outcomeProb_succ, mul_div_cancel_left₀ _ (prob_pos ε _).ne']
  cases i with
  | zero =>
    have := h₁.summable.tsum_eq_zero_add
    rw [h₁.tsum_eq] at this
    rw [coeff_zero, tsum_congr hs]
    linarith
  | succ i => exact hs i

end Selection

/-- The note's description of the space: `x` is a mixture of the attempts exactly when
`∑_{i ≥ 1} xᵢ / εᵢ ≤ 1`. -/
theorem mem_selections_iff {x : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)} :
    x ∈ selections ε ↔
      (Summable fun i ↦ x (i + 1) / ε (i + 1)) ∧ ∑' i, x (i + 1) / ε (i + 1) ≤ 1 := by
  constructor
  · intro hx
    have h (i : ℕ) : Selection.coeff ⟨x, hx⟩ (i + 1) = x (i + 1) / ε (i + 1) :=
      Selection.coeff_of_ne_zero ⟨x, hx⟩ i.succ_ne_zero
    simp only [← h]
    refine ⟨(summable_nat_add_iff 1).2 (Selection.hasSum_coeff _).summable, ?_⟩
    linarith [Selection.coeff_zero ⟨x, hx⟩, Selection.coeff_nonneg ⟨x, hx⟩ 0]
  · rintro ⟨h, h'⟩
    set q : ℕ → ℝ := fun i ↦
      i.casesOn (1 - ∑' i, x (i + 1) / ε (i + 1)) fun i ↦ x (i + 1) / ε (i + 1)
    have hq₀ (i : ℕ) : 0 ≤ q i := by
      cases i with
      | zero => exact sub_nonneg.2 h'
      | succ i => exact div_nonneg (x.nonneg _) (prob_pos ε _).le
    have hq₁ : HasSum q 1 := by
      have := HasSum.zero_add (f := q) h.hasSum
      simpa [q] using this
    have hs (i : ℕ) : x (i + 1) = ε (i + 1) * q (i + 1) :=
      (mul_div_cancel₀ _ (prob_pos ε _).ne').symm
    refine ⟨q, hq₀, hq₁, fun i ↦ ?_⟩
    cases i with
    | zero =>
      have := x.hasSum.summable.tsum_eq_zero_add
      rw [x.hasSum.tsum_eq] at this
      rw [outcomeProb_zero hq₀ hq₁, ← tsum_congr hs]
      linarith
    | succ i => rw [outcomeProb_succ, hs]

instance : Nonempty (Selection ε) :=
  ⟨.ofCoeff (Pi.single 0 1) (fun j ↦ by by_cases h : j = 0 <;> simp [h]) (hasSum_pi_single 0 1)⟩

/-- The random selections among the attempts, with the Shannon entropy and the topology of the
discrete classical space, form an ensemble space. -/
instance instEnsembleSpace : EnsembleSpace (Selection ε) :=
  have : Nonempty (selections ε) := inferInstanceAs (Nonempty (Selection ε))
  EnsembleSpace.subtype _ (isConvexSet_selections ε)

lemma entropy_eq (x : Selection ε) : entropy x = weightedEntropy x.dist := rfl

/-- The distribution of the outcome respects mixing. -/
lemma dist_mix (p : I) (x y : Selection ε) : (mix p x y).dist = mix p x.dist y.dist :=
  val_mix_subtype _ (isConvexSet_selections ε) p x y

/-- Orthogonality is disjointness of the supports of the outcomes. -/
lemma orthogonal_iff_dist {x y : Selection ε} :
    Orthogonal x y ↔ ∀ i, x.dist i = 0 ∨ y.dist i = 0 := by
  have : Nonempty (selections ε) := inferInstanceAs (Nonempty (Selection ε))
  exact (orthogonal_subtype_iff _ (isConvexSet_selections ε) x y).trans orthogonal_iff_of_one

/-- The selection probabilities respect mixing. -/
lemma coeff_mix (p : I) (x y : Selection ε) (i : ℕ) :
    (mix p x y).coeff i = p * x.coeff i + σ p * y.coeff i := by
  have hs (i : ℕ) :
      (mix p x y).coeff (i + 1) = p * x.coeff (i + 1) + σ p * y.coeff (i + 1) := by
    simp only [Selection.coeff_of_ne_zero _ i.succ_ne_zero, dist_mix, mix_apply]
    ring
  cases i with
  | zero =>
    have hx := (summable_nat_add_iff 1).2 x.hasSum_coeff.summable
    have hy := (summable_nat_add_iff 1).2 y.hasSum_coeff.summable
    rw [Selection.coeff_zero, tsum_congr hs, (hx.mul_left _).tsum_add (hy.mul_left _),
      tsum_mul_left, tsum_mul_left, Selection.coeff_zero x, Selection.coeff_zero y, coe_symm_eq]
    ring
  | succ i => exact hs i

/-- The entropy of the outcome, in nats, is at most `(2 + ∑_{i ≥ 1} εᵢ) / e`. -/
theorem entropy_le (x : Selection ε) :
    entropy x ≤ (2 + ∑' i, (ε (i + 1) : ℝ)) * exp (-1) := by
  have hε := (summable_nat_add_iff 1).2 ε.summable
  have hq := (summable_nat_add_iff 1).2 x.hasSum_coeff.summable
  have h := (hasSum_negMulLog_outcomeProb (ε := ε) x.coeff_nonneg x.hasSum_coeff).tsum_eq
  have h₁ : entropy x = ∑' i, negMulLog (outcomeProb ε x.coeff i) := by
    simp [entropy_eq, weightedEntropy, Selection.dist_apply]
  have h₂ := negMulLog_le_exp_neg_one (outcomeProb_nonneg (ε := ε) x.coeff_nonneg 0)
  have h₃ : ∑' i, (ε (i + 1) : ℝ) * negMulLog (x.coeff (i + 1)) ≤
      (∑' i, (ε (i + 1) : ℝ)) * exp (-1) := by
    rw [← tsum_mul_right]
    exact ((summable_nat_add_iff 1).2 (summable_prob_mul_negMulLog (ε := ε) x.coeff_nonneg
      x.hasSum_coeff)).tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
        (negMulLog_le_exp_neg_one (x.coeff_nonneg _)) (prob_pos ε _).le) (hε.mul_right _)
  have h₄ : ∑' i, x.coeff (i + 1) * negMulLog (ε (i + 1) : ℝ) ≤ exp (-1) := by
    refine (((summable_nat_add_iff 1).2 (summable_mul_negMulLog_prob (ε := ε) x.coeff_nonneg
      x.hasSum_coeff)).tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
        (negMulLog_le_exp_neg_one (prob_pos ε _).le) (x.coeff_nonneg _)) (hq.mul_right _)).trans ?_
    rw [tsum_mul_right]
    refine mul_le_of_le_one_left (exp_pos _).le ?_
    linarith [x.coeff_zero, x.coeff_nonneg 0]
  rw [h₁, h]
  linarith

/-! ### The topology -/

/-- The non-negative sequences with sum at most one: the tails `(qᵢ)_{i ≥ 1}`. -/
def tails : Set (ℕ → ℝ) := {r | (∀ i, 0 ≤ r i) ∧ ∀ s : Finset ℕ, ∑ i ∈ s, r i ≤ 1}

lemma isCompact_tails : IsCompact tails := by
  refine (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun r hr i _ ↦ ⟨hr.1 i, by simpa using hr.2 {i}⟩
  have : tails = (⋂ i, {r : ℕ → ℝ | 0 ≤ r i}) ∩ ⋂ s : Finset ℕ, {r | ∑ i ∈ s, r i ≤ 1} := by
    ext
    simp [tails]
  rw [this]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (_root_.continuous_apply i)).inter
    (isClosed_iInter fun s ↦ isClosed_le (by fun_prop) continuous_const)

lemma summable_of_mem_tails {r : ℕ → ℝ} (hr : r ∈ tails) : Summable r :=
  summable_of_sum_le hr.1 hr.2

/-- The probabilities `q` with the given tail. -/
def ofTailFun (r : ℕ → ℝ) (i : ℕ) : ℝ := i.casesOn (1 - ∑' i, r i) fun i ↦ r i

lemma ofTailFun_nonneg {r : ℕ → ℝ} (hr : r ∈ tails) (i : ℕ) : 0 ≤ ofTailFun r i := by
  cases i with
  | zero => exact sub_nonneg.2 ((summable_of_mem_tails hr).tsum_le_of_sum_le hr.2)
  | succ i => exact hr.1 i

lemma hasSum_ofTailFun {r : ℕ → ℝ} (hr : r ∈ tails) : HasSum (ofTailFun r) 1 := by
  simpa [ofTailFun] using HasSum.zero_add (f := ofTailFun r) (summable_of_mem_tails hr).hasSum

/-- The selection with the given tail. -/
def ofTail (r : tails) : Selection ε :=
  .ofCoeff (ofTailFun r) (ofTailFun_nonneg r.2) (hasSum_ofTailFun r.2)

lemma coeff_ofTail (r : tails) (i : ℕ) : (ofTail (ε := ε) r).coeff (i + 1) = r.1 i := by
  rw [ofTail, Selection.coeff_ofCoeff]
  rfl

/-- The tail `(qᵢ)_{i ≥ 1}` of a selection. -/
def tail (x : Selection ε) : tails :=
  ⟨fun i ↦ x.coeff (i + 1), fun _ ↦ x.coeff_nonneg _, fun s ↦ by
    have := sum_le_hasSum (s.map (addRightEmbedding 1)) (fun i _ ↦ x.coeff_nonneg i) x.hasSum_coeff
    simpa using this⟩

lemma ofTail_tail (x : Selection ε) : ofTail (tail x) = x :=
  Selection.ext_coeff_succ fun i ↦ by rw [coeff_ofTail, tail]

lemma tendsto_negMulLog_prob : Tendsto (fun i ↦ negMulLog (ε i : ℝ)) cofinite (𝓝 0) := by
  simpa [Function.comp_def] using
    (continuous_negMulLog.tendsto 0).comp ε.summable.tendsto_cofinite_zero

/-- The selection depends continuously on its tail. -/
lemma continuous_ofTail : Continuous (ofTail (ε := ε)) := by
  have hr (i : ℕ) : Continuous fun r : tails ↦ r.1 i :=
    (_root_.continuous_apply i).comp continuous_subtypeVal
  have hε := (summable_nat_add_iff 1).2 ε.summable
  have h₀ : Continuous fun r : tails ↦ (ofTail (ε := ε) r).dist 0 := by
    have h (r : tails) :
        (ofTail (ε := ε) r).dist 0 = 1 - ∑' i, (ε (i + 1) : ℝ) * r.1 i := by
      rw [Selection.dist_apply, outcomeProb_zero (Selection.coeff_nonneg _)
        (Selection.hasSum_coeff _)]
      simp only [coeff_ofTail]
    simp only [h]
    refine continuous_const.sub (continuous_tsum (fun i ↦ continuous_const.mul (hr i)) hε
      fun i r ↦ ?_)
    rw [norm_of_nonneg (mul_nonneg (prob_pos ε _).le (r.2.1 i))]
    exact mul_le_of_le_one_right (prob_pos ε _).le (by simpa using r.2.2 {i})
  refine Selection.isEmbedding_dist.continuous_iff.2 (continuous_iff.2 ⟨fun i ↦ ?_, ?_⟩)
  · cases i with
    | zero => exact h₀
    | succ i =>
      simp only [Function.comp_apply, Selection.dist_apply, outcomeProb_succ, coeff_ofTail]
      exact continuous_const.mul (hr i)
  · have h (r : tails) : weightedEntropy (ofTail (ε := ε) r).dist =
        negMulLog ((ofTail (ε := ε) r).dist 0) +
          (∑' i, (ε (i + 1) : ℝ) * negMulLog (r.1 i) +
            ∑' i, r.1 i • negMulLog (ε (i + 1) : ℝ)) := by
      have := (hasSum_negMulLog_outcomeProb (ε := ε) (ofTail (ε := ε) r).coeff_nonneg
        (ofTail (ε := ε) r).hasSum_coeff).tsum_eq
      simp only [← Selection.dist_apply, coeff_ofTail] at this
      simpa [weightedEntropy] using this
    simp only [Function.comp_apply, h]
    refine (continuous_negMulLog.comp h₀).add (Continuous.add ?_ ?_)
    · refine continuous_tsum (fun i ↦ continuous_const.mul (continuous_negMulLog.comp (hr i)))
        (hε.mul_right (exp (-1))) fun i r ↦ ?_
      have h₁ : r.1 i ≤ 1 := by simpa using r.2.2 {i}
      rw [norm_of_nonneg (mul_nonneg (prob_pos ε _).le (negMulLog_nonneg (r.2.1 i) h₁))]
      exact mul_le_mul_of_nonneg_left (negMulLog_le_exp_neg_one (r.2.1 i)) (prob_pos ε _).le
    · refine continuous_tsum_smul_of_tendsto_zero (C := 1) hr (fun s r ↦ ?_)
        (tendsto_negMulLog_prob.comp (add_left_injective 1).tendsto_cofinite)
      simpa [abs_of_nonneg (r.2.1 _)] using r.2.2 s

/-- The space of the unreliable channels is compact. -/
instance instCompactSpace : CompactSpace (Selection ε) := by
  have := isCompact_iff_compactSpace.1 isCompact_tails
  rw [← isCompact_univ_iff, ← (Function.LeftInverse.surjective ofTail_tail).range_eq]
  exact isCompact_range continuous_ofTail

lemma continuous_dist_apply (i : ℕ) : Continuous fun x : Selection ε ↦ x.dist i :=
  (continuous_apply i).comp Selection.isEmbedding_dist.continuous

/-- The selection probabilities `qᵢ` with `i ≥ 1` are continuous. For `q₀` see
`EnsembleSpace.UnreliableChannels.not_continuous_coeff_zero`. -/
lemma continuous_coeff {i : ℕ} (hi : i ≠ 0) : Continuous fun x : Selection ε ↦ x.coeff i := by
  simp only [Selection.coeff_of_ne_zero _ hi]
  exact (continuous_dist_apply i).div_const _

/-- The topology of the space is the topology of convergence of each `qᵢ`, `i ≥ 1`. -/
theorem isClosedEmbedding_coeff :
    IsClosedEmbedding fun (x : Selection ε) (i : ℕ) ↦ x.coeff (i + 1) :=
  (continuous_pi fun i ↦ continuous_coeff i.succ_ne_zero).isClosedEmbedding
    fun _ _ h ↦ Selection.ext_coeff_succ (congrFun h)

lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → Selection ε} {x : Selection ε} :
    Tendsto u l (𝓝 x) ↔
      ∀ i, Tendsto (fun n ↦ (u n).coeff (i + 1)) l (𝓝 (x.coeff (i + 1))) := by
  rw [isClosedEmbedding_coeff.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-! ### The attempts -/

/-- The ensemble `uᵢ`, "attempt `i`"; `u₀` is "no attempt". -/
def attempt (i : ℕ) : Selection ε :=
  .ofCoeff (Pi.single i 1) (fun j ↦ by by_cases h : j = i <;> simp [h]) (hasSum_pi_single i 1)

lemma coeff_attempt (i j : ℕ) : (attempt (ε := ε) i).coeff j = if j = i then 1 else 0 := by
  rw [attempt, Selection.coeff_ofCoeff, Pi.single_apply]

/-- The note's definition of the attempts: `uᵢ = εᵢ δᵢ + ε̄ᵢ δ₀`, and `u₀ = δ₀`. -/
lemma dist_attempt (i : ℕ) : (attempt (ε := ε) i).dist =
    mix ⟨ε i, (prob_pos ε i).le, prob_le_one ε i⟩ (pointMass i) (pointMass 0) := by
  refine Distribution.ext fun j ↦ ?_
  have h : ∑' k, (1 - (ε k : ℝ)) * (attempt (ε := ε) i).coeff k = 1 - ε i := by
    rw [tsum_eq_single i fun k hk ↦ by simp [coeff_attempt, hk]]
    simp [coeff_attempt]
  rw [Selection.dist_apply, outcomeProb, h, mix_apply, pointMass_apply, pointMass_apply,
    coeff_attempt, coe_symm_eq]
  rcases eq_or_ne j i with rfl | h
  · by_cases h' : j = 0 <;> simp [h']
  · simp [h]

lemma dist_attempt_zero : (attempt (ε := ε) 0).dist = pointMass 0 := by
  rw [dist_attempt, mix_self]

/-- Every ensemble is the mixture of the attempts with the weights `qⱼ`: `x = ∑ⱼ qⱼ uⱼ`. -/
lemma hasSum_coeff_mul_attempt (x : Selection ε) (i : ℕ) :
    HasSum (fun j ↦ x.coeff j * (attempt (ε := ε) j).dist i) (x.dist i) := by
  rw [Selection.dist_apply]
  have h₁ : HasSum (fun j ↦ if j = i then (ε i : ℝ) * x.coeff i else 0) (ε i * x.coeff i) :=
    hasSum_ite_eq i _
  have h₂ : HasSum (fun j ↦ if i = 0 then (1 - (ε j : ℝ)) * x.coeff j else 0)
      (if i = 0 then ∑' j, (1 - (ε j : ℝ)) * x.coeff j else 0) := by
    split_ifs
    · exact (summable_one_sub_prob_mul x.coeff_nonneg x.hasSum_coeff.summable).hasSum
    · exact hasSum_zero
  refine (h₁.add h₂).congr_fun fun j ↦ ?_
  rw [dist_attempt, mix_apply, pointMass_apply, pointMass_apply, coe_symm_eq]
  by_cases h : j = i
  · subst h
    split_ifs <;> simp <;> ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    split_ifs <;> simp [mul_comm]

/-- `uₙ → u₀`: experimentally, an attempt at a far site is almost the same as no attempt. -/
theorem tendsto_attempt : Tendsto (attempt (ε := ε)) atTop (𝓝 (attempt 0)) := by
  refine tendsto_iff.2 fun i ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (i + 1)] with n hn
  simp [coeff_attempt, hn.ne]

/-- Two different attempts are orthogonal exactly when one of them always succeeds. -/
theorem orthogonal_attempt_iff {i j : ℕ} (h : i ≠ j) :
    Orthogonal (attempt (ε := ε) i) (attempt j) ↔
      (i ≠ 0 ∧ (ε i : ℝ) = 1) ∨ (j ≠ 0 ∧ (ε j : ℝ) = 1) := by
  have h₀ (k : ℕ) : (attempt (ε := ε) k).dist 0 = 0 ↔ k ≠ 0 ∧ (ε k : ℝ) = 1 := by
    rw [dist_attempt, mix_apply, pointMass_apply, pointMass_apply, coe_symm_eq]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Ne.symm hk, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  have h₁ {k l : ℕ} (hl : l ≠ 0) (hkl : l ≠ k) : (attempt (ε := ε) k).dist l = 0 := by
    simp [dist_attempt, mix_apply, pointMass_apply, hl, hkl]
  rw [orthogonal_iff_dist, ← h₀, ← h₀]
  refine ⟨fun H ↦ H 0, fun H l ↦ ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · exact H
  · by_cases hli : l = i
    · exact .inr (h₁ hl (hli ▸ h))
    · exact .inl (h₁ hl hli)

/-- "Attempt `1`" and "no attempt" are orthogonal if the attempt `1` always succeeds. -/
lemma orthogonal_attempt_zero_one (h : (ε 1 : ℝ) = 1) :
    Orthogonal (attempt (ε := ε) 0) (attempt 1) :=
  (orthogonal_attempt_iff zero_ne_one).2 (.inr ⟨one_ne_zero, h⟩)

/-- The entropy of the attempt `n ≥ 1` is `I(εₙ)`. -/
lemma entropy_attempt {n : ℕ} (hn : n ≠ 0) :
    entropy (attempt (ε := ε) n) = binEntropy (ε n) := by
  have : Orthogonal (pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) n) (pointMass 0) :=
    (orthogonal_pointMass_iff hn).2 ⟨by simp, by simp⟩
  rw [entropy_eq, dist_attempt, ← entropy_eq_weightedEntropy, this]
  simp

lemma entropy_attempt_zero : entropy (attempt (ε := ε) 0) = 0 := by
  rw [entropy_eq, dist_attempt_zero, weightedEntropy_pointMass]

end EnsembleSpace.UnreliableChannels
