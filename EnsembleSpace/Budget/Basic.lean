/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.FiniteMean
public import EnsembleSpace.Reducible
public import EnsembleSpace.Submodel
import EnsembleSpace.DiscreteClassical.Separate
import EnsembleSpace.MissingTail.Basic
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Finite resolution and a budget

The ensemble space of Example 1 of `book-problems/ES4/ES4-op1-op1.tex`, in a more general form. The
outcomes are the points of a countable topological space `α`, and an outcome `i` has a cost `N i ≥ 0`.
The ensembles are the probability distributions `x` of finite Shannon entropy such that

* (R) the set of the possible outcomes `{i | 0 < x i}` is open;
* (C) the mean cost `∑ᵢ Nᵢ xᵢ` is less than one.

The entropy and the topology are those of the discrete classical space. In the note `α` is the set of
the rational numbers between `0` and `1`, see `EnsembleSpace.Budget.Rational`. The proofs use only that
the outcomes without cost are dense and, for the decomposition of every ensemble, that `α` is a `T₁`
space without isolated points in which the clopen sets are a basis.

Everything rests on one construction: a distribution `a` that satisfies (R) and has a finite mean cost
becomes as cheap as we like, without a change of its support, if it is diluted with an outcome
`g` without cost that `a` contains (`EnsembleSpace.Budget.exists_cheap`).

## Main definitions

* `EnsembleSpace.Budget N`: the space.
* `EnsembleSpace.Budget.mean`: the mean cost.

## Main results

* `EnsembleSpace.Budget.exists_hasMixture_iff_summable`, `EnsembleSpace.Budget.mixtureComplete`:
  Example 1(a);
* `EnsembleSpace.Budget.separate_iff`, `EnsembleSpace.Budget.orthogonal_iff`: Example 1(b);
* `EnsembleSpace.Budget.exists_eq_mix_orthogonal`, `EnsembleSpace.Budget.not_isExtremePoint`,
  `EnsembleSpace.Budget.isReducible`: Example 1(c).
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology TopologicalSpace unitInterval
open scoped NNReal

namespace EnsembleSpace

open DiscreteClassical

variable {α : Type*} [TopologicalSpace α]

/-- The distributions of finite entropy with open support and a mean cost below one. -/
def budgetSet (N : α → ℝ≥0) : Set (Distribution (1 : α → Ioc (0 : ℝ) 1)) :=
  {x | IsOpen {i | 0 < x i} ∧ (Summable fun i ↦ (N i : ℝ) * x i) ∧ ∑' i, (N i : ℝ) * x i < 1}

/-- The space of Example 1 of `ES4-op1-op1`: the distributions of finite entropy with open support and
a mean cost below one. -/
def Budget (N : α → ℝ≥0) : Type _ := budgetSet N

variable {N : α → ℝ≥0}

namespace Budget

/-! ### The space -/

omit [TopologicalSpace α] in
lemma pos_mix_iff {w : α → Ioc (0 : ℝ) 1} {t : I} (h₀ : 0 < (t : ℝ)) (h₁ : (t : ℝ) < 1)
    (a b : Distribution w) (i : α) : 0 < mix t a b i ↔ 0 < a i ∨ 0 < b i := by
  have h₂ : 0 < 1 - (t : ℝ) := sub_pos.2 h₁
  rw [mix_apply, coe_symm_eq]
  constructor
  · intro h
    by_contra! hc
    rw [le_antisymm hc.1 (a.nonneg i), le_antisymm hc.2 (b.nonneg i)] at h
    simp at h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg (mul_pos h₀ h) (mul_nonneg h₂.le (b.nonneg i))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀.le (a.nonneg i)) (mul_pos h₂ h)

variable (N) in
lemma isConvexSet_budgetSet : IsConvexSet ℝ (budgetSet N) := by
  refine .of_convexCombPair_mem fun s t hs ht hst a ha b hb ↦ ?_
  rw [mix_eq_convexCombPair]
  set r : I := ⟨s, hs, by linarith⟩
  rcases hs.eq_or_lt with h | h₀
  · have : r = 0 := Subtype.ext h.symm
    rwa [this, mix_zero]
  rcases ht.eq_or_lt with h | h₁
  · have : r = 1 := Subtype.ext (show s = 1 by linarith)
    rwa [this, mix_one]
  have hsum : HasSum (fun i ↦ (N i : ℝ) * mix r a b i)
      (s * ∑' i, (N i : ℝ) * a i + t * ∑' i, (N i : ℝ) * b i) := by
    refine ((ha.2.1.hasSum.mul_left s).add (hb.2.1.hasSum.mul_left t)).congr_fun fun i ↦ ?_
    rw [mix_apply, coe_symm_eq, ← eq_sub_of_add_eq' hst]
    ring
  refine ⟨?_, hsum.summable, ?_⟩
  · simp only [pos_mix_iff (t := r) h₀ (show s < 1 by linarith)]
    exact ha.1.union hb.1
  · rw [hsum.tsum_eq]
    nlinarith [ha.2.2, hb.2.2]

instance : ConvexSpace ℝ (Budget N) := ConvexSpace.subtype _ (isConvexSet_budgetSet N)

instance : TopologicalSpace (Budget N) := instTopologicalSpaceSubtype

/-- The distribution of the outcome. -/
def dist (x : Budget N) : Distribution (1 : α → Ioc (0 : ℝ) 1) := x.1

lemma dist_injective : Function.Injective (dist (N := N)) := Subtype.val_injective

lemma isEmbedding_dist : IsEmbedding (dist (N := N)) := .subtypeVal

lemma dist_mix (t : I) (x y : Budget N) : dist (mix t x y) = mix t (dist x) (dist y) :=
  val_mix_subtype _ (isConvexSet_budgetSet N) t x y

lemma isOpen_support (x : Budget N) : IsOpen {i | 0 < dist x i} := x.2.1

/-- The ensemble as a distribution of finite mean cost. -/
def toFiniteMean (x : Budget N) : FiniteMean (1 : α → Ioc (0 : ℝ) 1) N := .mk (dist x) x.2.2.1

@[simp] lemma dist_toFiniteMean (x : Budget N) : FiniteMean.dist (toFiniteMean x) = dist x := rfl

/-- The mean cost: the fraction of the budget that is used. -/
def mean (x : Budget N) : ℝ := FiniteMean.mean (toFiniteMean x)

lemma hasSum_mean (x : Budget N) : HasSum (fun i ↦ (N i : ℝ) * dist x i) (mean x) :=
  FiniteMean.hasSum_mean _

lemma mean_nonneg (x : Budget N) : 0 ≤ mean x := FiniteMean.mean_nonneg _

lemma mean_lt_one (x : Budget N) : mean x < 1 := x.2.2.2

/-- The mean cost respects mixing. -/
lemma mean_mix (t : I) (x y : Budget N) : mean (mix t x y) = t * mean x + σ t * mean y := by
  have : toFiniteMean (mix t x y) = mix t (toFiniteMean x) (toFiniteMean y) :=
    FiniteMean.dist_injective <| by
      rw [FiniteMean.dist_mix]
      exact dist_mix t x y
  rw [mean, this, FiniteMean.mean_mix]
  rfl

/-- The ensemble with the distribution `a`. -/
def ofDist (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) (ho : IsOpen {i | 0 < a i}) {m : ℝ}
    (hm : HasSum (fun i ↦ (N i : ℝ) * a i) m) (h1 : m < 1) : Budget N :=
  ⟨a, ho, hm.summable, hm.tsum_eq.trans_lt h1⟩

@[simp] lemma dist_ofDist (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) (ho : IsOpen {i | 0 < a i})
    {m : ℝ} (hm : HasSum (fun i ↦ (N i : ℝ) * a i) m) (h1 : m < 1) :
    dist (ofDist a ho hm h1) = a := rfl

lemma mean_ofDist (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) (ho : IsOpen {i | 0 < a i})
    {m : ℝ} (hm : HasSum (fun i ↦ (N i : ℝ) * a i) m) (h1 : m < 1) :
    mean (ofDist a ho hm h1) = m := hm.tsum_eq

omit [TopologicalSpace α] in
lemma exists_pos (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) : ∃ i, 0 < a i := by
  by_contra! h
  exact zero_ne_one (hasSum_zero.unique
    (a.hasSum.congr_fun fun i ↦ (le_antisymm (h i) (a.nonneg i)).symm))

instance instEnsembleSpace [Countable α] [Nonempty (Budget N)] : EnsembleSpace (Budget N) :=
  have : Nonempty α := (exists_pos (dist (Classical.arbitrary (Budget N)))).nonempty
  have : Nonempty (budgetSet N) := ‹Nonempty (Budget N)›
  EnsembleSpace.subtype _ (isConvexSet_budgetSet N)

lemma entropy_eq [Countable α] [Nonempty (Budget N)] (x : Budget N) :
    entropy x = weightedEntropy (dist x) := rfl

lemma entropy_nonneg [Countable α] [Nonempty (Budget N)] (x : Budget N) : 0 ≤ entropy x :=
  weightedEntropy_nonneg _

/-- Two ensembles are orthogonal if and only if their supports are disjoint. -/
theorem orthogonal_iff [Countable α] [Nonempty (Budget N)] {x y : Budget N} :
    Orthogonal x y ↔ ∀ i, dist x i = 0 ∨ dist y i = 0 := by
  have : Nonempty α := (exists_pos (dist x)).nonempty
  have : Nonempty (budgetSet N) := ‹Nonempty (Budget N)›
  exact (orthogonal_subtype_iff _ (isConvexSet_budgetSet N) x y).trans orthogonal_iff_of_one

/-! ### Constructions -/

omit [TopologicalSpace α] in
/-- A function `0 ≤ f ≤ a` of sum `m > 0`, normalized, is a distribution of finite entropy. -/
lemma exists_normalized (a : Distribution (1 : α → Ioc (0 : ℝ) 1)) {f : α → ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (hle : ∀ i, f i ≤ a i) {m : ℝ} (hm : HasSum f m) (hm₀ : 0 < m) :
    ∃ c : Distribution (1 : α → Ioc (0 : ℝ) 1), ∀ i, c i = m⁻¹ * f i := by
  have hS : Summable fun i ↦ (((1 : α → Ioc (0 : ℝ) 1) i : Ioc (0 : ℝ) 1) : ℝ) * negMulLog (f i) :=
    .of_nonneg_of_le
      (fun i ↦ mul_nonneg (weight_pos i).le (negMulLog_nonneg (h₀ i) ((hle i).trans (a.le_one i))))
      (fun i ↦ (mul_le_mul_of_nonneg_left (negMulLog_le_add_negMulLog (h₀ i) (hle i) (a.le_one i))
        (weight_pos i).le).trans_eq (mul_add _ _ _))
      ((summable_weight_mul a.nonneg a.hasSum.summable).add a.summable)
  exact ⟨.ofFun (fun i ↦ m⁻¹ * f i) (fun i ↦ mul_nonneg (inv_nonneg.2 hm₀.le) (h₀ i))
    (by simpa [hm₀.ne'] using hm.mul_left m⁻¹) (summable_negMulLog_mul _ h₀ hm.summable hS),
    fun _ ↦ rfl⟩

/-- **Cheap ensembles.** Let `a` have open support and finite mean cost, and let it contain an outcome
`g` without cost. Then a dilution of `a` with `g`, which has the same support, is an ensemble of mean
cost at most `δ`. -/
lemma exists_cheap [DecidableEq α] (a : Distribution (1 : α → Ioc (0 : ℝ) 1))
    (ho : IsOpen {i | 0 < a i}) (hs : Summable fun i ↦ (N i : ℝ) * a i) {g : α} (hg : 0 < a g)
    (hN : N g = 0) {δ : ℝ} (hδ : 0 < δ) : ∃ (c : Budget N) (t : I), 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
      dist c = mix t a (pointMass g) ∧ (∀ i, 0 < dist c i ↔ 0 < a i) ∧ mean c ≤ δ := by
  set M := ∑' i, (N i : ℝ) * a i
  have hM : 0 ≤ M := tsum_nonneg fun i ↦ mul_nonneg (N i).2 (a.nonneg i)
  set r := min (1 / 2) (min δ (1 / 2) / (M + 1))
  have hr₀ : 0 < r := lt_min (by norm_num) (div_pos (lt_min hδ (by norm_num)) (by linarith))
  have hr₁ : r ≤ 1 / 2 := min_le_left _ _
  have hrM : r * M ≤ min δ (1 / 2) := by
    have h : r * (M + 1) ≤ min δ (1 / 2) :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  set t : I := ⟨r, hr₀.le, by linarith⟩
  have h₁ : (t : ℝ) < 1 := show r < 1 by linarith
  have hsupp (i : α) : 0 < mix t a (pointMass g) i ↔ 0 < a i := by
    rw [pos_mix_iff hr₀ h₁, pointMass_apply]
    refine or_iff_left_of_imp fun h ↦ ?_
    split_ifs at h with hi
    · exact hi ▸ hg
    · exact absurd h (lt_irrefl _)
  have hm : HasSum (fun i ↦ (N i : ℝ) * mix t a (pointMass g) i) (r * M) := by
    refine (hs.hasSum.mul_left r).congr_fun fun i ↦ ?_
    rw [mix_apply, pointMass_apply]
    split_ifs with hi
    · simp [hi, hN]
    · simp only [mul_zero, add_zero, t]
      ring
  refine ⟨ofDist (mix t a (pointMass g)) (by simpa only [hsupp] using ho) hm
    (hrM.trans_lt ((min_le_right _ _).trans_lt (by norm_num))), t, hr₀, h₁, rfl, hsupp, ?_⟩
  rw [mean_ofDist]
  exact hrM.trans (min_le_left _ _)

/-- If some outcome has no cost, there is an ensemble that contains every outcome, of arbitrarily small
mean cost. -/
theorem exists_full [Countable α] {g : α} (hN : N g = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Budget N, (∀ i, 0 < dist x i) ∧ mean x ≤ δ := by
  classical
  have : Nonempty α := ⟨g⟩
  -- the weights `2^{-k}`, divided by `1 + N`
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  have hhalf : Summable fun j ↦ negMulLog (Weights.halving j) :=
    MissingTail.Procedure.halving.summable_negMulLog
  obtain ⟨m, hm⟩ := (exists_hasMixture_pointMass_iff (w := (1 : ℕ → Ioc (0 : ℝ) 1)) Weights.halving
    (Function.Embedding.refl ℕ)).2 (by simpa using hhalf)
  have hm' (k : ℕ) : m k = Weights.halving k := by
    rw [DiscreteClassical.hasMixture_iff.1 hm]
    exact mixProb_pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) Weights.halving
      (Function.Embedding.refl ℕ) k
  have hfs : Summable fun i ↦ m (f i) := m.hasSum.summable.comp_injective hf
  have hpos (i : α) : 0 < m (f i) := hm' (f i) ▸ Weights.halving.pos _
  have hZ : 0 < ∑' i, m (f i) := hfs.tsum_pos (fun i ↦ (hpos i).le) g (hpos g)
  have hfS : Summable fun i ↦ negMulLog (m (f i)) := by
    simpa [Function.comp_def] using m.summable.comp_injective hf
  let b : Distribution (1 : α → Ioc (0 : ℝ) 1) := .ofFun (fun i ↦ (∑' i, m (f i))⁻¹ * m (f i))
    (fun i ↦ mul_nonneg (inv_nonneg.2 hZ.le) (hpos i).le)
    (by simpa [hZ.ne'] using hfs.hasSum.mul_left (∑' i, m (f i))⁻¹)
    (summable_negMulLog_mul _ (fun i ↦ (hpos i).le) hfs (by simpa using hfS))
  have hb (i : α) : 0 < b i := mul_pos (inv_pos.2 hZ) (hpos i)
  have h1 (i : α) : 0 < 1 + (N i : ℝ) := by positivity
  have hle (i : α) : (1 + (N i : ℝ))⁻¹ * b i ≤ b i :=
    mul_le_of_le_one_left (hb i).le (inv_le_one_of_one_le₀ (by linarith [(N i).coe_nonneg]))
  have hpos' (i : α) : 0 < (1 + (N i : ℝ))⁻¹ * b i := mul_pos (inv_pos.2 (h1 i)) (hb i)
  have hs : Summable fun i ↦ (1 + (N i : ℝ))⁻¹ * b i :=
    .of_nonneg_of_le (fun i ↦ (hpos' i).le) hle b.hasSum.summable
  have hs₀ := hs.tsum_pos (fun i ↦ (hpos' i).le) g (hpos' g)
  obtain ⟨a, ha⟩ := exists_normalized b (fun i ↦ (hpos' i).le) hle hs.hasSum hs₀
  have hapos (i : α) : 0 < a i := ha i ▸ mul_pos (inv_pos.2 hs₀) (hpos' i)
  have hNa : Summable fun i ↦ (N i : ℝ) * a i := by
    refine .of_nonneg_of_le (fun i ↦ mul_nonneg (N i).2 (a.nonneg i)) (fun i ↦ ?_)
      (b.hasSum.summable.mul_left (∑' i, (1 + (N i : ℝ))⁻¹ * b i)⁻¹)
    rw [ha, mul_left_comm, ← mul_assoc (N i : ℝ)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hb i).le ?_) (inv_nonneg.2 hs₀.le)
    rw [← div_eq_mul_inv, div_le_one (h1 i)]
    linarith
  obtain ⟨c, -, -, -, -, hc, hcm⟩ := exists_cheap (N := N) a
    (by simp only [hapos, ofPred_true, isOpen_univ]) hNa (hapos g) hN hδ
  exact ⟨c, fun i ↦ (hc i).2 (hapos i), hcm⟩

theorem nonempty_of_eq_zero [Countable α] {g : α} (hN : N g = 0) : Nonempty (Budget N) :=
  ⟨(exists_full hN one_pos).choose⟩

/-! ### Components: Example 1(b) -/

/-- An ensemble that is at most a multiple of `x` is a component of `x`. -/
lemma isComponent_of_le {c x : Budget N} {C : ℝ} (h : ∀ i, dist c i ≤ C * dist x i) :
    IsComponent c x := by
  have hx₁ := mean_lt_one x
  have hx₀ := mean_nonneg x
  set κ := min (1 / (2 * (|C| + 1))) ((1 - mean x) / 2)
  have hC : 0 < 2 * (|C| + 1) := by positivity
  have hκ₀ : 0 < κ := lt_min (by positivity) (by linarith)
  have hκ₂ : κ ≤ (1 - mean x) / 2 := min_le_right _ _
  have hκ₁ : κ * C ≤ 1 / 2 := by
    have h₁ : κ * (2 * (|C| + 1)) ≤ 1 := (le_div_iff₀ hC).1 (min_le_left _ _)
    nlinarith [le_abs_self C]
  have hκ₃ : 0 < 1 - κ := by linarith
  have hhalf (i : α) : 1 / 2 * dist x i ≤ dist x i - κ * dist c i := by
    have h₁ := mul_le_mul_of_nonneg_left (h i) hκ₀.le
    have h₂ := mul_le_mul_of_nonneg_right hκ₁ ((dist x).nonneg i)
    linarith
  have hle (i : α) : dist x i - κ * dist c i ≤ dist x i :=
    sub_le_self _ (mul_nonneg hκ₀.le ((dist c).nonneg i))
  obtain ⟨d, hd⟩ := exists_normalized (dist x) (f := fun i ↦ dist x i - κ * dist c i)
    (fun i ↦ (mul_nonneg (by norm_num) ((dist x).nonneg i)).trans (hhalf i)) hle
    (m := 1 - κ) (by simpa using (dist x).hasSum.sub ((dist c).hasSum.mul_left κ)) hκ₃
  have hsupp (i : α) : 0 < d i ↔ 0 < dist x i := by
    rw [hd, mul_pos_iff_of_pos_left (inv_pos.2 hκ₃)]
    exact ⟨fun h ↦ h.trans_le (hle i), fun h ↦ (mul_pos (by norm_num) h).trans_le (hhalf i)⟩
  have hm : HasSum (fun i ↦ (N i : ℝ) * d i) ((1 - κ)⁻¹ * (mean x - κ * mean c)) := by
    refine (((hasSum_mean x).sub ((hasSum_mean c).mul_left κ)).mul_left _).congr_fun fun i ↦ ?_
    rw [hd]
    ring
  refine ⟨⟨κ, hκ₀.le, by linarith⟩, hκ₀, ofDist d (by simpa only [hsupp] using x.isOpen_support) hm ?_,
    dist_injective (Distribution.ext fun i ↦ ?_)⟩
  · rw [inv_mul_lt_iff₀ hκ₃]
    linarith [mul_nonneg hκ₀.le (mean_nonneg c)]
  · rw [dist_mix, mix_apply, dist_ofDist, hd, coe_symm_eq]
    field_simp
    ring

/-- A component of `x` is a component of `x` in the classical space. -/
lemma isComponent_dist {c x : Budget N} (h : IsComponent c x) : IsComponent (dist c) (dist x) := by
  obtain ⟨p, hp, y, rfl⟩ := h
  exact ⟨p, hp, dist y, dist_mix p c y⟩

/-- **Example 1(b)** of `ES4-op1-op1`: if the outcomes without cost are dense, two ensembles are
separate if and only if their supports are disjoint. -/
theorem separate_iff (hN : Dense {i | N i = 0}) {x y : Budget N} :
    Separate x y ↔ ∀ i, dist x i = 0 ∨ dist y i = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h hc ↦ ?_⟩
  · by_contra! ⟨j, hxj, hyj⟩
    refine h (hasCommonComponent_iff.2 ?_)
    -- the common part of `x` and `y` contains an outcome `g` without cost
    have hmin (i : α) : 0 < min (dist x i) (dist y i) ↔ 0 < dist x i ∧ 0 < dist y i := lt_min_iff
    have ho : IsOpen {i | 0 < min (dist x i) (dist y i)} := by
      simp only [hmin]
      exact x.isOpen_support.inter y.isOpen_support
    have hj : 0 < min (dist x j) (dist y j) :=
      (hmin j).2 ⟨((dist x).nonneg j).lt_of_ne' hxj, ((dist y).nonneg j).lt_of_ne' hyj⟩
    obtain ⟨g, hg, hgN⟩ := hN.inter_open_nonempty _ ho ⟨j, hj⟩
    have h₀ (i : α) : 0 ≤ min (dist x i) (dist y i) := le_min ((dist x).nonneg i) ((dist y).nonneg i)
    have hs : Summable fun i ↦ min (dist x i) (dist y i) :=
      .of_nonneg_of_le h₀ (fun _ ↦ min_le_left _ _) (dist x).hasSum.summable
    have hZ := hs.tsum_pos h₀ j hj
    obtain ⟨u, hu⟩ := exists_normalized (dist x) h₀ (fun _ ↦ min_le_left _ _) hs.hasSum hZ
    set Z := ∑' i, min (dist x i) (dist y i)
    have hupos (i : α) : 0 < u i ↔ 0 < min (dist x i) (dist y i) := by
      rw [hu, mul_pos_iff_of_pos_left (inv_pos.2 hZ)]
    obtain ⟨c, t, ht₀, ht₁, hc, -, -⟩ := exists_cheap (N := N) u (by simpa only [hupos] using ho)
      (.of_nonneg_of_le (fun i ↦ mul_nonneg (N i).2 (u.nonneg i)) (fun i ↦ by
        rw [hu, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (N i).2)
          (inv_nonneg.2 hZ.le)) (x.hasSum_mean.summable.mul_left Z⁻¹)) ((hupos g).2 hg) hgN one_pos
    have hle {z : Budget N} (hz : ∀ i, min (dist x i) (dist y i) ≤ dist z i) (i : α) :
        dist c i ≤ (Z⁻¹ + (dist z g)⁻¹) * dist z i := by
      have hzg : 0 < dist z g := hg.trans_le (hz g)
      have h₁ : (t : ℝ) * u i ≤ Z⁻¹ * dist z i := by
        refine (mul_le_of_le_one_left (u.nonneg i) ht₁.le).trans ?_
        rw [hu]
        exact mul_le_mul_of_nonneg_left (hz i) (inv_nonneg.2 hZ.le)
      have h₂ : (σ t : ℝ) * pointMass (w := (1 : α → Ioc (0 : ℝ) 1)) g i ≤
          (dist z g)⁻¹ * dist z i := by
        refine (mul_le_of_le_one_left ((pointMass g).nonneg i) (σ t).2.2).trans ?_
        rw [pointMass_apply]
        split_ifs with hi
        · rw [hi, inv_mul_cancel₀ hzg.ne']
        · exact mul_nonneg (inv_nonneg.2 hzg.le) ((dist z).nonneg i)
      rw [hc, mix_apply, add_mul]
      exact add_le_add h₁ h₂
    exact ⟨c, isComponent_of_le (hle fun _ ↦ min_le_left _ _),
      isComponent_of_le (hle fun _ ↦ min_le_right _ _)⟩
  · obtain ⟨c, hcx, hcy⟩ := hasCommonComponent_iff.1 hc
    obtain ⟨i, hi⟩ := exists_pos (dist c)
    rcases h i with h | h
    · exact hi.ne' (apply_eq_zero_of_isComponent (isComponent_dist hcx) h)
    · exact hi.ne' (apply_eq_zero_of_isComponent (isComponent_dist hcy) h)

/-! ### Decompositions: Example 1(c) -/

/-- `x`, given that the outcome is in the clopen set `A`, is an ensemble if `A` does not use more than
its share of the budget. -/
lemma exists_restrict (x : Budget N) {A : Set α} (hA : IsClopen A)
    (h : 0 < ∑' i, A.indicator (fun i ↦ (1 - (N i : ℝ)) * dist x i) i) :
    0 < ∑' i, A.indicator (dist x) i ∧ ∃ c : Budget N, ∀ i,
      dist c i = (∑' i, A.indicator (dist x) i)⁻¹ * A.indicator (dist x) i := by
  have h₀ (i : α) : 0 ≤ A.indicator (dist x) i := indicator_nonneg (fun i _ ↦ (dist x).nonneg i) i
  have hm := (dist x).hasSum.summable.indicator A
  have hn := x.hasSum_mean.summable.indicator A
  have hn₀ : 0 ≤ ∑' i, A.indicator (fun i ↦ (N i : ℝ) * dist x i) i :=
    tsum_nonneg fun i ↦ indicator_nonneg (fun i _ ↦ mul_nonneg (N i).2 ((dist x).nonneg i)) i
  have hsub : ∑' i, A.indicator (fun i ↦ (1 - (N i : ℝ)) * dist x i) i =
      ∑' i, A.indicator (dist x) i - ∑' i, A.indicator (fun i ↦ (N i : ℝ) * dist x i) i := by
    rw [← hm.tsum_sub hn]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ A <;> simp [hi, sub_mul]
  rw [hsub] at h
  have hpos : 0 < ∑' i, A.indicator (dist x) i := by linarith
  refine ⟨hpos, ?_⟩
  obtain ⟨c, hc⟩ := exists_normalized (dist x) h₀
    (indicator_le_self' fun i _ ↦ (dist x).nonneg i) hm.hasSum hpos
  refine ⟨ofDist c ?_ (m := (∑' i, A.indicator (dist x) i)⁻¹ *
    ∑' i, A.indicator (fun i ↦ (N i : ℝ) * dist x i) i) ?_ ?_, hc⟩
  · convert x.isOpen_support.inter hA.isOpen using 1
    ext i
    simp only [mem_ofPred_eq, hc, mul_pos_iff_of_pos_left (inv_pos.2 hpos), mem_inter_iff]
    by_cases hi : i ∈ A <;> simp [hi]
  · refine (hn.hasSum.mul_left _).congr_fun fun i ↦ ?_
    rw [hc]
    by_cases hi : i ∈ A <;> simp [hi, mul_left_comm]
  · rw [inv_mul_lt_iff₀ hpos]
    linarith

variable [T1Space α] [∀ i : α, (𝓝[≠] i).NeBot]

/-- **Example 1(c)** of `ES4-op1-op1`: every ensemble is a mixture of two ensembles with disjoint
supports. -/
theorem exists_eq_mix_disjoint (hN : Dense {i | N i = 0})
    (hB : IsTopologicalBasis {s : Set α | IsClopen s}) (x : Budget N) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : Budget N,
      (∀ i, dist a i = 0 ∨ dist b i = 0) ∧ x = mix p a b := by
  classical
  -- `h i` is the part of the unused budget that the outcome `i` accounts for
  set h : α → ℝ := fun i ↦ (1 - (N i : ℝ)) * dist x i with hh
  have hsum : HasSum h (1 - mean x) :=
    ((dist x).hasSum.sub x.hasSum_mean).congr_fun fun i ↦ by rw [hh]; ring
  have hv : 0 < 1 - mean x := sub_pos.2 x.mean_lt_one
  -- an outcome `g` without cost and of small probability
  have hfin : {i | ¬ dist x i < (1 - mean x) / 2}.Finite :=
    ((dist x).hasSum.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hv)))
  obtain ⟨g, hg : 0 < dist x g, hgN, hg'⟩ := (hN.sdiff_finite hfin).inter_open_nonempty _
    x.isOpen_support (exists_pos (dist x))
  have hgN : N g = 0 := hgN
  have hg' : dist x g < (1 - mean x) / 2 := not_not.1 hg'
  have hhg : h g = dist x g := by simp [hh, hgN]
  -- a finite set that carries almost everything
  have habs : Summable fun i ↦ |h i| := hsum.summable.abs
  obtain ⟨Φ, hΦ⟩ := ((habs.hasSum).eventually
    (lt_mem_nhds (sub_lt_self (∑' i, |h i|) (half_pos hg)))).exists
  have hgV : g ∈ {i | 0 < dist x i} \ ((Φ.erase g : Finset α) : Set α) := ⟨hg, by simp⟩
  have hVo : IsOpen ({i | 0 < dist x i} \ ((Φ.erase g : Finset α) : Set α)) :=
    x.isOpen_support.sdiff (Finset.finite_toSet _).isClosed
  obtain ⟨J, hJ : IsClopen J, hgJ, hJU⟩ :=
    hB.exists_subset_of_mem_open hgV hVo
  -- `J` accounts for about as much as `g`
  have hJbound : |∑' i, J.indicator h i - dist x g| < dist x g / 2 := by
    have h₁ : ∑' i, J.indicator h i - dist x g = ∑' i, (J \ {g}).indicator h i := by
      rw [(hsum.summable.indicator J).tsum_eq_add_tsum_ite g, indicator_of_mem hgJ, hhg,
        add_sub_cancel_left]
      refine tsum_congr fun i ↦ ?_
      by_cases hi : i = g
      · simp [hi]
      · by_cases hiJ : i ∈ J <;> simp [hi, hiJ]
    have h₂ : ∑' i, |(J \ {g}).indicator h i| + ∑ i ∈ Φ, |h i| ≤ ∑' i, |h i| := by
      have hΦs : HasSum ((Φ : Set α).indicator fun i ↦ |h i|) (∑ i ∈ Φ, |h i|) := by
        rw [← Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (Finset.mem_coe.2 hi) fun i ↦ |h i|]
        exact hasSum_sum_of_ne_finset_zero fun i hi ↦ indicator_of_notMem (by simpa using hi) _
      refine hasSum_le (fun i ↦ ?_) ((hsum.summable.indicator _).abs.hasSum.add hΦs) habs.hasSum
      by_cases hiΦ : i ∈ Φ
      · have : i ∉ J \ {g} := fun hi ↦ (hJU hi.1).2 (by simpa [hiΦ] using hi.2)
        simp [hiΦ, this]
      · by_cases hi : i ∈ J \ {g}
        · simp [hiΦ, indicator_of_mem hi]
        · simp [hiΦ, indicator_of_notMem hi]
    rw [h₁]
    refine (?_ : _ ≤ ∑' i, |(J \ {g}).indicator h i|).trans_lt (by linarith)
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := (J \ {g}).indicator h) (hsum.summable.indicator _).abs
  rw [abs_lt] at hJbound
  have hcompl : ∑' i, J.indicator h i + ∑' i, Jᶜ.indicator h i = 1 - mean x := by
    rw [← (hsum.summable.indicator J).tsum_add (hsum.summable.indicator Jᶜ)]
    exact (tsum_congr fun i ↦ indicator_self_add_compl_apply J h i).trans hsum.tsum_eq
  obtain ⟨hp, a, ha⟩ := exists_restrict x hJ (by linarith)
  obtain ⟨hq, b, hb⟩ := exists_restrict x hJ.compl (by linarith)
  have hpq : ∑' i, J.indicator (dist x) i + ∑' i, Jᶜ.indicator (dist x) i = 1 := by
    rw [← ((dist x).hasSum.summable.indicator J).tsum_add ((dist x).hasSum.summable.indicator Jᶜ)]
    exact (tsum_congr fun i ↦ indicator_self_add_compl_apply J (dist x) i).trans
      (dist x).hasSum.tsum_eq
  refine ⟨⟨∑' i, J.indicator (dist x) i, hp.le, by linarith⟩, hp,
    show ∑' i, J.indicator (dist x) i < 1 by linarith, a, b, fun i ↦ ?_,
    dist_injective (Distribution.ext fun i ↦ ?_)⟩
  · by_cases hi : i ∈ J
    · exact .inr (by simp [hb, hi])
    · exact .inl (by simp [ha, hi])
  · rw [dist_mix, mix_apply, ha, hb, coe_symm_eq]
    simp only
    rw [← eq_sub_of_add_eq' hpq, mul_inv_cancel_left₀ hp.ne', mul_inv_cancel_left₀ hq.ne',
      indicator_self_add_compl_apply]

variable [Countable α] [Nonempty (Budget N)]

/-- **Example 1(c)** of `ES4-op1-op1`: every ensemble is a mixture of two orthogonal ensembles. -/
theorem exists_eq_mix_orthogonal (hN : Dense {i | N i = 0})
    (hB : IsTopologicalBasis {s : Set α | IsClopen s}) (x : Budget N) :
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ∃ a b : Budget N, Orthogonal a b ∧ x = mix p a b := by
  obtain ⟨p, h₀, h₁, a, b, hab, h⟩ := exists_eq_mix_disjoint hN hB x
  exact ⟨p, h₀, h₁, a, b, orthogonal_iff.2 hab, h⟩

/-- **Example 1(c)** of `ES4-op1-op1`: there are no extreme points. -/
theorem not_isExtremePoint (hN : Dense {i | N i = 0})
    (hB : IsTopologicalBasis {s : Set α | IsClopen s}) (x : Budget N) : ¬ IsExtremePoint x := by
  intro hx
  obtain ⟨p, h₀, h₁, a, b, hab, h⟩ := exists_eq_mix_orthogonal hN hB x
  have ha : a = x := hx a (h ▸ isComponent_mix_left h₀ a b)
  have hb : b = x := hx b (h ▸ isComponent_mix_right h₁ a b)
  exact not_orthogonal_self x (by rwa [ha, hb] at hab)

/-- **Example 1**, (b) and (c), of `ES4-op1-op1`: the space is reducible. -/
theorem isReducible (hN : Dense {i | N i = 0})
    (hB : IsTopologicalBasis {s : Set α | IsClopen s}) : IsReducible (Budget N) where
  separatelyDecomposable x _ := by
    obtain ⟨p, h₀, h₁, a, b, hab, h⟩ := exists_eq_mix_disjoint hN hB x
    exact ⟨p, h₀, h₁, a, b, (separate_iff hN).2 hab, h⟩
  orthogonal_of_separate _ _ h := orthogonal_iff.2 ((separate_iff hN).1 h)

end Budget

/-! ### Infinite mixtures: Example 1(a) -/

namespace Budget

variable (p : Weights) (e : ℕ → Budget N)

lemma dist_partialMix (n : ℕ) :
    dist (p.partialMix e n) = p.partialMix (fun j ↦ dist (e j)) n := by
  refine Distribution.ext fun i ↦ ?_
  rw [partialMix_apply]
  exact map_finMix (F := fun a : Budget N ↦ dist a i)
    (fun t a b ↦ by rw [dist_mix, mix_apply]) e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

lemma mean_partialMix (n : ℕ) :
    mean (p.partialMix e n) = (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * mean (e j) :=
  map_finMix mean_mix e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

lemma summable_mul_mean : Summable fun j ↦ p j * mean (e j) :=
  .of_nonneg_of_le (fun j ↦ mul_nonneg (p.nonneg j) (mean_nonneg _))
    (fun j ↦ mul_le_of_le_one_right (p.nonneg j) (mean_lt_one _).le) p.hasSum.summable

variable {p e}

/-- If an infinite mixture of ensembles of `Budget N` converges in the classical space, the limit is in
`Budget N`, and the mixture converges to it in `Budget N`. -/
theorem exists_hasMixture_of_dist {m : Distribution (1 : α → Ioc (0 : ℝ) 1)}
    (h : p.HasMixture (fun j ↦ dist (e j)) m) :
    ∃ m' : Budget N, dist m' = m ∧ mean m' = ∑' j, p j * mean (e j) ∧ p.HasMixture e m' := by
  have hm := DiscreteClassical.hasMixture_iff.1 h
  have hs := summable_mul_mean p e
  have hsN : Summable fun i ↦ (N i : ℝ) * m i := by
    simp only [hm]
    exact (FiniteMean.summable_mean_iff p fun j ↦ toFiniteMean (e j)).2 hs
  have htsum : ∑' i, (N i : ℝ) * m i = ∑' j, p j * mean (e j) := by
    simp only [hm]
    exact FiniteMean.tsum_mean_mixProb p (fun j ↦ toFiniteMean (e j)) hs
  have hlt : ∑' j, p j * mean (e j) < 1 := by
    rw [← p.hasSum.tsum_eq]
    exact Summable.tsum_lt_tsum (i := 0)
      (fun j ↦ mul_le_of_le_one_right (p.nonneg j) (mean_lt_one _).le)
      (mul_lt_of_lt_one_right (p.pos 0) (mean_lt_one _)) hs p.hasSum.summable
  have ho : IsOpen {i | 0 < m i} := by
    have : {i | 0 < m i} = ⋃ j, {i | 0 < dist (e j) i} := by
      ext i
      have hi := hasSum_mixProb p (fun j ↦ dist (e j)) i
      rw [← hm] at hi
      have h₀ (j : ℕ) : 0 ≤ p j * dist (e j) i := mul_nonneg (p.nonneg j) ((dist (e j)).nonneg i)
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hpos
        by_contra! hc
        refine hpos.ne' (hi.unique (hasSum_zero.congr_fun fun j ↦ ?_))
        rw [le_antisymm (hc j) ((dist (e j)).nonneg i), mul_zero]
      · rintro ⟨j, hj⟩
        exact (mul_pos (p.pos j) hj).trans_le (le_hasSum hi j fun k _ ↦ h₀ k)
    rw [this]
    exact isOpen_iUnion fun j ↦ (e j).isOpen_support
  refine ⟨ofDist m ho (htsum ▸ hsN.hasSum) hlt, rfl, mean_ofDist _ _ _ _, ?_⟩
  rw [Weights.HasMixture, isEmbedding_dist.tendsto_nhds_iff]
  exact h.congr fun n ↦ (dist_partialMix p e n).symm

variable (p e)

/-- **Example 1(a)** of `ES4-op1-op1`: an infinite mixture converges if and only if the distribution
with the probabilities `∑ⱼ pⱼ eⱼ(i)` has finite entropy. -/
theorem exists_hasMixture_iff_summable :
    (∃ m, p.HasMixture e m) ↔ Summable fun i ↦ negMulLog (mixProb p (fun j ↦ dist (e j)) i) := by
  have h := DiscreteClassical.exists_hasMixture_iff_summable p fun j ↦ dist (e j)
  simp only [Pi.one_apply, Set.Ioc.coe_one, one_mul] at h
  rw [← h]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨dist m, ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · exact ((isEmbedding_dist.continuous.tendsto m).comp hm).congr fun n ↦ dist_partialMix p e n
  · obtain ⟨m', -, -, h⟩ := exists_hasMixture_of_dist hm
    exact ⟨m', h⟩

variable (N) in
/-- **Example 1(a)** of `ES4-op1-op1`: the space is mixture complete. -/
theorem mixtureComplete [Countable α] [Nonempty (Budget N)] : MixtureComplete (Budget N) := by
  intro p e hb hb'
  have : Nonempty α := (exists_pos (dist (e 0))).nonempty
  have he (n : ℕ) : entropy (p.partialMix e n) = entropy (p.partialMix (fun j ↦ dist (e j)) n) := by
    rw [← dist_partialMix]
    rfl
  simp only [he] at hb hb'
  obtain ⟨m, hm⟩ := DiscreteClassical.mixtureComplete _ p (fun j ↦ dist (e j)) hb hb'
  obtain ⟨m', -, -, h⟩ := exists_hasMixture_of_dist hm
  exact ⟨m', h⟩

end Budget

end EnsembleSpace
