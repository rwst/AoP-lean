/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.BaseNorm

import EnsembleSpace.EntropyDilution

/-!
# The entropic vector topology on the linear extension

Section 7.2 of the note *Affine and linear extensions of ensemble spaces*
(`book-problems/ES1/ES1.tex`), in every ensemble space whose entropy is bounded below
(assumption (B), here `0 ≤ S`).

The *entropy contributed* by a weighted ensemble is `Ŝ(r · b) = r S(b) + η(r)`, `η = negMulLog`
(Definition 12). Pooling never creates more of it than the portions carry (Lemma 13), and the
extensive entropy `r S(b)` is quasilinear (Remark 14). With `c₀ = 1/e`,
`ν(x) = min {c₀, m(x) + Ŝ(x)}` for `m(x) < c₀` and `ν(x) = c₀` otherwise, the *entropic size* of
`w ∈ W` is `N(w) = inf {ν(x) + ν(y) | w = x - y}` (Definition 15). It is an F-norm, and the metric
`N(w - w')` makes `W` a metrizable Hausdorff topological vector space whose trace on the
ensembles is at least as fine as the topology of `D + |ΔS|` (Theorem 16(a)–(c)).

All entropies are in nats; `c₀ = 1/e` is the same constant as in bits.

## Main definitions

* `EnsembleSpace.NonnegEntropy X`: assumption (B).
* `EnsembleSpace.WeightedEnsemble.entropyContributed`: `Ŝ`.
* `EnsembleSpace.WeightedEnsemble.extensiveEntropy`: `Σ(r · b) = r S(b)`.
* `EnsembleSpace.WeightedEnsemble.nu`: `ν`.
* `EnsembleSpace.entropicSize`: `N`.
* `EnsembleSpace.EntropicExtension X`: the linear extension with the metric `N(w - w')`.

## Main results

* Lemma 13: `entropyContributed_add_le`, `entropyContributed_add_eq_iff` (equality exactly for
  orthogonal ensembles), `entropyContributed_nonneg`, `entropyContributed_smul_le`,
  `tendsto_entropyContributed_smul`.
* Remark 14: `extensiveEntropy_add_ge`, `extensiveEntropy_add_le`.
* Theorem 16(a): `entropicSize_add_le`, `entropicSize_neg`, `entropicSize_smul_le`,
  `tendsto_entropicSize_smul`, `min_le_entropicSize`, `entropicSize_le`,
  `entropicSize_eq_zero_iff`.
* Theorem 16(b): instances `NormedAddCommGroup`, `ContinuousSMul ℝ` on `EntropicExtension X`;
  `EntropicExtension.dist_ofW_of`.
* Theorem 16(c): `mixingDistance_lt_of_entropicSize_lt`,
  `abs_entropy_sub_lt_of_entropicSize_lt`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology Real NNReal

namespace EnsembleSpace

/-! ### The bound function -/

/-- `φ(k) = η(k) - η(1 + k) = (1 + k) log (1 + k) - k log k` for `k ≥ 0`. -/
lemma mixingBound_eq {k : ℝ} (hk : 0 ≤ k) : mixingBound k = negMulLog k - negMulLog (1 + k) := by
  have h1k : (0 : ℝ) < 1 + k := by linarith
  have e : 1 - (1 + k)⁻¹ = k * (1 + k)⁻¹ := by field_simp; ring
  rw [mixingBound, binEntropy_eq_negMulLog_add_negMulLog_one_sub, e, negMulLog_mul]
  simp only [negMulLog, log_inv]
  field_simp
  ring

/-- `φ` is monotone on `[0, ∞)`. -/
lemma monotoneOn_mixingBound : MonotoneOn mixingBound (Ici 0) := by
  have hf : MonotoneOn (fun k ↦ negMulLog k - negMulLog (1 + k)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
    · intro k hk
      rw [interior_Ici] at hk
      have h1 : (1 + k) ≠ 0 := by linarith [mem_Ioi.1 hk]
      exact ((differentiableAt_negMulLog_iff.2 (mem_Ioi.1 hk).ne').sub
        ((differentiableAt_negMulLog_iff.2 h1).comp k
          (differentiableAt_const _ |>.add differentiableAt_id))).differentiableWithinAt
    · intro k hk
      rw [interior_Ici] at hk
      have hk0 : 0 < k := hk
      have h1 : (1 + k) ≠ 0 := by linarith
      have hd : HasDerivAt (fun k ↦ negMulLog k - negMulLog (1 + k))
          ((-log k - 1) - (-log (1 + k) - 1)) k :=
        (hasDerivAt_negMulLog hk0.ne').sub ((hasDerivAt_negMulLog h1).comp_const_add 1 k)
      rw [hd.deriv]
      linarith [log_le_log hk0 (by linarith : k ≤ 1 + k)]
  exact hf.congr fun k hk ↦ (mixingBound_eq hk).symm

lemma mixingBound_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ mixingBound k := by
  simpa using monotoneOn_mixingBound (mem_Ici.2 le_rfl) hk hk

/-- `(r + s) I(r / (r + s)) = η(r) + η(s) - η(r + s)`. -/
lemma mul_binEntropy_div {r s : ℝ} (hrs : 0 < r + s) :
    (r + s) * binEntropy (r / (r + s)) = negMulLog r + negMulLog s - negMulLog (r + s) := by
  have e1 := negMulLog_mul (r / (r + s)) (r + s)
  have e2 := negMulLog_mul (1 - r / (r + s)) (r + s)
  rw [show r / (r + s) * (r + s) = r by field_simp] at e1
  rw [show (1 - r / (r + s)) * (r + s) = s by field_simp; ring] at e2
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, e1, e2]
  have : r / (r + s) + (1 - r / (r + s)) = 1 := by ring
  linear_combination (negMulLog (r + s)) * this

/-- `η` is monotone on `[0, 1/e]`. -/
lemma monotoneOn_negMulLog : MonotoneOn negMulLog (Icc 0 (exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_negMulLog.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (differentiableAt_negMulLog_iff.2 hx.1.ne').differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_negMulLog hx.1.ne']
    have : log x ≤ -1 := by
      rw [← log_exp (-1)]
      exact log_le_log hx.1 hx.2.le
    linarith

lemma exp_neg_one_lt_one : exp (-1) < 1 := by
  simp

/-! ### Assumption (B) -/

/-- Assumption (B): the entropy is bounded below; by a shift, nonnegative. -/
class NonnegEntropy (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] :
    Prop where
  entropy_nonneg (x : X) : 0 ≤ entropy x

export NonnegEntropy (entropy_nonneg)

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

namespace WeightedEnsemble

/-! ### The entropy contributed (Definition 12, Lemma 13, Remark 14) -/

/-- Definition 12: the entropy contributed by a weighted ensemble, `Ŝ(r · b) = r S(b) + η(r)`. -/
def entropyContributed : WeightedEnsemble X → ℝ
  | zero => 0
  | pos r _ b => r * entropy b + negMulLog r

/-- Remark 14: the extensive entropy `Σ(r · b) = r S(b)`. -/
def extensiveEntropy : WeightedEnsemble X → ℝ
  | zero => 0
  | pos r _ b => r * entropy b

@[simp] lemma extensiveEntropy_zero : extensiveEntropy (0 : WeightedEnsemble X) = 0 := rfl

@[simp] lemma extensiveEntropy_pos (r : ℝ) (hr : 0 < r) (b : X) :
    extensiveEntropy (pos r hr b) = r * entropy b := rfl

@[simp] lemma entropyContributed_zero : entropyContributed (0 : WeightedEnsemble X) = 0 := rfl

@[simp] lemma entropyContributed_pos (r : ℝ) (hr : 0 < r) (b : X) :
    entropyContributed (pos r hr b) = r * entropy b + negMulLog r := rfl

lemma entropyContributed_eq (x : WeightedEnsemble X) :
    x.entropyContributed = x.extensiveEntropy + negMulLog x.weight := by
  cases x <;> simp [entropyContributed, extensiveEntropy, weight]

/-- The upper variability bound for pooling, with the defect. -/
lemma entropyContributed_pos_add_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (b c : X) :
    entropyContributed (pos r hr b + pos s hs c) =
      entropyContributed (pos r hr b) + entropyContributed (pos s hs c) -
        (r + s) * (binEntropy (toI (r / (r + s))) + toI (r / (r + s)) * entropy b +
          σ (toI (r / (r + s))) * entropy c - entropy (mix (toI (r / (r + s))) b c)) := by
  have hrs : 0 < r + s := add_pos hr hs
  have h1 : r / (r + s) ≤ 1 := (div_le_one hrs).2 (by linarith)
  have hp : (toI (r / (r + s)) : ℝ) = r / (r + s) := coe_toI (div_nonneg hr.le hrs.le) h1
  rw [pos_add_pos, entropyContributed_pos, entropyContributed_pos, entropyContributed_pos,
    coe_symm_eq, hp, mul_sub, mul_add, mul_add, mul_binEntropy_div hrs]
  field_simp
  ring

/-- Lemma 13(a): pooling never creates entropy: `Ŝ(x + y) ≤ Ŝ(x) + Ŝ(y)`. -/
theorem entropyContributed_add_le (x y : WeightedEnsemble X) :
    (x + y).entropyContributed ≤ x.entropyContributed + y.entropyContributed := by
  cases x with
  | zero => simp
  | pos r hr b =>
    cases y with
    | zero => simp
    | pos s hs c =>
      rw [entropyContributed_pos_add_pos]
      have := entropy_mix_le (toI (r / (r + s))) b c
      nlinarith [add_pos hr hs]

/-- Lemma 13(a): equality holds exactly for orthogonal ensembles. -/
theorem entropyContributed_add_eq_iff (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (b c : X) :
    entropyContributed (pos r hr b + pos s hs c) =
        entropyContributed (pos r hr b) + entropyContributed (pos s hs c) ↔ Orthogonal b c := by
  have hrs : 0 < r + s := add_pos hr hs
  have hp0 : 0 < (toI (r / (r + s)) : ℝ) := by
    rw [coe_toI (div_nonneg hr.le hrs.le) ((div_le_one hrs).2 (by linarith))]; positivity
  have hp1 : (toI (r / (r + s)) : ℝ) < 1 := by
    rw [coe_toI (div_nonneg hr.le hrs.le) ((div_le_one hrs).2 (by linarith)), div_lt_one hrs]
    linarith
  rw [entropyContributed_pos_add_pos, sub_eq_self, mul_eq_zero, or_iff_right hrs.ne', sub_eq_zero]
  constructor
  · intro h
    exact isOrthogonalFor_of_eq _ b c hp0 hp1 h.symm
  · intro h
    exact (h _).symm

variable [NonnegEntropy X]

/-- Lemma 13(b): `Ŝ(x) ≥ 0` for `m(x) ≤ 1`. -/
lemma entropyContributed_nonneg {x : WeightedEnsemble X} (hx : x.weight ≤ 1) :
    0 ≤ x.entropyContributed := by
  cases x with
  | zero => simp
  | pos r hr b =>
    exact add_nonneg (mul_nonneg hr.le (entropy_nonneg b)) (negMulLog_nonneg hr.le hx)

omit [NonnegEntropy X] in
lemma entropyContributed_smul_pos (t : ℝ≥0) (r : ℝ) (hr : 0 < r) (b : X) :
    entropyContributed (t • pos r hr b) = t * r * entropy b + negMulLog (t * r) := by
  change entropyContributed (WeightedEnsemble.smul t (pos r hr b)) = _
  rw [WeightedEnsemble.smul]
  split_ifs with ht
  · simp [ht]
  · rfl

/-- Lemma 13(b): `Ŝ(t x) ≤ Ŝ(x)` for `t ∈ [0, 1]` and `m(x) ≤ 1/e`. -/
lemma entropyContributed_smul_le {t : ℝ≥0} (ht : t ≤ 1) {x : WeightedEnsemble X}
    (hx : x.weight ≤ exp (-1)) : (t • x).entropyContributed ≤ x.entropyContributed := by
  cases x with
  | zero => simp
  | pos r hr b =>
    rw [entropyContributed_smul_pos, entropyContributed_pos]
    have ht' : (t : ℝ) ≤ 1 := ht
    have htr : (t : ℝ) * r ≤ r := mul_le_of_le_one_left hr.le ht'
    have h1 := mul_le_mul_of_nonneg_right htr (entropy_nonneg b)
    have h2 := monotoneOn_negMulLog ⟨mul_nonneg t.2 hr.le, htr.trans hx⟩ ⟨hr.le, hx⟩ htr
    exact add_le_add h1 h2

omit [NonnegEntropy X] in
/-- Lemma 13(c): `Ŝ(t x) → 0` as `t → 0`. -/
lemma tendsto_entropyContributed_smul (x : WeightedEnsemble X) :
    Tendsto (fun t : ℝ≥0 ↦ (t • x).entropyContributed) (𝓝 0) (𝓝 0) := by
  cases x with
  | zero => simp
  | pos r hr b =>
    simp only [entropyContributed_smul_pos]
    have : Continuous fun t : ℝ≥0 ↦ (t : ℝ) * r * entropy b + negMulLog (t * r) := by fun_prop
    simpa using this.tendsto 0

omit [NonnegEntropy X] in
/-- Remark 14: the extensive entropy is superadditive (concavity). -/
theorem extensiveEntropy_add_ge (x y : WeightedEnsemble X) :
    x.extensiveEntropy + y.extensiveEntropy ≤ (x + y).extensiveEntropy := by
  cases x with
  | zero => simp
  | pos r hr b =>
    cases y with
    | zero => simp
    | pos s hs c =>
      have hrs : 0 < r + s := add_pos hr hs
      have hp : (toI (r / (r + s)) : ℝ) = r / (r + s) :=
        coe_toI (div_nonneg hr.le hrs.le) ((div_le_one hrs).2 (by linarith))
      have := entropy_mix_ge (toI (r / (r + s))) b c
      rw [coe_symm_eq, hp] at this
      simp only [pos_add_pos, extensiveEntropy_pos]
      have e : r * entropy b + s * entropy c =
          (r + s) * (r / (r + s) * entropy b + (1 - r / (r + s)) * entropy c) := by
        field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this hrs.le

omit [NonnegEntropy X] in
/-- Remark 14: the extensive entropy is quasilinear with constant `log 2` (one bit). -/
theorem extensiveEntropy_add_le (x y : WeightedEnsemble X) :
    (x + y).extensiveEntropy ≤
      x.extensiveEntropy + y.extensiveEntropy + (x.weight + y.weight) * log 2 := by
  cases x with
  | zero =>
    have := mul_nonneg y.weight_nonneg (log_nonneg one_le_two : (0 : ℝ) ≤ log 2)
    simp; linarith
  | pos r hr b =>
    cases y with
    | zero =>
      have := mul_nonneg hr.le (log_nonneg one_le_two : (0 : ℝ) ≤ log 2)
      simp; linarith
    | pos s hs c =>
      have hrs : 0 < r + s := add_pos hr hs
      have hp : (toI (r / (r + s)) : ℝ) = r / (r + s) :=
        coe_toI (div_nonneg hr.le hrs.le) ((div_le_one hrs).2 (by linarith))
      have h := entropy_mix_le (toI (r / (r + s))) b c
      have hb := binEntropy_le_log_two (p := (toI (r / (r + s)) : ℝ))
      rw [coe_symm_eq, hp] at h
      rw [hp] at hb
      simp only [pos_add_pos, extensiveEntropy_pos, weight_pos]
      have e : r * entropy b + s * entropy c =
          (r + s) * (r / (r + s) * entropy b + (1 - r / (r + s)) * entropy c) := by
        field_simp; ring
      rw [e]
      nlinarith

/-! ### The entropic size (Definition 15) -/

omit [NonnegEntropy X] in
/-- Definition 15: `ν(x) = min {c₀, m(x) + Ŝ(x)}` if `m(x) < c₀ = 1/e`, and `c₀` otherwise. -/
def nu (x : WeightedEnsemble X) : ℝ :=
  if x.weight < exp (-1) then min (exp (-1)) (x.weight + x.entropyContributed) else exp (-1)

omit [NonnegEntropy X] in
lemma nu_le (x : WeightedEnsemble X) : x.nu ≤ exp (-1) := by
  unfold nu; split_ifs <;> simp

lemma min_le_nu (x : WeightedEnsemble X) : min (exp (-1)) x.weight ≤ x.nu := by
  unfold nu
  split_ifs with h
  · exact min_le_min le_rfl (le_add_of_nonneg_right
      (entropyContributed_nonneg (h.le.trans exp_neg_one_lt_one.le)))
  · exact min_le_left _ _

lemma nu_nonneg (x : WeightedEnsemble X) : 0 ≤ x.nu :=
  (le_min (exp_pos (-1)).le x.weight_nonneg).trans (min_le_nu x)

omit [NonnegEntropy X] in
lemma nu_le_add {x : WeightedEnsemble X} (h : x.weight < exp (-1)) :
    x.nu ≤ x.weight + x.entropyContributed := by
  simp only [nu, h, ↓reduceIte]; exact min_le_right _ _

omit [NonnegEntropy X] in
lemma nu_eq_of_lt {x : WeightedEnsemble X} (h : x.nu < exp (-1)) :
    x.weight < exp (-1) ∧ x.nu = x.weight + x.entropyContributed := by
  unfold nu at h ⊢
  split_ifs at h ⊢ with hw
  · refine ⟨hw, min_eq_right ?_⟩
    by_contra h'
    rw [min_eq_left (not_le.1 h').le] at h
    exact lt_irrefl _ h
  · exact absurd h (lt_irrefl _)

omit [NonnegEntropy X] in
@[simp] lemma nu_zero : (0 : WeightedEnsemble X).nu = 0 := by
  simp [nu, exp_pos, (exp_pos (-1)).le]

omit [NonnegEntropy X] in
lemma min_add_le_add_min {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min c (u + v) ≤ min c u + min c v := by
  by_cases h1 : c ≤ u
  · rw [min_eq_left h1]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hc hv))
  by_cases h2 : c ≤ v
  · rw [min_eq_left h2]; exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hc hu))
  rw [not_le] at h1 h2
  rw [min_eq_right h1.le, min_eq_right h2.le]
  exact min_le_right _ _

/-- `ν` is subadditive. -/
theorem nu_add_le (x y : WeightedEnsemble X) : (x + y).nu ≤ x.nu + y.nu := by
  by_cases h : x.weight + y.weight < exp (-1)
  · have hx : x.weight < exp (-1) := by linarith [y.weight_nonneg]
    have hy : y.weight < exp (-1) := by linarith [x.weight_nonneg]
    have hxy : (x + y).weight < exp (-1) := by rwa [weight_add]
    have hS := entropyContributed_add_le x y
    have h0x := entropyContributed_nonneg (hx.le.trans exp_neg_one_lt_one.le)
    have h0y := entropyContributed_nonneg (hy.le.trans exp_neg_one_lt_one.le)
    simp only [nu, hx, hy, hxy, ↓reduceIte]
    rw [weight_add]
    exact (min_le_min le_rfl (by linarith)).trans (min_add_le_add_min (exp_pos (-1)).le
      (add_nonneg x.weight_nonneg h0x) (add_nonneg y.weight_nonneg h0y))
  · have h' := min_add_le_add_min (exp_pos (-1)).le x.weight_nonneg y.weight_nonneg
    rw [min_eq_left (not_lt.1 h)] at h'
    linarith [nu_le (x + y), min_le_nu x, min_le_nu y]

/-- `ν(t x) ≤ ν(x)` for `t ∈ [0, 1]`. -/
theorem nu_smul_le {t : ℝ≥0} (ht : t ≤ 1) (x : WeightedEnsemble X) : (t • x).nu ≤ x.nu := by
  by_cases hx : x.weight < exp (-1)
  · have htx : (t • x).weight ≤ x.weight := by
      rw [weight_smul]; exact mul_le_of_le_one_left x.weight_nonneg ht
    simp only [nu, htx.trans_lt hx, hx, ↓reduceIte]
    exact min_le_min le_rfl (add_le_add htx (entropyContributed_smul_le ht hx.le))
  · simp only [nu, hx, ↓reduceIte]; exact nu_le _

/-- `ν(t x) → 0` as `t → 0`. -/
theorem tendsto_nu_smul (x : WeightedEnsemble X) :
    Tendsto (fun t : ℝ≥0 ↦ (t • x).nu) (𝓝 0) (𝓝 0) := by
  have hw : Tendsto (fun t : ℝ≥0 ↦ (t • x).weight) (𝓝 0) (𝓝 0) := by
    simp only [weight_smul]
    have : Continuous fun t : ℝ≥0 ↦ (t : ℝ) * x.weight := by fun_prop
    simpa using this.tendsto 0
  have hb : Tendsto (fun t : ℝ≥0 ↦ (t • x).weight + (t • x).entropyContributed) (𝓝 0) (𝓝 0) := by
    simpa using hw.add (tendsto_entropyContributed_smul x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun t ↦ nu_nonneg _) ?_
  filter_upwards [hw.eventually (gt_mem_nhds (exp_pos (-1)))] with t ht
  exact nu_le_add ht

end WeightedEnsemble

open WeightedEnsemble

local notation "j" => LinearExtension.of ℝ

/-- Definition 15: the entropic size `N(w) = inf {ν(x) + ν(y) | w = x - y}`. -/
def entropicSize (w : LinearExtension ℝ X) : ℝ :=
  sInf {u | ∃ x y : WeightedEnsemble X, w = toW x - toW y ∧ x.nu + y.nu = u}

variable [NonnegEntropy X]

lemma bddBelow_entropicSize (w : LinearExtension ℝ X) :
    BddBelow {u | ∃ x y : WeightedEnsemble X, w = toW x - toW y ∧ x.nu + y.nu = u} :=
  ⟨0, fun _ ⟨x, y, _, h⟩ ↦ h ▸ add_nonneg (nu_nonneg x) (nu_nonneg y)⟩

lemma entropicSize_nonneg (w : LinearExtension ℝ X) : 0 ≤ entropicSize w :=
  Real.sInf_nonneg fun _ ⟨x, y, _, h⟩ ↦ h ▸ add_nonneg (nu_nonneg x) (nu_nonneg y)

lemma entropicSize_le {w : LinearExtension ℝ X} {x y : WeightedEnsemble X}
    (h : w = toW x - toW y) : entropicSize w ≤ x.nu + y.nu :=
  csInf_le (bddBelow_entropicSize w) ⟨x, y, h, rfl⟩

omit [NonnegEntropy X] in
lemma le_entropicSize {w : LinearExtension ℝ X} {t : ℝ}
    (H : ∀ x y : WeightedEnsemble X, w = toW x - toW y → t ≤ x.nu + y.nu) :
    t ≤ entropicSize w := by
  obtain ⟨x, y, h⟩ := exists_eq_toW_sub_toW w
  exact le_csInf ⟨_, x, y, h, rfl⟩ fun _ ⟨x, y, hw, hu⟩ ↦ hu ▸ H x y hw

@[simp] lemma entropicSize_zero : entropicSize (0 : LinearExtension ℝ X) = 0 :=
  le_antisymm (by simpa using entropicSize_le (w := 0) (x := 0) (y := 0) (by simp))
    (entropicSize_nonneg 0)

/-- Theorem 16(a): `N(-w) = N(w)`. -/
lemma entropicSize_neg (w : LinearExtension ℝ X) : entropicSize (-w) = entropicSize w := by
  have H : ∀ w : LinearExtension ℝ X, entropicSize (-w) ≤ entropicSize w := fun w ↦
    le_entropicSize fun x y h ↦ (entropicSize_le (x := y) (y := x) (by rw [h, neg_sub])).trans
      (add_comm _ _).le
  exact le_antisymm (H w) (by simpa using H (-w))

/-- Theorem 16(a): `N` is subadditive. -/
lemma entropicSize_add_le (u v : LinearExtension ℝ X) :
    entropicSize (u + v) ≤ entropicSize u + entropicSize v := by
  have : entropicSize (u + v) - entropicSize v ≤ entropicSize u := le_entropicSize fun x y hu ↦ by
    have : entropicSize (u + v) - (x.nu + y.nu) ≤ entropicSize v :=
      le_entropicSize fun x' y' hv ↦ by
        have h := entropicSize_le (w := u + v) (x := x + x') (y := y + y')
          (by rw [hu, hv, toW_add, toW_add]; abel)
        linarith [nu_add_le x x', nu_add_le y y']
    linarith
  linarith

omit [TopologicalSpace X] [EnsembleSpace X] [NonnegEntropy X] in
/-- The representation of `t w` from one of `w`. -/
lemma smul_toW_sub_toW (t : ℝ) (x y : WeightedEnsemble X) :
    t • (toW x - toW y) = if 0 ≤ t then toW (t.toNNReal • x) - toW (t.toNNReal • y)
      else toW ((-t).toNNReal • y) - toW ((-t).toNNReal • x) := by
  split_ifs with ht
  · rw [toW_smul, toW_smul, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ ht, smul_sub]
  · rw [toW_smul, toW_smul, NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal _ (by linarith), smul_sub, neg_smul, neg_smul]
    abel

/-- `N(t w) ≤ ν(|t| x) + ν(|t| y)` for a representation `w = x - y`. -/
lemma entropicSize_smul_le_nu (t : ℝ) {w : LinearExtension ℝ X} {x y : WeightedEnsemble X}
    (h : w = toW x - toW y) :
    entropicSize (t • w) ≤ (|t|.toNNReal • x).nu + (|t|.toNNReal • y).nu := by
  rw [h, smul_toW_sub_toW]
  split_ifs with ht
  · rw [abs_of_nonneg ht]; exact entropicSize_le rfl
  · rw [abs_of_neg (not_le.1 ht), add_comm]; exact entropicSize_le rfl

/-- Theorem 16(a): `N(t w) ≤ N(w)` for `|t| ≤ 1`. -/
lemma entropicSize_smul_le {t : ℝ} (ht : |t| ≤ 1) (w : LinearExtension ℝ X) :
    entropicSize (t • w) ≤ entropicSize w :=
  le_entropicSize fun x y h ↦ (entropicSize_smul_le_nu t h).trans
    (add_le_add (nu_smul_le (Real.toNNReal_le_one.2 ht) x)
      (nu_smul_le (Real.toNNReal_le_one.2 ht) y))

/-- Theorem 16(a): `N(t w) → 0` as `t → 0`. -/
theorem tendsto_entropicSize_smul (w : LinearExtension ℝ X) :
    Tendsto (fun t : ℝ ↦ entropicSize (t • w)) (𝓝 0) (𝓝 0) := by
  obtain ⟨x, y, h⟩ := exists_eq_toW_sub_toW w
  have hc : Tendsto (fun t : ℝ ↦ |t|.toNNReal) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ |t|.toNNReal := by fun_prop
    simpa using this.tendsto 0
  have hb := ((tendsto_nu_smul x).comp hc).add ((tendsto_nu_smul y).comp hc)
  rw [add_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun t ↦ entropicSize_nonneg _) fun t ↦ entropicSize_smul_le_nu t h

/-- Theorem 16(a): `N(w) ≤ 2 c₀`. -/
lemma entropicSize_le_two_mul (w : LinearExtension ℝ X) : entropicSize w ≤ 2 * exp (-1) := by
  obtain ⟨x, y, h⟩ := exists_eq_toW_sub_toW w
  linarith [entropicSize_le h, nu_le x, nu_le y]

/-- Theorem 16(a): `min {c₀, β(w)} ≤ N(w)`. -/
theorem min_le_entropicSize (w : LinearExtension ℝ X) :
    min (exp (-1)) (baseNorm w) ≤ entropicSize w := by
  refine le_entropicSize fun x y h ↦ ?_
  have hβ : baseNorm w ≤ x.weight + y.weight := by
    cases x with
    | zero =>
      cases y with
      | zero => simp [h]
      | pos s hs c =>
        exact baseNorm_le le_rfl hs.le (b := c) (c := c) (by simp [h])
    | pos r hr b =>
      cases y with
      | zero => exact baseNorm_le hr.le le_rfl (b := b) (c := b) (by simp [h])
      | pos s hs c => exact baseNorm_le hr.le hs.le (b := b) (c := c) (by simp [h])
  have h1 := min_le_nu x
  have h2 := min_le_nu y
  have := min_add_le_add_min (exp_pos (-1)).le x.weight_nonneg y.weight_nonneg
  linarith [min_le_min (le_refl (exp (-1))) hβ]

/-- Theorem 16(a): `N(w) = 0` only for `w = 0`. -/
theorem entropicSize_eq_zero_iff {w : LinearExtension ℝ X} : entropicSize w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ entropicSize_zero⟩
  have := min_le_entropicSize w
  rw [h] at this
  have hβ : baseNorm w = 0 := by
    rcases min_le_iff.1 this with h' | h'
    · exact absurd h' (not_le.2 (exp_pos _))
    · exact le_antisymm h' (baseNorm_nonneg w)
  exact eq_zero_of_baseNorm_eq_zero hβ

lemma entropicSize_nsmul_le (n : ℕ) (w : LinearExtension ℝ X) :
    entropicSize (n • w) ≤ n * entropicSize w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (entropicSize_add_le _ _).trans (add_le_add_left ih _)

/-- `N(t w) ≤ n N(w)` for `|t| ≤ n`. -/
lemma entropicSize_smul_le_nat {n : ℕ} {t : ℝ} (ht : |t| ≤ n) (w : LinearExtension ℝ X) :
    entropicSize (t • w) ≤ n * entropicSize w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : t = 0 := by simpa using ht
    simp [this]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : t • w = n • ((t / n) • w) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn'.ne']
  rw [e]
  refine (entropicSize_nsmul_le n _).trans (mul_le_mul_of_nonneg_left
    (entropicSize_smul_le ?_ w) hn'.le)
  rw [abs_div, Nat.abs_cast, div_le_one hn']
  exact ht

/-- Theorem 16(a): the entropic size is an additive group norm (an F-norm). -/
def entropicNorm : AddGroupNorm (LinearExtension ℝ X) where
  toFun := entropicSize
  map_zero' := entropicSize_zero
  add_le' := entropicSize_add_le
  neg' := entropicSize_neg
  eq_zero_of_map_eq_zero' _ h := entropicSize_eq_zero_iff.1 h

variable (X) in
/-- The linear extension with the metric `N(w - w')` of the entropic vector topology. -/
def EntropicExtension : Type _ := LinearExtension ℝ X

namespace EntropicExtension

instance : AddCommGroup (EntropicExtension X) :=
  inferInstanceAs (AddCommGroup (LinearExtension ℝ X))

/-- Theorem 16(b): the entropic size makes the linear extension a metric group. -/
instance : NormedAddCommGroup (EntropicExtension X) :=
  AddGroupNorm.toNormedAddCommGroup (entropicNorm : AddGroupNorm (LinearExtension ℝ X))

instance : Module ℝ (EntropicExtension X) := inferInstanceAs (Module ℝ (LinearExtension ℝ X))

/-- The identity of the linear extension, onto the copy with the entropic topology. -/
def ofW : LinearExtension ℝ X ≃ₗ[ℝ] EntropicExtension X := LinearEquiv.refl _ _

@[simp] lemma norm_ofW (w : LinearExtension ℝ X) : ‖ofW w‖ = entropicSize w := rfl

lemma norm_def (w : EntropicExtension X) : ‖w‖ = entropicSize (ofW.symm w) := rfl

/-- Theorem 16(b): scalar multiplication is continuous, so the entropic topology is a vector
topology. -/
instance : ContinuousSMul ℝ (EntropicExtension X) := by
  refine ⟨continuous_iff_continuousAt.2 fun q ↦ ?_⟩
  obtain ⟨t, w⟩ := q
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
  have h1 : Tendsto (fun q : ℝ × EntropicExtension X ↦ (n : ℝ) * ‖q.2 - w‖ + ‖(q.1 - t) • w‖)
      (𝓝 (t, w)) (𝓝 0) := by
    have ha : Tendsto (fun q : ℝ × EntropicExtension X ↦ (n : ℝ) * ‖q.2 - w‖) (𝓝 (t, w))
        (𝓝 0) := by
      have : Continuous fun q : ℝ × EntropicExtension X ↦ (n : ℝ) * ‖q.2 - w‖ := by fun_prop
      simpa using this.tendsto (t, w)
    have hb : Tendsto (fun q : ℝ × EntropicExtension X ↦ q.1 - t) (𝓝 (t, w)) (𝓝 0) := by
      have : Continuous fun q : ℝ × EntropicExtension X ↦ q.1 - t := by fun_prop
      simpa using this.tendsto (t, w)
    have := ha.add ((tendsto_entropicSize_smul (ofW.symm w)).comp hb)
    rw [add_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  have hc : Tendsto (fun q : ℝ × EntropicExtension X ↦ |q.1|) (𝓝 (t, w)) (𝓝 |t|) :=
    (continuous_abs.comp continuous_fst).tendsto (t, w)
  filter_upwards [hc.eventually (gt_mem_nhds (by linarith : |t| < |t| + 1))] with q hq
  calc ‖q.1 • q.2 - t • w‖ = ‖q.1 • (q.2 - w) + (q.1 - t) • w‖ := by
        congr 1; rw [smul_sub, sub_smul]; abel
    _ ≤ ‖q.1 • (q.2 - w)‖ + ‖(q.1 - t) • w‖ := norm_add_le _ _
    _ ≤ n * ‖q.2 - w‖ + ‖(q.1 - t) • w‖ := add_le_add_left
        (entropicSize_smul_le_nat (hq.le.trans hn) (ofW.symm (q.2 - w))) _

/-- Theorem 16(b): on ensembles the metric is `G(a, b) = N(j(a) - j(b))`. -/
lemma dist_ofW_of (a b : X) :
    dist (ofW (j a)) (ofW (j b)) = entropicSize (j a - j b) := by
  rw [dist_eq_norm, ← map_sub, norm_ofW]

omit [NonnegEntropy X] in
/-- Theorem 16(b): `G` is a metric on the ensembles. -/
lemma injective_ofW_of : Function.Injective fun a : X ↦ ofW (j a) :=
  ofW.injective.comp LinearExtension.of_injective

end EntropicExtension

/-! ### Comparison with `D + |ΔS|` (Theorem 16(c)) -/

/-- A representation that almost attains the entropic size of a difference of ensembles. -/
lemma exists_dilute_eq_of_entropicSize_lt {a b : X} {ε : ℝ}
    (h : entropicSize (j a - j b) < ε) (hε : ε ≤ exp (-1)) :
    0 < ε ∧ (a = b ∨ ∃ k : ℝ, 0 < k ∧ k < exp (-1) ∧ ∃ c d : X, dilute k a c = dilute k b d ∧
      2 * k + (k * entropy c + negMulLog k) + (k * entropy d + negMulLog k) < ε) := by
  obtain ⟨x₀, y₀, h₀⟩ := exists_eq_toW_sub_toW (j a - j b)
  rw [entropicSize] at h
  obtain ⟨_, ⟨x, y, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (s := {u | ∃ x y : WeightedEnsemble X, j a - j b = toW x - toW y ∧ x.nu + y.nu = u})
    ⟨_, x₀, y₀, h₀, rfl⟩ h
  have hx0 := nu_nonneg x
  have hy0 := nu_nonneg y
  refine ⟨by linarith, ?_⟩
  have hx := nu_eq_of_lt (x := x) (by linarith)
  have hy := nu_eq_of_lt (x := y) (by linarith)
  have hm := congrArg (LinearExtension.mass ℝ X) hw
  simp only [map_sub, LinearExtension.mass_of, sub_self, mass_toW] at hm
  cases x with
  | zero =>
    cases y with
    | zero =>
      left
      simpa [sub_eq_zero, LinearExtension.of_injective.eq_iff] using hw
    | pos s hs c => exact absurd hm (by simp; exact hs.ne')
  | pos k hk d =>
    cases y with
    | zero => exact absurd hm (by simp; exact hk.ne)
    | pos k' hk' c =>
      simp only [weight_pos] at hm
      have hk'k : k' = k := by linarith
      subst hk'k
      right
      refine ⟨k', hk', by simpa using hx.1, c, d, ?_, ?_⟩
      · rw [← diff_eq_smul_diff_iff hk'.le]
        apply Differences.val_injective
        simp [hw, smul_sub]
      · simp only [entropyContributed_pos, weight_pos] at hx hy
        linarith [hx.2, hy.2]

/-- Theorem 16(c): if `G(a, b) < ε ≤ c₀`, then `D(a, b) < ε`. -/
theorem mixingDistance_lt_of_entropicSize_lt {a b : X} {ε : ℝ}
    (h : entropicSize (j a - j b) < ε) (hε : ε ≤ exp (-1)) : mixingDistance a b < ε := by
  obtain ⟨hε0, rfl | ⟨k, hk, hkc0, c, d, hcd, hlt⟩⟩ := exists_dilute_eq_of_entropicSize_lt h hε
  · simpa using hε0
  · have hkc := mul_nonneg hk.le (entropy_nonneg c)
    have hkd := mul_nonneg hk.le (entropy_nonneg d)
    have hη := negMulLog_nonneg hk.le (hkc0.le.trans exp_neg_one_lt_one.le)
    exact (mixingDistance_le_of_hides hk.le ⟨c, d, hcd⟩).trans_lt (by linarith)

/-- Theorem 16(c): if `G(a, b) < ε ≤ c₀`, then `|S(a) - S(b)| < φ(ε) + ε`. -/
theorem abs_entropy_sub_lt_of_entropicSize_lt {a b : X} {ε : ℝ}
    (h : entropicSize (j a - j b) < ε) (hε : ε ≤ exp (-1)) :
    |entropy a - entropy b| < mixingBound ε + ε := by
  obtain ⟨hε0, rfl | ⟨k, hk, hkc0, c, d, hcd, hlt⟩⟩ := exists_dilute_eq_of_entropicSize_lt h hε
  · simpa using add_pos_of_nonneg_of_pos (mixingBound_nonneg hε0.le) hε0
  have hkc := mul_nonneg hk.le (entropy_nonneg c)
  have hkd := mul_nonneg hk.le (entropy_nonneg d)
  have hη := negMulLog_nonneg hk.le (hkc0.le.trans exp_neg_one_lt_one.le)
  have hS₁ := entropy_sub_entropy_le_of_dilute_eq hk.le hcd
  have hS₂ := entropy_sub_entropy_le_of_dilute_eq hk.le hcd.symm
  have hφ := monotoneOn_mixingBound (mem_Ici.2 hk.le) (mem_Ici.2 hε0.le)
    (show k ≤ ε by linarith)
  have hc0 := mul_nonneg hk.le (entropy_nonneg c)
  have hd0 := mul_nonneg hk.le (entropy_nonneg d)
  rw [abs_sub_lt_iff]
  constructor <;> nlinarith

end EnsembleSpace
