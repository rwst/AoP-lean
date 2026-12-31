/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.FiniteMean
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import EnsembleSpace.MixtureEntropy
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Finite means and mixture completeness, continuous classical case

Let `N ≥ 0` be a measurable function on the phase space, for instance the energy, and let
`FiniteMean μ N` be the ensemble space of the densities of finite entropy and finite mean `⟨N⟩`
(`EnsembleSpace.ContinuousClassical.FiniteMean`). Remark 22 of the note on ensemble space completeness
(`book-problems/ES4/ES4.tex`) says that completeness has to be asked relative to all quantities that
must be finite. For a measure without atoms we determine when this is the right notion, and when
Definition 14, which bounds the entropy only, is enough.

* **Entropy and mean** (`mixtureCompleteFor_mean_iff`). Every infinite mixture whose partial mixtures
  have bounded entropies and bounded means converges, if and only if `∫ e^(-β N) dμ < ∞` for some
  `β > 0`. For the energy this says that there is a canonical ensemble at some temperature. If there
  is none, there are arbitrarily broad densities `bₖ`, with `S(bₖ) ≥ 2ᵏ`, whose means stay bounded.
  Mix each of them equally with a narrow density of the entropy `-S(bₖ)`, and mix the results with the
  weights `2⁻ᵏ`. This is Example 20 of the note, for `N = 0`, in a general form.
* **Entropy only** (`mixtureComplete_iff`). The space is mixture complete in the sense of Definition
  14 if and only if the total volume is finite and `∫ e^(c N) dμ < ∞` for some `c > 0`. In a finite
  volume a large mean of `N` needs a narrow density, hence a low entropy, if `N` is large only on very
  small sets. This makes precise the statement for discrete outcomes, where the space is mixture
  complete if and only if `N` is bounded.

In the phase space `ℝⁿ × ℝⁿ` the energy `N = ∑ᵢ (qᵢ² + pᵢ²) / 2` of `n` harmonic oscillators has a
finite partition function. So bounded entropies and bounded mean energies suffice for the convergence,
and bounded entropies alone do not.

## Main results

* `EnsembleSpace.ContinuousClassical.FiniteMean.mixtureCompleteFor_mean_iff`;
* `EnsembleSpace.ContinuousClassical.FiniteMean.mixtureComplete_iff`;
* `EnsembleSpace.ContinuousClassical.FiniteMean.mixtureComplete_iff_of_isFiniteMeasure`: the second
  criterion for finite volume, also for measures with atoms;
* `EnsembleSpace.ContinuousClassical.FiniteMean.not_mixtureComplete_of_measure_eq_top`.
-/

public section

open Convexity Filter MeasureTheory Real Set Topology unitInterval
open scoped ENNReal NNReal

namespace EnsembleSpace.ContinuousClassical.FiniteMean

/-! ### Mixtures with the weights `2⁻ᵏ` -/

section Halving

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- Bounded entropies of the components give bounded entropies of the partial mixtures. -/
private lemma bdd_entropy_partialMix (e : ℕ → X) {K : ℝ} (h : ∀ j, |entropy (e j)| ≤ K) :
    BddAbove (range fun n ↦ entropy (Weights.halving.partialMix e n)) ∧
      BddBelow (range fun n ↦ entropy (Weights.halving.partialMix e n)) := by
  obtain ⟨s, hs, -⟩ := Weights.halving.exists_tendsto_entropy_partialMix e
    hasSum_negMulLog_half_pow.summable
    ((Weights.halving.hasSum.summable.mul_right K).of_nonneg_of_le
      (fun j ↦ mul_nonneg (Weights.halving.nonneg j) (abs_nonneg _))
      fun j ↦ mul_le_mul_of_nonneg_left (h j) (Weights.halving.nonneg j))
  exact ⟨hs.bddAbove_range, hs.bddBelow_range⟩

/-- If `fⱼ ≥ 2^(j + 1)`, the means of `f₀, …, fₙ` with the weights `2⁻¹, 2⁻², …` are unbounded. -/
private lemma le_mean_halving {f : ℕ → ℝ} (hf : ∀ j, 2 ^ (j + 1) ≤ f j) (n : ℕ) :
    (n : ℝ) ≤ (Weights.halving.P n)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), Weights.halving j * f j := by
  have h₁ : ((n + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), Weights.halving j * f j := by
    calc ((n + 1 : ℕ) : ℝ) = ∑ j ∈ Finset.range (n + 1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
        calc (1 : ℝ) = Weights.halving j * 2 ^ (j + 1) := by
              rw [Weights.halving_apply, ← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (hf j) (Weights.halving.nonneg j)
  push_cast at h₁
  have h₂ := (one_le_inv₀ (Weights.halving.P_pos n)).2 (Weights.halving.P_le_one n)
  nlinarith [n.cast_nonneg (α := ℝ)]

private lemma not_bddAbove_of_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, (n : ℝ) ≤ f n) :
    ¬ BddAbove (range f) := fun ⟨B, hB⟩ ↦
  let ⟨n, hn⟩ := exists_nat_gt B
  (hn.trans_le (hf n)).not_ge (hB ⟨n, rfl⟩)

end Halving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℝ≥0} [hN : Fact (Measurable N)]

/-! ### Exponential moments and the volumes of the sets `N ≤ n` and `N ≥ n` -/

include hN in
private lemma measurableSet_le' (c : ℝ≥0) : MeasurableSet {x | N x ≤ c} :=
  measurableSet_le hN.out measurable_const

include hN in
private lemma measurableSet_ge' (c : ℝ≥0) : MeasurableSet {x | c ≤ N x} :=
  measurableSet_le measurable_const hN.out

include hN in
/-- A function of the form `e^(a N)` is integrable if it is dominated, on the sets `sₙ`, by the terms
of a convergent series. -/
private lemma integrable_exp_of_le {a : ℝ} {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n))
    {c d : ℕ → ℝ} (hd : Summable d) (hd₀ : ∀ n, 0 ≤ d n)
    (hμ : ∀ n, ENNReal.ofReal (c n) * μ (s n) ≤ ENNReal.ofReal (d n))
    (hx : ∀ x, ∃ n, x ∈ s n ∧ exp (a * N x) ≤ c n) : Integrable (fun x ↦ exp (a * N x)) μ := by
  have hm : Measurable fun x ↦ exp (a * N x) :=
    measurable_exp.comp ((measurable_coe_nnreal_real.comp hN.out).const_mul a)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ (exp_pos _).le)]
  calc ∫⁻ x, ENNReal.ofReal (exp (a * N x)) ∂μ
      ≤ ∫⁻ x, ∑' n, (s n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        obtain ⟨n, hn, hle⟩ := hx x
        refine (ENNReal.ofReal_le_ofReal hle).trans (le_trans ?_ (le_tsum _ n))
        rw [indicator_of_mem hn]
    _ = ∑' n, ENNReal.ofReal (c n) * μ (s n) := by
        rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hs n)).aemeasurable]
        simp only [lintegral_indicator_const (hs _)]
    _ ≤ ∑' n, ENNReal.ofReal (d n) := tsum_le_tsum hμ
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hd₀ hd]
        exact ENNReal.ofReal_lt_top

private lemma summable_const_mul_exp_neg {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Summable fun n : ℕ ↦ A * exp (-(b * n)) := by
  refine ((summable_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.2 (neg_lt_zero.2 hb))).mul_left
    A).congr fun n ↦ ?_
  rw [← exp_natCast_mul]
  congr 2
  ring

include hN in
/-- If no `e^(-β N)` is integrable, the volumes of the sets `N ≤ n` grow faster than every
exponential. -/
private lemma exists_lt_measure_le (h : ∀ β > 0, ¬ Integrable (fun x ↦ exp (-(β * N x))) μ) {β : ℝ}
    (hβ : 0 < β) : ∃ n : ℕ, ENNReal.ofReal (exp (β * (n + 1))) < μ {x | N x ≤ n} := by
  by_contra! hle
  refine h (2 * β) (by positivity) ?_
  have key := integrable_exp_of_le (μ := μ) (N := N) (a := -(2 * β))
    (s := fun n : ℕ ↦ {x | N x ≤ (n + 1 : ℕ)}) (fun n ↦ measurableSet_le' _)
    (c := fun n ↦ exp (-(2 * β * n))) (d := fun n ↦ exp (2 * β) * exp (-(β * n)))
    (summable_const_mul_exp_neg hβ _) (fun n ↦ by positivity)
    (fun n ↦ ?_) fun x ↦ ⟨⌊N x⌋₊, ?_, ?_⟩
  · exact key.congr (.of_forall fun x ↦ congrArg exp (neg_mul _ _))
  · refine (mul_le_mul_right (hle (n + 1)) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq ?_))
    push_cast
    ring
  · exact (Nat.lt_floor_add_one (N x)).le.trans (by push_cast; rfl)
  · refine exp_le_exp.2 ?_
    have : ((⌊N x⌋₊ : ℕ) : ℝ) ≤ N x := by exact_mod_cast Nat.floor_le (N x).2
    nlinarith

include hN in
/-- If no `e^(c N)` is integrable, the volumes of the sets `N ≥ n` do not decrease exponentially. -/
private lemma exists_lt_measure_ge (h : ∀ c > 0, ¬ Integrable (fun x ↦ exp (c * N x)) μ) {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A) : ∃ n : ℕ, ENNReal.ofReal (A * exp (-(c * n))) < μ {x | n ≤ N x} := by
  by_contra! hle
  refine h (c / 2) (by positivity) ?_
  refine integrable_exp_of_le (μ := μ) (N := N) (a := c / 2)
    (s := fun n : ℕ ↦ {x | (n : ℝ≥0) ≤ N x}) (fun n ↦ measurableSet_ge' _)
    (c := fun n ↦ exp (c / 2 * (n + 1))) (d := fun n ↦ A * exp (c / 2) * exp (-(c / 2 * n)))
    (summable_const_mul_exp_neg (by positivity) _) (fun n ↦ by positivity)
    (fun n ↦ ?_) fun x ↦ ⟨⌊N x⌋₊, Nat.floor_le (N x).2, ?_⟩
  · refine (mul_le_mul_right (hle n) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    congr 2
    ring
  · refine exp_le_exp.2 ?_
    have : (N x : ℝ) ≤ (⌊N x⌋₊ : ℕ) + 1 := by exact_mod_cast (Nat.lt_floor_add_one (N x)).le
    nlinarith

omit hN in
/-- The part of a set on which `N` is bounded has almost the full measure. -/
private lemma exists_lt_measure_inter {A : Set Ω} {r : ℝ≥0∞} (hr : r < μ A) :
    ∃ j : ℕ, r < μ (A ∩ {x | N x ≤ j}) := by
  have hmono : Monotone fun j : ℕ ↦ A ∩ {x | N x ≤ j} := fun i j hij x hx ↦
    ⟨hx.1, le_trans hx.2 (Nat.cast_le.2 hij)⟩
  have hU : ⋃ j : ℕ, A ∩ {x | N x ≤ j} = A := by
    rw [← inter_iUnion, inter_eq_left]
    exact fun x _ ↦ mem_iUnion.2 (exists_nat_ge (N x))
  rw [← hU, hmono.measure_iUnion] at hr
  exact lt_iSup_iff.1 hr

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

lemma entropy_uniform {s : Set Ω} (hs : MeasurableSet s) (h₀ : μ s ≠ 0) (hT : μ s ≠ ∞) {C : ℝ≥0}
    (hC : ∀ x ∈ s, N x ≤ C) : entropy (uniform hs h₀ hT hC) = log (μ.real s) :=
  diffEntropy_uniform hs h₀ hT

/-! ### Bounded entropy and bounded mean -/

section NoAtoms

variable [NoAtoms μ]

/-- If no `e^(-β N)` is integrable, there are densities of arbitrarily large entropy and bounded
mean. -/
private lemma exists_broad (h : ∀ β > 0, ¬ Integrable (fun x ↦ exp (-(β * N x))) μ)
    (u : FiniteMean μ N) (K : ℝ) : ∃ b : FiniteMean μ N, K ≤ entropy b ∧ mean b ≤ mean u + 1 := by
  set β := |K| + |entropy u| + 1 with hβ
  have hβ₀ : 0 < β := by positivity
  obtain ⟨n, hn⟩ := exists_lt_measure_le h hβ₀
  obtain ⟨E, hE, hEm, hEv⟩ := NoAtoms.exists_measurable_subset_measure_eq (μ := μ)
    (measurableSet_le' (N := N) n) (a := ((exp (β * (n + 1))).toNNReal : ℝ≥0)) hn.le
  have hE₀ : μ E ≠ 0 := by
    rw [hEv]
    exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have hET : μ E ≠ ∞ := hEv ▸ ENNReal.coe_ne_top
  -- the uniform distribution on `E` has the entropy `β (n + 1)` and a mean of at most `n`
  set v := uniform hEm hE₀ hET (C := n) hE
  have hSv : entropy v = β * (n + 1) := by
    rw [entropy_uniform hEm hE₀ hET (C := n) hE, measureReal_def, hEv, ENNReal.coe_toReal,
      coe_toNNReal _ (exp_pos _).le, log_exp]
  have hmv : mean v ≤ n := mean_uniform_le hEm hE₀ hET hE
  have hn₁ : (0 : ℝ) < n + 1 := by positivity
  let ε : I := ⟨(n + 1 : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  have hε : (ε : ℝ) = (n + 1 : ℝ)⁻¹ := rfl
  refine ⟨mix ε v u, ?_, ?_⟩
  · refine le_trans ?_ (entropy_mix_ge ε v u)
    have h₁ : (ε : ℝ) * entropy v = β := by
      rw [hSv, hε]
      field_simp
    have h₂ : -|entropy u| ≤ σ ε * entropy u := by
      have := abs_mul (σ ε : ℝ) (entropy u)
      rw [abs_of_nonneg (σ ε).2.1] at this
      have h' := mul_le_of_le_one_left (abs_nonneg (entropy u)) (σ ε).2.2
      linarith [neg_abs_le ((σ ε : ℝ) * entropy u)]
    linarith [le_abs_self K]
  · rw [mean_mix]
    have h₁ : (ε : ℝ) * mean v ≤ 1 := by
      rw [hε, inv_mul_le_iff₀ hn₁]
      linarith
    have h₂ := mul_le_of_le_one_left (mean_nonneg u) (σ ε).2.2
    linarith

/-- If no `e^(-β N)` is integrable, bounded entropies and bounded means do not suffice for the
convergence of an infinite mixture. -/
theorem not_mixtureCompleteFor_mean (h : ∀ β > 0, ¬ Integrable (fun x ↦ exp (-(β * N x))) μ) :
    ¬ MixtureCompleteFor (mean (μ := μ) (N := N)) := by
  intro hc
  obtain ⟨s, C, hs, hs₀, hsT, hC⟩ := exists_bounded_set μ N
  set u := uniform hs hs₀ hsT hC
  have hu : mean u ≤ C := mean_uniform_le hs hs₀ hsT hC
  -- broad densities `b k`, and narrow ones `a k` with the opposite entropy
  have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs₀ hsT
  choose b hb hbm using fun k : ℕ ↦ exists_broad h u (max (2 ^ (k + 1)) (-log (μ.real s)))
  have ha (k : ℕ) : ∃ a : FiniteMean μ N, entropy a = -entropy (b k) ∧ mean a ≤ C := by
    have hv : ((exp (-entropy (b k))).toNNReal : ℝ≥0∞) ≤ μ s := by
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [← measureReal_def, ← exp_log hs_pos]
      exact exp_le_exp.2 (neg_le.1 ((le_max_right _ _).trans (hb k)))
    obtain ⟨E, hE, hEm, hEv⟩ := NoAtoms.exists_measurable_subset_measure_eq hs hv
    have hE₀ : μ E ≠ 0 := by
      rw [hEv]
      exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
    have hET : μ E ≠ ∞ := hEv ▸ ENNReal.coe_ne_top
    refine ⟨uniform hEm hE₀ hET fun x hx ↦ hC x (hE hx), ?_, mean_uniform_le _ _ _ _⟩
    rw [entropy_uniform, measureReal_def, hEv, ENNReal.coe_toReal, coe_toNNReal _ (exp_pos _).le,
      log_exp]
  choose a haS ham using ha
  set e : ℕ → FiniteMean μ N := fun k ↦ mix half (b k) (a k) with he
  -- the entropies of the `e k` are between `0` and `log 2`, the means at most `C + 1`
  have hSe (k : ℕ) : |entropy (e k)| ≤ log 2 := by
    have h₁ := entropy_mix_ge half (b k) (a k)
    have h₂ := entropy_mix_le half (b k) (a k)
    rw [haS, coe_half, coe_symm_half] at h₁ h₂
    rw [binEntropy_two_inv] at h₂
    exact abs_le.2 ⟨by linarith [log_pos one_lt_two], by linarith⟩
  have hme (k : ℕ) : mean (e k) ≤ C + 1 := by
    rw [he, mean_mix, coe_half, coe_symm_half]
    linarith [hbm k, ham k]
  have hbdd := bdd_entropy_partialMix e hSe
  obtain ⟨m, hm⟩ := hc Weights.halving e hbdd.1 hbdd.2 ⟨C + 1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [mean_partialMix, inv_mul_le_iff₀ (Weights.halving.P_pos n), Weights.P, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hme j) (Weights.halving.nonneg j)⟩
    ⟨0, by rintro _ ⟨n, rfl⟩; exact mean_nonneg _⟩
  -- then the mixture of the `b k` would converge in `τ_S`, as `b k ≤ 2 e k`
  have hi := (ContinuousClassical.exists_hasMixture_iff _ _).1
    ((exists_hasMixture_iff _ _).1 ⟨m, hm⟩).1
  set ρ := mixL1 Weights.halving fun j ↦ dens (e j)
  have hle : mixL1 Weights.halving (fun j ↦ dens (b j)) ≤ᵐ[μ] fun x ↦ 2 * ρ x := by
    filter_upwards [hasSum_mixL1_ae Weights.halving fun j ↦ dens (b j),
      hasSum_mixL1_ae Weights.halving fun j ↦ dens (e j), nonneg_ae fun j ↦ dens (a j),
      ae_all_iff.2 fun j ↦ mix_ae half (dens (b j)) (dens (a j))] with x h₁ h₂ h₃ h₄
    refine hasSum_le (fun j ↦ ?_) h₁ (h₂.mul_left 2)
    rw [he, dens_mix, h₄, coe_half, coe_symm_half]
    have := mul_nonneg (Weights.halving.nonneg j) (h₃ j)
    linarith
  have hiρ : Integrable ρ μ := L1.integrable_coeFn _
  obtain ⟨m', hm'⟩ := (ContinuousClassical.exists_hasMixture_iff Weights.halving
    fun j ↦ dens (b j)).2 (((hiρ.const_mul 2).add
      (integrable_negMulLog_const_mul 2 hiρ hi).abs).mono'
      (continuous_negMulLog.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) (by
        filter_upwards [hle, mixL1_nonneg Weights.halving fun j ↦ dens (b j)] with x h₁ h₀
        exact abs_negMulLog_le_add_abs h₀ h₁))
  -- but its partial mixtures have unbounded entropies
  refine not_bddAbove_of_le (fun n ↦ ?_) (Weights.HasMixture.tendsto_entropy _ hm').bddAbove_range
  refine (le_mean_halving (fun j ↦ (le_max_left _ _).trans (hb j)) n).trans ?_
  have := sum_mul_entropy_le_entropy_finMix Weights.halving (fun j ↦ dens (b j))
    (s := Finset.range (n + 1)) Finset.nonempty_range_add_one fun i _ ↦ Weights.halving.pos i
  rw [Weights.sum_div_P_mul_entropy, div_eq_inv_mul] at this
  exact this

/-- **Remark 22** of the note, continuous classical case: for a measure without atoms, the space is
mixture complete relative to the entropy and the mean of `N` if and only if `∫ e^(-β N) dμ < ∞` for
some `β > 0`. -/
theorem mixtureCompleteFor_mean_iff : MixtureCompleteFor (mean (μ := μ) (N := N)) ↔
    ∃ β > 0, Integrable (fun x ↦ exp (-(β * N x))) μ := by
  refine ⟨fun h ↦ ?_, fun ⟨β, _, hZ⟩ ↦ mixtureCompleteFor_mean hZ⟩
  by_contra! h'
  exact not_mixtureCompleteFor_mean h' h

end NoAtoms

/-! ### Bounded entropy only -/

/-- An infinite mixture does not converge if the means of the components grow like `2^j`. -/
private lemma not_mixtureComplete_of_le_mean {e : ℕ → FiniteMean μ N} {K : ℝ}
    (hS : ∀ j, |entropy (e j)| ≤ K) (hm : ∀ j, 2 ^ (j + 1) ≤ mean (e j)) :
    ¬ MixtureComplete (FiniteMean μ N) := fun h ↦ by
  have hb := bdd_entropy_partialMix e hS
  refine not_bddAbove_of_le (fun n ↦ ?_)
    ((exists_hasMixture_iff _ _).1 (h Weights.halving e hb.1 hb.2)).2
  rw [mean_partialMix]
  exact le_mean_halving hm n

/-- For finite volume the space is mixture complete if `∫ e^(c N) dμ < ∞` for some `c > 0`: then
`c ⟨N⟩ ≤ ∫ e^(c N) dμ - 1 - S`, and bounded entropies imply bounded means. -/
theorem mixtureComplete_of_integrable [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x ↦ exp (c * N x)) μ) : MixtureComplete (FiniteMean μ N) := by
  intro p e hA ⟨b, hb⟩
  have hd (n : ℕ) : entropy (p.partialMix e n) =
      entropy (p.partialMix (fun j ↦ dens (e j)) n) := by
    rw [entropy_eq, dens_partialMix, entropy_eq_diffEntropy]
  refine (exists_hasMixture_iff p e).2 ⟨mixtureComplete_of_isFiniteMeasure μ p _ ?_ ?_,
    (∫ x, exp (c * N x) ∂μ - 1 - b) / c, ?_⟩
  · simpa only [hd] using hA
  · exact ⟨b, by simpa only [hd] using hb⟩
  · rintro _ ⟨n, rfl⟩
    have h₁ := entropy_le (β := -c) (by simpa only [neg_mul, neg_neg] using h) (p.partialMix e n)
    simp only [neg_mul, neg_neg] at h₁
    have h₂ := hb ⟨n, rfl⟩
    simp only at h₂
    rw [le_div_iff₀ hc]
    linarith

/-- For finite volume the space is not mixture complete if no `e^(c N)` is integrable. Then there are
densities of bounded entropy and arbitrarily large mean. -/
theorem not_mixtureComplete_of_not_integrable [IsFiniteMeasure μ]
    (h : ∀ c > 0, ¬ Integrable (fun x ↦ exp (c * N x)) μ) :
    ¬ MixtureComplete (FiniteMean μ N) := by
  obtain ⟨s, C, hs, hs₀, hsT, hC⟩ := exists_bounded_set μ N
  set u := uniform hs hs₀ hsT hC
  set V := μ.real univ with hV
  have hV₀ : 0 < V := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top μ _)
  have key (T : ℝ) (hT : 0 < T) : ∃ e : FiniteMean μ N,
      |entropy e| ≤ V + |log V| + |entropy u| + 1 ∧ T ≤ mean e := by
    -- a set `E` in `N ≥ n` of volume more than `V e^(1 - n / T)`, so `n > T`
    obtain ⟨n, hn⟩ := exists_lt_measure_ge h (c := T⁻¹) (A := V * exp 1) (by positivity)
      (by positivity)
    have hnT : T < n := by
      have h₁ := hn.trans_le (measure_mono (subset_univ _))
      rw [← ofReal_measureReal, ENNReal.ofReal_lt_ofReal_iff hV₀, mul_assoc, ← exp_add,
        mul_lt_iff_lt_one_right hV₀, exp_lt_one_iff] at h₁
      rw [← sub_eq_add_neg, sub_neg, ← div_eq_inv_mul, one_lt_div hT] at h₁
      exact h₁
    have hn₀ : (0 : ℝ) < n := hT.trans hnT
    obtain ⟨j, hj⟩ := exists_lt_measure_inter (N := N) hn
    set E := {x | (n : ℝ≥0) ≤ N x} ∩ {x | N x ≤ j}
    have hEm : MeasurableSet E := (measurableSet_ge' _).inter (measurableSet_le' _)
    have hE₀ : μ E ≠ 0 := (bot_le.trans_lt hj).ne'
    have hET : μ E ≠ ∞ := measure_ne_top μ E
    set v := uniform hEm hE₀ hET (C := j) fun x hx ↦ hx.2
    have hSv : log V + 1 - n / T ≤ entropy v := by
      rw [entropy_uniform]
      have h₁ : V * exp 1 * exp (-(T⁻¹ * n)) < μ.real E := by
        rw [← ofReal_measureReal] at hj
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hj
      have h₂ := log_le_log (by positivity) h₁.le
      rw [log_mul (by positivity) (exp_pos _).ne', log_mul hV₀.ne' (exp_pos _).ne', log_exp,
        log_exp] at h₂
      linarith [div_eq_inv_mul (n : ℝ) T]
    have hmv : (n : ℝ) ≤ mean v := le_mean_uniform hEm hE₀ hET _ fun x hx ↦ by
      exact_mod_cast hx.1
    -- dilute it to the mean `T`
    let ε : I := ⟨T / n, by positivity, (div_le_one hn₀).2 hnT.le⟩
    have hε : (ε : ℝ) = T / n := rfl
    refine ⟨mix ε v u, abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · have h₁ : -|log V| - 1 ≤ ε * entropy v := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hSv ε.2.1)
        have h₂ : (ε : ℝ) * (log V + 1 - n / T) = ε * log V + ε - 1 := by
          rw [hε]
          field_simp
        have h₃ := abs_mul (ε : ℝ) (log V)
        rw [abs_of_nonneg ε.2.1] at h₃
        have h₄ := mul_le_of_le_one_left (abs_nonneg (log V)) ε.2.2
        linarith [neg_abs_le ((ε : ℝ) * log V), ε.2.1]
      have h₂ : -|entropy u| ≤ σ ε * entropy u := by
        have := abs_mul (σ ε : ℝ) (entropy u)
        rw [abs_of_nonneg (σ ε).2.1] at this
        have h' := mul_le_of_le_one_left (abs_nonneg (entropy u)) (σ ε).2.2
        linarith [neg_abs_le ((σ ε : ℝ) * entropy u)]
      linarith [entropy_mix_ge ε v u]
    · have := entropy_le (β := 0) (by simp) (mix ε v u)
      simp only [zero_mul, neg_zero, exp_zero, integral_const, smul_eq_mul, mul_one, zero_add]
        at this
      linarith [abs_nonneg (log V), abs_nonneg (entropy u)]
    · rw [mean_mix]
      have h₁ : T ≤ ε * mean v := by
        rw [hε, div_mul_eq_mul_div, le_div_iff₀ hn₀]
        exact mul_le_mul_of_nonneg_left hmv hT.le
      linarith [mul_nonneg (σ ε).2.1 (mean_nonneg u)]
  choose e he hem using fun j : ℕ ↦ key (2 ^ (j + 1)) (by positivity)
  exact not_mixtureComplete_of_le_mean he hem

/-- For finite volume the space is mixture complete in the sense of Definition 14 of the note if and
only if `∫ e^(c N) dμ < ∞` for some `c > 0`. -/
theorem mixtureComplete_iff_of_isFiniteMeasure [IsFiniteMeasure μ] :
    MixtureComplete (FiniteMean μ N) ↔ ∃ c > 0, Integrable (fun x ↦ exp (c * N x)) μ := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h⟩ ↦ mixtureComplete_of_integrable hc h⟩
  by_contra! h'
  exact not_mixtureComplete_of_not_integrable h' h

/-- If the total volume is infinite and the measure has no atoms, the space is not mixture complete in
the sense of Definition 14 of the note, whatever `N` is. -/
theorem not_mixtureComplete_of_measure_eq_top [NoAtoms μ] (hT : μ univ = ∞) :
    ¬ MixtureComplete (FiniteMean μ N) := by
  by_cases h : ∃ β > 0, Integrable (fun x ↦ exp (-(β * N x))) μ
  swap
  · exact fun hc ↦ h (mixtureCompleteFor_mean_iff.1 (hc.mixtureCompleteFor _))
  -- the sets `N ≤ c` have finite volume, so the sets `N ≥ c` have infinite volume
  obtain ⟨β, hβ, hZ⟩ := h
  have hfin (c : ℝ≥0) : μ {x | N x ≤ c} ≠ ∞ := by
    refine ne_top_of_le_ne_top (hZ.measure_ge_lt_top (exp_pos (-(β * c)))).ne (measure_mono ?_)
    intro x (hx : N x ≤ c)
    have : (N x : ℝ) ≤ c := hx
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this hβ.le))
  have hinf (c : ℝ≥0) : μ {x | c ≤ N x} = ∞ := by
    by_contra hne
    refine measure_union_ne_top (hfin c) hne ?_
    rw [← hT]
    exact congrArg μ (eq_univ_of_forall fun x ↦ le_total (N x) c)
  -- uniform distributions on sets of volume `1` in `N ≥ 2^(j + 1)`
  have key (j : ℕ) : ∃ e : FiniteMean μ N, entropy e = 0 ∧ 2 ^ (j + 1) ≤ mean e := by
    obtain ⟨k, hk⟩ := exists_lt_measure_inter (N := N) (r := 1)
      ((hinf (2 ^ (j + 1))).symm ▸ ENNReal.one_lt_top)
    obtain ⟨E, hE, hEm, hEv⟩ := NoAtoms.exists_measurable_subset_measure_eq (μ := μ)
      ((measurableSet_ge' (2 ^ (j + 1))).inter (measurableSet_le' (N := N) k)) (a := (1 : ℝ≥0))
      (by simpa using hk.le)
    rw [ENNReal.coe_one] at hEv
    have hE₀ : μ E ≠ 0 := by simp [hEv]
    have hET : μ E ≠ ∞ := by simp [hEv]
    refine ⟨uniform hEm hE₀ hET (C := k) fun x hx ↦ (hE hx).2, ?_,
      le_mean_uniform hEm hE₀ hET _ fun x hx ↦ ?_⟩
    · rw [entropy_uniform, measureReal_def, hEv]
      simp
    · have := (hE hx).1
      exact_mod_cast this
  choose e he hem using key
  exact not_mixtureComplete_of_le_mean (K := 0) (fun j ↦ by simp [he]) hem

/-- **Remark 22** of the note, continuous classical case: for a measure without atoms, the space of
the densities of finite entropy and finite mean of `N` is mixture complete in the sense of Definition
14 if and only if the total volume is finite and `∫ e^(c N) dμ < ∞` for some `c > 0`. -/
theorem mixtureComplete_iff [NoAtoms μ] : MixtureComplete (FiniteMean μ N) ↔
    IsFiniteMeasure μ ∧ ∃ c > 0, Integrable (fun x ↦ exp (c * N x)) μ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ mixtureComplete_iff_of_isFiniteMeasure.2 h⟩
  have : IsFiniteMeasure μ :=
    ⟨lt_top_iff_ne_top.2 fun hT ↦ not_mixtureComplete_of_measure_eq_top hT h⟩
  exact ⟨this, mixtureComplete_iff_of_isFiniteMeasure.1 h⟩

end EnsembleSpace.ContinuousClassical.FiniteMean
