/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Budget.Basic
public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.Selection
import EnsembleSpace.Budget.MixingDistance
import EnsembleSpace.ContinuousClassical.Separate
import EnsembleSpace.DiscreteClassical.Separate
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Classical spaces closed under selection

The examples after condition (H) of `book-problems/ES4/ES4-op1-op1.tex`. The probability densities of
finite entropy, the discrete distributions of finite weighted entropy, and those that also have a
finite mean of a quantity `N ≥ 0` are closed under selection. For the weighted entropy, separate
ensembles need not be orthogonal, and then the Pinsker-type inequality fails.

The space with finite resolution and a budget (Example 1) is not closed under selection, and it has no
other representation by probability densities that is.

## Main definitions

* `EnsembleSpace.ContinuousClassical.selectionRep`, `EnsembleSpace.DiscreteClassical.selectionRep`,
  `EnsembleSpace.DiscreteClassical.FiniteMean.selectionRep`.

## Main results

* `EnsembleSpace.DiscreteClassical.not_forall_le_mixingEntropy`: if there are two outcomes and one
  has a weight below one, `MS ≥ ψ(D)` fails for the weighted entropy;
* `EnsembleSpace.Budget.isEmpty_selectionRep`.
-/

@[expose] public noncomputable section

open Convexity MeasureTheory Real Set TopologicalSpace unitInterval
open scoped NNReal

namespace EnsembleSpace

/-- The probability densities of finite entropy are closed under selection. -/
def ContinuousClassical.selectionRep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    SelectionRep (Density μ) μ where
  density a := a
  integrable := Density.integrable
  nonneg := Density.nonneg
  integral_eq_one := Density.integral_eq_one
  density_mix := mix_ae
  ext := Density.ext
  exists_of_le a f C hf h₀ h₁ hfa := by
    refine ⟨.ofFun f hf h₀ h₁ ?_, Density.ofFun_ae hf h₀ h₁ _⟩
    -- `f / (|C| + 1)` is at most the density `a`
    have hC : 0 < |C| + 1 := by positivity
    have h := integrable_negMulLog_of_le a (hf.const_mul (|C| + 1)⁻¹)
      (by filter_upwards [h₀] with x hx using mul_nonneg (inv_nonneg.2 hC.le) hx) (by
        filter_upwards [hfa, a.nonneg] with x hx ha
        rw [inv_mul_le_iff₀ hC]
        exact hx.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) ha))
    refine (integrable_negMulLog_const_mul (|C| + 1) (hf.const_mul _) h).congr
      (.of_forall fun x ↦ ?_)
    simp only [mul_inv_cancel_left₀ hC.ne']

namespace DiscreteClassical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {w : α → Ioc (0 : ℝ) 1}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A function `0 ≤ f ≤ C a` has finite weighted entropy if the distribution `a` has. -/
lemma summable_negMulLog_of_le (a : Distribution w) {f : α → ℝ} {C : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (hf : Summable f) (hfa : ∀ i, f i ≤ C * a i) : Summable fun i ↦ (w i : ℝ) * negMulLog (f i) := by
  have hC : 0 < |C| + 1 := by positivity
  have h : Summable fun i ↦ (w i : ℝ) * negMulLog ((|C| + 1)⁻¹ * f i) := by
    refine .of_norm_bounded ((summable_weight_mul (w := w) a.nonneg a.hasSum.summable).add
      a.summable) fun i ↦ ?_
    have h₂ : 0 ≤ (|C| + 1)⁻¹ * f i := mul_nonneg (inv_nonneg.2 hC.le) (h₀ i)
    have h₃ : (|C| + 1)⁻¹ * f i ≤ a i := by
      rw [inv_mul_le_iff₀ hC]
      exact (hfa i).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (a.nonneg i))
    have h₄ := abs_negMulLog_le_add_abs h₂ h₃
    rw [abs_of_nonneg (negMulLog_nonneg (a.nonneg i) (a.le_one i))] at h₄
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (weight_pos i), ← mul_add]
    exact mul_le_mul_of_nonneg_left h₄ (weight_pos i).le
  refine (summable_negMulLog_mul (|C| + 1) (fun i ↦ mul_nonneg (inv_nonneg.2 hC.le) (h₀ i))
    (hf.mul_left _) h).congr fun i ↦ ?_
  rw [mul_inv_cancel_left₀ hC.ne']

/-- The discrete distributions of finite weighted entropy are closed under selection. -/
def selectionRep [Countable α] (w : α → Ioc (0 : ℝ) 1) :
    SelectionRep (Distribution w) (Measure.count : Measure α) where
  density a := a
  integrable a := integrable_count_iff.2 (summable_abs_iff.2 a.hasSum.summable)
  nonneg a := .of_forall a.nonneg
  integral_eq_one a := by
    rw [integral_countable (integrable_count_iff.2 (summable_abs_iff.2 a.hasSum.summable))]
    simpa using a.hasSum.tsum_eq
  density_mix p a b := .of_forall (mix_apply p a b)
  ext h := Distribution.ext (Measure.ae_count_iff.1 h)
  exists_of_le a f C hf h₀ h₁ hfa := by
    have hf' : Summable f := (integrable_count_iff.1 hf).of_norm
    rw [integral_countable hf] at h₁
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h₁
    have h₀' : ∀ i, 0 ≤ f i := Measure.ae_count_iff.1 h₀
    have hS := summable_negMulLog_of_le a h₀' hf' (Measure.ae_count_iff.1 hfa)
    exact ⟨.ofFun f h₀' (h₁ ▸ hf'.hasSum) hS, .of_eq rfl⟩

/-- The discrete distributions of finite weighted entropy and finite mean of `N ≥ 0` are closed under
selection. -/
def FiniteMean.selectionRep [Countable α] (w : α → Ioc (0 : ℝ) 1) (N : α → ℝ≥0) :
    SelectionRep (FiniteMean w N) (Measure.count : Measure α) where
  density a := dist a
  integrable a := (DiscreteClassical.selectionRep w).integrable (dist a)
  nonneg a := (DiscreteClassical.selectionRep w).nonneg (dist a)
  integral_eq_one a := (DiscreteClassical.selectionRep w).integral_eq_one (dist a)
  density_mix p a b := by
    rw [dist_mix]
    exact (DiscreteClassical.selectionRep w).density_mix p (dist a) (dist b)
  ext h := dist_injective ((DiscreteClassical.selectionRep w).ext h)
  exists_of_le a f C hf h₀ h₁ hfa := by
    obtain ⟨c, hc⟩ := (DiscreteClassical.selectionRep w).exists_of_le (dist a) f C hf h₀ h₁ hfa
    refine ⟨mk c (.of_nonneg_of_le (fun i ↦ mul_nonneg (N i).2 (c.nonneg i)) (fun i ↦ ?_)
      (a.summable.mul_left C)), hc⟩
    have h₂ : c i = f i := Measure.ae_count_iff.1 hc i
    have h₃ : f i ≤ C * dist a i := Measure.ae_count_iff.1 hfa i
    calc (N i : ℝ) * c i ≤ N i * (C * dist a i) := mul_le_mul_of_nonneg_left (h₂ ▸ h₃) (N i).2
      _ = C * (N i * dist a i) := by ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- For the weighted entropy the Pinsker-type inequality of the standard cases fails, if there are two
outcomes and one has a weight below one. The space is closed under selection, but the two outcomes are
separate and not orthogonal. -/
theorem not_forall_le_mixingEntropy [Countable α] [Nonempty α] {i k : α} (hik : i ≠ k)
    (hw : (w i : ℝ) ≠ 1) : ¬ ∀ a b : Distribution w,
      log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  classical
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  intro h
  have hs : Separate (pointMass (w := w) i) (pointMass k) := separate_iff.2 fun l ↦ by
    simp only [pointMass_apply]
    by_cases hl : l = i
    · exact .inr (by rw [ite_eq_right (hl ▸ hik)])
    · exact .inl (by rw [ite_eq_right hl])
  have h' := (selectionRep w).tfae.out 2 1
  have := (orthogonal_iff.1 (h'.1 h _ _ hs) i).2
  exact hw (this (.inl (by simp [pointMass_apply])))

end DiscreteClassical

/-- **Example 1 is not closed under selection**, and no other representation of the space by
probability densities is, for any measure. -/
theorem Budget.isEmpty_selectionRep {α : Type*} [TopologicalSpace α] [Countable α] [T1Space α]
    [∀ i : α, (nhdsWithin i {i}ᶜ).NeBot] {N : α → ℝ≥0} [Nonempty (Budget N)]
    (hN : Dense {i | N i = 0}) (hB : IsTopologicalBasis {s : Set α | IsClopen s})
    (hN' : ¬ BddAbove (range N)) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsEmpty (SelectionRep (Budget N) μ) :=
  (Budget.isReducible hN hB).isEmpty_selectionRep (Budget.not_continuous_mixingDistance hN hN') μ

end EnsembleSpace
