/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EnsembleSpace.StateCapacity

/-!
# The count of states is the exponential of the entropy

The book asks which function `f` of the entropy can count the states over which an ensemble is
spread. Mixing two ensembles can at most add their counts, and for orthogonal ensembles some mixture
reaches the sum. Up to a factor, only the exponential has these properties
(`pm-es-uniquenessExponentialEntropy`).

The book requires the properties in every ensemble space. One space is enough: the probability
densities on the real line. For `x, y > 0` the uniform distributions on `(0, x]` and `(x, x + y]`
are orthogonal and have the entropies `log x` and `log y`. The optimal mixture of two such
ensembles has the entropy `log (x + y)`. So `h(x) = f(log x)` satisfies `h(x + y) = h(x) + h(y)`.
Because `h` is increasing, it is linear. It is not needed that `f` is continuous.

## Main definitions

* `EnsembleSpace.CountsStates X f`: in the ensemble space `X` the function `f` of the entropy is
  subadditive under mixing, and additive for some mixture of orthogonal ensembles.

## Main results

* `EnsembleSpace.countsStates_exp`: the multiples of the exponential have this property in every
  ensemble space;
* `EnsembleSpace.ContinuousClassical.eq_const_mul_exp_of_countsStates`: they are the only ones,
  already for the densities on the real line.
-/

@[expose] public section

open Convexity MeasureTheory Real Set unitInterval

namespace EnsembleSpace

variable (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- The function `f` of the entropy counts states in the ensemble space `X`: mixing at most adds the
counts, and the sum is reached for a mixture of two orthogonal ensembles. -/
structure CountsStates (f : ℝ → ℝ) : Prop where
  mix_le (p : I) (a b : X) : f (entropy (mix p a b)) ≤ f (entropy a) + f (entropy b)
  exists_mix_eq {a b : X} (h : Orthogonal a b) : ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
    f (entropy (mix p a b)) = f (entropy a) + f (entropy b)

/-- The multiples of the exponential count states, in every ensemble space. -/
theorem countsStates_exp {c : ℝ} (hc : 0 ≤ c) : CountsStates X fun s ↦ c * exp s where
  mix_le p a b := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_entropy_mix_le p a b) hc
  exists_mix_eq {a b} h := ⟨optimalWeight a b, optimalWeight_pos a b, optimalWeight_lt_one a b, by
    rw [← mul_add, exp_entropy_mix_eq_iff.2 ⟨h, rfl⟩]⟩

variable {X}

/-- For orthogonal ensembles `f` is additive at the largest entropy of their mixtures. -/
lemma CountsStates.apply_log {f : ℝ → ℝ} (h : CountsStates X f) (hf : Monotone f) {a b : X}
    (hab : Orthogonal a b) :
    f (log (exp (entropy a) + exp (entropy b))) = f (entropy a) + f (entropy b) := by
  refine le_antisymm ?_ ?_
  · rw [← hab.entropy_mix_optimalWeight]
    exact h.mix_le _ a b
  · obtain ⟨p, -, -, hp⟩ := h.exists_mix_eq hab
    exact hp.symm.trans_le (hf (entropy_mix_le_log p a b))

/-- **Cauchy's functional equation** for an increasing function of the positive numbers. -/
private lemma eq_mul_of_map_add {h : ℝ → ℝ} (h₀ : ∀ x, 0 < x → 0 ≤ h x)
    (hm : ∀ x y, 0 < x → x ≤ y → h x ≤ h y)
    (ha : ∀ x y, 0 < x → 0 < y → h (x + y) = h x + h y) {x : ℝ} (hx : 0 < x) :
    h x = x * h 1 := by
  have hn {y : ℝ} (hy : 0 < y) (n : ℕ) : h ((n + 1) * y) = (n + 1) * h y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) + 1 : ℝ) * y = (n + 1) * y + y by push_cast; ring,
        ha _ _ (by positivity) hy, ih]
      push_cast
      ring
  -- `|(n + 1) h(x) - (n + 1) x h(1)| ≤ h(1)` for all `n`
  have key (n : ℕ) : (n + 1) * |h x - x * h 1| ≤ h 1 := by
    have hpos : 0 < (n + 1) * x := by positivity
    have h₁ := Nat.floor_le hpos.le
    have h₂ := Nat.lt_floor_add_one ((n + 1) * x)
    set m := ⌊(n + 1) * x⌋₊
    have h₃ : h ((n + 1) * x) ≤ (m + 1) * h 1 := by
      have := hn one_pos m
      rw [mul_one] at this
      exact this ▸ hm _ _ hpos h₂.le
    have h₄ : m * h 1 ≤ h ((n + 1) * x) := by
      rcases m.eq_zero_or_pos with hm₀ | hm₀
      · rw [hm₀]
        simpa using h₀ _ hpos
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
        have := hn one_pos k
        rw [mul_one] at this
        rw [hk, Nat.succ_eq_add_one, Nat.cast_add_one, ← this]
        refine hm _ _ (by positivity) ?_
        rwa [hk, Nat.succ_eq_add_one, Nat.cast_add_one] at h₁
    rw [hn hx] at h₃ h₄
    have h₅ := h₀ 1 one_pos
    rw [← abs_of_pos (by positivity : (0 : ℝ) < n + 1), ← abs_mul, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hd : 0 < |h x - x * h 1| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn'⟩ := exists_nat_gt (h 1 / |h x - x * h 1|)
  rw [div_lt_iff₀ hd] at hn'
  nlinarith [key n]

namespace ContinuousClassical

/-- The uniform distributions on `(0, x]` and `(x, x + y]`: two orthogonal densities with the
entropies `log x` and `log y`. -/
lemma exists_orthogonal_diffEntropy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ a b : Density (volume : Measure ℝ), Orthogonal a b ∧ entropy a = log x ∧
      entropy b = log y := by
  have h₁ : volume (Ioc 0 x) ≠ 0 := by simpa using hx
  have h₂ : volume (Ioc x (x + y)) ≠ 0 := by simpa using hy
  refine ⟨uniform (Ioc 0 x) measurableSet_Ioc h₁ measure_Ioc_lt_top.ne,
    uniform (Ioc x (x + y)) measurableSet_Ioc h₂ measure_Ioc_lt_top.ne, orthogonal_iff.2 ?_, ?_, ?_⟩
  · filter_upwards [uniform_ae measurableSet_Ioc h₁ measure_Ioc_lt_top.ne,
      uniform_ae measurableSet_Ioc h₂ measure_Ioc_lt_top.ne] with t ht₁ ht₂
    rw [ht₁, ht₂]
    rcases le_or_gt t x with h | h
    · exact .inr (indicator_of_notMem (fun h' : t ∈ Ioc x (x + y) ↦ h'.1.not_ge h) _)
    · exact .inl (indicator_of_notMem (fun h' : t ∈ Ioc 0 x ↦ h'.2.not_gt h) _)
  · rw [entropy_eq_diffEntropy, diffEntropy_uniform, Real.volume_real_Ioc_of_le hx.le, sub_zero]
  · rw [entropy_eq_diffEntropy, diffEntropy_uniform, Real.volume_real_Ioc_of_le (by linarith),
      add_sub_cancel_left]

/-- **Uniqueness of the exponential entropy**: an increasing positive function of the entropy that
counts states for the probability densities on the real line is a multiple of the exponential. -/
theorem eq_const_mul_exp_of_countsStates {f : ℝ → ℝ} (h₀ : ∀ s, 0 < f s) (hf : Monotone f)
    (h : CountsStates (Density (volume : Measure ℝ)) f) : ∃ c > 0, ∀ s, f s = c * exp s := by
  refine ⟨f 0, h₀ 0, fun s ↦ ?_⟩
  have := eq_mul_of_map_add (h := fun x ↦ f (log x)) (fun _ _ ↦ (h₀ _).le)
    (fun x y hx hxy ↦ hf (log_le_log hx hxy)) (fun x y hx hy ↦ ?_) (exp_pos s)
  · simpa [mul_comm] using this
  · obtain ⟨a, b, hab, ha, hb⟩ := exists_orthogonal_diffEntropy hx hy
    have := h.apply_log hf hab
    rwa [ha, hb, exp_log hx, exp_log hy] at this

end ContinuousClassical

end EnsembleSpace
