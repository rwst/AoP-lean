/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.FiniteMean
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import ForMathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# A bounded energy does not make the continuous entropy continuous

The paragraph "At bounded energy the two topologies agree" after Theorem 18 of the note on ensemble
space completeness (`book-problems/ES4/ES4.tex`): in the discrete classical and in the quantum
spaces a bound on the mean energy makes the entropy continuous for the mixing distance, if the
partition function is finite at every temperature. In the continuous classical space it does not.

The entropy of a density is not bounded below. Let the measure `μ` have no atoms, and let `N ≥ 0` be
any quantity, such as the energy. There is a set of finite non-zero volume `V` on which `N` is
bounded. Replace a density `ρ` with the probability `1/n` by the uniform distribution on a part of
this set of volume `2⁻ⁿ V`. The mixing distance from `ρ` is at most `1/n`, and the mean of `N`
converges to the one of `ρ`. But the entropy of the uniform distribution is `log V - n` bits, so the
entropy of the mixture tends to `S(ρ)` minus one bit. The partition function plays no role.

In Lean `n` starts at `0`, so `n` stands for `n + 1` here.

## Main results

* `EnsembleSpace.ContinuousClassical.FiniteMean.exists_tendsto_diffEntropy_sub_log_two`.
-/

public section

open Convexity Filter MeasureTheory Real Set Topology unitInterval
open scoped ENNReal NNReal

namespace EnsembleSpace.ContinuousClassical.FiniteMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] [NeZero μ] [NoAtoms μ]
  {N : Ω → ℝ≥0} [hN : Fact (Measurable N)]

/-- Every density `a` of finite mean of `N` is a limit for `D` of densities whose means tend to the
mean of `a`, but whose entropies tend to `S(a) - log 2`, one bit less than the entropy of `a`. -/
theorem exists_tendsto_diffEntropy_sub_log_two (a : FiniteMean μ N) :
    ∃ u : ℕ → FiniteMean μ N,
      Tendsto (fun n ↦ mixingDistance (dens (u n)) (dens a)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ mean (u n)) atTop (𝓝 (mean a)) ∧
      Tendsto (fun n ↦ diffEntropy (dens (u n))) atTop (𝓝 (diffEntropy (dens a) - log 2)) := by
  obtain ⟨s, C, hs, h₀, hT, hC⟩ := exists_bounded_set μ N
  -- a part `t n` of `s` of the volume `2⁻⁽ⁿ⁺¹⁾ μ(s)`
  have hv (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * μ s ≤ μ s :=
    mul_le_of_le_one_left' (pow_le_one' (by simp) _)
  choose t hts ht htv using fun n ↦ NoAtoms.exists_measurable_subset_measure_eq hs hT (hv n)
  have ht₀ (n : ℕ) : μ (t n) ≠ 0 := by
    rw [htv]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) h₀
  have htT (n : ℕ) : μ (t n) ≠ ∞ := ((htv n).trans_le (hv n)).trans_lt hT.lt_top |>.ne
  set q : ℕ → I := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hqc (n : ℕ) : (q n : ℝ) = ((n : ℝ) + 1)⁻¹ := rfl
  have hq : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 0) := by
    simpa [hqc, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hq' : Tendsto (fun n ↦ (σ (q n) : ℝ)) atTop (𝓝 1) := by
    simpa only [coe_symm_eq, sub_zero] using hq.const_sub 1
  set b : ℕ → FiniteMean μ N := fun n ↦ uniform (ht n) (ht₀ n) (htT n) fun x hx ↦ hC x (hts n hx)
  refine ⟨fun n ↦ mix (σ (q n)) a (b n), ?_, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun n ↦ ?_) hq
    rw [dens_mix, mixingDistance_comm]
    simpa using mixingDistance_mix_self_le (σ (q n)) (dens a) (dens (b n))
  · simp only [mean_mix, symm_symm]
    have h : Tendsto (fun n ↦ (q n : ℝ) * mean (b n)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ mul_nonneg (q n).2.1 (mean_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_left (mean_uniform_le _ _ _ _) (q n).2.1)
        (by simpa using hq.mul_const (C : ℝ))
    simpa using (hq'.mul_const (mean a)).add h
  · -- `qₙ S(bₙ) = qₙ log μ(s) - log 2`
    have hb (n : ℕ) : (q n : ℝ) * diffEntropy (dens (b n)) = q n * log (μ.real s) - log 2 := by
      have hV : μ.real s ≠ 0 := (measureReal_ne_zero_iff hT).2 h₀
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [dens_uniform, diffEntropy_uniform, measureReal_def, htv, ENNReal.toReal_mul,
        ← measureReal_def, log_mul (by simp) hV]
      simp [hqc]
      field_simp
      ring
    have h₁ : Tendsto (fun n ↦ (σ (q n) : ℝ) * diffEntropy (dens a) +
        (q n * log (μ.real s) - log 2)) atTop (𝓝 (diffEntropy (dens a) - log 2)) := by
      simpa [sub_eq_add_neg] using
        (hq'.mul_const (diffEntropy (dens a))).add
          ((hq.mul_const (log (μ.real s))).sub_const (log 2))
    have h₂ : Tendsto (fun n ↦ binEntropy (σ (q n)) + ((σ (q n) : ℝ) * diffEntropy (dens a) +
        (q n * log (μ.real s) - log 2))) atTop (𝓝 (diffEntropy (dens a) - log 2)) := by
      simpa using ((binEntropy_continuous.tendsto 1).comp hq').add h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun n ↦ ?_) fun n ↦ ?_
    · have := diffEntropy_mix_ge (σ (q n)) (dens a) (dens (b n))
      rwa [symm_symm, hb, ← dens_mix] at this
    · have := diffEntropy_mix_le (σ (q n)) (dens a) (dens (b n))
      rwa [symm_symm, hb, ← dens_mix, add_assoc] at this

end EnsembleSpace.ContinuousClassical.FiniteMean
