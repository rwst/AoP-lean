/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixtureComplete
public import EnsembleSpace.StatisticalProperty
import EnsembleSpace.BaseNorm
import EnsembleSpace.HalvingMixture
import EnsembleSpace.MixtureEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounded statistical quantities

Tools for the section *Statistical quantities* of the chapter *Ensemble spaces* of *Assumptions of
Physics*, where the bounded statistical quantities of the classical and quantum spaces are
identified with the expectations of bounded random variables and observables.

* **Extension.** Let `T` be an affine map of an ensemble space into a normed space `B`, with
  `D(a, b) ≤ K ‖T a - T b‖` for the mixing distance `D`. Then every bounded affine `F` is
  `F(a) = φ(T a) + c` with a continuous linear functional `φ` on `B` and a constant `c`. The proof
  defines `φ` on the differences `T a - T b` and uses the Hahn-Banach theorem. It does not need that
  the image of `T` contains all probability densities, or all density operators. This matters
  because an ensemble space contains only those of finite entropy.
* **Boundedness.** In a mixture complete space, every statistical quantity is bounded on the
  ensembles whose entropies lie in a bounded interval. Otherwise there are ensembles `eᵢ` in this
  set with `|F(eᵢ)| ≥ 2ⁱ⁺¹`, and the terms of the convergent series
  `Σᵢ 2⁻ⁱ⁻¹ F(eᵢ) = F(Σᵢ 2⁻ⁱ⁻¹ eᵢ)` do not tend to zero.

## Main results

* `EnsembleSpace.exists_strongDual_add_const`;
* `EnsembleSpace.Weights.HasMixture.tendsto_sum`: `F(Σᵢ pᵢ eᵢ) = Σᵢ pᵢ F(eᵢ)`;
* `EnsembleSpace.MixtureComplete.exists_abs_le_of_abs_entropy_le`.
-/

@[expose] public section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### Extension -/

open Differences in
/-- **Extension of bounded affine functions.** If `T` is an affine map into a normed space with
`D(a, b) ≤ K ‖T a - T b‖`, every bounded affine `F` is a continuous linear functional of `T a`, up
to a constant. -/
theorem exists_strongDual_add_const {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {T : X → B}
    (hT : ∀ (p : I) (a b : X), T (mix p a b) = (p : ℝ) • T a + (σ p : ℝ) • T b) {K : ℝ}
    (hK : ∀ a b, mixingDistance a b ≤ K * ‖T a - T b‖) {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ a, lo ≤ F a) (hhi : ∀ a, F a ≤ hi) :
    ∃ (φ : StrongDual ℝ B) (c : ℝ), ∀ a, F a = φ (T a) + c := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hr : 0 ≤ hi - lo := by linarith [hlo x₀, hhi x₀]
  set S : Differences X →ₗ[ℝ] B := (extendLinear T hT).comp val with hS
  set G : Differences X →ₗ[ℝ] ℝ := (extendLinear F hF).comp val with hG
  have hSd (a b : X) : S (diff a b) = T a - T b := by simp [hS]
  have hGd (a b : X) : G (diff a b) = F a - F b := by simp [hG]
  have hGS (v : Differences X) : |G v| ≤ (hi - lo) * K * ‖S v‖ := by
    obtain ⟨r, hr₀, b, c, rfl⟩ := exists_eq_smul_diff v
    rw [map_smul, map_smul, hSd, hGd, smul_eq_mul, abs_mul, abs_of_nonneg hr₀, norm_smul,
      Real.norm_of_nonneg hr₀]
    calc r * |F b - F c| ≤ r * ((hi - lo) * (K * ‖T b - T c‖)) :=
          mul_le_mul_of_nonneg_left ((abs_sub_le_mul_mixingDistance hF hlo hhi b c).trans
            (mul_le_mul_of_nonneg_left (hK b c) hr)) hr₀
      _ = _ := by ring
  have hinj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    obtain ⟨r, hr₀, b, c, rfl⟩ := exists_eq_smul_diff v
    rw [map_smul, hSd, smul_eq_zero] at hv
    rcases hv with rfl | hv
    · simp
    · have : mixingDistance b c = 0 :=
        le_antisymm (by simpa [hv] using hK b c) (mixingDistance_nonneg b c)
      rw [eq_of_mixingDistance_eq_zero this, diff_self, smul_zero]
  -- the functional on the image of the differences
  set e := LinearEquiv.ofInjective S hinj
  obtain ⟨φ, hφ, -⟩ := exists_extension_norm_eq S.range
    ((G.comp e.symm.toLinearMap).mkContinuous ((hi - lo) * K) fun y ↦ by
      obtain ⟨v, rfl⟩ := e.surjective y
      simpa [e] using hGS v)
  refine ⟨φ, F x₀ - φ (T x₀), fun a ↦ ?_⟩
  have h : φ (S (diff a x₀)) = G (diff a x₀) := by
    have := hφ (e (diff a x₀))
    simpa [e] using this
  rw [hSd, hGd, map_sub] at h
  linarith

/-! ### Infinite mixtures -/

omit [EnsembleSpace X] in
/-- **A statistical quantity of an infinite mixture is the sum** `Σᵢ pᵢ F(eᵢ)`, as the limit of the
partial sums. -/
theorem Weights.HasMixture.tendsto_sum {p : Weights} {e : ℕ → X} {m : X} (h : p.HasMixture e m)
    {F : X → ℝ} (hF : IsStatisticalQuantity F) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), p i * F (e i)) atTop (𝓝 (F m)) := by
  have h₁ := p.tendsto_P.mul ((hF.continuous.tendsto m).comp h)
  rw [one_mul] at h₁
  refine h₁.congr fun n ↦ ?_
  have := map_finMix hF.map_mix e (Finset.nonempty_range_add_one (n := n)) (p := p)
    fun i _ ↦ p.pos i
  change p.P n * F (p.partialMix e n) = _
  rw [show F (p.partialMix e n) = (p.P n)⁻¹ * ∑ i ∈ Finset.range (n + 1), p i * F (e i) from this,
    mul_inv_cancel_left₀ (p.P_pos n).ne']

omit [EnsembleSpace X] in
/-- The terms `pᵢ F(eᵢ)` of a convergent mixture tend to zero. -/
lemma Weights.HasMixture.tendsto_mul {p : Weights} {e : ℕ → X} {m : X} (h : p.HasMixture e m)
    {F : X → ℝ} (hF : IsStatisticalQuantity F) :
    Tendsto (fun n ↦ p (n + 1) * F (e (n + 1))) atTop (𝓝 0) := by
  have h₁ := h.tendsto_sum hF
  have := (h₁.comp (tendsto_add_atTop_nat 1)).sub h₁
  rw [sub_self] at this
  refine this.congr fun n ↦ ?_
  simp [Finset.sum_range_succ _ (n + 1)]

omit [EnsembleSpace X] in
/-- If the values of `F` at the parts `eᵢ` lie in `[lo, hi]`, so does the value at the infinite
mixture. -/
lemma Weights.HasMixture.mem_Icc {p : Weights} {e : ℕ → X} {m : X} (h : p.HasMixture e m)
    {F : X → ℝ} (hF : IsStatisticalQuantity F) {lo hi : ℝ} (he : ∀ i, F (e i) ∈ Icc lo hi) :
    F m ∈ Icc lo hi := by
  have h₁ := h.tendsto_sum hF
  refine ⟨le_of_tendsto_of_tendsto' ?_ h₁ fun n ↦ Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (he i).1 (p.nonneg i),
    le_of_tendsto_of_tendsto' h₁ ?_ fun n ↦ Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (he i).2 (p.nonneg i)⟩
  · simpa [Finset.sum_mul, Weights.P] using p.tendsto_P.mul_const lo
  · simpa [Finset.sum_mul, Weights.P] using p.tendsto_P.mul_const hi

/-! ### Boundedness -/

/-- **In a mixture complete space, a statistical quantity is bounded on the ensembles whose
entropies lie in a bounded interval.** -/
theorem MixtureComplete.exists_abs_le_of_abs_entropy_le (hX : MixtureComplete X) {F : X → ℝ}
    (hF : IsStatisticalQuantity F) (C : ℝ) : ∃ M, ∀ a, |entropy a| ≤ C → |F a| ≤ M := by
  by_contra! H
  choose e he hFe using fun n : ℕ ↦ H (2 ^ (n + 1))
  have hw (n i : ℕ) : 0 ≤ Weights.halving i / ∑ j ∈ Finset.range (n + 1), Weights.halving j :=
    div_nonneg (Weights.halving.nonneg i) (Finset.sum_nonneg fun j _ ↦ Weights.halving.nonneg j)
  have h1 (n : ℕ) : ∑ i ∈ Finset.range (n + 1),
      Weights.halving i / ∑ j ∈ Finset.range (n + 1), Weights.halving j = 1 := by
    rw [← Finset.sum_div, div_self (Weights.halving.sum_pos Finset.nonempty_range_add_one).ne']
  obtain ⟨m, hm⟩ := hX Weights.halving e
    ⟨2 * Real.log 2 + C, by
      rintro _ ⟨n, rfl⟩
      refine (entropy_finMix_le Weights.halving e (s := Finset.range (n + 1))
        Finset.nonempty_range_add_one fun i _ ↦ Weights.halving.pos i).trans ?_
      refine add_le_add (Weights.sum_negMulLog_div_P_halving_le n) ?_
      calc _ ≤ ∑ i ∈ Finset.range (n + 1),
            Weights.halving i / (∑ j ∈ Finset.range (n + 1), Weights.halving j) * C :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_le.1 (he i)).2 (hw n i)
        _ = C := by rw [← Finset.sum_mul, h1, one_mul]⟩
    ⟨-C, by
      rintro _ ⟨n, rfl⟩
      refine le_trans ?_ (sum_mul_entropy_le_entropy_finMix Weights.halving e
        (s := Finset.range (n + 1)) Finset.nonempty_range_add_one fun i _ ↦ Weights.halving.pos i)
      calc -C = ∑ i ∈ Finset.range (n + 1),
            Weights.halving i / (∑ j ∈ Finset.range (n + 1), Weights.halving j) * -C := by
            rw [← Finset.sum_mul, h1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_le.1 (he i)).1 (hw n i)⟩
  have h₀ := (hm.tendsto_mul hF).abs
  rw [abs_zero] at h₀
  obtain ⟨n, hn⟩ := (h₀.eventually (gt_mem_nhds one_pos)).exists
  rw [abs_mul, abs_of_pos (Weights.halving.pos _), Weights.halving_apply] at hn
  have := mul_lt_mul_of_pos_left (hFe (n + 1)) (show (0 : ℝ) < (1 / 2) ^ (n + 1 + 1) by positivity)
  rw [← mul_pow] at this
  norm_num at this hn
  linarith

end EnsembleSpace
