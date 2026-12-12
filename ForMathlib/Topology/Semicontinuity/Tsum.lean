/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuity of sums of non-negative series

A pointwise convergent series of non-negative continuous real functions is lower semicontinuous,
but in general not continuous. It is continuous as soon as adding a second such series gives a
continuous function: the first series is then also the difference of a continuous and a lower
semicontinuous function. This replaces a dominated convergence argument when no uniform summable
bound is at hand. Scheffé's lemma for series is a special case, since
`∑ᵢ (aᵢ - bᵢ)⁺ + ∑ᵢ min aᵢ bᵢ = ∑ᵢ aᵢ`.

## Main statements

* `lowerSemicontinuous_tsum_of_nonneg`: lower semicontinuity of `x ↦ ∑' i, f i x` for lower
  semicontinuous `f i ≥ 0`.
* `continuous_tsum_of_continuous_add`: if `f i, g i ≥ 0` are lower semicontinuous and
  `x ↦ ∑' i, f i x + ∑' i, g i x` is continuous, then so is `x ↦ ∑' i, f i x`.
-/

public section

variable {ι X : Type*} [TopologicalSpace X] {f g : ι → X → ℝ}

/-- A pointwise convergent series of non-negative lower semicontinuous functions is lower
semicontinuous. -/
theorem lowerSemicontinuous_tsum_of_nonneg (hf : ∀ i, LowerSemicontinuous (f i))
    (hf₀ : ∀ i x, 0 ≤ f i x) (hfs : ∀ x, Summable fun i ↦ f i x) :
    LowerSemicontinuous fun x ↦ ∑' i, f i x := by
  intro x y hy
  obtain ⟨s, hs⟩ := ((hfs x).hasSum.eventually (lt_mem_nhds hy)).exists
  filter_upwards [lowerSemicontinuous_sum (fun i (_ : i ∈ s) ↦ hf i) x y hs] with z hz
  exact hz.trans_le ((hfs z).sum_le_tsum s fun i _ ↦ hf₀ i z)

/-- If two pointwise convergent series of non-negative lower semicontinuous functions have a
continuous total, then each of them is continuous. -/
theorem continuous_tsum_of_continuous_add (hf : ∀ i, LowerSemicontinuous (f i))
    (hf₀ : ∀ i x, 0 ≤ f i x) (hfs : ∀ x, Summable fun i ↦ f i x)
    (hg : ∀ i, LowerSemicontinuous (g i)) (hg₀ : ∀ i x, 0 ≤ g i x)
    (hgs : ∀ x, Summable fun i ↦ g i x)
    (h : Continuous fun x ↦ ∑' i, f i x + ∑' i, g i x) : Continuous fun x ↦ ∑' i, f i x := by
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨lowerSemicontinuous_tsum_of_nonneg hf hf₀ hfs, fun x y hy ↦ ?_⟩
  -- near `x`, the total is below `F x + G x + ε` and `G` is above `G x - ε`
  set ε := (y - ∑' i, f i x) / 2 with hε
  have hε₀ : 0 < ε := half_pos (sub_pos.2 hy)
  filter_upwards [(h.tendsto x).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε₀)),
    lowerSemicontinuous_tsum_of_nonneg hg hg₀ hgs x _ (sub_lt_self _ hε₀)] with z h₁ h₂
  simp only [hε] at h₁ h₂ ⊢
  linarith
