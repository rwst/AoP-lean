/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.StatisticalProperty
import EnsembleSpace.BoundedQuantity
import EnsembleSpace.DiscreteClassical.Capacity
import EnsembleSpace.DiscreteClassical.MixingDistance
import EnsembleSpace.DiscreteClassical.MixtureComplete
import EnsembleSpace.MixingDistanceContinuity

/-!
# Statistical quantities of the discrete classical spaces are expectations

From the section *Statistical quantities* of the chapter *Ensemble spaces* of *Assumptions of
Physics*, discrete classical case. A random variable is a function `f : α → ℝ` on the outcomes. Its
expectation in the distribution `a` is `∑ᵢ f(i) a(i)`. The statistical quantities with values in
`[lo, hi]` are exactly the expectations of the random variables with values in `[lo, hi]`, and the
random variable is unique: `f(i)` is the value of the quantity at the point mass `δᵢ`.

**Every statistical quantity is bounded** here, so the statistical quantities are exactly the
expectations of the bounded random variables. The book assumes the bound.

**Proof.** Let `F` be affine with `|F| ≤ M`. A distribution `a` is the mixture of `δᵢ` with the
weight `a(i)` and of `a` conditioned on the other outcomes. By induction on a finite set `s` of
outcomes, `|F(a) - ∑_{i ∈ s} F(δᵢ) a(i)| ≤ M (1 - a(s))`, and the bound tends to zero. The
continuity of `F` is not used. For a continuous `F` that is not known to be bounded, the values at
the point masses are bounded because the space is mixture complete and the point masses have entropy
zero. Every distribution is a finite or infinite mixture of point masses, so the same bound holds
for all.

## Main definitions

* `EnsembleSpace.DiscreteClassical.expectation f a`.

## Main results

* `EnsembleSpace.DiscreteClassical.isStatisticalQuantity_expectation`;
* `EnsembleSpace.DiscreteClassical.eq_expectation_of_affine`;
* `EnsembleSpace.DiscreteClassical.isStatisticalQuantity_and_mem_Icc_iff`: the statement of the
  book;
* `EnsembleSpace.DiscreteClassical.exists_abs_le_of_isStatisticalQuantity`,
  `EnsembleSpace.DiscreteClassical.isStatisticalQuantity_iff`: no bound is needed;
* `EnsembleSpace.DiscreteClassical.exists_isStatisticalQuantity_ne`: bounded statistical quantities
  separate ensembles.
-/

@[expose] public noncomputable section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1}

/-- The expectation `∑ᵢ f(i) a(i)` of the random variable `f` in the distribution `a`. -/
def expectation (f : α → ℝ) (a : Distribution w) : ℝ := ∑' i, f i * a i

/-- A bounded random variable has an expectation in every distribution. -/
lemma hasSum_expectation {f : α → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (a : Distribution w) :
    HasSum (fun i ↦ f i * a i) (expectation f a) :=
  (Summable.of_norm_bounded (a.hasSum.summable.mul_left M) fun i ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (a.nonneg i)]
    exact mul_le_mul_of_nonneg_right (hf i) (a.nonneg i)).hasSum

lemma abs_le_of_mem_Icc {x lo hi : ℝ} (h : x ∈ Icc lo hi) : |x| ≤ max |lo| |hi| :=
  abs_le_max_abs_abs h.1 h.2

/-- The expectation lies between the bounds of the random variable. -/
lemma expectation_mem_Icc {f : α → ℝ} {lo hi : ℝ} (hf : ∀ i, f i ∈ Icc lo hi)
    (a : Distribution w) : expectation f a ∈ Icc lo hi := by
  have h := hasSum_expectation (fun i ↦ abs_le_of_mem_Icc (hf i)) a
  have h₁ (c : ℝ) : HasSum (fun i ↦ c * a i) c := by simpa using a.hasSum.mul_left c
  exact ⟨hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (hf i).1 (a.nonneg i)) (h₁ lo) h,
    hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (hf i).2 (a.nonneg i)) h (h₁ hi)⟩

/-- The expectation respects mixing. -/
lemma expectation_mix {f : α → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (p : I) (a b : Distribution w) :
    expectation f (mix p a b) = p * expectation f a + σ p * expectation f b := by
  refine (hasSum_expectation hf _).unique ?_
  convert ((hasSum_expectation hf a).mul_left (p : ℝ)).add
    ((hasSum_expectation hf b).mul_left (σ p : ℝ)) using 2 with i
  rw [mix_apply]
  ring

@[simp] lemma expectation_pointMass [DecidableEq α] (f : α → ℝ) (i : α) :
    expectation f (pointMass (w := w) i) = f i := by
  rw [expectation, tsum_eq_single i fun j hj ↦ by simp [pointMass_apply, hj]]
  simp [pointMass_apply]

/-- **A bounded affine function is the expectation of its values at the point masses.** Its
continuity is not needed. -/
theorem eq_expectation_of_affine [DecidableEq α] {F : Distribution w → ℝ}
    (hF : ∀ (p : I) (a b : Distribution w), F (mix p a b) = p * F a + σ p * F b) {M : ℝ}
    (hM : ∀ a, |F a| ≤ M) (a : Distribution w) :
    F a = expectation (fun i ↦ F (pointMass i)) a := by
  have key (s : Finset α) : ∀ a : Distribution w,
      |F a - ∑ i ∈ s, F (pointMass i) * a i| ≤ M * (1 - ∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hM
    | insert i s hi ih =>
      intro a
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      rcases (a.le_one i).eq_or_lt with h | h
      · have h₀ : ∀ j ∈ s, a j = 0 := fun j hj ↦ by
          rw [eq_pointMass h, pointMass_apply, ite_eq_right (ne_of_mem_of_not_mem hj hi)]
        rw [Finset.sum_eq_zero fun j hj ↦ by rw [h₀ j hj, mul_zero], Finset.sum_eq_zero h₀, h,
          eq_pointMass h]
        simp
      obtain ⟨c, -, hac⟩ := exists_eq_mix_pointMass a h
      have hFa : F a = a i * F (pointMass i) + (1 - a i) * F c := by
        conv_lhs => rw [hac, hF]
        rfl
      have hc : ∀ j ∈ s, a j = (1 - a i) * c j := fun j hj ↦ by
        conv_lhs => rw [hac, mix_apply, pointMass_apply, ite_eq_right (ne_of_mem_of_not_mem hj hi)]
        simp [coe_symm_eq]
      have h₁ : ∑ j ∈ s, F (pointMass j) * a j =
          (1 - a i) * ∑ j ∈ s, F (pointMass j) * c j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj]; ring
      have h₂ : ∑ j ∈ s, a j = (1 - a i) * ∑ j ∈ s, c j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hc
      have h₃ : 0 < 1 - a i := sub_pos.2 h
      calc _ = |(1 - a i) * (F c - ∑ j ∈ s, F (pointMass j) * c j)| := by
            rw [hFa, h₁]
            congr 1
            ring
        _ ≤ (1 - a i) * (M * (1 - ∑ j ∈ s, c j)) := by
            rw [abs_mul, abs_of_pos h₃]
            exact mul_le_mul_of_nonneg_left (ih c) h₃.le
        _ = _ := by rw [h₂]; ring
  have h₁ := hasSum_expectation (f := fun i ↦ F (pointMass i)) (fun i ↦ hM _) a
  have h₂ : Tendsto (fun s : Finset α ↦ ∑ i ∈ s, F (pointMass i) * a i) atTop
      (𝓝 (expectation (fun i ↦ F (pointMass i)) a)) := by simpa [HasSum] using h₁
  have h₃ : Tendsto (fun s : Finset α ↦ M * (1 - ∑ i ∈ s, a i)) atTop (𝓝 0) := by
    have : Tendsto (fun s : Finset α ↦ ∑ i ∈ s, a i) atTop (𝓝 1) := by
      simpa [HasSum] using a.hasSum
    simpa using (this.const_sub 1).const_mul M
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) h₂
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ ?_) h₃
  rw [dist_comm, Real.dist_eq]
  exact key s a

variable [Countable α] [Nonempty α]

/-- The expectation of a bounded random variable is a statistical quantity. -/
theorem isStatisticalQuantity_expectation {f : α → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    IsStatisticalQuantity (expectation (w := w) f) := by
  have hI (a : Distribution w) := expectation_mem_Icc (fun i ↦ abs_le.1 (hf i)) a
  exact ⟨continuous_of_affine (continuous_mixingDistance_iff.1 continuous_mixingDistance)
    (expectation_mix hf) (fun a ↦ (hI a).1) fun a ↦ (hI a).2, expectation_mix hf⟩

/-- **The statistical quantities with values in `[lo, hi]` are exactly the expectations of the
random variables with values in `[lo, hi]`.** -/
theorem isStatisticalQuantity_and_mem_Icc_iff {F : Distribution w → ℝ} {lo hi : ℝ} :
    (IsStatisticalQuantity F ∧ ∀ a, F a ∈ Icc lo hi) ↔
      ∃ f : α → ℝ, (∀ i, f i ∈ Icc lo hi) ∧ F = expectation f := by
  classical
  constructor
  · rintro ⟨hF, hI⟩
    exact ⟨fun i ↦ F (pointMass i), fun i ↦ hI _,
      funext (eq_expectation_of_affine hF.map_mix fun a ↦ abs_le_of_mem_Icc (hI a))⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨isStatisticalQuantity_expectation fun i ↦ abs_le_of_mem_Icc (hf i),
      expectation_mem_Icc hf⟩

/-! ### Every statistical quantity is bounded -/

omit [Nonempty α] in
/-- If the values of a statistical quantity at the point masses lie in `[lo, hi]`, so do all its
values. -/
lemma mem_Icc_of_pointMass [DecidableEq α] {F : Distribution w → ℝ}
    (hF : IsStatisticalQuantity F) {lo hi : ℝ} (h : ∀ i, F (pointMass i) ∈ Icc lo hi)
    (a : Distribution w) : F a ∈ Icc lo hi := by
  rcases (Function.support a).finite_or_infinite with hs | hs
  · have ha : a ∈ supportedOn w (hs.toFinset : Set α) := fun i hi ↦ by simpa using hi
    refine convexHull_min (C := F ⁻¹' Icc lo hi) ?_ (isConvexSet_iff_mix_mem.2 ?_)
      (mem_convexHull_pointMass hs.toFinset a ha)
    · rintro _ ⟨i, -, rfl⟩
      exact h i
    · intro p b hb c hc
      rw [mem_preimage, hF.map_mix]
      exact (convex_Icc lo hi) hb hc p.2.1 (σ p).2.1 (coe_add_coe_symm p)
  · have := hs.to_subtype
    obtain ⟨_⟩ := nonempty_denumerable (Function.support a)
    set e : ℕ ≃ Function.support a := (Denumerable.eqv _).symm
    let p : Weights :=
      { toFun k := a (e k)
        pos k := lt_of_le_of_ne (a.nonneg _) (Ne.symm (e k).2)
        hasSum := (e.hasSum_iff (f := fun i : Function.support a ↦ a i)).2
          (hasSum_subtype_support.2 a.hasSum) }
    have hm : p.HasMixture (fun k ↦ pointMass (w := w) (e k)) a := hasMixture_iff.2 fun i ↦ ?_
    · exact hm.mem_Icc hF fun k ↦ h _
    by_cases hi : a i = 0
    · rw [hi, mixProb, tsum_congr fun k ↦ ?_, tsum_zero]
      have : i ≠ e k := fun h ↦ (e k).2 (h ▸ hi)
      simp [pointMass_apply, this]
    · have h₀ : (e (e.symm ⟨i, hi⟩) : α) = i := by simp
      rw [mixProb, tsum_eq_single (e.symm ⟨i, hi⟩) fun k hk ↦ ?_]
      · simp only [pointMass_apply, h₀]
        simp [p]
      · have : i ≠ e k := fun h ↦ hk (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h.symm)
        simp [pointMass_apply, this]

/-- **Every statistical quantity of a discrete classical space is bounded.** -/
theorem exists_abs_le_of_isStatisticalQuantity {F : Distribution w → ℝ}
    (hF : IsStatisticalQuantity F) : ∃ M, ∀ a, |F a| ≤ M := by
  classical
  obtain ⟨M, hM⟩ := (mixtureComplete w).exists_abs_le_of_abs_entropy_le hF 0
  exact ⟨M, fun a ↦ abs_le.2 (mem_Icc_of_pointMass hF
    (fun i ↦ abs_le.1 (hM _ (by simp))) a)⟩

/-- **The statistical quantities of a discrete classical space are exactly the expectations of the
bounded random variables.** -/
theorem isStatisticalQuantity_iff {F : Distribution w → ℝ} :
    IsStatisticalQuantity F ↔ ∃ f : α → ℝ, (∃ M, ∀ i, |f i| ≤ M) ∧ F = expectation f := by
  classical
  constructor
  · intro hF
    obtain ⟨M, hM⟩ := exists_abs_le_of_isStatisticalQuantity hF
    exact ⟨_, ⟨M, fun i ↦ hM (pointMass i)⟩, funext (eq_expectation_of_affine hF.map_mix hM)⟩
  · rintro ⟨f, ⟨M, hf⟩, rfl⟩
    exact isStatisticalQuantity_expectation hf

omit [Countable α] [Nonempty α] in
/-- The random variable is determined by its expectations. -/
lemma expectation_injective : Function.Injective (expectation (w := w)) := fun f g h ↦ by
  classical exact funext fun i ↦ by simpa using congrFun h (pointMass i)

omit [Countable α] [Nonempty α] in
/-- **Bounded statistical quantities separate ensembles.** One with values in `[0, 1]`, the
probability of one outcome, suffices. -/
theorem exists_isStatisticalQuantity_ne {a b : Distribution w} (h : a ≠ b) :
    ∃ F : Distribution w → ℝ, IsStatisticalQuantity F ∧ (∀ c, F c ∈ Icc 0 1) ∧ F a ≠ F b := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! H
    exact h (Distribution.ext H)
  exact ⟨fun c ↦ c i, ⟨continuous_apply i, fun p a b ↦ mix_apply p a b i⟩,
    fun c ↦ ⟨c.nonneg i, c.le_one i⟩, hi⟩

end EnsembleSpace.DiscreteClassical
