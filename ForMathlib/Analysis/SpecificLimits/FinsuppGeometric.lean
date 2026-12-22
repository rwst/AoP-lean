/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Sums of monomials over finitely supported functions

For numbers `xᵢ ∈ [0, 1)` with `∑ᵢ xᵢ < ∞`, the sum of the monomials `∏ᵢ xᵢ ^ nᵢ` over all finitely
supported functions `n : ι →₀ ℕ` is the infinite product of geometric series
`∏ᵢ (1 - xᵢ)⁻¹`. In physics this is the partition function of a gas of bosons, with
`xᵢ = exp (-β εᵢ)`.

## Main results

* `ENNReal.tsum_finsupp_prod`: in `[0, ∞]`, the sum of the products `∏ᵢ gᵢ(nᵢ)` is the supremum of
  the finite products of the sums `∑ₖ gᵢ(k)`;
* `ENNReal.tsum_finsupp_prod_pow`: in `[0, ∞]`, the sum is the supremum of the finite products;
* `Real.summable_finsupp_prod_pow`, `Real.hasProd_inv_one_sub`: the sum and the product of real
  numbers;
* `Real.hasSum_finsupp_prod_pow_div_factorial`: `∑ₙ ∏ᵢ xᵢ ^ nᵢ / nᵢ! = exp (∑ᵢ xᵢ)`;
* `Complex.hasSum_finsupp_prod_pow_div_factorial`: the same for complex numbers.
-/

open Filter Topology
open scoped ENNReal

@[expose] public section

variable {ι : Type*}

namespace Finsupp

/-- A function with support in `insert j s` consists of its value at `j` and a function with support
in `s`. -/
noncomputable def insertSupportEquiv [DecidableEq ι] {j : ι} {s : Finset ι} (hj : j ∉ s) :
    ℕ × {m : ι →₀ ℕ // m.support ⊆ s} ≃ {n : ι →₀ ℕ // n.support ⊆ insert j s} where
  toFun p := ⟨p.2.1 + single j p.1, fun i hi => by
    rw [Finset.mem_insert]
    by_contra! h
    rw [mem_support_iff, add_apply, single_eq_of_ne h.1, add_zero] at hi
    exact h.2 (p.2.2 (mem_support_iff.2 hi))⟩
  invFun n := (n.1 j, ⟨n.1.erase j, fun i hi => by
    rw [support_erase, Finset.mem_erase] at hi
    exact Finset.mem_of_mem_insert_of_ne (n.2 hi.2) hi.1⟩)
  left_inv p := by
    have h1 : p.2.1 j = 0 := notMem_support_iff.1 fun h => hj (p.2.2 h)
    refine Prod.ext (by simp [h1]) (Subtype.ext ?_)
    change (p.2.1 + single j p.1).erase j = p.2.1
    rw [erase_add, erase_single, add_zero, erase_of_notMem_support (notMem_support_iff.2 h1)]
  right_inv n := Subtype.ext (erase_add_single j n.1)

end Finsupp

namespace ENNReal

open Finsupp

/-- The sum of `∏ᵢ gᵢ(nᵢ)` over the `n` with support in a finite set, if `gᵢ(0) = 1`. -/
lemma tsum_support_subset_prod {g : ι → ℕ → ℝ≥0∞} (hg : ∀ i, g i 0 = 1) (s : Finset ι) :
    ∑' n : {n : ι →₀ ℕ // n.support ⊆ s}, n.1.prod g = ∏ i ∈ s, ∑' k, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ n : {n : ι →₀ ℕ // n.support ⊆ ∅}, n = ⟨0, by simp⟩ := fun n =>
      Subtype.ext (support_eq_empty.1 (Finset.subset_empty.1 n.2))
    rw [tsum_eq_single ⟨0, by simp⟩ fun n hn => absurd (h1 n) hn]
    simp
  | insert j s hj ih =>
    rw [← (insertSupportEquiv hj).tsum_eq, Finset.prod_insert hj, ← ih, ← ENNReal.tsum_mul_right]
    rw [_root_.tsum_prod (f := fun (k : ℕ) (m : {m : ι →₀ ℕ // m.support ⊆ s}) =>
      (insertSupportEquiv hj (k, m)).1.prod g)]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    -- `m` vanishes at `j`
    have h0 : m.1 j = 0 := notMem_support_iff.1 fun h => hj (m.2 h)
    have hdisj : Disjoint m.1.support (single j k).support :=
      Finset.disjoint_left.2 fun i hi hi' => by
        rw [Finset.mem_singleton.1 (support_single_subset hi')] at hi
        exact mem_support_iff.1 hi h0
    change (m.1 + single j k).prod g = _
    rw [prod_add_index_of_disjoint hdisj, prod_single_index (hg j), mul_comm]

/-- **The sum of all products** `∏ᵢ gᵢ(nᵢ)` is the supremum of the finite products of the sums
`∑ₖ gᵢ(k)`, if `gᵢ(0) = 1`. -/
theorem tsum_finsupp_prod {g : ι → ℕ → ℝ≥0∞} (hg : ∀ i, g i 0 = 1) :
    ∑' n : ι →₀ ℕ, n.prod g = ⨆ s : Finset ι, ∏ i ∈ s, ∑' k, g i k := by
  classical
  refine le_antisymm ?_ (iSup_le fun s => ?_)
  · rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun t => le_iSup_of_le (t.biUnion fun n => n.support) ?_
    rw [← tsum_support_subset_prod hg]
    let e : t → {n : ι →₀ ℕ // n.support ⊆ t.biUnion fun n => n.support} := fun n =>
      ⟨n.1, Finset.subset_biUnion_of_mem (fun n : ι →₀ ℕ => n.support) n.2⟩
    have he : Function.Injective e := fun n m h => by
      have h1 : (e n).1 = (e m).1 := by rw [h]
      exact Subtype.ext h1
    rw [← Finset.sum_coe_sort, ← tsum_fintype (L := .unconditional _)]
    exact _root_.tsum_comp_le_tsum_of_injective he fun n => n.1.prod g
  · rw [← tsum_support_subset_prod hg]
    exact _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun n : ι →₀ ℕ => n.prod g

/-- **The sum of all monomials** `∏ᵢ xᵢ ^ nᵢ` is the supremum of the finite products of the
geometric series. -/
theorem tsum_finsupp_prod_pow (x : ι → ℝ≥0∞) : ∑' n : ι →₀ ℕ, n.prod (fun i k => x i ^ k) =
    ⨆ s : Finset ι, ∏ i ∈ s, (1 - x i)⁻¹ := by
  simp only [tsum_finsupp_prod (g := fun i k => x i ^ k) fun _ => pow_zero _,
    ENNReal.tsum_geometric]

end ENNReal

namespace Real

variable {x : ι → ℝ}

/-- The product `∏ᵢ (1 - xᵢ)⁻¹` converges if `∑ᵢ xᵢ` does. -/
lemma multipliable_inv_one_sub (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i < 1) (hs : Summable x) :
    Multipliable fun i => (1 - x i)⁻¹ := by
  have h2 : Summable fun i => x i / (1 - x i) := by
    refine Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_
    have h3 := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos one_pos))
    filter_upwards [h3] with i hi
    have h4 : 0 < 1 - x i := by linarith [h1 i]
    rw [norm_of_nonneg (div_nonneg (h0 i) h4.le), div_le_iff₀ h4]
    nlinarith [h0 i]
  refine (Real.multipliable_one_add_of_summable h2).congr fun i => ?_
  have h4 : 1 - x i ≠ 0 := by linarith [h1 i]
  field_simp
  ring

variable (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i < 1) (hs : Summable x)

include h0 h1 hs

/-- `∑ₙ ∏ᵢ xᵢ ^ nᵢ = ∏ᵢ (1 - xᵢ)⁻¹`, in `[0, ∞]`. -/
lemma tsum_ofReal_finsupp_prod_pow : ∑' n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun i k => x i ^ k) =
    ENNReal.ofReal (∏' i, (1 - x i)⁻¹) := by
  have h2 : ∀ n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun i k => x i ^ k) =
      n.prod fun i k => ENNReal.ofReal (x i) ^ k := fun n => by
    rw [Finsupp.prod, Finsupp.prod, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (h0 i) _]
    exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_pow (h0 i) _
  simp only [h2]
  rw [ENNReal.tsum_finsupp_prod_pow]
  have h3 : ∀ s : Finset ι, ∏ i ∈ s, (1 - ENNReal.ofReal (x i))⁻¹ =
      ENNReal.ofReal (∏ i ∈ s, (1 - x i)⁻¹) := fun s => by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => inv_nonneg.2 (by linarith [h1 i])]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (by linarith [h1 i]), ENNReal.ofReal_sub _ (h0 i),
      ENNReal.ofReal_one]
  have hmono : Monotone fun s : Finset ι => ∏ i ∈ s, (1 - ENNReal.ofReal (x i))⁻¹ := fun s t hst =>
    Finset.prod_le_prod_of_subset_of_one_le hst fun i _ _ =>
      ENNReal.one_le_inv.2 tsub_le_self
  refine tendsto_nhds_unique (tendsto_atTop_iSup hmono) ?_
  simp only [h3]
  exact ENNReal.tendsto_ofReal (multipliable_inv_one_sub h0 h1 hs).hasProd

/-- The sum of the monomials converges. -/
theorem summable_finsupp_prod_pow : Summable fun n : ι →₀ ℕ => n.prod fun i k => x i ^ k := by
  have h2 : ∀ n : ι →₀ ℕ, 0 ≤ n.prod fun i k => x i ^ k := fun n =>
    Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _
  have h3 : ∑' n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun i k => x i ^ k) ≠ ⊤ := by
    rw [tsum_ofReal_finsupp_prod_pow h0 h1 hs]
    exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal h3).congr fun n => ENNReal.toReal_ofReal (h2 n)

/-- **The product of the geometric series** `∏ᵢ (1 - xᵢ)⁻¹` converges to the sum of all monomials
`∏ᵢ xᵢ ^ nᵢ`, over the finitely supported `n`. -/
theorem hasProd_inv_one_sub :
    HasProd (fun i => (1 - x i)⁻¹) (∑' n : ι →₀ ℕ, n.prod fun i k => x i ^ k) := by
  have h2 : ∀ n : ι →₀ ℕ, 0 ≤ n.prod fun i k => x i ^ k := fun n =>
    Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _
  have hm := multipliable_inv_one_sub h0 h1 hs
  have h3 := tsum_ofReal_finsupp_prod_pow h0 h1 hs
  rw [← ENNReal.ofReal_tsum_of_nonneg h2 (summable_finsupp_prod_pow h0 h1 hs)] at h3
  have h4 : 0 ≤ ∏' i, (1 - x i)⁻¹ := ge_of_tendsto' hm.hasProd fun s =>
    Finset.prod_nonneg fun i _ => inv_nonneg.2 (by linarith [h1 i])
  rw [(ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h2) h4).1 h3]
  exact hm.hasProd

omit h1 in
/-- **The exponential series in many variables**: `∑ₙ ∏ᵢ xᵢ ^ nᵢ / nᵢ! = exp (∑ᵢ xᵢ)`, over the
finitely supported `n`. -/
theorem hasSum_finsupp_prod_pow_div_factorial :
    HasSum (fun n : ι →₀ ℕ => n.prod fun i k => x i ^ k / k.factorial) (exp (∑' i, x i)) := by
  have hf0 : ∀ i k, 0 ≤ x i ^ k / (k.factorial : ℝ) := fun i k =>
    div_nonneg (pow_nonneg (h0 i) _) (Nat.cast_nonneg _)
  have h2 : ∀ n : ι →₀ ℕ, 0 ≤ n.prod fun i k => x i ^ k / (k.factorial : ℝ) := fun n =>
    Finset.prod_nonneg fun i _ => hf0 i _
  have h3 : ∑' n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun i k => x i ^ k / (k.factorial : ℝ)) =
      ENNReal.ofReal (exp (∑' i, x i)) := by
    have h4 : ∀ n : ι →₀ ℕ, ENNReal.ofReal (n.prod fun i k => x i ^ k / (k.factorial : ℝ)) =
        n.prod fun i k => ENNReal.ofReal (x i ^ k / k.factorial) := fun n => by
      rw [Finsupp.prod, Finsupp.prod, ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 i _]
    simp only [h4]
    rw [ENNReal.tsum_finsupp_prod (g := fun i k => ENNReal.ofReal (x i ^ k / k.factorial))
      fun i => by simp]
    have h5 : ∀ i, ∑' k : ℕ, ENNReal.ofReal (x i ^ k / k.factorial) = ENNReal.ofReal (exp (x i)) :=
      fun i => by
        have h6 : HasSum (fun k : ℕ => x i ^ k / (k.factorial : ℝ)) (exp (x i)) := by
          rw [exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp (x i)
        rw [← ENNReal.ofReal_tsum_of_nonneg (hf0 i) h6.summable, h6.tsum_eq]
    simp only [h5]
    have h6 : ∀ s : Finset ι, ∏ i ∈ s, ENNReal.ofReal (exp (x i)) =
        ENNReal.ofReal (exp (∑ i ∈ s, x i)) := fun s => by
      rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
    simp only [h6]
    have hmono : Monotone fun s : Finset ι => ENNReal.ofReal (exp (∑ i ∈ s, x i)) := fun s t hst =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.2
        (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => h0 i))
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
      (ENNReal.tendsto_ofReal ((continuous_exp.tendsto _).comp hs.hasSum))
  have h4 : Summable fun n : ι →₀ ℕ => n.prod fun i k => x i ^ k / (k.factorial : ℝ) := by
    refine (ENNReal.summable_toReal (h3 ▸ ENNReal.ofReal_ne_top)).congr fun n =>
      ENNReal.toReal_ofReal (h2 n)
  rw [← ENNReal.ofReal_tsum_of_nonneg h2 h4,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h2) (exp_pos _).le] at h3
  exact h3 ▸ h4.hasSum

end Real

namespace Complex

open Finsupp

variable {x : ι → ℂ}

/-- The exponential series in the variables of a finite set. -/
lemma tsum_support_subset_prod_pow_div_factorial (hs : Summable fun i => ‖x i‖) (s : Finset ι) :
    ∑' n : {n : ι →₀ ℕ // n.support ⊆ s}, n.1.prod (fun i k => x i ^ k / (k.factorial : ℂ)) =
      ∏ i ∈ s, exp (x i) := by
  classical
  set F : (ι →₀ ℕ) → ℂ := fun n => n.prod fun i k => x i ^ k / (k.factorial : ℂ)
  have hsum : Summable fun n : ι →₀ ℕ => ‖F n‖ := by
    refine (Real.hasSum_finsupp_prod_pow_div_factorial (fun i => norm_nonneg (x i))
      hs).summable.congr fun n => ?_
    change _ = ‖n.prod _‖
    rw [Finsupp.prod, Finsupp.prod, norm_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [norm_div, norm_pow, norm_natCast]
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ n : {n : ι →₀ ℕ // n.support ⊆ ∅}, n = ⟨0, by simp⟩ := fun n =>
      Subtype.ext (support_eq_empty.1 (Finset.subset_empty.1 n.2))
    rw [tsum_eq_single ⟨0, by simp⟩ fun n hn => absurd (h1 n) hn]
    simp
  | insert j s hj ih =>
    rw [← (insertSupportEquiv hj).tsum_eq, Finset.prod_insert hj, ← ih]
    have h1 : ∀ p : ℕ × {m : ι →₀ ℕ // m.support ⊆ s}, F (insertSupportEquiv hj p).1 =
        x j ^ p.1 / (p.1.factorial : ℂ) * F p.2.1 := fun ⟨k, m⟩ => by
      have h0 : m.1 j = 0 := notMem_support_iff.1 fun h => hj (m.2 h)
      have hdisj : Disjoint m.1.support (single j k).support :=
        Finset.disjoint_left.2 fun i hi hi' => by
          rw [Finset.mem_singleton.1 (support_single_subset hi')] at hi
          exact mem_support_iff.1 hi h0
      change (m.1 + single j k).prod _ = _
      rw [prod_add_index_of_disjoint hdisj, prod_single_index (by simp), mul_comm]
    refine (tsum_congr h1).trans ?_
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine (tsum_mul_tsum_of_summable_norm (NormedSpace.norm_expSeries_div_summable (x j))
      (hsum.comp_injective Subtype.val_injective)).symm

/-- **The exponential series in many complex variables**: `∑ₙ ∏ᵢ xᵢ ^ nᵢ / nᵢ! = exp (∑ᵢ xᵢ)`, over
the finitely supported `n`, if `∑ᵢ xᵢ` converges absolutely. -/
theorem hasSum_finsupp_prod_pow_div_factorial (hs : Summable fun i => ‖x i‖) :
    HasSum (fun n : ι →₀ ℕ => n.prod fun i k => x i ^ k / (k.factorial : ℂ))
      (exp (∑' i, x i)) := by
  classical
  set F : (ι →₀ ℕ) → ℂ := fun n => n.prod fun i k => x i ^ k / (k.factorial : ℂ)
  have hsum : Summable fun n : ι →₀ ℕ => ‖F n‖ := by
    refine (Real.hasSum_finsupp_prod_pow_div_factorial (fun i => norm_nonneg (x i))
      hs).summable.congr fun n => ?_
    change _ = ‖n.prod _‖
    rw [Finsupp.prod, Finsupp.prod, norm_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [norm_div, norm_pow, norm_natCast]
  have h1 : Tendsto (fun s : Finset ι => ∑' n, {n : ι →₀ ℕ | n.support ⊆ s}.indicator F n) atTop
      (𝓝 (∑' n, F n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_)
      (.of_forall fun s n => norm_indicator_le_norm_self _ _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n.support] with s hs
    exact (Set.indicator_of_mem (s := {n : ι →₀ ℕ | n.support ⊆ s}) hs F).symm
  have h2 : Tendsto (fun s : Finset ι => ∏ i ∈ s, exp (x i)) atTop (𝓝 (exp (∑' i, x i))) := by
    simp only [← exp_sum]
    exact (continuous_exp.tendsto _).comp hs.of_norm.hasSum
  have h3 : ∑' n, F n = exp (∑' i, x i) := by
    refine tendsto_nhds_unique h1 (h2.congr fun s => ?_)
    rw [← tsum_support_subset_prod_pow_div_factorial hs, ← tsum_subtype]
    rfl
  rw [← h3]
  exact hsum.of_norm.hasSum

end Complex
