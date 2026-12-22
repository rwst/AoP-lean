/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums of monomials over finitely supported functions

For numbers `xᵢ ∈ [0, 1)` with `∑ᵢ xᵢ < ∞`, the sum of the monomials `∏ᵢ xᵢ ^ nᵢ` over all finitely
supported functions `n : ι →₀ ℕ` is the infinite product of geometric series
`∏ᵢ (1 - xᵢ)⁻¹`. In physics this is the partition function of a gas of bosons, with
`xᵢ = exp (-β εᵢ)`.

## Main results

* `ENNReal.tsum_finsupp_prod_pow`: in `[0, ∞]`, the sum is the supremum of the finite products;
* `Real.summable_finsupp_prod_pow`, `Real.hasProd_inv_one_sub`: the sum and the product of real
  numbers.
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

/-- The sum of `∏ᵢ xᵢ ^ nᵢ` over the `n` with support in a finite set. -/
lemma tsum_support_subset_prod_pow (x : ι → ℝ≥0∞) (s : Finset ι) :
    ∑' n : {n : ι →₀ ℕ // n.support ⊆ s}, n.1.prod (fun i k => x i ^ k) =
      ∏ i ∈ s, (1 - x i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ n : {n : ι →₀ ℕ // n.support ⊆ ∅}, n = ⟨0, by simp⟩ := fun n =>
      Subtype.ext (support_eq_empty.1 (Finset.subset_empty.1 n.2))
    rw [tsum_eq_single ⟨0, by simp⟩ fun n hn => absurd (h1 n) hn]
    simp
  | insert j s hj ih =>
    rw [← (insertSupportEquiv hj).tsum_eq, Finset.prod_insert hj, ← ih, ← ENNReal.tsum_geometric,
      ← ENNReal.tsum_mul_right]
    rw [_root_.tsum_prod (f := fun (k : ℕ) (m : {m : ι →₀ ℕ // m.support ⊆ s}) =>
      (insertSupportEquiv hj (k, m)).1.prod fun i k => x i ^ k)]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    change (m.1 + single j k).prod (fun i k => x i ^ k) = _
    have h1 : (single j k).prod (fun i k => x i ^ k) = x j ^ k := prod_single_index (pow_zero _)
    rw [prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _, h1, mul_comm]

/-- **The sum of all monomials** `∏ᵢ xᵢ ^ nᵢ` is the supremum of the finite products of the
geometric series. -/
theorem tsum_finsupp_prod_pow (x : ι → ℝ≥0∞) : ∑' n : ι →₀ ℕ, n.prod (fun i k => x i ^ k) =
    ⨆ s : Finset ι, ∏ i ∈ s, (1 - x i)⁻¹ := by
  classical
  refine le_antisymm ?_ (iSup_le fun s => ?_)
  · rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun t => le_iSup_of_le (t.biUnion fun n => n.support) ?_
    rw [← tsum_support_subset_prod_pow]
    let e : t → {n : ι →₀ ℕ // n.support ⊆ t.biUnion fun n => n.support} := fun n =>
      ⟨n.1, Finset.subset_biUnion_of_mem (fun n : ι →₀ ℕ => n.support) n.2⟩
    have he : Function.Injective e := fun n m h => by
      have h1 : (e n).1 = (e m).1 := by rw [h]
      exact Subtype.ext h1
    rw [← Finset.sum_coe_sort, ← tsum_fintype (L := .unconditional _)]
    exact _root_.tsum_comp_le_tsum_of_injective he fun n => n.1.prod fun i k => x i ^ k
  · rw [← tsum_support_subset_prod_pow]
    exact _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun n : ι →₀ ℕ => n.prod fun i k => x i ^ k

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

end Real
