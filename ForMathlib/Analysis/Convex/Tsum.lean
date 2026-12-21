/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Countable convex combinations in convex sets

A closed convex set in a real topological vector space contains the countable convex
combinations `∑' i, w i • z i` of its points, whenever the series converges. In finite dimension the
set need not be closed.

## Main results

* `Convex.tsum_mem`: a closed convex set contains the convergent countable convex combinations
  of its points.
* `Convex.hasSum_mem_of_finiteDimensional`: in finite dimension this holds for every convex set.
-/

@[expose] public section

open Filter Topology Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- A closed convex set contains the convergent countable convex combinations of its points. -/
theorem Convex.tsum_mem (hs : Convex ℝ s) (hsc : IsClosed s) {w : ℕ → ℝ} {z : ℕ → E}
    (h₀ : ∀ i, 0 ≤ w i) (h₁ : HasSum w 1) (hz : ∀ i, z i ∈ s)
    (hwz : Summable fun i ↦ w i • z i) : ∑' i, w i • z i ∈ s := by
  classical
  -- the finite convex combinations `(1 - Σ_{i<n} wᵢ) z₀ + Σ_{i<n} wᵢ zᵢ`
  set T : ℕ → E := fun n ↦ (1 - ∑ i ∈ range n, w i) • z 0 + ∑ i ∈ range n, w i • z i
  have hT : ∀ n, T n ∈ s := fun n ↦ by
    have hle : ∑ i ∈ range n, w i ≤ 1 := sum_le_hasSum _ (fun i _ ↦ h₀ i) h₁
    have := hs.sum_mem (t := insertNone (range n))
      (w := fun o ↦ o.elim (1 - ∑ i ∈ range n, w i) w) (z := fun o ↦ o.elim (z 0) z)
      (by rintro (_ | i) _ <;> simp [h₀, hle]) (by simp [sum_insertNone])
      (by rintro (_ | i) _ <;> simp [hz])
    simpa [sum_insertNone, T] using this
  have hlim : Tendsto T atTop (𝓝 ((1 - 1 : ℝ) • z 0 + ∑' i, w i • z i)) :=
    ((tendsto_const_nhds.sub h₁.tendsto_sum_nat).smul_const _).add
      hwz.hasSum.tendsto_sum_nat
  rw [sub_self, zero_smul, zero_add] at hlim
  exact hsc.mem_of_tendsto hlim (Eventually.of_forall hT)

/-- If `0` is not in the convex set `s` of a finite-dimensional space, then some linear functional
`f ≠ 0` is nowhere positive on `s`, provided that it cannot be a constant `c ≠ 0`. -/
private lemma Convex.exists_ne_zero_forall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) (h0 : (0 : E) ∉ s)
    (hc : ∀ (f : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ z ∈ s, f z = c) → c = 0) :
    ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ z ∈ s, f z ≤ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  by_cases hint : (interior s).Nonempty
  · obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hs
      (fun h ↦ h0 (interior_subset h)) hint
    exact ⟨f.toLinearMap, fun h ↦ hf0 (ContinuousLinearMap.coe_injective h),
      fun z hz ↦ by simpa using hf z hz⟩
  · rw [hs.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨z₀, hz₀⟩] at hint
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hint)
    have hconst (z : E) (hz : z ∈ s) : f z = f z₀ := by
      have := hf (vsub_mem_vectorSpan ℝ hz hz₀)
      rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
    exact ⟨f, hf0, fun z hz ↦ ((hconst z hz).trans (hc f _ hconst)).le⟩

/-- In a finite-dimensional space every convex set contains the convergent countable convex
combinations of its points; it need not be closed. -/
theorem Convex.hasSum_mem_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : Convex ℝ s) {w : ℕ → ℝ} {z : ℕ → E}
    (h₀ : ∀ i, 0 < w i) (h₁ : HasSum w 1) (hz : ∀ i, z i ∈ s) {m : E}
    (hm : HasSum (fun i ↦ w i • z i) m) : m ∈ s := by
  -- we can assume `m = 0`, and use induction on the dimension
  suffices H : ∀ (n : ℕ) (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (s : Set E) (z : ℕ → E), Module.finrank ℝ E = n → Convex ℝ s →
      (∀ i, z i ∈ s) → HasSum (fun i ↦ w i • z i) 0 → (0 : E) ∈ s by
    have := H _ E ((fun x ↦ x + m) ⁻¹' s) (fun i ↦ z i - m) rfl (hs.translate_preimage_left m)
      (fun i ↦ by simpa using hz i) (by
        have := hm.sub (h₁.smul_const m)
        simpa [smul_sub] using this)
    simpa using this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ s z hn hs hz hm
  by_contra h0
  have hsum (f : E →ₗ[ℝ] ℝ) : HasSum (fun i ↦ w i * f (z i)) 0 := by
    simpa using hm.mapL (LinearMap.toContinuousLinearMap f)
  obtain ⟨f, hf0, hf⟩ := hs.exists_ne_zero_forall_le ⟨_, hz 0⟩ h0 fun f c hc ↦ by
    have := (hsum f).unique (by simpa [hc _ (hz _)] using h₁.mul_right c)
    exact this.symm
  -- all `z i` are in the kernel of `f`
  have hker (i : ℕ) : f (z i) = 0 := by
    have h2 : HasSum (fun i ↦ -(w i * f (z i))) 0 := by simpa using (hsum f).neg
    have h3 := (hasSum_zero_iff_of_nonneg fun i ↦
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (h₀ i).le (hf _ (hz i)))).1 h2
    have h4 := congrFun h3 i
    simpa [(h₀ i).ne'] using h4
  have hlt : Module.finrank ℝ (LinearMap.ker f) < n := by
    rw [← hn]
    exact Submodule.finrank_lt fun h ↦ hf0 (LinearMap.ker_eq_top.1 h)
  refine h0 (ih _ hlt (LinearMap.ker f) (Subtype.val ⁻¹' s) (fun i ↦ ⟨z i, hker i⟩) rfl
    (hs.linear_preimage (LinearMap.ker f).subtype) hz ?_)
  exact (Topology.IsInducing.subtypeVal.hasSum_iff (g := (LinearMap.ker f).subtype) _ _).1
    (by simpa [Function.comp_def] using hm)
