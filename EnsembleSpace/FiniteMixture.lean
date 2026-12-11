/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance

/-!
# Finite mixtures with proportional weights

For weights `p : ι → ℝ` and a finite set `s` of positive total weight `P_s = Σ_{i ∈ s} pᵢ`, the
finite mixture `m_s = Σ_{i ∈ s} (pᵢ / P_s) eᵢ`. The partial mixtures, submixtures and reordered
partial mixtures of an infinite mixture `Σᵢ pᵢ eᵢ` are all of this form, for different `s`.

If `s ⊆ s'`, then `m_s` is a component of `m_{s'}` with weight `P_s / P_{s'}`, and so
`D(m_s, m_{s'}) ≤ 1 - P_s / P_{s'}` (the note on ensemble space completeness,
`book-problems/ES4/ES4.tex`, Proposition 8). This uses the convex structure only.

## Main definitions

* `EnsembleSpace.finDist p s`: the distribution `pᵢ / P_s` on `s`.
* `EnsembleSpace.finMix p e s`: the mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ`.

## Main results

* `EnsembleSpace.finMix_eq_mix`: `m_{s'} = (P_s/P_{s'}) m_s + (1 - P_s/P_{s'}) m_{s' \ s}`.
* `EnsembleSpace.mixingDistance_finMix_le`: `D(m_s, m_{s'}) ≤ 1 - P_s / P_{s'}`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Finset

namespace EnsembleSpace

variable {ι : Type*} [DecidableEq ι]

/-- The distribution with weights `pᵢ / P_s` on the finite set `s`. -/
def finDist (p : ι → ℝ) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i) :
    StdSimplex ℝ ι where
  weights := (∑ i ∈ s, p i)⁻¹ • ∑ i ∈ s, Finsupp.single i (p i)
  nonneg := smul_nonneg (inv_nonneg.2 hs.le)
    (Finset.sum_nonneg fun i hi ↦ Finsupp.single_nonneg.2 (hp i hi))
  total := by
    have hF : (∑ i ∈ s, Finsupp.single i (p i)).sum (fun _ r ↦ r) = ∑ i ∈ s, p i := by
      rw [← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index rfl
    rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum, hF,
      inv_mul_cancel₀ hs.ne']

variable {p : ι → ℝ} {s s' : Finset ι}

omit [DecidableEq ι] in
lemma weights_finDist (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i) :
    (finDist p s hp hs).weights = (∑ i ∈ s, p i)⁻¹ • ∑ i ∈ s, Finsupp.single i (p i) := rfl

/-- `P_{s'} = P_s + P_{s' \ s}` and the same for the weight vectors. -/
lemma finDist_eq_mix (hss : s ⊆ s') (hp : ∀ i ∈ s', 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i)
    (ht : 0 < ∑ i ∈ s' \ s, p i) (hs' : 0 < ∑ i ∈ s', p i) :
    finDist p s' hp hs' = mix (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i))
      (finDist p s (fun i hi ↦ hp i (hss hi)) hs)
      (finDist p (s' \ s) (fun i hi ↦ hp i (mem_sdiff.1 hi).1) ht) := by
  have hP := Finset.sum_sdiff hss (f := p)
  have hF := Finset.sum_sdiff hss (f := fun i ↦ Finsupp.single i (p i))
  have h1 : (∑ i ∈ s, p i) / ∑ i ∈ s', p i ≤ 1 := (div_le_one hs').2 (by linarith)
  rw [← StdSimplex.weights_inj, weights_mix, coe_symm_eq,
    coe_toI (div_nonneg hs.le hs'.le) h1, weights_finDist, weights_finDist, weights_finDist,
    ← hF]
  rw [← hP] at hs' ⊢
  have := hs.ne'
  have := ht.ne'
  have := hs'.ne'
  match_scalars <;> field_simp
  ring

variable {X : Type*} [ConvexSpace ℝ X]

/-- The mixture `Σ_{i ∈ s} (pᵢ / P_s) eᵢ`. -/
def finMix (p : ι → ℝ) (e : ι → X) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) : X :=
  iConvexComb (finDist p s hp hs) e

omit [DecidableEq ι] in
lemma iConvexComb_mix (α : I) (u v : StdSimplex ℝ ι) (e : ι → X) :
    iConvexComb (mix α u v) e = mix α (iConvexComb u e) (iConvexComb v e) := by
  simp only [iConvexComb, mix, (StdSimplex.isAffineMap_map ℝ e).map_convexCombPair,
    sConvexComb_convexCombPair]

/-- `m_{s'} = (P_s/P_{s'}) m_s + (1 - P_s/P_{s'}) m_{s' \ s}`. -/
lemma finMix_eq_mix (e : ι → X) (hss : s ⊆ s') (hp : ∀ i ∈ s', 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) (ht : 0 < ∑ i ∈ s' \ s, p i) (hs' : 0 < ∑ i ∈ s', p i) :
    finMix p e s' hp hs' = mix (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i))
      (finMix p e s (fun i hi ↦ hp i (hss hi)) hs)
      (finMix p e (s' \ s) (fun i hi ↦ hp i (mem_sdiff.1 hi).1) ht) := by
  rw [finMix, finDist_eq_mix hss hp hs ht hs', iConvexComb_mix]
  rfl

/-- The mixtures over `s ⊆ s'` agree if the extra weights vanish. -/
lemma finMix_eq_of_sum_sdiff_eq_zero (e : ι → X) (hss : s ⊆ s') (hp : ∀ i ∈ s', 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) (ht : ∑ i ∈ s' \ s, p i = 0) (hs' : 0 < ∑ i ∈ s', p i) :
    finMix p e s' hp hs' = finMix p e s (fun i hi ↦ hp i (hss hi)) hs := by
  have hzero : ∀ i ∈ s' \ s, p i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hp i (mem_sdiff.1 hi).1).1 ht
  have hP := Finset.sum_sdiff hss (f := p)
  have hF := Finset.sum_sdiff hss (f := fun i ↦ Finsupp.single i (p i))
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hzero i hi, Finsupp.single_zero]] at hF
  rw [ht, zero_add] at hP
  simp only [finMix]
  congr 1
  rw [← StdSimplex.weights_inj, weights_finDist, weights_finDist, ← hF, ← hP]
  simp

/-- Proposition 8 of the note, for finite sets: `D(m_s, m_{s'}) ≤ 1 - P_s / P_{s'}` for
`s ⊆ s'`. -/
theorem mixingDistance_finMix_le (e : ι → X) (hss : s ⊆ s') (hp : ∀ i ∈ s', 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) (hs' : 0 < ∑ i ∈ s', p i) :
    mixingDistance (finMix p e s (fun i hi ↦ hp i (hss hi)) hs) (finMix p e s' hp hs') ≤
      1 - (∑ i ∈ s, p i) / ∑ i ∈ s', p i := by
  have hP := Finset.sum_sdiff hss (f := p)
  have ht0 : 0 ≤ ∑ i ∈ s' \ s, p i := Finset.sum_nonneg fun i hi ↦ hp i (mem_sdiff.1 hi).1
  rcases ht0.eq_or_lt with ht | ht
  · rw [finMix_eq_of_sum_sdiff_eq_zero e hss hp hs ht.symm hs', mixingDistance_self]
    rw [← ht, zero_add] at hP
    rw [hP, div_self hs'.ne', sub_self]
  rw [finMix_eq_mix e hss hp hs ht hs']
  have h1 : (∑ i ∈ s, p i) / ∑ i ∈ s', p i ≤ 1 := (div_le_one hs').2 (by linarith)
  have hc : (σ (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i)) : ℝ) =
      1 - (∑ i ∈ s, p i) / ∑ i ∈ s', p i := by
    rw [coe_symm_eq, coe_toI (div_nonneg hs.le hs'.le) h1]
  generalize toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i) = t at hc ⊢
  generalize finMix p e s (fun i hi ↦ hp i (hss hi)) hs = m
  generalize finMix p e (s' \ s) (fun i hi ↦ hp i (mem_sdiff.1 hi).1) ht = n
  calc mixingDistance m (mix t m n) = mixingDistance (mix t m m) (mix t m n) := by rw [mix_self]
    _ ≤ σ t * mixingDistance m n := mixingDistance_mix_le _ _ _ _
    _ ≤ σ t := mul_le_of_le_one_right (σ t).2.1 (mixingDistance_le_one _ _)
    _ = _ := hc

end EnsembleSpace
