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
* `EnsembleSpace.finMix_comp`: reindexing along an embedding and rescaling the weights do not
  change the mixture.
* `EnsembleSpace.map_finMix`: a quantity that respects mixing takes on `m_s` the mean of its values.
  `EnsembleSpace.map_finMix_smul` is the version for maps into a vector space.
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

omit [DecidableEq ι] in
/-- The mixture depends on the finite set only. -/
lemma finMix_congr (e : ι → X) {t : Finset ι} (h : s = t) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) (hp' : ∀ i ∈ t, 0 ≤ p i) (ht : 0 < ∑ i ∈ t, p i) :
    finMix p e s hp hs = finMix p e t hp' ht := by
  subst h
  rfl

omit [DecidableEq ι] in
/-- Reindexing and rescaling: for an embedding `f` and `c > 0`, the mixture over `s` with weights
`c p_{f k}` and ensembles `e_{f k}` is the mixture over `f(s)` with weights `pᵢ` and ensembles
`eᵢ`. -/
lemma finMix_comp {κ : Type*} (f : κ ↪ ι) {c : ℝ} (hc : 0 < c) (e : ι → X)
    (t : Finset κ) (hp : ∀ k ∈ t, 0 ≤ c * p (f k)) (ht : 0 < ∑ k ∈ t, c * p (f k))
    (hp' : ∀ i ∈ t.map f, 0 ≤ p i) (ht' : 0 < ∑ i ∈ t.map f, p i) :
    finMix (fun k ↦ c * p (f k)) (e ∘ f) t hp ht = finMix p e (t.map f) hp' ht' := by
  have h : (finDist (fun k ↦ c * p (f k)) t hp ht).map f = finDist p (t.map f) hp' ht' := by
    rw [← StdSimplex.weights_inj, StdSimplex.weights_map, weights_finDist, weights_finDist,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum, Finset.sum_map, Finset.sum_map]
    simp only [Finsupp.mapDomain_single]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ (Finsupp.smul_single' c (f k) _).symm,
      ← Finset.smul_sum, smul_smul]
    rw [Finset.sum_map] at ht'
    congr 1
    field_simp
  simp only [finMix, iConvexComb]
  rw [StdSimplex.map_comp, h]

omit [DecidableEq ι] in
lemma finMix_singleton (e : ι → X) (a : ι) (hp : ∀ i ∈ ({a} : Finset ι), 0 ≤ p i)
    (hs : 0 < ∑ i ∈ {a}, p i) : finMix p e {a} hp hs = e a := by
  have h : finDist p {a} hp hs = StdSimplex.single a := by
    rw [Finset.sum_singleton] at hs
    rw [← StdSimplex.weights_inj, weights_finDist, StdSimplex.weights_single, Finset.sum_singleton,
      Finset.sum_singleton, Finsupp.smul_single', inv_mul_cancel₀ hs.ne']
  rw [finMix, iConvexComb, h, StdSimplex.map_single, sConvexComb_single]

/-- `m_{a ∪ t} = (p_a / P) e_a + (P_t / P) m_t` for `a ∉ t`, `P = p_a + P_t`. -/
lemma finMix_cons (e : ι → X) {a : ι} {t : Finset ι} (h : a ∉ t) (hp : ∀ i ∈ t.cons a h, 0 < p i)
    (ht : t.Nonempty) :
    finMix p e (t.cons a h) (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp (cons_nonempty h)) =
      mix (toI (p a / ∑ i ∈ t.cons a h, p i)) (e a)
        (finMix p e t (fun i hi ↦ (hp i (mem_cons_of_mem hi)).le)
          (Finset.sum_pos (fun i hi ↦ hp i (mem_cons_of_mem hi)) ht)) := by
  have hss : ({a} : Finset ι) ⊆ t.cons a h := by simp
  have hsd : t.cons a h \ {a} = t := by
    ext i
    simp only [mem_sdiff, mem_cons, mem_singleton]
    constructor
    · rintro ⟨rfl | hi, hia⟩
      · exact absurd rfl hia
      · exact hi
    · intro hi
      exact ⟨Or.inr hi, fun hia ↦ h (hia ▸ hi)⟩
  have ha : 0 < ∑ i ∈ {a}, p i := by simpa using hp a (mem_cons_self a t)
  have hpt : 0 < ∑ i ∈ t, p i := Finset.sum_pos (fun i hi ↦ hp i (mem_cons_of_mem hi)) ht
  rw [finMix_eq_mix e hss _ ha (by rw [hsd]; exact hpt), finMix_singleton, Finset.sum_singleton]
  congr 1
  exact finMix_congr e hsd _ _ _ _

omit [DecidableEq ι] in
/-- A map into a vector space that respects mixing takes on a finite mixture the mean of its values:
`F(m_s) = P_s⁻¹ Σ_{i ∈ s} pᵢ F(eᵢ)`. -/
lemma map_finMix_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {F : X → E}
    (hF : ∀ (t : I) (a b : X), F (mix t a b) = (t : ℝ) • F a + (σ t : ℝ) • F b)
    (e : ι → X) (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i) :
    F (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) =
      (∑ i ∈ s, p i)⁻¹ • ∑ i ∈ s, p i • F (e i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [finMix_singleton, Finset.sum_singleton, Finset.sum_singleton,
      inv_smul_smul₀ (hp a (mem_singleton_self a)).ne']
  | cons a t h ht ih =>
    have hpt (i : ι) (hi : i ∈ t) : 0 < p i := hp i (mem_cons_of_mem hi)
    have ha := hp a (mem_cons_self a t)
    have hP := Finset.sum_pos hpt ht
    rw [finMix_cons e h hp ht, hF, ih hpt, coe_symm_eq, Finset.sum_cons, Finset.sum_cons,
      coe_toI (by positivity) ((div_le_one (by positivity)).2 (by linarith)), smul_add, smul_smul,
      smul_smul]
    congr 2
    · field_simp
    · field_simp
      ring

omit [DecidableEq ι] in
/-- A quantity that respects mixing takes on a finite mixture the mean of its values:
`F(m_s) = P_s⁻¹ Σ_{i ∈ s} pᵢ F(eᵢ)`. -/
lemma map_finMix {F : X → ℝ} (hF : ∀ (t : I) (a b : X), F (mix t a b) = t * F a + σ t * F b)
    (e : ι → X) (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i) :
    F (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) =
      (∑ i ∈ s, p i)⁻¹ * ∑ i ∈ s, p i * F (e i) :=
  map_finMix_smul hF e hs hp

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
  exact (mixingDistance_mix_self_le _ _ _).trans hc.le

end EnsembleSpace
