/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteMixture
public import EnsembleSpace.MixingDistanceEntropy
public import ForMathlib.Geometry.Convex.ConvexSpace.Cancellative

import EnsembleSpace.Differences
import EnsembleSpace.MixtureEntropy

/-!
# Entropy across a dilution

Results of the note on convex integrals of ensembles (`book-problems/ES3/ES3.tex`, Section 4),
which hold in every ensemble space.

If a dilution `k` makes `a` and `b` equal, `a ⊕ₖ c = b ⊕ₖ d`, the entropy of `a` exceeds that of
`b` by at most `φ(k)` plus `k` times the excess entropy of the diluent of `b` over that of `a`
(Lemma 8 of the note):

  `S(a) - S(b) ≤ φ(k) + k (S(d) - S(c))`,  `φ(k) = (1 + k) log (1 + k) - k log k`.

For a finite mixture with weights `q`, the mixing entropy `χ(q; e) = S(Σᵢ qᵢ eᵢ) - Σᵢ qᵢ S(eᵢ)` is
continuous in the components (Theorem 9): with `kᵢ = D(aᵢ, bᵢ)`, `K = Σᵢ qᵢ kᵢ` and
`q'ᵢ = qᵢ kᵢ / K`,

  `χ(q; a) - χ(q; b) ≤ φ(K) + K H(q') + Σᵢ qᵢ φ(kᵢ) ≤ φ(K) + Σᵢ qᵢ φ(kᵢ) + Σᵢ qᵢ kᵢ log (1/qᵢ)`.

Entropies are in nats; the note uses bits, and all statements are homogeneous in the base of the
logarithm.

## Main definitions

* `EnsembleSpace.finMixingEntropy`: the mixing entropy `χ` of a finite mixture.

## Main results

* `EnsembleSpace.entropy_sub_entropy_le_of_dilute_eq`: Lemma 8.
* `EnsembleSpace.finMixingEntropy_sub_le`: Theorem 9, first inequality.
* `EnsembleSpace.finMixingEntropy_sub_le'`: Theorem 9, second inequality.

## Implementation notes

Identities between finite mixtures are proved in the linear extension, into which an ensemble
space embeds (`EnsembleSpace.linearExtension_of_injective`). The mixing distance is an infimum
that need not be attained; as in the note, the bound is first proved for dilutions that hide
the differences and then passed to the limit. In the limit the term `K H(q')` is written as
`Σᵢ η(qᵢ kᵢ) - η(K)`, `η(x) = -x log x`, which is continuous also at `K = 0`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Finset Filter Topology

namespace EnsembleSpace

section Convex

variable {ι : Type*} {X : Type*} [ConvexSpace ℝ X]

/-- The linear extension sends a finite mixture to the weighted sum of its components. -/
lemma of_finMix (p : ι → ℝ) (e : ι → X) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : 0 < ∑ i ∈ s, p i) :
    LinearExtension.of ℝ (finMix p e s hp hs) =
      ∑ i ∈ s, (p i / ∑ j ∈ s, p j) • LinearExtension.of ℝ (e i) := by
  classical
  rw [finMix, (LinearExtension.isAffineMap_of (R := ℝ) (X := X)).map_iConvexComb,
    iConvexComb_eq_sum, weights_finDist, Finsupp.sum_smul_index (by simp),
    ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ ↦ by rw [mul_add, add_smul])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp), Function.comp_apply, div_eq_inv_mul]

end Convex

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### Lemma 8 -/

/-- Lemma 8 of the note: if `a ⊕ₖ c = b ⊕ₖ d` with `k ≥ 0`, then
`S(a) - S(b) ≤ φ(k) + k (S(d) - S(c))`. -/
theorem entropy_sub_entropy_le_of_dilute_eq {k : ℝ} (hk : 0 ≤ k) {a b c d : X}
    (h : dilute k a c = dilute k b d) :
    entropy a - entropy b ≤ mixingBound k + k * (entropy d - entropy c) := by
  have h₁ := entropy_mix_ge (toI (1 + k)⁻¹) a c
  have h₂ := entropy_mix_le (toI (1 + k)⁻¹) b d
  rw [dilute, dilute] at h
  rw [h] at h₁
  rw [coe_symm_eq, coe_toI_inv hk] at h₁ h₂
  have h1k : 0 < 1 + k := by linarith
  have key : (1 + k)⁻¹ * (entropy a - entropy b) ≤
      binEntropy (1 + k)⁻¹ + (1 - (1 + k)⁻¹) * (entropy d - entropy c) := by
    nlinarith
  have hk' : (1 + k) * (1 - (1 + k)⁻¹) = k := by field_simp; ring
  calc entropy a - entropy b = (1 + k) * ((1 + k)⁻¹ * (entropy a - entropy b)) := by
        field_simp
    _ ≤ (1 + k) * (binEntropy (1 + k)⁻¹ + (1 - (1 + k)⁻¹) * (entropy d - entropy c)) := by
        gcongr
    _ = mixingBound k + k * (entropy d - entropy c) := by
        rw [mixingBound, mul_add, ← mul_assoc, hk']

/-! ### Dilutions and finite mixtures -/

/-- A larger dilution also hides the difference. -/
lemma Hides.mono {k k' : ℝ} (hk : 0 ≤ k) (hkk' : k ≤ k') {a b : X} (h : Hides k a b) :
    Hides k' a b := by
  obtain ⟨c, d, h⟩ := h
  rcases hk.eq_or_lt with rfl | hk0
  · simp only [dilute_zero] at h
    subst h
    exact ⟨a, a, rfl⟩
  have hk'0 : 0 < k' := hk0.trans_le hkk'
  set t : I := toI (k / k')
  have ht : (t : ℝ) = k / k' := coe_toI (by positivity) ((div_le_one hk'0).2 hkk')
  refine ⟨mix t c a, mix t d a, linearExtension_of_injective ?_⟩
  have hx := congrArg (fun x ↦ (1 + k) • LinearExtension.of ℝ x) h
  simp only [smul_of_dilute hk] at hx
  refine smul_right_injective _ (by positivity : (1 + k') ≠ 0) ?_
  simp only [smul_of_dilute (hk.trans hkk'), of_mix, coe_symm_eq, ht]
  have e : k' * (k / k') = k := by field_simp
  have e' : k' * (1 - k / k') = k' - k := by field_simp
  simp only [smul_add, smul_smul, e, e']
  linear_combination (norm := module) hx

/-- Finite mixtures that agree on the support agree. -/
lemma finMix_congr_fun {ι : Type*} (p : ι → ℝ) {e e' : ι → X} (s : Finset ι)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : 0 < ∑ i ∈ s, p i) (h : ∀ i ∈ s, e i = e' i) :
    finMix p e s hp hs = finMix p e' s hp hs := by
  refine linearExtension_of_injective ?_
  rw [of_finMix, of_finMix]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

/-! ### The mixing entropy of a finite mixture -/

variable {ι : Type*}

/-- The mixing entropy `χ(q; e) = S(Σᵢ qᵢ eᵢ) - Σᵢ qᵢ S(eᵢ)` of the finite mixture with
weights `qᵢ / Σⱼ qⱼ`, `i ∈ s`. -/
def finMixingEntropy (q : ι → ℝ) (e : ι → X) (s : Finset ι) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : 0 < ∑ i ∈ s, q i) : ℝ :=
  entropy (finMix q e s hq hs) - ∑ i ∈ s, q i / (∑ j ∈ s, q j) * entropy (e i)

/-- `K H(x / K) = Σᵢ η(xᵢ) - η(K)` for `K = Σᵢ xᵢ`, `xᵢ ≥ 0`, `η(x) = -x log x`; both sides
vanish for `K = 0`. -/
lemma mul_sum_negMulLog_div {s : Finset ι} {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) * ∑ i ∈ s, negMulLog (x i / ∑ j ∈ s, x j) =
      ∑ i ∈ s, negMulLog (x i) - negMulLog (∑ i ∈ s, x i) := by
  rcases (Finset.sum_nonneg hx).eq_or_lt with hK | hK
  · have h0 : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).1 hK.symm
    have h1 : ∑ i ∈ s, negMulLog (x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [h0 i hi, negMulLog_zero]
    rw [h1, ← hK]
    simp
  set K := ∑ i ∈ s, x i with hKdef
  clear_value K
  have h : ∀ i ∈ s, K * negMulLog (x i / K) = negMulLog (x i) + x i * log K := by
    intro i hi
    rcases (hx i hi).eq_or_lt with h0 | h0
    · simp [← h0]
    rw [negMulLog, negMulLog, log_div h0.ne' hK.ne']
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← hKdef, negMulLog]
  ring

/-- The core of Theorem 9: the bound for dilutions `kᵢ` that hide the differences, with
`K = Σᵢ qᵢ kᵢ > 0`. -/
private lemma finMixingEntropy_sub_le_of_dilute_eq [DecidableEq ι] {s : Finset ι}
    {q : ι → ℝ} (hq : ∀ i ∈ s, 0 < q i) (hq1 : ∑ i ∈ s, q i = 1) (a b c d : ι → X)
    {k : ι → ℝ} (hk : ∀ i ∈ s, 0 ≤ k i)
    (hcd : ∀ i ∈ s, dilute (k i) (a i) (c i) = dilute (k i) (b i) (d i))
    (hK : 0 < ∑ i ∈ s, q i * k i) :
    finMixingEntropy q a s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) -
        finMixingEntropy q b s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) ≤
      mixingBound (∑ i ∈ s, q i * k i) +
        (∑ i ∈ s, negMulLog (q i * k i) - negMulLog (∑ i ∈ s, q i * k i)) +
        ∑ i ∈ s, q i * mixingBound (k i) := by
  set K := ∑ i ∈ s, q i * k i with hKdef
  set w : ι → ℝ := fun i ↦ q i * k i with hw
  -- the components with a positive dilution
  set t := s.filter fun i ↦ 0 < k i with ht
  have hzero : ∀ i ∈ s, i ∉ t → k i = 0 := fun i hi hit ↦
    le_antisymm (not_lt.1 fun h ↦ hit (Finset.mem_filter.2 ⟨hi, h⟩)) (hk i hi)
  have hab : ∀ i ∈ s, i ∉ t → a i = b i := fun i hi hit ↦ by
    simpa [hzero i hi hit] using hcd i hi
  have hwt : ∀ i ∈ t, 0 < w i := fun i hi ↦
    mul_pos (hq i (Finset.mem_filter.1 hi).1) (Finset.mem_filter.1 hi).2
  have hsum_t : ∀ f : ι → ℝ, (∀ i ∈ s, i ∉ t → f i = 0) → ∑ i ∈ t, f i = ∑ i ∈ s, f i :=
    fun f hf ↦ Finset.sum_subset (Finset.filter_subset _ _) hf
  have hKt : ∑ i ∈ t, w i = K := hsum_t w fun i hi hit ↦ by simp [hw, hzero i hi hit]
  have htne : t.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hKt
    linarith
  have hs1 : (0 : ℝ) < ∑ i ∈ s, q i := hq1 ▸ one_pos
  -- the four mixtures
  set A := finMix q a s (fun i hi ↦ (hq i hi).le) hs1
  set B := finMix q b s (fun i hi ↦ (hq i hi).le) hs1
  set C := finMix w c t (fun i hi ↦ (hwt i hi).le) (Finset.sum_pos hwt htne)
  set D := finMix w d t (fun i hi ↦ (hwt i hi).le) (Finset.sum_pos hwt htne)
  -- `A ⊕_K C = B ⊕_K D`: both are the mixture of the common mixtures `xᵢ`
  have hAC : ∀ (a c : ι → X),
      (1 + K) • LinearExtension.of ℝ (dilute K (finMix q a s (fun i hi ↦ (hq i hi).le) hs1)
        (finMix w c t (fun i hi ↦ (hwt i hi).le) (Finset.sum_pos hwt htne))) =
      ∑ i ∈ s, q i • ((1 + k i) • LinearExtension.of ℝ (dilute (k i) (a i) (c i))) := by
    intro a c
    have hR : ∑ i ∈ s, q i • ((1 + k i) • LinearExtension.of ℝ (dilute (k i) (a i) (c i))) =
        ∑ i ∈ s, q i • (LinearExtension.of ℝ (a i) + k i • LinearExtension.of ℝ (c i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [smul_of_dilute (hk i hi)]
    rw [hR, smul_of_dilute hK.le, of_finMix, of_finMix, hq1, hKt, Finset.smul_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [← Finset.sum_subset (show t ⊆ s from Finset.filter_subset _ _) fun i hi hit ↦ by
        simp [hzero i hi hit]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, mul_div_cancel₀ _ hK.ne']
  have hACBD : dilute K A C = dilute K B D := by
    refine linearExtension_of_injective (smul_right_injective _ (by positivity : (1 + K) ≠ 0) ?_)
    simp only [A, B, C, D, hAC]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcd i hi]
  have h8 := entropy_sub_entropy_le_of_dilute_eq hK.le hACBD
  have hD := entropy_finMix_le w d htne hwt
  have hC := sum_mul_entropy_le_entropy_finMix w c htne hwt
  rw [mixBound, hKt] at hD
  rw [hKt] at hC
  have hrev : ∀ i ∈ t, w i * (entropy (d i) - entropy (c i)) ≤
      q i * mixingBound (k i) + q i * (entropy (a i) - entropy (b i)) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).1
    have := entropy_sub_entropy_le_of_dilute_eq (hk i hi') (hcd i hi').symm
    have hqi := (hq i hi').le
    simp only [hw]
    nlinarith [mul_le_mul_of_nonneg_left this hqi]
  have hKD : K * (entropy D - entropy C) ≤
      K * ∑ i ∈ t, negMulLog (w i / K) + ∑ i ∈ t, w i * (entropy (d i) - entropy (c i)) := by
    have e : ∀ f : ι → ℝ, K * ∑ i ∈ t, w i / K * f i = ∑ i ∈ t, w i * f i := fun f ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    have := e (fun i ↦ entropy (d i))
    have := e (fun i ↦ entropy (c i))
    simp only [mul_sub, Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_left hD hK.le, mul_le_mul_of_nonneg_left hC hK.le]
  have hH : K * ∑ i ∈ t, negMulLog (w i / K) =
      ∑ i ∈ s, negMulLog (q i * k i) - negMulLog K := by
    have := mul_sum_negMulLog_div (s := t) (x := w) fun i hi ↦ (hwt i hi).le
    rw [hKt] at this
    rw [this, hsum_t (fun i ↦ negMulLog (w i)) fun i hi hit ↦ by simp [hw, hzero i hi hit]]
  have hφ : ∑ i ∈ t, q i * mixingBound (k i) = ∑ i ∈ s, q i * mixingBound (k i) :=
    hsum_t _ fun i hi hit ↦ by simp [hzero i hi hit]
  have hS : ∑ i ∈ t, q i * (entropy (a i) - entropy (b i)) =
      ∑ i ∈ s, q i * (entropy (a i) - entropy (b i)) :=
    hsum_t _ fun i hi hit ↦ by simp [hab i hi hit]
  have hsum := Finset.sum_le_sum hrev
  rw [Finset.sum_add_distrib, hφ, hS] at hsum
  simp only [finMixingEntropy, hq1, div_one]
  change entropy A - _ - (entropy B - _) ≤ _
  simp only [mul_sub, Finset.sum_sub_distrib] at hS hsum hKD ⊢
  linarith

/-- Theorem 9 of the note, first inequality: with `kᵢ = D(aᵢ, bᵢ)`, `K = Σᵢ qᵢ kᵢ` and
`q'ᵢ = qᵢ kᵢ / K`, `χ(q; a) - χ(q; b) ≤ φ(K) + K H(q') + Σᵢ qᵢ φ(kᵢ)`. For `K = 0` the middle
term is zero. -/
theorem finMixingEntropy_sub_le {s : Finset ι} {q : ι → ℝ} (hq : ∀ i ∈ s, 0 < q i)
    (hq1 : ∑ i ∈ s, q i = 1) (a b : ι → X) :
    finMixingEntropy q a s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) -
        finMixingEntropy q b s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) ≤
      mixingBound (∑ i ∈ s, q i * mixingDistance (a i) (b i)) +
        (∑ i ∈ s, q i * mixingDistance (a i) (b i)) *
          ∑ i ∈ s, negMulLog (q i * mixingDistance (a i) (b i) /
            ∑ j ∈ s, q j * mixingDistance (a j) (b j)) +
        ∑ i ∈ s, q i * mixingBound (mixingDistance (a i) (b i)) := by
  classical
  rw [mul_sum_negMulLog_div fun i hi ↦ mul_nonneg (hq i hi).le (mixingDistance_nonneg _ _)]
  set k : ι → ℝ := fun i ↦ mixingDistance (a i) (b i) with hk
  have hk0 : ∀ i, 0 ≤ k i := fun i ↦ mixingDistance_nonneg _ _
  rcases (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hq i hi).le (hk0 i)).eq_or_lt with hK | hK
  · -- `K = 0`: the components agree
    have h0 : ∀ i ∈ s, k i = 0 := fun i hi ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        mul_nonneg (hq i hi).le (hk0 i)).1 hK.symm i hi)).resolve_left (hq i hi).ne'
    have hab : ∀ i ∈ s, a i = b i := fun i hi ↦ eq_of_mixingDistance_eq_zero (h0 i hi)
    have hL : finMixingEntropy q a s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) =
        finMixingEntropy q b s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) := by
      rw [finMixingEntropy, finMixingEntropy, finMix_congr_fun q s _ _ hab]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hab i hi]
    have h0' : ∀ i ∈ s, mixingDistance (a i) (b i) = 0 := h0
    rw [hL, sub_self, Finset.sum_eq_zero fun i hi ↦ by rw [h0' i hi, mul_zero],
      Finset.sum_eq_zero fun i hi ↦ by rw [h0' i hi, mul_zero, negMulLog_zero],
      Finset.sum_eq_zero fun i hi ↦ by rw [h0' i hi, mixingBound_zero, mul_zero]]
    simp
  -- dilutions `kₙᵢ` with `kᵢ ≤ kₙᵢ < kᵢ + 1/(n+1)` that hide the differences
  have hex : ∀ (n : ℕ) (i : ι), ∃ l ∈ Set.Icc (0 : ℝ) 1, l < k i + 1 / (n + 1) ∧
      Hides l (a i) (b i) := fun n i ↦
    exists_hides_lt (lt_add_of_pos_right (k i) (by positivity))
  choose l hl hlk hh using hex
  have hkl : ∀ n i, k i ≤ l n i := fun n i ↦ mixingDistance_le_of_hides (hl n i).1 (hh n i)
  choose c d hcd using hh
  have hlim : ∀ i, Tendsto (fun n ↦ l n i) atTop (𝓝 (k i)) := fun i ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ hkl n i)
      (fun n ↦ (hlk n i).le)
    simpa using (tendsto_const_nhds (x := k i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hKn : ∀ n, 0 < ∑ i ∈ s, q i * l n i := fun n ↦
    hK.trans_le (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hkl n i) (hq i hi).le)
  have hbound := fun n ↦ finMixingEntropy_sub_le_of_dilute_eq hq hq1 a b (c n) (d n)
    (fun i _ ↦ (hl n i).1) (fun i _ ↦ hcd n i) (hKn n)
  refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ hbound
  have hsum : Tendsto (fun n ↦ ∑ i ∈ s, q i * l n i) atTop (𝓝 (∑ i ∈ s, q i * k i)) :=
    tendsto_finsetSum _ fun i _ ↦ (hlim i).const_mul _
  refine (((continuousAt_mixingBound hK.le).tendsto.comp hsum).add
    ((tendsto_finsetSum _ fun i _ ↦
      (continuous_negMulLog.tendsto _).comp ((hlim i).const_mul _)).sub
      ((continuous_negMulLog.tendsto _).comp hsum))).add
    (tendsto_finsetSum _ fun i _ ↦
      ((continuousAt_mixingBound (hk0 i)).tendsto.comp (hlim i)).const_mul _)

/-- `K H(q') ≤ Σᵢ qᵢ kᵢ log (1/qᵢ)` for `K = Σᵢ qᵢ kᵢ`, `q'ᵢ = qᵢ kᵢ / K`. -/
lemma mul_sum_negMulLog_div_le {s : Finset ι} {q k : ι → ℝ} (hq : ∀ i ∈ s, 0 < q i)
    (hq1 : ∑ i ∈ s, q i = 1) (hk : ∀ i ∈ s, 0 ≤ k i) :
    (∑ i ∈ s, q i * k i) * ∑ i ∈ s, negMulLog (q i * k i / ∑ j ∈ s, q j * k j) ≤
      ∑ i ∈ s, q i * k i * log (q i)⁻¹ := by
  rw [mul_sum_negMulLog_div fun i hi ↦ mul_nonneg (hq i hi).le (hk i hi)]
  set K := ∑ i ∈ s, q i * k i with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hq i hi).le (hk i hi)
  -- termwise: `η(qᵢ kᵢ) - qᵢ kᵢ log (1/qᵢ) ≤ -qᵢ kᵢ log K + qᵢ K - qᵢ kᵢ`
  have hterm : ∀ i ∈ s, negMulLog (q i * k i) - q i * k i * log (q i)⁻¹ ≤
      -(q i * k i) * log K + q i * K - q i * k i := by
    intro i hi
    have hqi := hq i hi
    rcases (hk i hi).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [mul_zero, negMulLog_zero, zero_mul, sub_zero, neg_zero]
      positivity
    have hKpos : 0 < K := lt_of_lt_of_le (mul_pos hqi h0)
      (Finset.single_le_sum (f := fun i ↦ q i * k i)
        (fun j hj ↦ mul_nonneg (hq j hj).le (hk j hj)) hi)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hKpos h0)
    rw [log_div hKpos.ne' h0.ne'] at hlog
    have e : negMulLog (q i * k i) - q i * k i * log (q i)⁻¹ = -(q i * k i) * log (k i) := by
      rw [negMulLog, log_mul hqi.ne' h0.ne', log_inv]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlog (mul_pos hqi h0).le
    have e' : q i * k i * (K / k i - 1) = q i * K - q i * k i := by field_simp
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hq1, Finset.sum_neg_distrib, ← hKdef] at hsum
  rw [negMulLog]
  linarith

/-- Theorem 9 of the note, second inequality:
`χ(q; a) - χ(q; b) ≤ φ(K) + Σᵢ qᵢ φ(kᵢ) + Σᵢ qᵢ kᵢ log (1/qᵢ)`, with `kᵢ = D(aᵢ, bᵢ)` and
`K = Σᵢ qᵢ kᵢ`. -/
theorem finMixingEntropy_sub_le' {s : Finset ι} {q : ι → ℝ} (hq : ∀ i ∈ s, 0 < q i)
    (hq1 : ∑ i ∈ s, q i = 1) (a b : ι → X) :
    finMixingEntropy q a s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) -
        finMixingEntropy q b s (fun i hi ↦ (hq i hi).le) (hq1 ▸ one_pos) ≤
      mixingBound (∑ i ∈ s, q i * mixingDistance (a i) (b i)) +
        ∑ i ∈ s, q i * mixingBound (mixingDistance (a i) (b i)) +
        ∑ i ∈ s, q i * mixingDistance (a i) (b i) * log (q i)⁻¹ := by
  have h := finMixingEntropy_sub_le hq hq1 a b
  have h' := mul_sum_negMulLog_div_le hq hq1 fun i _ ↦ mixingDistance_nonneg (a i) (b i)
  linarith

end EnsembleSpace
