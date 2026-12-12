/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.MixtureComplete

/-!
# The discrete classical spaces are mixture complete

Theorem 19 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
distributions on `α` of finite weighted entropy (`EnsembleSpace.DiscreteClassical.Basic`): an
infinite mixture `∑ⱼ pⱼ eⱼ` converges if and only if the entropies of its partial mixtures `mₙ` are
bounded. For the weight one this is the note's discrete classical case.

There is only one candidate for the limit, the distribution with the probabilities
`m(i) = ∑ⱼ pⱼ eⱼ(i)`. It always exists, but its entropy can be infinite, and the mixture converges
exactly when it is finite. The proof is the one of the note:

* every finite part of the series `S(m)` is a limit of finite parts of the series `S(mₙ)`. So if the
  `S(mₙ)` are bounded, then `S(m)` is finite, and in any case `S(m) ≤ lim inf S(mₙ)`;
* `m = Pₙ mₙ + (1 - Pₙ) tₙ`, where `tₙ` is the rest of the mixture, and `η(x) = -x log x` is concave,
  and non-negative on `[0, 1]`. Hence `Pₙ S(mₙ) ≤ S(m)`, and `S(mₙ) → S(m)` because `Pₙ → 1`.

The converse of "compact implies mixture complete"
(`EnsembleSpace.mixtureComplete_of_compactSpace`) fails here: if there are infinitely many outcomes,
the space is not compact, because the point masses have no cluster point.

## Main definitions

* `EnsembleSpace.DiscreteClassical.mixProb`: the probabilities `∑ⱼ pⱼ eⱼ(i)`.

## Main results

* `EnsembleSpace.DiscreteClassical.hasMixture_iff`: `∑ⱼ pⱼ eⱼ` converges to `m` if and only if
  `m(i) = ∑ⱼ pⱼ eⱼ(i)` for every outcome `i`;
* `EnsembleSpace.DiscreteClassical.exists_hasMixture_iff_summable`: it converges if and only if the
  distribution `∑ⱼ pⱼ eⱼ(i)` has finite entropy;
* `EnsembleSpace.DiscreteClassical.mixtureComplete`: the space is mixture complete;
* `EnsembleSpace.DiscreteClassical.exists_hasMixture_iff`: an infinite mixture converges if and only
  if the entropies of its partial mixtures are bounded;
* `EnsembleSpace.DiscreteClassical.not_compactSpace`: the space is not compact if there are
  infinitely many outcomes.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology

namespace EnsembleSpace.DiscreteClassical

variable {α : Type*} {w : α → Ioc (0 : ℝ) 1} (p : Weights) (e : ℕ → Distribution w)

/-! ### The probabilities of an infinite mixture -/

/-- The probabilities `∑ⱼ pⱼ eⱼ(i)` of the outcomes in the infinite mixture `∑ⱼ pⱼ eⱼ`. -/
def mixProb (i : α) : ℝ := ∑' j, p j * e j i

lemma hasSum_mixProb (i : α) : HasSum (fun j ↦ p j * e j i) (mixProb p e i) :=
  (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (p.nonneg j) ((e j).nonneg i))
    (fun j ↦ mul_le_of_le_one_right (p.nonneg j) ((e j).le_one i)) p.hasSum.summable).hasSum

lemma mixProb_nonneg (i : α) : 0 ≤ mixProb p e i :=
  tsum_nonneg fun j ↦ mul_nonneg (p.nonneg j) ((e j).nonneg i)

/-- The probabilities of an infinite mixture have the sum one. -/
lemma hasSum_mixProb_one : HasSum (mixProb p e) 1 := by
  have h (j : ℕ) : HasSum (fun i ↦ p j * e j i) (p j) := by simpa using (e j).hasSum.mul_left (p j)
  have hs : Summable fun q : ℕ × α ↦ p q.1 * e q.1 q.2 :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (p.nonneg q.1) ((e q.1).nonneg q.2)).2
      ⟨fun j ↦ (h j).summable, by simpa only [(h _).tsum_eq] using p.hasSum.summable⟩
  have h₁ : ∑' i, mixProb p e i = 1 := by
    rw [← p.hasSum.tsum_eq, ← tsum_congr fun j ↦ (h j).tsum_eq]
    exact hs.tsum_comm
  exact h₁ ▸ hs.prod_symm.prod.hasSum

lemma mixProb_le_one (i : α) : mixProb p e i ≤ 1 :=
  le_hasSum (hasSum_mixProb_one p e) i fun j _ ↦ mixProb_nonneg p e j

lemma partialMix_apply (n : ℕ) (i : α) :
    p.partialMix e n i = (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * e j i :=
  map_finMix (F := fun a : Distribution w ↦ a i) (fun t a b ↦ mix_apply t a b i) e
    Finset.nonempty_range_add_one fun j _ ↦ p.pos j

/-- The probabilities of the partial mixtures converge to those of the infinite mixture. -/
lemma tendsto_partialMix_apply (i : α) :
    Tendsto (fun n ↦ p.partialMix e n i) atTop (𝓝 (mixProb p e i)) := by
  simp only [partialMix_apply]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).mul
    ((hasSum_mixProb p e i).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- `Pₙ η(mₙ(i)) ≤ η(m(i))`: the mixture `m` contains `mₙ` with the weight `Pₙ`, and `η` is concave
and non-negative. -/
lemma P_mul_negMulLog_le (n : ℕ) (i : α) :
    p.P n * negMulLog (p.partialMix e n i) ≤ negMulLog (mixProb p e i) := by
  have hP := p.P_pos n
  have hQ : 0 < 1 - p.P n := sub_pos.2 (p.P_lt_one n)
  -- the rest `r = ∑_{j > n} pⱼ eⱼ(i)` lies between `0` and `1 - Pₙ`
  set r := mixProb p e i - ∑ j ∈ Finset.range (n + 1), p j * e j i with hr
  have hrs := (hasSum_nat_add_iff' (n + 1)).2 (hasSum_mixProb p e i)
  have hr₀ : 0 ≤ r := hrs.nonneg fun j ↦ mul_nonneg (p.nonneg _) ((e _).nonneg i)
  have hr₁ : r ≤ 1 - p.P n :=
    hasSum_le (fun j ↦ mul_le_of_le_one_right (p.nonneg _) ((e _).le_one i)) hrs
      ((hasSum_nat_add_iff' (n + 1)).2 p.hasSum)
  have hm : mixProb p e i = p.P n * p.partialMix e n i + (1 - p.P n) * ((1 - p.P n)⁻¹ * r) := by
    rw [partialMix_apply, mul_inv_cancel_left₀ hP.ne', mul_inv_cancel_left₀ hQ.ne', hr]
    ring
  have ht₀ : 0 ≤ (1 - p.P n)⁻¹ * r := mul_nonneg (inv_nonneg.2 hQ.le) hr₀
  have hc := concaveOn_negMulLog.2 ((p.partialMix e n).nonneg i) ht₀ hP.le hQ.le (by ring)
  simp only [smul_eq_mul, ← hm] at hc
  exact (le_add_of_nonneg_right (mul_nonneg hQ.le
    (negMulLog_nonneg ht₀ ((inv_mul_le_one₀ hQ).2 hr₁)))).trans hc

/-! ### Convergence -/

/-- Every finite part of the entropy of the mixture is a limit of finite parts of the entropies of
the partial mixtures. -/
lemma tendsto_sum_negMulLog_partialMix (s : Finset α) :
    Tendsto (fun n ↦ ∑ i ∈ s, (w i : ℝ) * negMulLog (p.partialMix e n i)) atTop
      (𝓝 (∑ i ∈ s, (w i : ℝ) * negMulLog (mixProb p e i))) :=
  tendsto_finsetSum s fun i _ ↦
    ((continuous_negMulLog.tendsto _).comp (tendsto_partialMix_apply p e i)).const_mul _

lemma sum_le_weightedEntropy (a : Distribution w) (s : Finset α) :
    ∑ i ∈ s, (w i : ℝ) * negMulLog (a i) ≤ weightedEntropy a :=
  sum_le_hasSum s (fun i _ ↦ entropyTerm_nonneg a i) (hasSum_weightedEntropy a)

/-- If the entropies of the partial mixtures are bounded, the mixture has finite entropy. -/
lemma summable_negMulLog_mixProb
    (h : BddAbove (range fun n ↦ weightedEntropy (p.partialMix e n))) :
    Summable fun i ↦ (w i : ℝ) * negMulLog (mixProb p e i) := by
  obtain ⟨B, hB⟩ := h
  refine summable_of_sum_le (c := B) (fun i ↦ mul_nonneg (weight_pos i).le
    (negMulLog_nonneg (mixProb_nonneg p e i) (mixProb_le_one p e i))) fun s ↦ ?_
  exact le_of_tendsto' (tendsto_sum_negMulLog_partialMix p e s) fun n ↦
    (sum_le_weightedEntropy _ s).trans (hB ⟨n, rfl⟩)

variable {p e}

/-- The entropies of the partial mixtures converge to the entropy of the mixture, if it is
finite. -/
lemma tendsto_weightedEntropy_partialMix {m : Distribution w} (hm : ∀ i, m i = mixProb p e i) :
    Tendsto (fun n ↦ weightedEntropy (p.partialMix e n)) atTop (𝓝 (weightedEntropy m)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨s, hs⟩ := ((hasSum_weightedEntropy m).eventually (lt_mem_nhds hy)).exists
    simp only [hm] at hs
    filter_upwards [(tendsto_sum_negMulLog_partialMix p e s).eventually (lt_mem_nhds hs)] with n hn
    exact hn.trans_le (sum_le_weightedEntropy _ s)
  · have hP : Tendsto (fun n ↦ (p.P n)⁻¹ * weightedEntropy m) atTop (𝓝 (weightedEntropy m)) := by
      simpa using (p.tendsto_P.inv₀ one_ne_zero).mul_const (weightedEntropy m)
    filter_upwards [hP.eventually (gt_mem_nhds hy)] with n hn
    refine lt_of_le_of_lt ((le_inv_mul_iff₀ (p.P_pos n)).2 ?_) hn
    refine hasSum_le (fun i ↦ ?_) ((hasSum_weightedEntropy (p.partialMix e n)).mul_left (p.P n))
      (hasSum_weightedEntropy m)
    rw [hm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (P_mul_negMulLog_le p e n i) (weight_pos i).le

/-- An infinite mixture converges to `m` if and only if `m` has the probabilities
`m(i) = ∑ⱼ pⱼ eⱼ(i)`. -/
theorem hasMixture_iff {m : Distribution w} :
    p.HasMixture e m ↔ ∀ i, m i = mixProb p e i := by
  refine ⟨fun h i ↦ tendsto_nhds_unique (((continuous_apply i).tendsto m).comp h)
    (tendsto_partialMix_apply p e i), fun h ↦ ?_⟩
  rw [Weights.HasMixture, isEmbedding_toProd.tendsto_nhds_iff, toProd, nhds_prod_eq,
    tendsto_prod_iff', tendsto_pi_nhds]
  exact ⟨fun i ↦ h i ▸ tendsto_partialMix_apply p e i, tendsto_weightedEntropy_partialMix h⟩

variable (p e)

/-- An infinite mixture converges if and only if the distribution with the probabilities
`∑ⱼ pⱼ eⱼ(i)` has finite entropy. -/
theorem exists_hasMixture_iff_summable :
    (∃ m, p.HasMixture e m) ↔ Summable fun i ↦ (w i : ℝ) * negMulLog (mixProb p e i) := by
  refine ⟨fun ⟨m, h⟩ ↦ m.summable.congr fun i ↦ by rw [hasMixture_iff.1 h i], fun h ↦ ?_⟩
  exact ⟨.ofFun (mixProb p e) (mixProb_nonneg p e) (hasSum_mixProb_one p e) h,
    hasMixture_iff.2 fun _ ↦ rfl⟩

/-! ### The space is not compact -/

variable (w) in
/-- If there are infinitely many outcomes, the space is not compact: a cluster point of the point
masses would give every outcome the probability zero. -/
theorem not_compactSpace [Infinite α] : ¬ CompactSpace (Distribution w) := by
  classical
  intro _
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map (pointMass (w := w)) cofinite)
  have h (i : α) : a i = 0 := by
    have h₀ : Tendsto (fun j ↦ pointMass (w := w) j i) cofinite (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [(finite_singleton i).compl_mem_cofinite] with j hj
        rw [pointMass_apply, ite_eq_right (Ne.symm hj)]
    exact eq_of_nhds_neBot <|
      (MapClusterPt.tendsto_comp ((continuous_apply i).tendsto a) ha).neBot.mono
        (inf_le_inf_left _ h₀)
  exact zero_ne_one (hasSum_zero.unique (a.hasSum.congr_fun fun i ↦ (h i).symm))

/-! ### Theorem 19 -/

variable [Countable α] [Nonempty α]

variable (w) in
/-- **Theorem 19** of the note, discrete classical case: the distributions of finite weighted
entropy form a mixture complete ensemble space. -/
theorem mixtureComplete : MixtureComplete (Distribution w) := fun p e h _ ↦
  (exists_hasMixture_iff_summable p e).2 (summable_negMulLog_mixProb p e h)

/-- **Theorem 19** of the note, discrete classical case: an infinite mixture converges if and only
if the entropies of its partial mixtures are bounded. -/
theorem exists_hasMixture_iff :
    (∃ m, p.HasMixture e m) ↔ BddAbove (range fun n ↦ weightedEntropy (p.partialMix e n)) :=
  p.exists_hasMixture_iff (mixtureComplete w) weightedEntropy_nonneg e

/-! ### Theorem 15 for the discrete classical spaces

Parts (c) and (d) hold in every ensemble space for which the submixtures converge, see
`EnsembleSpace.Weights.eq_mix_of_hasMixture_comp` and
`EnsembleSpace.Weights.HasMixture.tendsto_entropy`. -/

variable {p e} {m : Distribution w}

/-- Every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp (h : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' :=
  p.exists_hasMixture_comp (mixtureComplete w) weightedEntropy_nonneg h f

/-- Every reordering of a convergent mixture converges to the same distribution. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e m) (σ : ℕ ≃ ℕ) :
    (p.comp σ.toEmbedding).HasMixture (e ∘ σ) m :=
  p.hasMixture_comp_equiv (mixtureComplete w) weightedEntropy_nonneg h σ

/-- The partial mixtures of a convergent mixture converge also for the mixing distance, with
`D(mₙ, m) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture (h : p.HasMixture e m) (n : ℕ) :
    mixingDistance (p.partialMix e n) m ≤ 1 - p.P n :=
  p.mixingDistance_partialMix_le_of_hasMixture (mixtureComplete w) weightedEntropy_nonneg h n

end EnsembleSpace.DiscreteClassical
