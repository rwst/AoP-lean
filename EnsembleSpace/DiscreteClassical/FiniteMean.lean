/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.InfiniteEntropy
public import EnsembleSpace.Refinement
import EnsembleSpace.MissingTail.Basic
import EnsembleSpace.MixtureEntropy
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantities with a finite mean

Remark 22 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the discrete
classical spaces. The book's example of `n` particles with the probability `6 / (π² n²)`, `n ≥ 1`,
has finite entropy, so the infinite mixture `∑ₙ pₙ δₙ` converges in `τ_S`, although the mean particle
number is infinite. To exclude it one has to require that the mean is finite.

Let `N ≥ 0` be a quantity, with the value `Nᵢ` for the outcome `i`. The distributions of finite
entropy and finite mean `⟨N⟩ = ∑ᵢ Nᵢ aᵢ`, with the coarsest topology that contains `τ_S` and makes
`⟨N⟩` continuous, are an ensemble space `FiniteMean w N`. The proof of Theorem 19 works for `⟨N⟩` as
for `S`: an infinite mixture converges if and only if both the entropies and the means of its partial
mixtures are bounded. The limit has the mean `∑ⱼ pⱼ ⟨N⟩(eⱼ)`, so the second condition says that this
series converges.

This space is mixture complete in the sense of Definition 14, where only the entropies of the partial
mixtures have to be bounded, exactly when `N` is bounded. If `N` is unbounded, there are outcomes
`iₖ` with `N ≥ 2ᵏ`. The mixture `∑ₖ 2⁻ᵏ δ_{iₖ}` has partial mixtures of at most two bits, but its mean
is infinite.

## Main definitions

* `EnsembleSpace.Weights.invSq`: the weights `6 / (π² n²)`, `n ≥ 1`.
* `EnsembleSpace.DiscreteClassical.FiniteMean w N`: the distributions of finite entropy and finite
  mean of `N`, an ensemble space.
* `EnsembleSpace.DiscreteClassical.FiniteMean.mean`: the mean of `N`.

## Main results

* `EnsembleSpace.DiscreteClassical.exists_hasMixture_not_summable_mean`: the mixture of the book's
  example converges in `τ_S`, to a distribution of infinite mean;
* `EnsembleSpace.DiscreteClassical.FiniteMean.exists_hasMixture_iff`: an infinite mixture converges
  in `FiniteMean w N` if and only if the entropies and the means of its partial mixtures are bounded;
* `EnsembleSpace.DiscreteClassical.FiniteMean.mixtureCompleteFor_mean`: the space is mixture
  complete relative to the entropy and the mean of `N`;
* `EnsembleSpace.DiscreteClassical.FiniteMean.exists_hasMixture_comp`,
  `EnsembleSpace.DiscreteClassical.FiniteMean.hasMixture_comp_equiv`,
  `EnsembleSpace.DiscreteClassical.FiniteMean.mixingDistance_partialMix_le_of_hasMixture`: the
  consequences of Theorem 15;
* `EnsembleSpace.DiscreteClassical.FiniteMean.mixtureComplete_iff`: `FiniteMean w N` is mixture
  complete if and only if `N` is bounded.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval
open scoped NNReal

namespace EnsembleSpace

/-! ### The weights `6 / (π² n²)` -/

namespace Weights

/-- The weights `6 / (π² n²)`, `n ≥ 1`, numbered from `0`. -/
def invSq : Weights where
  toFun j := 6 / (π ^ 2 * ((j : ℝ) + 1) ^ 2)
  pos j := by positivity
  hasSum := by
    have h := ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).mul_left (6 / π ^ 2)
    have hπ : π ^ 2 ≠ 0 := by positivity
    convert h using 1
    · ext j
      push_cast
      field_simp
    · simp [field]

lemma invSq_apply (j : ℕ) : invSq j = 6 / (π ^ 2 * ((j : ℝ) + 1) ^ 2) := rfl

/-- The weights `6 / (π² n²)` have finite Shannon entropy. -/
lemma summable_negMulLog_invSq : Summable fun j ↦ negMulLog (invSq j) := by
  -- `η(x) ≤ 4 x^(3/4)`, and `∑ n^(-3/2)` converges
  have hs : Summable fun j : ℕ ↦ 4 * (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    ((summable_nat_add_iff 1).2 (summable_nat_rpow_inv.2 (by norm_num))).mul_left 4
  refine .of_nonneg_of_le (fun j ↦ negMulLog_nonneg (invSq.nonneg j) (by
    simpa using invSq.sum_le_one {j})) (fun j ↦ ?_) hs
  have hp := invSq.pos j
  have hp₁ : invSq j ≤ 1 := by simpa using invSq.sum_le_one {j}
  have hn : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hle : invSq j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hπ : 6 ≤ π ^ 2 := by nlinarith [pi_gt_three]
    rw [invSq_apply, ← div_div, Nat.cast_succ, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 hπ)
  calc negMulLog (invSq j)
      = invSq j ^ (3 / 4 : ℝ) * -(log (invSq j) * invSq j ^ (1 / 4 : ℝ)) := by
        rw [mul_neg, mul_left_comm, ← rpow_add hp, negMulLog]
        norm_num [mul_comm]
    _ ≤ invSq j ^ (3 / 4 : ℝ) * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hp.le _)
        have := (abs_log_mul_self_rpow_lt (invSq j) (1 / 4) hp hp₁ (by norm_num)).le
        linarith [neg_abs_le (log (invSq j) * invSq j ^ (1 / 4 : ℝ))]
    _ ≤ ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (3 / 4 : ℝ) * 4 := by gcongr
    _ = 4 * (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul hn.le, mul_comm]
        norm_num

/-- The mean `∑ₙ n pₙ` of the weights `6 / (π² n²)` is infinite. -/
lemma not_summable_mul_invSq : ¬ Summable fun j ↦ ((j + 1 : ℕ) : ℝ) * invSq j := by
  have h : (fun j ↦ ((j + 1 : ℕ) : ℝ) * invSq j) = fun j ↦ 6 / π ^ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
    ext j
    rw [invSq_apply]
    push_cast
    field_simp
  rw [h, summable_mul_left_iff (by positivity)]
  exact fun h ↦ not_summable_natCast_inv ((summable_nat_add_iff 1).1 h)

end Weights

namespace DiscreteClassical

/-- **Remark 22**, the book's example: the infinite mixture of the ensembles of `n` particles with the
probabilities `6 / (π² n²)` converges in `τ_S`, but the mean particle number is infinite. -/
theorem exists_hasMixture_not_summable_mean :
    ∃ m : Distribution (1 : ℕ → Ioc (0 : ℝ) 1),
      Weights.invSq.HasMixture (fun j ↦ pointMass (j + 1)) m ∧ ¬ Summable fun n : ℕ ↦ (n : ℝ) * m n := by
  obtain ⟨m, hm⟩ := (exists_hasMixture_pointMass_iff (w := (1 : ℕ → Ioc (0 : ℝ) 1)) Weights.invSq
    (addRightEmbedding 1)).2 (by simpa using Weights.summable_negMulLog_invSq)
  refine ⟨m, hm, fun h ↦ Weights.not_summable_mul_invSq ?_⟩
  refine ((summable_nat_add_iff 1).2 h).congr fun j ↦ ?_
  rw [hasMixture_iff.1 hm, ← mixProb_pointMass (w := (1 : ℕ → Ioc (0 : ℝ) 1)) Weights.invSq
    (addRightEmbedding 1) j, addRightEmbedding_apply]

/-! ### The distributions of finite mean -/

variable {α : Type*}

/-- The distributions of finite mean of `N`, as a set of distributions of finite entropy. -/
def finiteMeans (w : α → Ioc (0 : ℝ) 1) (N : α → ℝ≥0) : Set (Distribution w) :=
  {a | Summable fun i ↦ (N i : ℝ) * a i}

/-- The distributions of finite entropy and finite mean of `N`. It is not reducible to a subtype of
`Distribution w`, whose topology is coarser. -/
def FiniteMean (w : α → Ioc (0 : ℝ) 1) (N : α → ℝ≥0) : Type _ := finiteMeans w N

variable {w : α → Ioc (0 : ℝ) 1} {N : α → ℝ≥0}

lemma isConvexSet_finiteMeans : IsConvexSet ℝ (finiteMeans w N) := by
  refine .of_convexCombPair_mem fun s t hs ht hst a ha b hb ↦ ?_
  rw [mix_eq_convexCombPair]
  refine ((Summable.mul_left s ha).add (Summable.mul_left t hb)).congr fun i ↦ ?_
  rw [mix_apply, coe_symm_eq, ← eq_sub_of_add_eq' hst]
  ring

namespace FiniteMean

instance : ConvexSpace ℝ (FiniteMean w N) := ConvexSpace.subtype _ isConvexSet_finiteMeans

/-- The distribution of the outcome. -/
def dist (a : FiniteMean w N) : Distribution w := a.1

lemma summable (a : FiniteMean w N) : Summable fun i ↦ (N i : ℝ) * dist a i := a.2

/-- The distribution `a` of finite mean. -/
def mk (a : Distribution w) (h : Summable fun i ↦ (N i : ℝ) * a i) : FiniteMean w N := ⟨a, h⟩

@[simp] lemma dist_mk (a : Distribution w) (h : Summable fun i ↦ (N i : ℝ) * a i) :
    dist (mk a h) = a := rfl

lemma dist_injective : Function.Injective (dist (w := w) (N := N)) := Subtype.val_injective

lemma dist_mix (t : I) (a b : FiniteMean w N) : dist (mix t a b) = mix t (dist a) (dist b) :=
  val_mix_subtype _ isConvexSet_finiteMeans t a b

/-- The mean of `N`. -/
def mean (a : FiniteMean w N) : ℝ := ∑' i, (N i : ℝ) * dist a i

lemma hasSum_mean (a : FiniteMean w N) : HasSum (fun i ↦ (N i : ℝ) * dist a i) (mean a) :=
  a.summable.hasSum

lemma mean_nonneg (a : FiniteMean w N) : 0 ≤ mean a :=
  tsum_nonneg fun i ↦ mul_nonneg (N i).2 ((dist a).nonneg i)

/-- The mean respects mixing. -/
lemma mean_mix (t : I) (a b : FiniteMean w N) :
    mean (mix t a b) = t * mean a + σ t * mean b := by
  refine (hasSum_mean _).unique ((((hasSum_mean a).mul_left (t : ℝ)).add
    ((hasSum_mean b).mul_left (σ t : ℝ))).congr_fun fun i ↦ ?_)
  rw [dist_mix, mix_apply]
  ring

/-- The coarsest topology that contains `τ_S` and makes the mean of `N` continuous. -/
instance : TopologicalSpace (FiniteMean w N) := .induced (fun a ↦ (dist a, mean a)) inferInstance

lemma isInducing : IsInducing fun a : FiniteMean w N ↦ (dist a, mean a) := ⟨rfl⟩

lemma continuous_dist : Continuous (dist (w := w) (N := N)) :=
  continuous_fst.comp isInducing.continuous

lemma continuous_mean : Continuous (mean (w := w) (N := N)) :=
  continuous_snd.comp isInducing.continuous

/-- Convergence is convergence in `τ_S` together with the convergence of the mean. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → FiniteMean w N} {a : FiniteMean w N} :
    Tendsto u l (𝓝 a) ↔ Tendsto (fun n ↦ dist (u n)) l (𝓝 (dist a)) ∧
      Tendsto (fun n ↦ mean (u n)) l (𝓝 (mean a)) := by
  rw [isInducing.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff']
  rfl

/-- The point mass `δᵢ`, of mean `Nᵢ`. -/
def point [DecidableEq α] (i : α) : FiniteMean w N :=
  mk (pointMass i) (summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    rw [pointMass_apply, ite_eq_right (by simpa using hj), mul_zero])

@[simp] lemma dist_point [DecidableEq α] (i : α) :
    dist (point (w := w) (N := N) i) = pointMass i := rfl

@[simp] lemma mean_point [DecidableEq α] (i : α) : mean (point (w := w) (N := N) i) = N i := by
  rw [mean, tsum_eq_single i fun j hj ↦ by simp [pointMass_apply, hj]]
  simp [pointMass_apply]

/-- The distributions of finite entropy and finite mean of `N`, with the topology of `τ_S` and the
mean, form an ensemble space. -/
instance instEnsembleSpace [Countable α] [Nonempty α] : EnsembleSpace (FiniteMean w N) :=
  have : Nonempty (FiniteMean w N) := by classical exact ⟨point (Classical.arbitrary α)⟩
  pullback dist dist_mix dist_injective mean (by
    simp only [mean_mix]
    have := continuous_mean (w := w) (N := N)
    fun_prop) isInducing

lemma entropy_eq [Countable α] [Nonempty α] (a : FiniteMean w N) :
    entropy a = weightedEntropy (dist a) := rfl

/-! ### Infinite mixtures -/

variable (p : Weights) (e : ℕ → FiniteMean w N)

lemma dist_partialMix (n : ℕ) :
    dist (p.partialMix e n) = p.partialMix (fun j ↦ dist (e j)) n := by
  refine Distribution.ext fun i ↦ ?_
  rw [partialMix_apply]
  exact map_finMix (F := fun a : FiniteMean w N ↦ dist a i)
    (fun t a b ↦ by rw [dist_mix, mix_apply]) e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

lemma mean_partialMix (n : ℕ) :
    mean (p.partialMix e n) = (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * mean (e j) :=
  map_finMix mean_mix e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

private lemma hasSum_row (j : ℕ) :
    HasSum (fun i ↦ p j * (N i * dist (e j) i)) (p j * mean (e j)) := (hasSum_mean (e j)).mul_left _

private lemma hasSum_column (i : α) : HasSum (fun j ↦ p j * (N i * dist (e j) i))
    (N i * mixProb p (fun j ↦ dist (e j)) i) :=
  ((hasSum_mixProb p (fun j ↦ dist (e j)) i).mul_left (N i : ℝ)).congr_fun fun j ↦ by ring

private lemma term_nonneg (j : ℕ) (i : α) : 0 ≤ p j * ((N i : ℝ) * dist (e j) i) :=
  mul_nonneg (p.nonneg j) (mul_nonneg (N i).2 ((dist (e j)).nonneg i))

private lemma summable_uncurry_iff :
    Summable (Function.uncurry fun j i ↦ p j * ((N i : ℝ) * dist (e j) i)) ↔
      Summable fun j ↦ p j * mean (e j) := by
  refine (summable_prod_of_nonneg fun q ↦ term_nonneg p e q.1 q.2).trans ?_
  simp only [(hasSum_row p e _).tsum_eq]
  exact and_iff_right fun j ↦ (hasSum_row p e j).summable

/-- The mixture `∑ⱼ pⱼ eⱼ` has a finite mean if and only if the series `∑ⱼ pⱼ ⟨N⟩(eⱼ)` converges. -/
lemma summable_mean_iff : (Summable fun i ↦ (N i : ℝ) * mixProb p (fun j ↦ dist (e j)) i) ↔
    Summable fun j ↦ p j * mean (e j) := by
  rw [← summable_uncurry_iff, ← (Equiv.prodComm α ℕ).summable_iff]
  refine .symm ((summable_prod_of_nonneg fun q ↦ term_nonneg p e q.2 q.1).trans ?_)
  simp only [(hasSum_column p e _).tsum_eq]
  exact and_iff_right fun i ↦ (hasSum_column p e i).summable

/-- If it is finite, the mean of the mixture `∑ⱼ pⱼ eⱼ` is `∑ⱼ pⱼ ⟨N⟩(eⱼ)`. -/
lemma tsum_mean_mixProb (h : Summable fun j ↦ p j * mean (e j)) :
    ∑' i, (N i : ℝ) * mixProb p (fun j ↦ dist (e j)) i = ∑' j, p j * mean (e j) := by
  have := ((summable_uncurry_iff p e).2 h).tsum_comm
  simpa only [(hasSum_row p e _).tsum_eq, (hasSum_column p e _).tsum_eq] using this

variable {p e}

/-- An infinite mixture converges to `m` if and only if it does in `τ_S`. The means of the partial
mixtures then converge by themselves to the mean of `m`, which is finite. -/
theorem hasMixture_iff {m : FiniteMean w N} :
    p.HasMixture e m ↔ p.HasMixture (fun j ↦ dist (e j)) (dist m) := by
  have hd : (fun n ↦ dist (p.partialMix e n)) = p.partialMix fun j ↦ dist (e j) :=
    funext (dist_partialMix p e)
  rw [Weights.HasMixture, tendsto_iff, hd]
  refine and_iff_left_of_imp fun h ↦ ?_
  have hm := DiscreteClassical.hasMixture_iff.1 h
  have hs : Summable fun j ↦ p j * mean (e j) :=
    (summable_mean_iff p e).1 (m.summable.congr fun i ↦ by rw [hm])
  have hmean : mean m = ∑' j, p j * mean (e j) := by
    rw [← tsum_mean_mixProb p e hs, mean]
    simp only [hm]
  rw [hmean]
  simp only [mean_partialMix]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).mul
    (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

variable (p e)

/-- An infinite mixture converges if and only if it converges in `τ_S` and the series `∑ⱼ pⱼ ⟨N⟩(eⱼ)`
of the means converges. -/
theorem exists_hasMixture_iff_summable_mean :
    (∃ m, p.HasMixture e m) ↔
      (∃ m, p.HasMixture (fun j ↦ dist (e j)) m) ∧ Summable fun j ↦ p j * mean (e j) := by
  refine ⟨fun ⟨m, h⟩ ↦ ?_, fun ⟨⟨m, h⟩, hs⟩ ↦ ?_⟩
  · have h' := hasMixture_iff.1 h
    exact ⟨⟨_, h'⟩, (summable_mean_iff p e).1 (m.summable.congr fun i ↦ by
      rw [DiscreteClassical.hasMixture_iff.1 h'])⟩
  · exact ⟨mk m (((summable_mean_iff p e).2 hs).congr fun i ↦ by
      rw [DiscreteClassical.hasMixture_iff.1 h]), hasMixture_iff.2 h⟩

/-- The means of the partial mixtures are bounded if and only if the series `∑ⱼ pⱼ ⟨N⟩(eⱼ)`
converges. -/
lemma bddAbove_mean_partialMix_iff :
    BddAbove (range fun n ↦ mean (p.partialMix e n)) ↔ Summable fun j ↦ p j * mean (e j) := by
  have h₀ (j : ℕ) : 0 ≤ p j * mean (e j) := mul_nonneg (p.nonneg j) (mean_nonneg _)
  refine ⟨fun ⟨B, hB⟩ ↦ summable_of_sum_range_le (c := B) h₀ fun n ↦ ?_, fun h ↦ ?_⟩
  · have h := hB ⟨n, rfl⟩
    simp only [mean_partialMix] at h
    have hs₀ : 0 ≤ ∑ j ∈ Finset.range (n + 1), p j * mean (e j) := Finset.sum_nonneg fun j _ ↦ h₀ j
    calc ∑ j ∈ Finset.range n, p j * mean (e j)
        ≤ ∑ j ∈ Finset.range (n + 1), p j * mean (e j) := by
          rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (h₀ n)
      _ ≤ (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * mean (e j) :=
          le_mul_of_one_le_left hs₀ ((one_le_inv₀ (p.P_pos n)).2 (p.P_le_one n))
      _ ≤ B := h
  · simp only [mean_partialMix]
    exact ((p.tendsto_P.inv₀ one_ne_zero).mul
      (h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).bddAbove_range

variable [Countable α] [Nonempty α]

/-- **Remark 22** of the note, discrete classical case: in the space of the distributions of finite
entropy and finite mean of `N`, an infinite mixture converges if and only if the entropies and the
means of its partial mixtures are bounded. -/
theorem exists_hasMixture_iff :
    (∃ m, p.HasMixture e m) ↔ BddAbove (range fun n ↦ entropy (p.partialMix e n)) ∧
      BddAbove (range fun n ↦ mean (p.partialMix e n)) := by
  rw [exists_hasMixture_iff_summable_mean, DiscreteClassical.exists_hasMixture_iff,
    bddAbove_mean_partialMix_iff]
  simp only [entropy_eq, dist_partialMix]

/-- **Remark 22** of the note: the space is mixture complete relative to the entropy and the mean of
`N`, for every `N ≥ 0`. -/
theorem mixtureCompleteFor_mean : MixtureCompleteFor (mean (w := w) (N := N)) :=
  fun p e h₁ _ h₂ _ ↦ (exists_hasMixture_iff p e).2 ⟨h₁, h₂⟩

variable {p e} {m : FiniteMean w N}

/-- Every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp (h : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' := by
  obtain ⟨⟨m, hm⟩, hs⟩ := (exists_hasMixture_iff_summable_mean p e).1 ⟨m, h⟩
  refine (exists_hasMixture_iff_summable_mean _ _).2
    ⟨DiscreteClassical.exists_hasMixture_comp hm f, ?_⟩
  refine ((hs.comp_injective f.injective).mul_left (∑' j, p (f j))⁻¹).congr fun k ↦ ?_
  exact (mul_assoc _ _ _).symm

/-- Every reordering of a convergent mixture converges to the same distribution. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e m) (s : ℕ ≃ ℕ) :
    (p.comp s.toEmbedding).HasMixture (e ∘ s) m :=
  hasMixture_iff.2 (DiscreteClassical.hasMixture_comp_equiv (hasMixture_iff.1 h) s)

/-- The partial mixtures of a convergent mixture converge also for the mixing distance, with
`D(mₙ, m) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture (h : p.HasMixture e m) (n : ℕ) :
    mixingDistance (p.partialMix e n) m ≤ 1 - p.P n := by
  obtain ⟨t, ht⟩ := exists_hasMixture_comp h (addRightEmbedding (n + 1))
  refine p.mixingDistance_partialMix_le_of_hasMixture_rest h n (t := t) (ht.congr fun k ↦ ?_)
  rw [Weights.partialMix_comp, Weights.partialMix_rest]

/-! ### Mixture completeness in the sense of Definition 14 -/

/-- If `N` is unbounded, some infinite mixture of point masses has partial mixtures of bounded entropy
and does not converge, because the mean of `N` would be infinite. -/
theorem not_mixtureComplete (hN : ¬ BddAbove (range N)) : ¬ MixtureComplete (FiniteMean w N) := by
  classical
  have hN' (k : ℕ) : ∃ i, (2 : ℝ≥0) ^ (k + 1) < N i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hN (2 ^ (k + 1))
    exact ⟨i, hi⟩
  choose i hi using hN'
  intro h
  -- the weights `2^{-(k + 1)}`, of two bits
  set p := MissingTail.Procedure.halving.toWeights
  have hp (k : ℕ) : p k = (1 / 2) ^ (k + 1) := rfl
  obtain ⟨s, hs, -⟩ := p.exists_tendsto_entropy_partialMix
    (fun k ↦ point (w := w) (N := N) (i k)) MissingTail.Procedure.halving.summable_negMulLog
    (by simp [entropy_eq])
  have hsum := ((exists_hasMixture_iff_summable_mean p _).1
    (h p _ hs.bddAbove_range hs.bddBelow_range)).2.tendsto_atTop_zero
  refine zero_lt_one.not_ge (ge_of_tendsto' hsum fun k ↦ ?_)
  have hk : (2 : ℝ) ^ (k + 1) ≤ N (i k) := mod_cast (hi k).le
  calc (1 : ℝ) = (1 / 2) ^ (k + 1) * 2 ^ (k + 1) := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
      rw [hp, mean_point]
      exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- The distributions of finite entropy and finite mean of `N` form a mixture complete space, in the
sense of Definition 14 of the note, if and only if `N` is bounded. -/
theorem mixtureComplete_iff : MixtureComplete (FiniteMean w N) ↔ BddAbove (range N) := by
  refine ⟨fun h ↦ by_contra fun hN ↦ not_mixtureComplete hN h, fun ⟨C, hC⟩ p e hS _ ↦ ?_⟩
  refine (exists_hasMixture_iff p e).2 ⟨hS, (C : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC ⟨i, rfl⟩))
    ((dist _).nonneg i)) (hasSum_mean _) ((dist _).hasSum.mul_left (C : ℝ))).trans_eq (mul_one _)

/-- The book's example does not converge if the mean particle number must be finite. -/
theorem not_exists_hasMixture_invSq :
    ¬ ∃ m : FiniteMean (1 : ℕ → Ioc (0 : ℝ) 1) (fun n ↦ (n : ℝ≥0)),
      Weights.invSq.HasMixture (fun j ↦ point (j + 1)) m := by
  rw [exists_hasMixture_iff_summable_mean]
  refine fun h ↦ Weights.not_summable_mul_invSq (h.2.congr fun j ↦ ?_)
  simp [mul_comm]

end FiniteMean

end DiscreteClassical

end EnsembleSpace
