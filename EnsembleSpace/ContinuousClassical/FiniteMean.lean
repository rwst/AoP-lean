/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.InfiniteMixture
public import EnsembleSpace.Refinement
import EnsembleSpace.Submodel
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ForMathlib.MeasureTheory.Integral.Fatou
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quantities with a finite mean, continuous classical case

Remark 22 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the continuous
classical space. Let `N ≥ 0` be a measurable function on the phase space `Ω`, for instance the energy.
The probability densities `ρ` of finite entropy and finite mean `⟨N⟩ = ∫ N ρ dμ`, with the coarsest
topology that contains `τ_S` and makes `⟨N⟩` continuous, are an ensemble space `FiniteMean μ N`.

An infinite mixture converges in this space if and only if it converges in `τ_S` and the means of its
partial mixtures are bounded. As in the discrete case this gives the consequences of Theorem 15.

In the discrete case bounded entropies and bounded means suffice for the convergence. Here they
suffice if

`∫ e^(-β N) dμ < ∞` for some `β > 0`.

If `N` is the energy, this is the partition function at the inverse temperature `β`. The reason is the
bound `S(ρ) ≤ β ⟨N⟩ + ∫ e^(-β N) dμ - 1`, which holds in the same way for the positive part of the
entropy: broad densities, which are what makes Example 20 fail, have a large mean of `N`. That the
condition is also necessary is proved in `EnsembleSpace.ContinuousClassical.FiniteMeanComplete`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.FiniteMean μ N`: the densities of finite entropy and finite mean
  of `N`, an ensemble space.
* `EnsembleSpace.ContinuousClassical.FiniteMean.mean`: the mean of `N`.

## Main results

* `EnsembleSpace.ContinuousClassical.FiniteMean.exists_hasMixture_iff`: an infinite mixture converges
  if and only if it converges in `τ_S` and the means of its partial mixtures are bounded;
* `EnsembleSpace.ContinuousClassical.FiniteMean.exists_hasMixture_comp`,
  `EnsembleSpace.ContinuousClassical.FiniteMean.hasMixture_comp_equiv`,
  `EnsembleSpace.ContinuousClassical.FiniteMean.mixingDistance_partialMix_le_of_hasMixture`: the
  consequences of Theorem 15;
* `EnsembleSpace.ContinuousClassical.FiniteMean.entropy_le`: `S ≤ β ⟨N⟩ + ∫ e^(-β N) dμ - 1`;
* `EnsembleSpace.ContinuousClassical.FiniteMean.exists_hasMixture_iff_of_integrable`,
  `EnsembleSpace.ContinuousClassical.FiniteMean.mixtureCompleteFor_mean`: if `∫ e^(-β N) dμ < ∞` for
  some `β > 0`, bounded entropies and bounded means suffice for the convergence.
-/

@[expose] public noncomputable section

open Convexity Filter MeasureTheory Real Set Topology unitInterval
open scoped ENNReal NNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The densities of finite mean of `N`, as a set of densities of finite entropy. -/
def finiteMeans (μ : Measure Ω) (N : Ω → ℝ≥0) : Set (Density μ) :=
  {a | Integrable (fun x ↦ (N x : ℝ) * a x) μ}

/-- The probability densities of finite entropy and finite mean of `N`. It is not reducible to a
subtype of `Density μ`, whose topology is coarser. -/
def FiniteMean (μ : Measure Ω) (N : Ω → ℝ≥0) : Type _ := finiteMeans μ N

variable {μ : Measure Ω} {N : Ω → ℝ≥0}

private lemma mul_mix_ae (N : Ω → ℝ≥0) (t : I) (a b : Density μ) :
    (fun x ↦ (N x : ℝ) * mix t a b x) =ᵐ[μ]
      fun x ↦ t * ((N x : ℝ) * a x) + σ t * ((N x : ℝ) * b x) := by
  filter_upwards [mix_ae t a b] with x hx
  rw [hx]
  ring

lemma isConvexSet_finiteMeans : IsConvexSet ℝ (finiteMeans μ N) := by
  refine .of_convexCombPair_mem fun s t hs ht hst a ha b hb ↦ ?_
  rw [mix_eq_convexCombPair]
  exact ((ha.const_mul _).add (hb.const_mul _)).congr (mul_mix_ae N _ a b).symm

namespace FiniteMean

instance : ConvexSpace ℝ (FiniteMean μ N) := ConvexSpace.subtype _ isConvexSet_finiteMeans

/-- The density. -/
def dens (a : FiniteMean μ N) : Density μ := a.1

lemma integrable (a : FiniteMean μ N) : Integrable (fun x ↦ (N x : ℝ) * dens a x) μ := a.2

/-- The density `a` of finite mean. -/
def mk (a : Density μ) (h : Integrable (fun x ↦ (N x : ℝ) * a x) μ) : FiniteMean μ N := ⟨a, h⟩

@[simp] lemma dens_mk (a : Density μ) (h : Integrable (fun x ↦ (N x : ℝ) * a x) μ) :
    dens (mk a h) = a := rfl

lemma dens_injective : Function.Injective (dens (μ := μ) (N := N)) := Subtype.val_injective

lemma dens_mix (t : I) (a b : FiniteMean μ N) : dens (mix t a b) = mix t (dens a) (dens b) :=
  val_mix_subtype _ isConvexSet_finiteMeans t a b

/-- The mean of `N`. -/
def mean (a : FiniteMean μ N) : ℝ := ∫ x, (N x : ℝ) * dens a x ∂μ

lemma mul_dens_nonneg (a : FiniteMean μ N) : 0 ≤ᵐ[μ] fun x ↦ (N x : ℝ) * dens a x := by
  filter_upwards [(dens a).nonneg] with x hx using mul_nonneg (N x).2 hx

lemma mean_nonneg (a : FiniteMean μ N) : 0 ≤ mean a := integral_nonneg_of_ae (mul_dens_nonneg a)

/-- The mean respects mixing. -/
lemma mean_mix (t : I) (a b : FiniteMean μ N) :
    mean (mix t a b) = t * mean a + σ t * mean b := by
  rw [mean, dens_mix, integral_congr_ae (mul_mix_ae N t (dens a) (dens b)),
    integral_add (a.integrable.const_mul _) (b.integrable.const_mul _), integral_const_mul,
    integral_const_mul]
  rfl

/-- The coarsest topology that contains `τ_S` and makes the mean of `N` continuous. -/
instance : TopologicalSpace (FiniteMean μ N) := .induced (fun a ↦ (dens a, mean a)) inferInstance

lemma isInducing : IsInducing fun a : FiniteMean μ N ↦ (dens a, mean a) := ⟨rfl⟩

lemma continuous_dens : Continuous (dens (μ := μ) (N := N)) :=
  continuous_fst.comp isInducing.continuous

lemma continuous_mean : Continuous (mean (μ := μ) (N := N)) :=
  continuous_snd.comp isInducing.continuous

/-- Convergence is convergence in `τ_S` together with the convergence of the mean. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → FiniteMean μ N} {a : FiniteMean μ N} :
    Tendsto u l (𝓝 a) ↔ Tendsto (fun n ↦ dens (u n)) l (𝓝 (dens a)) ∧
      Tendsto (fun n ↦ mean (u n)) l (𝓝 (mean a)) := by
  rw [isInducing.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff']
  rfl

/-! ### Uniform distributions -/

section Uniform

variable [hN : Fact (Measurable N)]

include hN in
lemma aestronglyMeasurable : AEStronglyMeasurable (fun x ↦ (N x : ℝ)) μ :=
  (measurable_coe_nnreal_real.comp hN.out).aestronglyMeasurable

variable {s : Set Ω} (hs : MeasurableSet s) (h₀ : μ s ≠ 0) (hT : μ s ≠ ∞) {C : ℝ≥0}
  (hC : ∀ x ∈ s, N x ≤ C)

include hN hC in
lemma integrable_mul_uniform :
    Integrable (fun x ↦ (N x : ℝ) * ContinuousClassical.uniform s hs h₀ hT x) μ := by
  refine ((uniform s hs h₀ hT).integrable.const_mul (C : ℝ)).mono'
    (aestronglyMeasurable.mul (uniform s hs h₀ hT).integrable.1) ?_
  filter_upwards [uniform_ae hs h₀ hT, (uniform s hs h₀ hT).nonneg] with x hx hx₀
  refine (norm_of_nonneg (mul_nonneg (N x).2 hx₀)).trans_le ?_
  by_cases hxs : x ∈ s
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC x hxs)) hx₀
  · simp [hx, hxs]

/-- The uniform distribution on a set of finite non-zero volume on which `N` is bounded. -/
def uniform : FiniteMean μ N :=
  mk (ContinuousClassical.uniform s hs h₀ hT) (integrable_mul_uniform hs h₀ hT hC)

@[simp] lemma dens_uniform : dens (uniform hs h₀ hT hC) = ContinuousClassical.uniform s hs h₀ hT :=
  rfl

lemma mean_uniform_le : mean (uniform hs h₀ hT hC) ≤ C := by
  have h : ∫ x, (C : ℝ) * ContinuousClassical.uniform s hs h₀ hT x ∂μ = C := by
    rw [integral_const_mul, Density.integral_eq_one, mul_one]
  refine (integral_mono_ae (FiniteMean.integrable _)
    ((ContinuousClassical.uniform s hs h₀ hT).integrable.const_mul (C : ℝ)) ?_).trans_eq h
  filter_upwards [uniform_ae hs h₀ hT, (ContinuousClassical.uniform s hs h₀ hT).nonneg] with x hx hx₀
  rw [dens_uniform]
  by_cases hxs : x ∈ s
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC x hxs)) hx₀
  · simp [hx, hxs]

lemma le_mean_uniform {c : ℝ} (hc : ∀ x ∈ s, c ≤ N x) : c ≤ mean (uniform hs h₀ hT hC) := by
  have h : ∫ x, c * ContinuousClassical.uniform s hs h₀ hT x ∂μ = c := by
    rw [integral_const_mul, Density.integral_eq_one, mul_one]
  refine h.symm.trans_le (integral_mono_ae
    ((ContinuousClassical.uniform s hs h₀ hT).integrable.const_mul c) (FiniteMean.integrable _) ?_)
  filter_upwards [uniform_ae hs h₀ hT, (ContinuousClassical.uniform s hs h₀ hT).nonneg] with x hx hx₀
  rw [dens_uniform]
  by_cases hxs : x ∈ s
  · exact mul_le_mul_of_nonneg_right (hc x hxs) hx₀
  · simp [hx, hxs]

variable (μ N) in
include hN in
/-- There is a set of finite non-zero volume on which `N` is bounded. -/
lemma exists_bounded_set [SigmaFinite μ] [NeZero μ] :
    ∃ (s : Set Ω) (C : ℝ≥0), MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ ∧ ∀ x ∈ s, N x ≤ C := by
  have hm (n : ℕ) : MeasurableSet (spanningSets μ n ∩ {x | N x ≤ n}) :=
    (measurableSet_spanningSets μ n).inter (measurableSet_le hN.out measurable_const)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (spanningSets μ n ∩ {x | N x ≤ n}) ≠ 0 := by
    by_contra! h
    refine NeZero.ne μ (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ ↦ ?_)
      (measure_iUnion_null h)))
    obtain ⟨k, hk⟩ := exists_nat_ge (N x)
    have hx : x ∈ ⋃ n, spanningSets μ n := iUnion_spanningSets μ ▸ mem_univ x
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨max j k, monotone_spanningSets μ (le_max_left j k) hj, ?_⟩
    exact hk.trans (by exact_mod_cast le_max_right j k)
  exact ⟨_, n, hm n, hn, ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne
    (measure_mono inter_subset_left), fun x hx ↦ hx.2⟩

instance [SigmaFinite μ] [NeZero μ] : Nonempty (FiniteMean μ N) :=
  let ⟨_, _, hs, h₀, hT, hC⟩ := exists_bounded_set μ N
  ⟨uniform hs h₀ hT hC⟩

end Uniform

/-! ### Infinite mixtures -/

variable (p : Weights) (e : ℕ → FiniteMean μ N)

lemma dens_partialMix (n : ℕ) :
    dens (p.partialMix e n) = p.partialMix (fun j ↦ dens (e j)) n := by
  refine Density.toL1_injective ?_
  rw [toL1_partialMix]
  exact map_finMix_smul (F := fun a : FiniteMean μ N ↦ (dens a).toL1)
    (fun t a b ↦ by rw [dens_mix, toL1_mix]) e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

lemma mean_partialMix (n : ℕ) :
    mean (p.partialMix e n) = (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * mean (e j) :=
  map_finMix mean_mix e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

/-- The means of the partial mixtures are bounded if and only if the mean of the density
`∑ⱼ pⱼ ρⱼ` is finite. -/
lemma bddAbove_mean_partialMix_iff :
    BddAbove (range fun n ↦ mean (p.partialMix e n)) ↔
      Integrable (fun x ↦ (N x : ℝ) * mixL1 p (fun j ↦ dens (e j)) x) μ := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun h ↦ ⟨∫ x, (N x : ℝ) * ((p 0)⁻¹ * mixL1 p (fun j ↦ dens (e j)) x) ∂μ,
    ?_⟩⟩
  · refine integrable_of_tendsto_ae_of_integral_le (fun n ↦ (p.partialMix e n).integrable)
      (fun n ↦ mul_dens_nonneg _) (fun n ↦ hB ⟨n, rfl⟩) ?_
    filter_upwards [tendsto_partialMix_ae p fun j ↦ dens (e j)] with x hx
    simp only [dens_partialMix]
    exact hx.const_mul _
  · rintro _ ⟨n, rfl⟩
    refine integral_mono_ae (FiniteMean.integrable _) ((h.const_mul (p 0)⁻¹).congr
      (.of_forall fun x ↦ by ring)) ?_
    filter_upwards [partialMix_le_ae p fun j ↦ dens (e j)] with x hx
    rw [dens_partialMix]
    exact mul_le_mul_of_nonneg_left (hx n) (N x).2

variable {p e}

/-- An infinite mixture converges to `m` if and only if it does in `τ_S`. The means of the partial
mixtures then converge by themselves to the mean of `m`, which is finite. -/
theorem hasMixture_iff {m : FiniteMean μ N} :
    p.HasMixture e m ↔ p.HasMixture (fun j ↦ dens (e j)) (dens m) := by
  have hd : (fun n ↦ dens (p.partialMix e n)) = p.partialMix fun j ↦ dens (e j) :=
    funext (dens_partialMix p e)
  rw [Weights.HasMixture, tendsto_iff, hd]
  refine and_iff_left_of_imp fun h ↦ ?_
  have hm := ContinuousClassical.hasMixture_iff.1 h
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (p 0)⁻¹ * ((N x : ℝ) * dens m x))
    (fun n ↦ (p.partialMix e n).integrable.1) (m.integrable.const_mul _) (fun n ↦ ?_) ?_
  · filter_upwards [partialMix_le_ae p fun j ↦ dens (e j), mul_dens_nonneg (p.partialMix e n)]
      with x h₁ h₀
    rw [norm_eq_abs, abs_of_nonneg h₀, dens_partialMix, hm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₁ n) (N x).2
  · filter_upwards [tendsto_partialMix_ae p fun j ↦ dens (e j)] with x hx
    simp only [dens_partialMix, hm]
    exact hx.const_mul _

variable (p e)

/-- **Remark 22** of the note, continuous classical case: an infinite mixture converges if and only if
it converges in `τ_S` and the means of its partial mixtures are bounded. -/
theorem exists_hasMixture_iff :
    (∃ m, p.HasMixture e m) ↔ (∃ m, p.HasMixture (fun j ↦ dens (e j)) m) ∧
      BddAbove (range fun n ↦ mean (p.partialMix e n)) := by
  refine ⟨fun ⟨m, h⟩ ↦ ⟨⟨_, hasMixture_iff.1 h⟩, ?_⟩, fun ⟨⟨m, h⟩, hB⟩ ↦ ?_⟩
  · exact ((continuous_mean.tendsto m).comp h).bddAbove_range
  · refine ⟨mk m ?_, hasMixture_iff.2 h⟩
    rw [ContinuousClassical.hasMixture_iff.1 h]
    exact (bddAbove_mean_partialMix_iff p e).1 hB

variable {p e} {m : FiniteMean μ N} [hN : Fact (Measurable N)]

/-- Every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp (h : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' := by
  refine (exists_hasMixture_iff _ _).2
    ⟨ContinuousClassical.exists_hasMixture_comp (hasMixture_iff.1 h) f, ?_⟩
  have hi := (bddAbove_mean_partialMix_iff p e).1 ((exists_hasMixture_iff p e).1 ⟨m, h⟩).2
  refine (bddAbove_mean_partialMix_iff _ _).2 ((hi.const_mul (∑' j, p (f j))⁻¹).mono'
    (aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_)
  filter_upwards [mixL1_comp_le p (fun j ↦ dens (e j)) f,
    mixL1_nonneg (p.comp f) ((fun j ↦ dens (e j)) ∘ f)] with x h₁ h₀
  rw [norm_eq_abs, mul_left_comm]
  exact (abs_of_nonneg (mul_nonneg (N x).2 h₀)).trans_le (mul_le_mul_of_nonneg_left h₁ (N x).2)

omit hN in
/-- Every reordering of a convergent mixture converges to the same density. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e m) (s : ℕ ≃ ℕ) :
    (p.comp s.toEmbedding).HasMixture (e ∘ s) m :=
  hasMixture_iff.2 (ContinuousClassical.hasMixture_comp_equiv (hasMixture_iff.1 h) s)

/-! ### The ensemble space -/

variable [SigmaFinite μ] [NeZero μ] [IsSeparable μ]

/-- The densities of finite entropy and finite mean of `N`, with the topology of `τ_S` and the mean,
form an ensemble space. -/
instance instEnsembleSpace : EnsembleSpace (FiniteMean μ N) :=
  pullback dens dens_mix dens_injective mean (by
    simp only [mean_mix]
    have := continuous_mean (μ := μ) (N := N)
    fun_prop) isInducing

lemma entropy_eq (a : FiniteMean μ N) : entropy a = diffEntropy (dens a) := rfl

/-- The partial mixtures of a convergent mixture converge also for the mixing distance, with
`D(mₙ, m) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture (h : p.HasMixture e m) (n : ℕ) :
    mixingDistance (p.partialMix e n) m ≤ 1 - p.P n := by
  obtain ⟨t, ht⟩ := exists_hasMixture_comp h (addRightEmbedding (n + 1))
  refine p.mixingDistance_partialMix_le_of_hasMixture_rest h n (t := t) (ht.congr fun k ↦ ?_)
  rw [Weights.partialMix_comp, Weights.partialMix_rest]

/-! ### The partition function -/

/-- The entropy is bounded by the mean of `N` and `∫ e^(-β N) dμ`: pointwise
`η(ρ) ≤ β N ρ + e^(-β N) - ρ`. -/
theorem entropy_le {β : ℝ} (hZ : Integrable (fun x ↦ exp (-(β * N x))) μ) (a : FiniteMean μ N) :
    entropy a ≤ β * mean a + ∫ x, exp (-(β * N x)) ∂μ - 1 := by
  have h₁ : Integrable (fun x ↦ β * ((N x : ℝ) * dens a x)) μ := a.integrable.const_mul β
  have h₂ : Integrable (fun x ↦ β * ((N x : ℝ) * dens a x) + exp (-(β * N x))) μ := h₁.add hZ
  have h : ∫ x, (β * ((N x : ℝ) * dens a x) + exp (-(β * N x)) - dens a x) ∂μ =
      β * mean a + ∫ x, exp (-(β * N x)) ∂μ - 1 := by
    rw [integral_sub h₂ (dens a).integrable, integral_add h₁ hZ, integral_const_mul,
      Density.integral_eq_one]
    rfl
  rw [entropy_eq, ← h]
  refine integral_mono_ae (dens a).integrable_negMulLog (h₂.sub (dens a).integrable) ?_
  filter_upwards [(dens a).nonneg] with x hx
  exact (negMulLog_le_exp_sub hx (-(β * N x))).trans_eq (by ring)

variable (p e)

/-- **Remark 22** of the note, continuous classical case: if `∫ e^(-β N) dμ < ∞` for some `β`, an
infinite mixture converges if and only if the entropies of its partial mixtures are bounded below and
their means are bounded. -/
theorem exists_hasMixture_iff_of_integrable {β : ℝ}
    (hZ : Integrable (fun x ↦ exp (-(β * N x))) μ) :
    (∃ m, p.HasMixture e m) ↔ BddBelow (range fun n ↦ entropy (p.partialMix e n)) ∧
      BddAbove (range fun n ↦ mean (p.partialMix e n)) := by
  refine ⟨fun ⟨m, h⟩ ↦ ⟨(Weights.HasMixture.tendsto_entropy p h).bddBelow_range,
    ((exists_hasMixture_iff p e).1 ⟨m, h⟩).2⟩, fun ⟨⟨b, hb⟩, hB⟩ ↦
    (exists_hasMixture_iff p e).2 ⟨(ContinuousClassical.exists_hasMixture_iff p _).2 ?_, hB⟩⟩
  have hNi := (bddAbove_mean_partialMix_iff p e).1 hB
  obtain ⟨B, hB⟩ := hB
  -- Fatou's lemma for `|β| N mₙ + e^(-β N) - η(mₙ) ≥ 0`
  have h₁ (n : ℕ) : Integrable (fun x ↦ |β| * ((N x : ℝ) * dens (p.partialMix e n) x) +
      exp (-(β * N x))) μ := ((p.partialMix e n).integrable.const_mul _).add hZ
  have hi : Integrable (fun x ↦ |β| * ((N x : ℝ) * mixL1 p (fun j ↦ dens (e j)) x) +
      exp (-(β * N x)) - negMulLog (mixL1 p (fun j ↦ dens (e j)) x)) μ := by
    refine integrable_of_tendsto_ae_of_integral_le (C := |β| * B + ∫ x, exp (-(β * N x)) ∂μ - b)
      (fun n ↦ (h₁ n).sub (dens (p.partialMix e n)).integrable_negMulLog) (fun n ↦ ?_)
      (fun n ↦ ?_) ?_
    · filter_upwards [(dens (p.partialMix e n)).nonneg] with x hx
      simp only [Pi.zero_apply] at hx
      have h := negMulLog_le_exp_sub hx (-(β * N x))
      have h' : β * ((N x : ℝ) * dens (p.partialMix e n) x) ≤
          |β| * ((N x : ℝ) * dens (p.partialMix e n) x) :=
        mul_le_mul_of_nonneg_right (le_abs_self β) (mul_nonneg (N x).2 hx)
      simp only [Pi.sub_apply, Pi.zero_apply]
      linarith
    · simp only [Pi.sub_apply]
      rw [integral_sub (h₁ n) (dens (p.partialMix e n)).integrable_negMulLog,
        integral_add ((p.partialMix e n).integrable.const_mul _) hZ, integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (abs_nonneg β)
      have := hb ⟨n, rfl⟩
      simp only [entropy_eq, diffEntropy, mean] at *
      linarith
    · filter_upwards [tendsto_partialMix_ae p fun j ↦ dens (e j)] with x hx
      simp only [dens_partialMix]
      exact (((hx.const_mul _).const_mul _).add_const _).sub
        ((continuous_negMulLog.tendsto _).comp hx)
  have h₂ : Integrable (fun x ↦ |β| * ((N x : ℝ) * mixL1 p (fun j ↦ dens (e j)) x) +
      exp (-(β * N x))) μ := (hNi.const_mul _).add hZ
  exact (h₂.sub hi).congr (.of_forall fun x ↦ sub_sub_cancel _ _)

/-- **Remark 22** of the note, continuous classical case: if `∫ e^(-β N) dμ < ∞` for some `β`, the
space is mixture complete relative to the entropy and the mean of `N`. -/
theorem mixtureCompleteFor_mean {β : ℝ} (hZ : Integrable (fun x ↦ exp (-(β * N x))) μ) :
    MixtureCompleteFor (mean (μ := μ) (N := N)) :=
  fun p e _ h₁ h₂ _ ↦ (exists_hasMixture_iff_of_integrable p e hZ).2 ⟨h₁, h₂⟩

end FiniteMean

end EnsembleSpace.ContinuousClassical
