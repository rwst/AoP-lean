/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.ContinuousClassical.Basic
public import EnsembleSpace.MixtureComplete
import EnsembleSpace.MixtureEntropy
import ForMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ForMathlib.MeasureTheory.Integral.Fatou
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite mixtures in the continuous classical space

An infinite mixture `∑ⱼ pⱼ eⱼ` of probability densities of finite entropy
(`EnsembleSpace.ContinuousClassical.Basic`) has only one candidate for its limit, the density
`ρ = ∑ⱼ pⱼ ρⱼ` (`mixL1`). The partial mixtures `mₙ` always converge to it in `L¹(μ)`. They converge
in `τ_S` exactly when `ρ` has finite entropy, that is when `∫ |ρ log ρ| dμ < ∞`
(`exists_hasMixture_iff`). One direction is clear. For the other, `mₙ ≤ ρ / p₀` gives the bound
`|η(mₙ)| ≤ ρ / p₀ + |η(ρ / p₀)|` with `η(x) = -x log x`, and the entropies converge by dominated
convergence.

This criterion has three consequences.

* **Proposition 21** of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`): if
  `H(p) < ∞` and `∑ⱼ pⱼ ∫ |ρⱼ log ρⱼ| dμ < ∞`, the mixture converges, in every order and with every
  submixture, and `∑ⱼ pⱼ S(eⱼ) ≤ S(∑ⱼ pⱼ eⱼ) ≤ H(p) + ∑ⱼ pⱼ S(eⱼ)`. The proof is the one of the
  note: at almost every point `|η(ρ)| ≤ ∑ⱼ (pⱼ |η(ρⱼ)| + ρⱼ η(pⱼ))`.
* The conclusions of Theorem 15 of the note hold for every convergent mixture: its submixtures
  converge, its reorderings converge to the same density, and `D(mₙ, m) ≤ 1 - Pₙ`. Theorem 15
  derives them from mixture completeness, which can fail here
  (`EnsembleSpace.ContinuousClassical.NotMixtureComplete`).
* If the volume `μ(Ω)` is finite, the space is mixture complete. Then `η(mₙ) ≤ e⁻¹` has a finite
  integral, and Fatou's lemma bounds `∫ η(ρ) dμ` from below by the entropies of the `mₙ`.

## Main definitions

* `EnsembleSpace.ContinuousClassical.mixL1`: the density `∑ⱼ pⱼ ρⱼ`.

## Main results

* `EnsembleSpace.ContinuousClassical.hasMixture_iff`: `∑ⱼ pⱼ eⱼ` converges to `m` if and only if `m`
  has the density `∑ⱼ pⱼ ρⱼ`;
* `EnsembleSpace.ContinuousClassical.exists_hasMixture_iff`: it converges if and only if `∑ⱼ pⱼ ρⱼ`
  has finite entropy;
* `EnsembleSpace.ContinuousClassical.exists_hasMixture_of_summable`,
  `EnsembleSpace.ContinuousClassical.diffEntropy_mem_Icc`: Proposition 21;
* `EnsembleSpace.ContinuousClassical.exists_hasMixture_comp`,
  `EnsembleSpace.ContinuousClassical.hasMixture_comp_equiv`,
  `EnsembleSpace.ContinuousClassical.mixingDistance_partialMix_le_of_hasMixture`: submixtures,
  reorderings and the distance of the partial mixtures;
* `EnsembleSpace.ContinuousClassical.mixtureComplete_of_isFiniteMeasure`: mixture completeness for
  finite volume.
-/

@[expose] public noncomputable section

open Convexity Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace EnsembleSpace.ContinuousClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : Weights) (e : ℕ → Density μ)

/-! ### The density of an infinite mixture -/

lemma norm_toL1 (a : Density μ) : ‖a.toL1‖ = 1 := by
  rw [L1.norm_eq_integral_norm, ← a.integral_eq_one]
  refine integral_congr_ae ?_
  filter_upwards [a.nonneg] with x hx
  rw [norm_eq_abs, abs_of_nonneg hx]

/-- The density `∑ⱼ pⱼ ρⱼ` of the infinite mixture `∑ⱼ pⱼ eⱼ`, as an element of `L¹(μ)`. -/
def mixL1 : Lp ℝ 1 μ := ∑' j, p j • (e j).toL1

lemma summable_norm_smul : Summable fun j ↦ ‖p j • (e j).toL1‖ := by
  refine p.hasSum.summable.congr fun j ↦ ?_
  rw [norm_smul, norm_toL1, mul_one, norm_eq_abs, abs_of_pos (p.pos j)]

lemma hasSum_mixL1 : HasSum (fun j ↦ p j • (e j).toL1) (mixL1 p e) :=
  (summable_norm_smul p e).of_norm.hasSum

/-- If the norms are summable, an `L¹` series converges at almost every point. -/
lemma hasSum_coeFn_tsum_of_summable {f : ℕ → Lp ℝ 1 μ} (h : Summable fun j ↦ ‖f j‖) :
    ∀ᵐ x ∂μ, HasSum (fun j ↦ f j x) ((∑' j, f j) x) := by
  refine Lp.hasSum_coeFn_tsum ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h]
  exact ENNReal.ofReal_ne_top

/-- The series `∑ⱼ pⱼ ρⱼ` converges at almost every point. -/
lemma hasSum_mixL1_ae : ∀ᵐ x ∂μ, HasSum (fun j ↦ p j * e j x) (mixL1 p e x) := by
  filter_upwards [hasSum_coeFn_tsum_of_summable (summable_norm_smul p e),
    ae_all_iff.2 fun j ↦ Lp.coeFn_smul (p j) (e j).toL1] with x hx h
  exact hx.congr_fun fun j ↦ (h j).symm

lemma nonneg_ae : ∀ᵐ x ∂μ, ∀ j, 0 ≤ e j x := ae_all_iff.2 fun j ↦ (e j).nonneg

lemma mixL1_nonneg : 0 ≤ᵐ[μ] mixL1 p e := by
  filter_upwards [hasSum_mixL1_ae p e, nonneg_ae e] with x hx h
  exact hx.nonneg fun j ↦ mul_nonneg (p.nonneg j) (h j)

lemma toL1_partialMix (n : ℕ) :
    (p.partialMix e n).toL1 = (p.P n)⁻¹ • ∑ j ∈ Finset.range (n + 1), p j • (e j).toL1 :=
  map_finMix_smul (fun t a b ↦ toL1_mix t a b) e Finset.nonempty_range_add_one fun j _ ↦ p.pos j

/-- The partial mixtures converge to `∑ⱼ pⱼ ρⱼ` in `L¹(μ)`. -/
lemma tendsto_toL1_partialMix :
    Tendsto (fun n ↦ (p.partialMix e n).toL1) atTop (𝓝 (mixL1 p e)) := by
  simp only [toL1_partialMix]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).smul
    ((hasSum_mixL1 p e).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

lemma integral_mixL1 : ∫ x, mixL1 p e x ∂μ = 1 := by
  have h := (continuous_integral.tendsto (mixL1 p e)).comp (tendsto_toL1_partialMix p e)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ ?_)
  exact (p.partialMix e n).integral_eq_one.symm

/-- The densities of all partial mixtures, at almost every point. -/
lemma partialMix_ae : ∀ᵐ x ∂μ, ∀ n,
    p.partialMix e n x = (p.P n)⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * e j x := by
  refine ae_all_iff.2 fun n ↦ ?_
  rw [toL1_partialMix]
  filter_upwards [Lp.coeFn_smul (p.P n)⁻¹ (∑ j ∈ Finset.range (n + 1), p j • (e j).toL1),
    Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) fun j ↦ p j • (e j).toL1,
    ae_all_iff.2 fun j ↦ Lp.coeFn_smul (p j) (e j).toL1] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  simp only [h₃, Pi.smul_apply, smul_eq_mul]

/-- The densities of the partial mixtures converge at almost every point. -/
lemma tendsto_partialMix_ae :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ p.partialMix e n x) atTop (𝓝 (mixL1 p e x)) := by
  filter_upwards [hasSum_mixL1_ae p e, partialMix_ae p e] with x hx h
  simp only [h]
  simpa using (p.tendsto_P.inv₀ one_ne_zero).mul
    (hx.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- `mₙ ≤ p₀⁻¹ ∑ⱼ pⱼ ρⱼ` almost everywhere, for all `n`. -/
lemma partialMix_le_ae : ∀ᵐ x ∂μ, ∀ n, p.partialMix e n x ≤ (p 0)⁻¹ * mixL1 p e x := by
  filter_upwards [hasSum_mixL1_ae p e, partialMix_ae p e, nonneg_ae e] with x hx h h₀ n
  have hn (j : ℕ) : 0 ≤ p j * e j x := mul_nonneg (p.nonneg j) (h₀ j)
  rw [h]
  refine mul_le_mul ?_ (sum_le_hasSum _ (fun j _ ↦ hn j) hx) (Finset.sum_nonneg fun j _ ↦ hn j)
    (inv_nonneg.2 (p.nonneg 0))
  exact inv_anti₀ (p.pos 0) (Finset.single_le_sum (fun j _ ↦ p.nonneg j) (by simp))

/-! ### The criterion -/

variable {p e}

/-- An infinite mixture converges to `m` if and only if `m` has the density `∑ⱼ pⱼ ρⱼ`. -/
theorem hasMixture_iff {m : Density μ} : p.HasMixture e m ↔ m.toL1 = mixL1 p e := by
  refine ⟨fun h ↦ tendsto_nhds_unique ((continuous_toL1.tendsto m).comp h)
    (tendsto_toL1_partialMix p e), fun h ↦ ?_⟩
  rw [Weights.HasMixture, isEmbedding_toProd.tendsto_nhds_iff, toProd, nhds_prod_eq,
    tendsto_prod_iff']
  refine ⟨h ▸ tendsto_toL1_partialMix p e, ?_⟩
  -- dominated convergence with the bound `ρ / p₀ + |η(ρ / p₀)|`
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ (p 0)⁻¹ * m x + |negMulLog ((p 0)⁻¹ * m x)|)
    (fun n ↦ (p.partialMix e n).integrable_negMulLog.1)
    ((m.integrable.const_mul _).add
      (integrable_negMulLog_const_mul _ m.integrable m.integrable_negMulLog).abs)
    (fun n ↦ ?_) ?_
  · filter_upwards [(p.partialMix e n).nonneg, partialMix_le_ae p e] with x h₀ h₁
    exact abs_negMulLog_le_add_abs h₀ (h ▸ h₁ n)
  · filter_upwards [tendsto_partialMix_ae p e] with x hx
    exact (continuous_negMulLog.tendsto _).comp (h ▸ hx)

variable (p e)

/-- An infinite mixture converges if and only if its density `ρ = ∑ⱼ pⱼ ρⱼ` has finite entropy,
`∫ |ρ log ρ| dμ < ∞`. -/
theorem exists_hasMixture_iff :
    (∃ m, p.HasMixture e m) ↔ Integrable (fun x ↦ negMulLog (mixL1 p e x)) μ := by
  refine ⟨fun ⟨m, h⟩ ↦ hasMixture_iff.1 h ▸ m.integrable_negMulLog, fun h ↦ ?_⟩
  exact ⟨⟨mixL1 p e, mixL1_nonneg p e, integral_mixL1 p e, h⟩, hasMixture_iff.2 rfl⟩

/-! ### Submixtures and reorderings -/

variable {p e} {m : Density μ}

/-- The density of a submixture is at most the density of the mixture, divided by the weight of the
submixture. -/
lemma mixL1_comp_le (p : Weights) (e : ℕ → Density μ) (f : ℕ ↪ ℕ) :
    mixL1 (p.comp f) (e ∘ f) ≤ᵐ[μ] fun x ↦ (∑' j, p (f j))⁻¹ * mixL1 p e x := by
  filter_upwards [hasSum_mixL1_ae p e, hasSum_mixL1_ae (p.comp f) (e ∘ f), nonneg_ae e]
    with x h₁ h₂ h₀
  have h₃ : HasSum (fun k ↦ (∑' j, p (f j))⁻¹ * (p (f k) * e (f k) x))
      (mixL1 (p.comp f) (e ∘ f) x) := h₂.congr_fun fun k ↦ (mul_assoc _ _ _).symm
  have hpf : 0 ≤ (∑' j, p (f j))⁻¹ := inv_nonneg.2 (p.tsum_comp_pos f).le
  exact hasSum_le_inj f f.injective
    (fun j _ ↦ mul_nonneg hpf (mul_nonneg (p.nonneg j) (h₀ j))) (fun k ↦ le_rfl) h₃
    (h₁.mul_left _)

/-- Every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp (h : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' := by
  have hm := hasMixture_iff.1 h
  refine (exists_hasMixture_iff _ _).2 (((m.integrable.const_mul (∑' j, p (f j))⁻¹).add
    (integrable_negMulLog_const_mul (∑' j, p (f j))⁻¹
      m.integrable m.integrable_negMulLog).abs).mono'
    (continuous_negMulLog.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_)
  filter_upwards [mixL1_comp_le p e f, mixL1_nonneg (p.comp f) (e ∘ f)] with x h₁ h₀
  exact abs_negMulLog_le_add_abs h₀ (hm ▸ h₁)

/-- Every reordering of a convergent mixture converges to the same density. -/
theorem hasMixture_comp_equiv (h : p.HasMixture e m) (σ : ℕ ≃ ℕ) :
    (p.comp σ.toEmbedding).HasMixture (e ∘ σ) m := by
  rw [hasMixture_iff] at h ⊢
  have h₁ : ∑' j, p (σ j) = 1 := (σ.tsum_eq fun j ↦ p j).trans p.hasSum.tsum_eq
  rw [h, mixL1, mixL1, ← σ.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Weights.comp, Equiv.coe_toEmbedding, Function.comp_apply, h₁, inv_one, one_mul]

/-- The partial mixtures of a convergent mixture satisfy `D(mₙ, m) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture [SigmaFinite μ] [NeZero μ] [IsSeparable μ]
    (h : p.HasMixture e m) (n : ℕ) : mixingDistance (p.partialMix e n) m ≤ 1 - p.P n := by
  obtain ⟨t, ht⟩ := exists_hasMixture_comp h (addRightEmbedding (n + 1))
  refine p.mixingDistance_partialMix_le_of_hasMixture_rest h n (t := t) (ht.congr fun k ↦ ?_)
  rw [Weights.partialMix_comp, Weights.partialMix_rest]

/-! ### Proposition 21 -/

variable (p e)

/-- **Proposition 21** of the note: if `H(p) < ∞` and `∑ⱼ pⱼ ∫ |ρⱼ log ρⱼ| dμ < ∞`, the infinite
mixture `∑ⱼ pⱼ eⱼ` converges in `τ_S`. Its submixtures and reorderings converge too, by
`exists_hasMixture_comp` and `hasMixture_comp_equiv`. -/
theorem exists_hasMixture_of_summable (hH : Summable fun j ↦ negMulLog (p j))
    (hS : Summable fun j ↦ p j * ∫ x, |negMulLog (e j x)| ∂μ) : ∃ m, p.HasMixture e m := by
  rw [exists_hasMixture_iff]
  have hη (j : ℕ) : 0 ≤ negMulLog (p j) := negMulLog_nonneg (p.nonneg j)
    (by simpa using p.sum_le_one {j})
  -- the dominating series
  have hg (j : ℕ) : Integrable (fun x ↦ p j * |negMulLog (e j x)| + e j x * negMulLog (p j)) μ :=
    ((e j).integrable_negMulLog.abs.const_mul _).add ((e j).integrable.mul_const _)
  have hgn (j : ℕ) : ‖(hg j).toL1 _‖ = p j * ∫ x, |negMulLog (e j x)| ∂μ + negMulLog (p j) := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae (g := fun x ↦ p j * |negMulLog (e j x)| +
      e j x * negMulLog (p j)), integral_add ((e j).integrable_negMulLog.abs.const_mul _)
      ((e j).integrable.mul_const _), integral_const_mul, integral_mul_const,
      (e j).integral_eq_one, one_mul]
    filter_upwards [(hg j).coeFn_toL1, (e j).nonneg] with x hx h₀
    rw [hx, norm_eq_abs, abs_of_nonneg]
    exact add_nonneg (mul_nonneg (p.nonneg j) (abs_nonneg _)) (mul_nonneg h₀ (hη j))
  have hG := hasSum_coeFn_tsum_of_summable ((hS.add hH).congr fun j ↦ (hgn j).symm)
  refine (L1.integrable_coeFn (∑' j, (hg j).toL1 _)).mono'
    (continuous_negMulLog.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hG, hasSum_mixL1_ae p e, nonneg_ae e, ae_all_iff.2 fun j ↦ (hg j).coeFn_toL1]
    with x h₁ h₂ h₀ h₃
  have h₄ := h₁.congr_fun fun j ↦ (h₃ j).symm
  rw [← h₂.tsum_eq, ← h₄.tsum_eq]
  exact abs_negMulLog_tsum_mul_le p.nonneg p.sum_le_one h₀ h₂.summable h₄.summable

/-- **Proposition 21** of the note, the bounds on the entropy:
`∑ⱼ pⱼ S(eⱼ) ≤ S(∑ⱼ pⱼ eⱼ) ≤ H(p) + ∑ⱼ pⱼ S(eⱼ)`. -/
theorem diffEntropy_mem_Icc [SigmaFinite μ] [NeZero μ] [IsSeparable μ]
    (hH : Summable fun j ↦ negMulLog (p j))
    (hS : Summable fun j ↦ p j * ∫ x, |negMulLog (e j x)| ∂μ) (h : p.HasMixture e m) :
    diffEntropy m ∈ Icc (∑' j, p j * diffEntropy (e j))
      (∑' j, negMulLog (p j) + ∑' j, p j * diffEntropy (e j)) := by
  obtain ⟨s, hs, h₁, h₂⟩ := p.exists_tendsto_entropy_partialMix e hH <|
    hS.of_nonneg_of_le (fun j ↦ mul_nonneg (p.nonneg j) (abs_nonneg _))
      fun j ↦ mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (p.nonneg j)
  rw [← entropy_eq_diffEntropy m, ← tendsto_nhds_unique hs (Weights.HasMixture.tendsto_entropy p h)]
  exact ⟨h₁, h₂⟩

/-! ### Finite volume -/

variable (μ) in
/-- If the volume `μ(Ω)` is finite, the continuous classical space is mixture complete. -/
theorem mixtureComplete_of_isFiniteMeasure [IsFiniteMeasure μ] [NeZero μ] [IsSeparable μ] :
    MixtureComplete (Density μ) := by
  intro p e _ ⟨B, hB⟩
  rw [exists_hasMixture_iff]
  -- Fatou's lemma for `e⁻¹ - η(mₙ) ≥ 0`
  have hc : Integrable (fun _ : Ω ↦ exp (-1)) μ := integrable_const _
  have hS (n : ℕ) : Integrable (fun x ↦ negMulLog (p.partialMix e n x)) μ :=
    (p.partialMix e n).integrable_negMulLog
  have hi : Integrable (fun x ↦ exp (-1) - negMulLog (mixL1 p e x)) μ := by
    refine integrable_of_tendsto_ae_of_integral_le (C := ∫ _, exp (-1) ∂μ - B)
      (fun n ↦ hc.sub (hS n)) (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · filter_upwards [(p.partialMix e n).nonneg] with x hx
      exact sub_nonneg.2 (negMulLog_le_exp_neg_one hx)
    · simp only [Pi.sub_apply]
      rw [integral_sub hc (hS n)]
      exact sub_le_sub_left (hB ⟨n, rfl⟩) _
    · filter_upwards [tendsto_partialMix_ae p e] with x hx
      exact ((continuous_negMulLog.tendsto _).comp hx).const_sub _
  exact (hc.sub hi).congr (.of_forall fun x ↦ sub_sub_cancel _ _)

end EnsembleSpace.ContinuousClassical
