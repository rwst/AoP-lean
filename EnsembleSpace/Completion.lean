/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.InfiniteMixture
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The completion for the mixing distance

Let `Ê` be the completion of an ensemble space `E` for the mixing distance `D`. Mixing is
Lipschitz for `D`, so it extends to `Ê`; and in `Ê` every infinite mixture converges, its limit
does not depend on the order, every submixture converges, and
`Σᵢ pᵢ eᵢ = p_f Σₖ (p_{f k} / p_f) e_{f k} + p_g Σₖ (p_{g k} / p_g) e_{g k}` whenever `ℕ` is split
into the ranges of `f` and `g` (the note on ensemble space completeness,
`book-problems/ES4/ES4.tex`, Theorem 9).

The completion is taken for `D`, whose topology need not be the topology of `E`
(`book-problems/ES4/ES4-op1.tex`, Example 4).

## Main definitions

* `EnsembleSpace.MixingCompletion X`: the completion of `(X, D)`.
* `EnsembleSpace.toCompletion`: the isometric embedding of `X`.
* `EnsembleSpace.hatMix p`: mixing with weight `p`, extended to the completion.
* `EnsembleSpace.Weights.hatMixture p e`: the infinite mixture `Σᵢ pᵢ eᵢ` in the completion.
-/

@[expose] public noncomputable section

open Convexity Filter Topology unitInterval UniformSpace

namespace EnsembleSpace

open MixingMetric

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

variable (X) in
/-- The completion of an ensemble space for the mixing distance. -/
abbrev MixingCompletion : Type _ := Completion (MixingMetric X)

/-- The ensemble `a` as a point of the completion. -/
def toCompletion (a : X) : MixingCompletion X := (toMixingMetric a : MixingMetric X)

lemma dist_toCompletion (a b : X) :
    dist (toCompletion a) (toCompletion b) = mixingDistance a b := by
  rw [toCompletion, toCompletion, Completion.dist_eq, dist_toMixingMetric]

lemma toCompletion_injective : Function.Injective (toCompletion : X → MixingCompletion X) :=
  (Completion.coe_injective _).comp toMixingMetric.injective

/-- Mixing on the metric copy of the ensemble space. -/
def mixMetric (p : I) (a b : MixingMetric X) : MixingMetric X :=
  toMixingMetric (mix p (toMixingMetric.symm a) (toMixingMetric.symm b))

/-- Mixing is `1`-Lipschitz for the maximum of the distances of the components. -/
lemma lipschitzWith_mixMetric (p : I) :
    LipschitzWith 1 (Function.uncurry (mixMetric (X := X) p)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := mixingDistance_mix_mix_le' p p (toMixingMetric.symm x.1) (toMixingMetric.symm x.2)
    (toMixingMetric.symm y.1) (toMixingMetric.symm y.2)
  rw [sub_self, abs_zero, zero_add] at h
  have h₁ : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  change mixingDistance (mix p _ _) (mix p _ _) ≤ _
  rw [NNReal.coe_one, one_mul]
  have hp := p.2.1
  have hσ := (σ p).2.1
  calc _ ≤ _ := h
    _ ≤ p * dist x y + σ p * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hp) (mul_le_mul_of_nonneg_left h₂ hσ)
    _ = dist x y := by rw [← add_mul, coe_add_coe_symm, one_mul]

/-- Theorem 9 of the note: mixing with weight `p` extends to the completion. -/
def hatMix (p : I) : MixingCompletion X → MixingCompletion X → MixingCompletion X :=
  Completion.map₂ (mixMetric p)

lemma hatMix_toCompletion (p : I) (a b : X) :
    hatMix p (toCompletion a) (toCompletion b) = toCompletion (mix p a b) :=
  Completion.map₂_coe_coe _ _ _ (lipschitzWith_mixMetric p).uniformContinuous

lemma continuous_hatMix (p : I) :
    Continuous fun q : MixingCompletion X × MixingCompletion X ↦ hatMix p q.1 q.2 :=
  Completion.continuous_map₂ continuous_fst continuous_snd

instance : Nonempty (MixingCompletion X) := ⟨toCompletion (Classical.arbitrary X)⟩

namespace Weights

variable (p : Weights)

/-- Theorem 9 of the note: every infinite mixture converges in the completion. -/
theorem exists_tendsto_completion (e : ℕ → X) :
    ∃ m, Tendsto (fun n ↦ toCompletion (p.partialMix e n)) atTop (𝓝 m) :=
  cauchySeq_tendsto_of_complete
    ((Completion.uniformContinuous_coe _).comp_cauchySeq (p.cauchySeq_partialMix e))

/-- The infinite mixture `Σᵢ pᵢ eᵢ` in the completion. -/
def hatMixture (e : ℕ → X) : MixingCompletion X :=
  limUnder atTop fun n ↦ toCompletion (p.partialMix e n)

lemma tendsto_hatMixture (e : ℕ → X) :
    Tendsto (fun n ↦ toCompletion (p.partialMix e n)) atTop (𝓝 (p.hatMixture e)) :=
  tendsto_nhds_limUnder (p.exists_tendsto_completion e)

/-- A mixture that converges in the ensemble space has the same limit in the completion if `D` is
continuous at the limit along the partial mixtures. -/
lemma hatMixture_eq_of_tendsto {e : ℕ → X} {m : X}
    (h : Tendsto (fun n ↦ mixingDistance (p.partialMix e n) m) atTop (𝓝 0)) :
    p.hatMixture e = toCompletion m := by
  refine tendsto_nhds_unique (p.tendsto_hatMixture e) ?_
  refine (tendsto_const_nhds (x := toCompletion m)).congr_dist ?_
  simpa [dist_toCompletion, mixingDistance_comm] using h

/-- Theorem 9 of the note: the limit does not depend on the order of the mixture. -/
theorem hatMixture_comp_equiv (e : ℕ → X) (s : ℕ ≃ ℕ) :
    (p.comp s.toEmbedding).hatMixture (e ∘ s) = p.hatMixture e := by
  have h : Tendsto (fun n ↦ toCompletion (p.reorderMix s e n)) atTop
      (𝓝 ((p.comp s.toEmbedding).hatMixture (e ∘ s))) :=
    ((p.comp s.toEmbedding).tendsto_hatMixture (e ∘ s)).congr fun n ↦
      congrArg toCompletion (p.partialMix_comp s.toEmbedding e n)
  refine tendsto_nhds_unique h ((p.tendsto_hatMixture e).congr_dist ?_)
  simpa only [dist_toCompletion] using p.tendsto_mixingDistance_partialMix_reorderMix s e

/-- Theorem 9 of the note: if `ℕ` is split into the ranges of `f` and `g`, then in the completion
`Σᵢ pᵢ eᵢ = p_f Σₖ (p_{f k} / p_f) e_{f k} + p_g Σₖ (p_{g k} / p_g) e_{g k}`. -/
theorem hatMixture_eq_hatMix (e : ℕ → X) {f g : ℕ ↪ ℕ}
    (hfg : IsCompl (Set.range f) (Set.range g)) :
    p.hatMixture e = hatMix (toI (∑' k, p (f k))) ((p.comp f).hatMixture (e ∘ f))
      ((p.comp g).hatMixture (e ∘ g)) := by
  obtain ⟨N, hNt, hD⟩ := p.exists_tendsto_mixingDistance_regroup e hfg
  have hM := ((continuous_hatMix (toI (∑' k, p (f k)))).tendsto
    ((p.comp f).hatMixture (e ∘ f), (p.comp g).hatMixture (e ∘ g))).comp
    (((p.comp f).tendsto_hatMixture (e ∘ f)).prodMk_nhds ((p.comp g).tendsto_hatMixture (e ∘ g)))
  simp only [Function.comp_def, hatMix_toCompletion] at hM
  refine tendsto_nhds_unique ((p.tendsto_hatMixture e).comp hNt) (hM.congr_dist ?_)
  simpa only [dist_toCompletion, mixingDistance_comm, Function.comp_def] using hD

end Weights

end EnsembleSpace
