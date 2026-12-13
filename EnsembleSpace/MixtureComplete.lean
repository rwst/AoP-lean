/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.InfiniteMixture

/-!
# Mixture complete ensemble spaces

An ensemble space is mixture complete if every infinite mixture whose partial mixtures have
bounded entropy converges (the note on ensemble space completeness, `book-problems/ES4/ES4.tex`,
Definition 14). In a mixture complete space with entropy bounded below, an infinite mixture
`m = Σᵢ pᵢ eᵢ` converges if and only if the entropies of its partial mixtures are bounded, and if
it converges (Theorem 15 of the note, `book-problems/ES4/ES4-op1.tex`, Theorem 3):

* (a) every submixture `Σₖ (p_{f k} / p_f) e_{f k}`, `f` injective, `p_f = Σₖ p_{f k}`, converges;
* (b) every reordering converges to `m`;
* (c) `m = p_f a + p_g b` if `ℕ` is split into the ranges of `f` and `g` and `a`, `b` are the
  submixtures; this holds without mixture completeness whenever `a` and `b` exist
  (`EnsembleSpace.Weights.eq_mix_of_hasMixture_comp`), and (a) provides them;
* (d) `S(m) = lim S(mₙ)`;
* (e) `D(mₙ, m) ≤ 1 - Pₙ`: the partial mixtures converge to `m` also for the mixing distance.

A compact ensemble space is mixture complete, and all its infinite mixtures converge
(`EnsembleSpace.mixtureComplete_of_compactSpace`).

Submixtures are described by `EnsembleSpace.Weights.comp p f`, the weights `p_{f k} / p_f` along
an injective `f : ℕ ↪ ℕ`; a reordering is the case of a bijection.

If an ensemble must also have a finite mean of another quantity `F`, bounded entropies need not
suffice, and one has to ask in addition that the values of `F` on the partial mixtures are bounded
(Remark 22 of the note).

## Main definitions

* `EnsembleSpace.MixtureComplete`: mixture completeness;
* `EnsembleSpace.MixtureCompleteFor F`: mixture completeness relative to the entropy and `F`.
-/

@[expose] public noncomputable section

open Convexity Finset Filter Topology

namespace EnsembleSpace

namespace Weights

variable (p : Weights)

variable {X : Type*} [ConvexSpace ℝ X]

variable [TopologicalSpace X] [EnsembleSpace X]

/-- The entropy of a component: if `s ⊆ s'` and the entropy is bounded below by `s₀`, then
`S(m_s) ≤ (S(m_{s'}) - s₀) / P_s + s₀`. -/
lemma entropy_mixOn_le_of_subset {s₀ : ℝ} (hs₀ : ∀ x : X, s₀ ≤ entropy x) (e : ℕ → X)
    {s s' : Finset ℕ} (hss : s ⊆ s') (hs : s.Nonempty) :
    entropy (p.mixOn e s hs) ≤ (entropy (p.mixOn e s' (hs.mono hss)) - s₀) / ∑ i ∈ s, p i + s₀ := by
  have hPs := p.sum_pos hs
  have hPs1 := p.sum_le_one s
  have h0 := sub_nonneg.2 (hs₀ (p.mixOn e s hs))
  rw [← sub_le_iff_le_add, le_div_iff₀ hPs]
  rcases (s' \ s).eq_empty_or_nonempty with h | h
  · obtain rfl : s' = s := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h) hss
    exact mul_le_of_le_one_right h0 hPs1
  have hPs' := p.sum_pos (hs.mono hss)
  have hm : p.mixOn e s' (hs.mono hss) = mix (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i))
      (p.mixOn e s hs) (finMix p e (s' \ s) (fun i _ ↦ p.nonneg i) (p.sum_pos h)) :=
    finMix_eq_mix e hss (fun i _ ↦ p.nonneg i) hPs (p.sum_pos h) hPs'
  have hF1 : (∑ i ∈ s, p i) / ∑ i ∈ s', p i ≤ 1 :=
    (div_le_one hPs').2 (sum_le_sum_of_subset_of_nonneg hss fun i _ _ ↦ p.nonneg i)
  have hF : (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i) : ℝ) = (∑ i ∈ s, p i) / ∑ i ∈ s', p i :=
    coe_toI (div_nonneg hPs.le hPs'.le) hF1
  have hlo := entropy_mix_ge (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i)) (p.mixOn e s hs)
    (finMix p e (s' \ s) (fun i _ ↦ p.nonneg i) (p.sum_pos h))
  have ht := hs₀ (finMix p e (s' \ s) (fun i _ ↦ p.nonneg i) (p.sum_pos h))
  have hσ := (unitInterval.symm (toI ((∑ i ∈ s, p i) / ∑ i ∈ s', p i))).2.1
  rw [unitInterval.coe_symm_eq, hF] at hlo hσ
  have hPF : ∑ i ∈ s, p i ≤ (∑ i ∈ s, p i) / ∑ i ∈ s', p i :=
    le_div_self hPs.le hPs' (p.sum_le_one s')
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_right hPF h0, mul_le_mul_of_nonneg_left ht hσ]

end Weights

/-- Definition 14 of the note: an ensemble space is mixture complete if every infinite mixture
whose partial mixtures have bounded entropy converges. -/
def MixtureComplete (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] :
    Prop :=
  ∀ (p : Weights) (e : ℕ → X), BddAbove (Set.range fun n ↦ entropy (p.partialMix e n)) →
    BddBelow (Set.range fun n ↦ entropy (p.partialMix e n)) → ∃ m, p.HasMixture e m

/-- Remark 22 of the note: an ensemble space is mixture complete relative to the entropy and a
quantity `F` if every infinite mixture converges for whose partial mixtures both are bounded. -/
def MixtureCompleteFor {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]
    (F : X → ℝ) : Prop :=
  ∀ (p : Weights) (e : ℕ → X), BddAbove (Set.range fun n ↦ entropy (p.partialMix e n)) →
    BddBelow (Set.range fun n ↦ entropy (p.partialMix e n)) →
    BddAbove (Set.range fun n ↦ F (p.partialMix e n)) →
    BddBelow (Set.range fun n ↦ F (p.partialMix e n)) → ∃ m, p.HasMixture e m

/-- Mixture completeness is the stronger property. -/
lemma MixtureComplete.mixtureCompleteFor {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] (h : MixtureComplete X) (F : X → ℝ) : MixtureCompleteFor F :=
  fun p e h₁ h₂ _ _ ↦ h p e h₁ h₂

/-- In a compact ensemble space every infinite mixture converges: its partial mixtures have a
cluster point, and two cluster points agree because the mixing distance of the partial mixtures
tends to zero. -/
theorem Weights.exists_hasMixture_of_compactSpace {X : Type*} [ConvexSpace ℝ X]
    [TopologicalSpace X] [EnsembleSpace X] [CompactSpace X] (p : Weights) (e : ℕ → X) :
    ∃ m, p.HasMixture e m := by
  have hD : Tendsto (fun q : ℕ × ℕ ↦ mixingDistance (p.partialMix e q.1) (p.partialMix e q.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h₀ : Tendsto (fun n ↦ 1 - p.P n) atTop (𝓝 0) := by
      simpa using p.tendsto_P.const_sub 1
    refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun q ↦ ?_)
      (by simpa using (h₀.comp tendsto_fst).add (h₀.comp tendsto_snd))
    rcases le_total q.1 q.2 with h | h
    · exact (p.mixingDistance_partialMix_le e h).trans
        (le_add_of_nonneg_right (sub_nonneg.2 (p.P_le_one _)))
    · rw [mixingDistance_comm]
      exact (p.mixingDistance_partialMix_le e h).trans
        (le_add_of_nonneg_left (sub_nonneg.2 (p.P_le_one _)))
  obtain ⟨m, hm⟩ := exists_clusterPt_of_compactSpace (map (p.partialMix e) atTop)
  refine ⟨m, le_nhds_of_unique_clusterPt fun m' hm' ↦ ?_⟩
  obtain ⟨U, hU, hUm⟩ := mapClusterPt_iff_ultrafilter.1 hm
  obtain ⟨V, hV, hVm⟩ := mapClusterPt_iff_ultrafilter.1 hm'
  exact eq_of_tendsto_of_tendsto_mixingDistance (l := (V : Filter ℕ) ×ˢ (U : Filter ℕ))
    (hVm.comp tendsto_fst) (hUm.comp tendsto_snd) (hD.mono_left (Filter.prod_mono hV hU))

/-- A compact ensemble space is mixture complete. -/
theorem mixtureComplete_of_compactSpace (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] [CompactSpace X] : MixtureComplete X :=
  fun p e _ _ ↦ p.exists_hasMixture_of_compactSpace e

namespace Weights

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] (p : Weights)

/-- The entropy of a convergent mixture is the limit of the entropies of its partial mixtures. -/
lemma HasMixture.tendsto_entropy {e : ℕ → X} {m : X} (h : p.HasMixture e m) :
    Tendsto (fun n ↦ entropy (p.partialMix e n)) atTop (𝓝 (entropy m)) :=
  (continuous_entropy.tendsto m).comp h

variable {s₀ : ℝ} (hX : MixtureComplete X) (hs₀ : ∀ x : X, s₀ ≤ entropy x)
include hX hs₀

/-- Theorem 15 of the note: in a mixture complete space with entropy bounded below, an infinite
mixture converges if and only if the entropies of its partial mixtures are bounded. -/
theorem exists_hasMixture_iff (e : ℕ → X) :
    (∃ m, p.HasMixture e m) ↔ BddAbove (Set.range fun n ↦ entropy (p.partialMix e n)) := by
  refine ⟨fun ⟨m, h⟩ ↦ (HasMixture.tendsto_entropy p h).bddAbove_range, fun h ↦ hX p e h ?_⟩
  exact ⟨s₀, by rintro _ ⟨n, rfl⟩; exact hs₀ _⟩

/-- Theorem 15(a) of the note: every submixture of a convergent mixture converges. -/
theorem exists_hasMixture_comp {e : ℕ → X} {m : X} (h : p.HasMixture e m) (f : ℕ ↪ ℕ) :
    ∃ m', (p.comp f).HasMixture (e ∘ f) m' := by
  obtain ⟨B, hB⟩ := (HasMixture.tendsto_entropy p h).bddAbove_range
  have hB0 : s₀ ≤ B := (hs₀ _).trans (hB ⟨0, rfl⟩)
  refine (exists_hasMixture_iff (p.comp f) hX hs₀ _).2 ⟨(B - s₀) / p (f 0) + s₀, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [partialMix_comp]
  obtain ⟨N, hN⟩ := exists_subset_range ((range (k + 1)).map f)
  refine (p.entropy_mixOn_le_of_subset hs₀ e hN _).trans (add_le_add_left ?_ s₀)
  have hf0 : p (f 0) ≤ ∑ i ∈ (range (k + 1)).map f, p i :=
    single_le_sum (fun i _ ↦ p.nonneg i) (mem_map_of_mem f (by simp))
  calc (entropy (p.mixOn e (range (N + 1)) _) - s₀) / ∑ i ∈ (range (k + 1)).map f, p i
      ≤ (B - s₀) / ∑ i ∈ (range (k + 1)).map f, p i :=
        div_le_div_of_nonneg_right (sub_le_sub_right (hB ⟨N, rfl⟩) s₀) (p.sum_pos (by simp)).le
    _ ≤ (B - s₀) / p (f 0) := div_le_div_of_nonneg_left (sub_nonneg.2 hB0) (p.pos _) hf0

/-- Theorem 15(b) of the note: every reordering of a convergent mixture converges to the same
ensemble. -/
theorem hasMixture_comp_equiv {e : ℕ → X} {m : X} (h : p.HasMixture e m) (σ : ℕ ≃ ℕ) :
    (p.comp σ.toEmbedding).HasMixture (e ∘ σ) m := by
  obtain ⟨m', hm'⟩ := p.exists_hasMixture_comp hX hs₀ h σ.toEmbedding
  have hr : Tendsto (p.reorderMix σ e) atTop (𝓝 m') := by
    refine hm'.congr fun k ↦ ?_
    exact p.partialMix_comp σ.toEmbedding e k
  rwa [← p.eq_of_hasMixture_of_tendsto_reorderMix h σ hr] at hm'

/-- Theorem 15(e) of the note: `D(mₙ, m) ≤ 1 - Pₙ`. -/
theorem mixingDistance_partialMix_le_of_hasMixture {e : ℕ → X} {m : X} (h : p.HasMixture e m)
    (n : ℕ) : mixingDistance (p.partialMix e n) m ≤ 1 - p.P n := by
  obtain ⟨t, ht⟩ := p.exists_hasMixture_comp hX hs₀ h (addRightEmbedding (n + 1))
  refine p.mixingDistance_partialMix_le_of_hasMixture_rest h n (t := t) (ht.congr fun k ↦ ?_)
  rw [partialMix_comp, partialMix_rest]

end Weights

end EnsembleSpace
