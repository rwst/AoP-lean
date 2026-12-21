/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixtureComplete

/-!
# Bounded sets of ensembles, and mixture completeness without the entropy

The book calls a set `U` of ensembles *bounded around* the ensemble `a` if for every open
neighbourhood `O` of `a` there is `p < 1` with `p a + p̄ U ⊆ O`. The definition uses only the
topology and mixing. The note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`), Section 7, uses it for a notion of completeness:

**Definition 10.** An ensemble space is *mixture complete* if every infinite mixture whose partial
mixtures form a bounded set converges.

The name `EnsembleSpace.MixtureComplete` is taken by the notion of the note on ensemble space
completeness (`ES4`, Definition 14), which asks this for every mixture whose partial mixtures have
bounded *entropy*. In every ensemble space the entropy is bounded on bounded sets, so that notion is
the stronger one (`EnsembleSpace.MixtureComplete.boundedMixtureComplete`).

**Proposition 9 (a).** The members of a convergent sequence form a set that is bounded around every
ensemble. This holds for every compact set of ensembles, by the tube lemma.

## Main definitions

* `EnsembleSpace.IsBoundedAround U a`: the set `U` is bounded around `a`;
* `EnsembleSpace.BoundedMixtureComplete X`: **Definition 10**.

## Main results

* `EnsembleSpace.isBoundedAround_iff_tendsto`, `EnsembleSpace.isBoundedAround_iff_seq`: the book's
  characterization, `pᵢ a + p̄ᵢ uᵢ → a` for all `pᵢ → 1` and `uᵢ ∈ U`;
* `EnsembleSpace.isBoundedAround_of_isCompact`, `EnsembleSpace.isBoundedAround_range_of_tendsto`:
  **Proposition 9 (a)**;
* `EnsembleSpace.IsBoundedAround.bddAbove_entropy`,
  `EnsembleSpace.IsBoundedAround.bddBelow_entropy`: the entropy is bounded on bounded sets;
* `EnsembleSpace.BoundedMixtureComplete.exists_hasMixture_iff`: in a mixture complete space an
  infinite mixture converges if and only if its partial mixtures form a bounded set.
-/

@[expose] public section

open Convexity Filter Set Topology unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] {U W : Set X} {a : X}

/-- The set `U` is **bounded around** `a`: for every open neighbourhood `O` of `a` there is `p < 1`
with `p a + p̄ U ⊆ O`. -/
def IsBoundedAround (U : Set X) (a : X) : Prop :=
  ∀ O : Set X, IsOpen O → a ∈ O → ∃ p : I, p < 1 ∧ ∀ u ∈ U, mix p a u ∈ O

lemma IsBoundedAround.mono (h : IsBoundedAround U a) (hW : W ⊆ U) : IsBoundedAround W a :=
  fun O hO ha => (h O hO ha).imp fun _ hp => ⟨hp.1, fun u hu => hp.2 u (hW hu)⟩

omit [TopologicalSpace X] in
/-- `t a + t̄ u` is a mixture of `a` and `p a + p̄ u`, if `p < t`. -/
lemma exists_mix_eq_mix_mix {p t : I} (h : p < t) (a u : X) :
    ∃ s : I, mix t a u = mix s a (mix p a u) := by
  have hpt : (p : ℝ) < t := h
  have hp1 : (0 : ℝ) < 1 - p := by linarith [t.2.2]
  have ht0 : (0 : ℝ) < t := p.2.1.trans_lt hpt
  let s : I := ⟨(t - p) / (1 - p), div_nonneg (by linarith) hp1.le,
    (div_le_one hp1).2 (by linarith [t.2.2])⟩
  have hst : (s : ℝ) ≤ t := by
    change ((t : ℝ) - p) / (1 - p) ≤ t
    rw [div_le_iff₀ hp1]
    nlinarith [mul_nonneg p.2.1 (sub_nonneg.2 t.2.2)]
  let t' : I := ⟨s / t, div_nonneg s.2.1 ht0.le, (div_le_one ht0).2 hst⟩
  have h1 : (s : ℝ) = t * t' := by change (s : ℝ) = t * (s / t); field_simp
  refine ⟨s, ?_⟩
  rw [mix_assoc (t := t) (t' := t') h1, mix_self]
  rw [coe_symm_eq, coe_symm_eq, mul_sub, mul_one, ← h1]
  change (1 - ((t : ℝ) - p) / (1 - p)) * p = t - (t - p) / (1 - p)
  field_simp
  ring

/-- `U` is bounded around `a` if and only if `p a + p̄ u → a` as `p → 1`, uniformly in `u ∈ U`. -/
theorem isBoundedAround_iff_tendsto
    (hc : Continuous fun q : I × X × X => mix q.1 q.2.1 q.2.2) : IsBoundedAround U a ↔
      Tendsto (fun q : I × X => mix q.1 a q.2) (𝓝 1 ×ˢ 𝓟 U) (𝓝 a) := by
  constructor
  · intro h
    refine tendsto_nhds.2 fun O hO ha => ?_
    -- a neighbourhood `V` of `a` with `t a + t̄ V ⊆ O` for all `t`
    have hS : IsOpen {q : I × X | mix q.1 a q.2 ∈ O} :=
      hO.preimage (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    obtain ⟨T, V, -, hV, hT, haV, hTV⟩ := generalized_tube_lemma (isCompact_univ (X := I))
      (isCompact_singleton (x := a)) hS (by rintro ⟨t, b⟩ ⟨-, rfl⟩; simpa using! ha)
    obtain ⟨p, hp, hpV⟩ := h V hV (haV rfl)
    refine eventually_prod_principal_iff.2 ((lt_mem_nhds hp).mono fun t ht u hu => ?_)
    obtain ⟨s, hs⟩ := exists_mix_eq_mix_mix ht a u
    change mix t a u ∈ O
    rw [hs]
    exact hTV (a := (s, mix p a u)) ⟨hT (mem_univ _), hpV u hu⟩
  · intro h O hO ha
    have h1 := eventually_prod_principal_iff.1 (h (hO.mem_nhds ha))
    have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    obtain ⟨p, hp, hp1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (1 : I)))).exists
    exact ⟨p, hp1, hp⟩

/-- **The book's characterization**: `U` is bounded around `a` if and only if `pᵢ a + p̄ᵢ uᵢ → a`
for all `pᵢ → 1` and `uᵢ ∈ U`. -/
theorem isBoundedAround_iff_seq
    (hc : Continuous fun q : I × X × X => mix q.1 q.2.1 q.2.2) : IsBoundedAround U a ↔
      ∀ (p : ℕ → I) (u : ℕ → X), Tendsto p atTop (𝓝 1) → (∀ n, u n ∈ U) →
        Tendsto (fun n => mix (p n) a (u n)) atTop (𝓝 a) := by
  constructor
  · intro h p u hp hu
    have h1 : Tendsto (fun n => (p n, u n)) atTop (𝓝 1 ×ˢ 𝓟 U) :=
      hp.prodMk (tendsto_principal.2 (.of_forall hu))
    have h2 := (isBoundedAround_iff_tendsto hc).1 h
    exact tendsto_def.2 fun O hO => h1 (h2 hO)
  · intro h
    by_contra hU
    simp only [IsBoundedAround] at hU
    push Not at hU
    obtain ⟨O, hO, ha, hOU⟩ := hU
    have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    obtain ⟨p, hp⟩ := exists_seq_tendsto (𝓝[<] (1 : I))
    have hp1 : ∀ᶠ n in atTop, p n < 1 := hp self_mem_nhdsWithin
    obtain ⟨u₀, hu₀, -⟩ := hOU 0 zero_lt_one
    have key : ∀ n, ∃ u ∈ U, p n < 1 → mix (p n) a u ∉ O := fun n => by
      by_cases hn : p n < 1
      · exact (hOU _ hn).imp fun u hu => ⟨hu.1, fun _ => hu.2⟩
      · exact ⟨u₀, hu₀, fun h => absurd h hn⟩
    choose u hu hu' using key
    have h1 : ∀ᶠ n in atTop, mix (p n) a (u n) ∈ O :=
      h p u (hp.mono_right nhdsWithin_le_nhds) hu (hO.mem_nhds ha)
    obtain ⟨n, hn, hn1⟩ := (h1.and hp1).exists
    exact hu' n hn1 hn

/-- A compact set is bounded around every ensemble. -/
theorem isBoundedAround_of_isCompact
    (hc : Continuous fun q : I × X × X => mix q.1 q.2.1 q.2.2) (hU : IsCompact U) (a : X) :
    IsBoundedAround U a := fun O hO ha => by
  have hS : IsOpen {q : I × X | mix q.1 a q.2 ∈ O} :=
    hO.preimage (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  obtain ⟨T, V, hT, -, h1, hUV, hTV⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : I)))
    hU hS (by rintro ⟨t, b⟩ ⟨rfl, -⟩; simpa using! ha)
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hT1 : ∀ᶠ p in 𝓝[<] (1 : I), p ∈ T := mem_nhdsWithin_of_mem_nhds (hT.mem_nhds (h1 rfl))
  obtain ⟨p, hp, hp1⟩ := (hT1.and (self_mem_nhdsWithin (s := Iio (1 : I)))).exists
  exact ⟨p, hp1, fun u hu => hTV (a := (p, u)) ⟨hp, hUV hu⟩⟩

/-- **Proposition 9 (a).** The members of a convergent sequence form a set that is bounded around
every ensemble. -/
theorem isBoundedAround_range_of_tendsto
    (hc : Continuous fun q : I × X × X => mix q.1 q.2.1 q.2.2) {u : ℕ → X} {b : X}
    (h : Tendsto u atTop (𝓝 b)) (a : X) : IsBoundedAround (range u) a :=
  (isBoundedAround_of_isCompact hc h.isCompact_insert_range a).mono (subset_insert _ _)

variable (X) in
/-- **Definition 10.** A space with mixing and a topology is mixture complete if every infinite
mixture whose partial mixtures form a bounded set converges. -/
def BoundedMixtureComplete : Prop :=
  ∀ (p : Weights) (e : ℕ → X), (∃ a, IsBoundedAround (range (p.partialMix e)) a) →
    ∃ m, Tendsto (p.partialMix e) atTop (𝓝 m)

section EnsembleSpace

variable [EnsembleSpace X]

/-- In a mixture complete space an infinite mixture converges if and only if its partial mixtures
form a bounded set, around some and then around every ensemble. -/
theorem BoundedMixtureComplete.exists_hasMixture_iff (hX : BoundedMixtureComplete X) (p : Weights)
    (e : ℕ → X) : [∃ m, p.HasMixture e m, ∃ a, IsBoundedAround (range (p.partialMix e)) a,
      ∀ a, IsBoundedAround (range (p.partialMix e)) a].TFAE := by
  tfae_have 1 → 3 := fun ⟨m, h⟩ a => isBoundedAround_range_of_tendsto continuous_mix h a
  tfae_have 3 → 2 := fun h => ⟨_, h (e 0)⟩
  tfae_have 2 → 1 := hX p e
  tfae_finish

/-- The entropy is bounded above on bounded sets. -/
theorem IsBoundedAround.bddAbove_entropy (h : IsBoundedAround U a) : BddAbove (entropy '' U) := by
  obtain ⟨p, hp, hU⟩ := h (entropy ⁻¹' Iio (entropy a + 1)) (isOpen_Iio.preimage continuous_entropy)
    (by simp)
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 hp
  refine ⟨(entropy a + 1 - p * entropy a) / (1 - p), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : entropy (mix p a u) < entropy a + 1 := hU u hu
  have h2 := entropy_mix_ge p a u
  rw [coe_symm_eq] at h2
  rw [le_div_iff₀ hp1]
  linarith

/-- The entropy is bounded below on bounded sets. -/
theorem IsBoundedAround.bddBelow_entropy (h : IsBoundedAround U a) : BddBelow (entropy '' U) := by
  obtain ⟨p, hp, hU⟩ := h (entropy ⁻¹' Ioi (entropy a - 1)) (isOpen_Ioi.preimage continuous_entropy)
    (by simp)
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 hp
  refine ⟨(entropy a - 1 - Real.binEntropy p - p * entropy a) / (1 - p), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 : entropy a - 1 < entropy (mix p a u) := hU u hu
  have h2 := entropy_mix_le p a u
  rw [coe_symm_eq] at h2
  rw [div_le_iff₀ hp1]
  linarith

/-- A space in which every infinite mixture converges whose partial mixtures have bounded entropy
is mixture complete in the sense of Definition 10. -/
theorem MixtureComplete.boundedMixtureComplete (h : MixtureComplete X) :
    BoundedMixtureComplete X := fun p e ⟨_, ha⟩ => by
  have h1 := ha.bddAbove_entropy
  have h2 := ha.bddBelow_entropy
  rw [← range_comp] at h1 h2
  exact h p e h1 h2

end EnsembleSpace

end EnsembleSpace
