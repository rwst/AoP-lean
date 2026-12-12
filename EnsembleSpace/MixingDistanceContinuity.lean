/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistanceEntropy

/-!
# Continuity of the mixing distance

The mixing distance `D` need not be continuous for the topology of an ensemble space
(`book-problems/ES4/ES4-op1.tex`, Example 4). This file contains the results of that note about
what continuity means and what holds without it.

* Proposition 7, (a) ⇔ (b): `D` is continuous if and only if the topology of `D` is coarser than
  the topology of the ensemble space. Sufficient: `MS ≥ ψ(D)` for an increasing `ψ` that is
  positive on `(0, 1]`. Consequences: every bounded affine map is continuous, and `(E, D)` is
  separable. Items (c) and (d), which use the normed space of differences, are in
  `EnsembleSpace.Tests`. In a compact ensemble space a continuous `D` defines the topology
  (`EnsembleSpace.isHomeomorph_toMixingMetric`).
* Proposition 9: in a compact ensemble space, `D` is lower semicontinuous.
* Proposition 10: (a) if `a = λ a' + λ̄ c`, `b = λ b' + λ̄ c` with `a' ⊥ b'`, then `D(a, b) ≤ λ`
  and `MS(a, b) ≥ λ log 2 - I(λ)` (nats); (b) if separate ensembles are orthogonal and `aₙ → a`,
  then eventually `aₙ` and `a` have a common component and `D(aₙ, a) < 1`.
-/

@[expose] public noncomputable section

open Convexity Set Filter Topology unitInterval Real

namespace EnsembleSpace

open MixingMetric

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### What continuity means -/

/-- Proposition 7, (a) ⇔ (b), of `ES4-op1`: `D` is continuous if and only if the topology of the
mixing distance is coarser than the topology of the ensemble space. -/
theorem continuous_mixingDistance_iff :
    Continuous (fun q : X × X ↦ mixingDistance q.1 q.2) ↔
      Continuous (toMixingMetric : X → MixingMetric X) := by
  constructor
  · intro h
    refine continuous_iff_continuousAt.2 fun b ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hc : Tendsto (fun x ↦ mixingDistance x b) (𝓝 b) (𝓝 0) := by
      have := (h.comp (continuous_id.prodMk (continuous_const (y := b)))).tendsto b
      simpa [Function.comp_def, mixingDistance_self] using this
    filter_upwards [hc.eventually (gt_mem_nhds hε)] with x hx
    rwa [dist_toMixingMetric]
  · intro h
    exact continuous_dist.comp (h.prodMap h)

/-- If a compact ensemble space has a continuous mixing distance, its topology is the topology of the
mixing distance. -/
theorem isHomeomorph_toMixingMetric [CompactSpace X]
    (hD : Continuous (toMixingMetric : X → MixingMetric X)) :
    IsHomeomorph (toMixingMetric : X → MixingMetric X) :=
  isHomeomorph_iff_continuous_bijective.2 ⟨hD, toMixingMetric.bijective⟩

/-- Proposition 7 of `ES4-op1`: the mixing distance is continuous if `MS ≥ ψ(D)` for a `ψ` that is
increasing on `[0, 1]` and positive on `(0, 1]`. -/
theorem continuous_toMixingMetric_of_le {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Icc 0 1))
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < ψ x)
    (hle : ∀ a b : X, ψ (mixingDistance a b) ≤ mixingEntropy a b) :
    Continuous (toMixingMetric : X → MixingMetric X) := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε' : min ε 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  filter_upwards [(tendsto_mixingEntropy (tendsto_id (x := 𝓝 b))).eventually
    (gt_mem_nhds (hpos _ hε'))] with x hx
  rw [dist_toMixingMetric]
  change mixingEntropy x b < _ at hx
  by_contra hcon
  push Not at hcon
  have h1 : min ε 1 ≤ mixingDistance x b := (min_le_left _ _).trans hcon
  have := hψ ⟨hε'.1.le, hε'.2⟩ ⟨hε'.1.le.trans h1, mixingDistance_le_one _ _⟩ h1
  linarith [hle x b]

/-- Proposition 7(i) of `ES4-op1`: if `D` is continuous, every bounded affine map is continuous,
hence a statistical quantity. -/
theorem continuous_of_affine (hD : Continuous (toMixingMetric : X → MixingMetric X)) {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) : Continuous F := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hr : 0 ≤ hi - lo := by linarith [hlo x₀, hhi x₀]
  have : Continuous fun y : MixingMetric X ↦ F (toMixingMetric.symm y) := by
    refine Metric.continuous_iff.2 fun y ε hε ↦ ⟨ε / (hi - lo + 1), by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h := abs_sub_le_mul_mixingDistance hF hlo hhi (toMixingMetric.symm z)
      (toMixingMetric.symm y)
    have hd : mixingDistance (toMixingMetric.symm z) (toMixingMetric.symm y) <
        ε / (hi - lo + 1) := hz
    have h0 := mixingDistance_nonneg (toMixingMetric.symm z) (toMixingMetric.symm y)
    have : (hi - lo + 1) * mixingDistance (toMixingMetric.symm z) (toMixingMetric.symm y) < ε := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at hd
    nlinarith
  exact this.comp hD

/-- Proposition 7(ii) of `ES4-op1`: if `D` is continuous, `(E, D)` is separable. -/
theorem separableSpace_mixingMetric (hD : Continuous (toMixingMetric : X → MixingMetric X)) :
    TopologicalSpace.SeparableSpace (MixingMetric X) :=
  toMixingMetric.surjective.denseRange.separableSpace hD

/-! ### Half of continuity -/

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- Dilutions of at most `r` that hide a difference, in terms of the coefficient `t = 1 / (1 + k)`
of the mixture. -/
lemma exists_hides_le_iff {r : ℝ} (hr : 0 ≤ r) {a b : X} :
    (∃ k ∈ Icc (0 : ℝ) r, Hides k a b) ↔
      ∃ t : I, (1 + r)⁻¹ ≤ (t : ℝ) ∧ ∃ c d : X, mix t a c = mix t b d := by
  constructor
  · rintro ⟨k, ⟨hk0, hkr⟩, c, d, h⟩
    refine ⟨toI (1 + k)⁻¹, ?_, c, d, h⟩
    rw [coe_toI_inv hk0]
    exact inv_anti₀ (by linarith) (by linarith)
  · rintro ⟨t, ht, c, d, h⟩
    have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht
    refine ⟨(t : ℝ)⁻¹ - 1, ⟨?_, ?_⟩, c, d, ?_⟩
    · rw [sub_nonneg]
      exact (one_le_inv₀ ht0).2 t.2.2
    · have := (inv_le_comm₀ ht0 (by positivity)).2 ht
      linarith
    · have h1 : (1 + ((t : ℝ)⁻¹ - 1))⁻¹ = t := by rw [add_sub_cancel, inv_inv]
      have : toI (1 + ((t : ℝ)⁻¹ - 1))⁻¹ = t := by
        ext
        rw [h1, coe_toI t.2.1 t.2.2]
      rw [dilute, dilute, this, h]

/-- In a compact ensemble space, the pairs hidden by a dilution at most `r` form a closed set. -/
lemma isClosed_setOf_exists_hides [CompactSpace X] {r : ℝ} (hr : 0 ≤ r) :
    IsClosed {q : X × X | ∃ k ∈ Icc (0 : ℝ) r, Hides k q.1 q.2} := by
  let C : Set (I × X × X × X × X) :=
    {z | (1 + r)⁻¹ ≤ (z.1 : ℝ)} ∩ {z | mix z.1 z.2.1 z.2.2.2.1 = mix z.1 z.2.2.1 z.2.2.2.2}
  have h₁ : Continuous fun z : I × X × X × X × X ↦ mix z.1 z.2.1 z.2.2.2.1 :=
    continuous_mix.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
      continuous_snd.snd.snd.fst))
  have h₂ : Continuous fun z : I × X × X × X × X ↦ mix z.1 z.2.2.1 z.2.2.2.2 :=
    continuous_mix.comp (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk
      continuous_snd.snd.snd.snd))
  have hC : IsClosed C :=
    (isClosed_le continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
      (isClosed_eq h₁ h₂)
  have : {q : X × X | ∃ k ∈ Icc (0 : ℝ) r, Hides k q.1 q.2} =
      (fun z : I × X × X × X × X ↦ (z.2.1, z.2.2.1)) '' C := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, exists_hides_le_iff hr, mem_image, C, mem_inter_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, c, d, h⟩
      exact ⟨(t, a, b, c, d), ⟨ht, h⟩, rfl, rfl⟩
    · rintro ⟨⟨t, a', b', c, d⟩, ⟨ht, h⟩, rfl, rfl⟩
      exact ⟨t, ht, c, d, h⟩
  rw [this]
  exact (hC.isCompact.image (by fun_prop)).isClosed

/-- Proposition 9 of `ES4-op1`: in a compact ensemble space the mixing distance is lower
semicontinuous. -/
theorem lowerSemicontinuous_mixingDistance [CompactSpace X] :
    LowerSemicontinuous fun q : X × X ↦ mixingDistance q.1 q.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ ?_
  rcases lt_or_ge y 0 with hy | hy
  · convert isClosed_empty
    ext q
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    linarith [mixingDistance_nonneg q.1 q.2]
  have : (fun q : X × X ↦ mixingDistance q.1 q.2) ⁻¹' Iic y =
      ⋂ n : ℕ, {q : X × X | ∃ k ∈ Icc (0 : ℝ) (y + 1 / (n + 1)), Hides k q.1 q.2} := by
    ext q
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n
      obtain ⟨k, hk, hkr, hh⟩ := exists_hides_lt (lt_of_le_of_lt h
        (lt_add_of_pos_right y (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      exact ⟨k, ⟨hk.1, hkr.le⟩, hh⟩
    · intro h
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨k, ⟨hk0, hkr⟩, hh⟩ := h n
      linarith [mixingDistance_le_of_hides hk0 hh]
  rw [this]
  exact isClosed_iInter fun n ↦ isClosed_setOf_exists_hides (by positivity)

/-! ### Common components -/

/-- Proposition 10(a) of `ES4-op1`: if `a = λ a' + λ̄ c` and `b = λ b' + λ̄ c` with `a' ⊥ b'`, then
`D(a, b) ≤ λ` and `MS(a, b) ≥ λ log 2 - I(λ)`. -/
theorem mixingDistance_le_and_le_mixingEntropy (l : I) {a' b' c : X} (h : Orthogonal a' b') :
    mixingDistance (mix l a' c) (mix l b' c) ≤ l ∧
      l * log 2 - binEntropy l ≤ mixingEntropy (mix l a' c) (mix l b' c) := by
  refine ⟨(mixingDistance_mix_le' l a' b' c).trans
    (mul_le_of_le_one_right l.2.1 (mixingDistance_le_one _ _)), ?_⟩
  have hmid : mix half (mix l a' c) (mix l b' c) = mix l (mix half a' b') c := by
    rw [mix_half_mix_mix, mix_self]
  have hc := entropy_mix_ge l (mix half a' b') c
  have ho := h half
  rw [coe_half, coe_symm_half, binEntropy_two_inv] at ho
  have ha := entropy_mix_le l a' c
  have hb := entropy_mix_le l b' c
  rw [mixingEntropy, hmid]
  rw [ho] at hc
  nlinarith [l.2.1]

/-- `a` and `b` have a common component: `a = μ c + μ̄ a'` and `b = ν c + ν̄ b'` with `μ, ν > 0`. -/
def HasCommonComponent (a b : X) : Prop :=
  ∃ (c : X) (μ ν : I), 0 < (μ : ℝ) ∧ 0 < (ν : ℝ) ∧ ∃ a' b' : X, a = mix μ c a' ∧ b = mix ν c b'

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- A component of weight `μ` contains a component of each weight `κ ≤ μ`. -/
lemma mix_eq_mix_mix_of_le {κ μ : I} (hκ : (κ : ℝ) ≤ μ) (hκ1 : (κ : ℝ) < 1) (hμ : 0 < (μ : ℝ))
    (c x : X) :
    mix μ c x = mix κ c (mix (toI ((μ - κ) / (1 - κ))) c x) := by
  have h1 : 0 < 1 - (κ : ℝ) := by linarith
  have hr : (toI ((μ - κ) / (1 - κ)) : ℝ) = (μ - κ) / (1 - κ) :=
    coe_toI (div_nonneg (by linarith) h1.le) ((div_le_one h1).2 (by linarith [μ.2.2]))
  have ht : (toI (κ / μ) : ℝ) = κ / μ := coe_toI (div_nonneg κ.2.1 hμ.le) ((div_le_one hμ).2 hκ)
  rw [mix_assoc (t := μ) (t' := toI (κ / μ)), mix_self]
  · rw [ht]
    field_simp
  · rw [coe_symm_eq, coe_symm_eq, hr, ht]
    field_simp

omit [TopologicalSpace X] [EnsembleSpace X] in
/-- Ensembles with a common component have mixing distance less than one. -/
theorem HasCommonComponent.mixingDistance_lt_one {a b : X} (h : HasCommonComponent a b) :
    mixingDistance a b < 1 := by
  obtain ⟨c, μ, ν, hμ, hν, a', b', rfl, rfl⟩ := h
  set κ : I := min μ ν
  have hκ : 0 < (κ : ℝ) := lt_min hμ hν
  rcases (κ.2.2).lt_or_eq with hκ1 | hκ1
  · rw [mix_eq_mix_mix_of_le (min_le_left μ ν) hκ1 hμ,
      mix_eq_mix_mix_of_le (min_le_right μ ν) hκ1 hν]
    refine (mixingDistance_mix_le κ c _ _).trans_lt ?_
    rw [coe_symm_eq]
    nlinarith [mixingDistance_le_one (mix (toI ((μ - κ) / (1 - κ))) c a')
      (mix (toI ((ν - κ) / (1 - κ))) c b'), mixingDistance_nonneg (mix (toI ((μ - κ) / (1 - κ))) c a')
      (mix (toI ((ν - κ) / (1 - κ))) c b')]
  · have hμ1 : μ = 1 := Subtype.ext (le_antisymm μ.2.2
      (by rw [Set.Icc.coe_one, ← hκ1]; exact min_le_left μ ν))
    have hν1 : ν = 1 := Subtype.ext (le_antisymm ν.2.2
      (by rw [Set.Icc.coe_one, ← hκ1]; exact min_le_right μ ν))
    rw [hμ1, hν1, mix_one, mix_one, mixingDistance_self]
    exact one_pos

/-- Proposition 10(b) of `ES4-op1`: if separate ensembles are orthogonal and `aᵢ → a`, then for
large `i` the ensembles `aᵢ` and `a` have a common component and `D(aᵢ, a) < 1`. -/
theorem eventually_hasCommonComponent
    (hsep : ∀ a b : X, ¬ HasCommonComponent a b → Orthogonal a b) {ι : Type*} {l : Filter ι}
    {u : ι → X} {a : X} (h : Tendsto u l (𝓝 a)) :
    ∀ᶠ i in l, HasCommonComponent (u i) a ∧ mixingDistance (u i) a < 1 := by
  filter_upwards [(tendsto_mixingEntropy h).eventually (gt_mem_nhds (log_pos one_lt_two))]
    with i hi
  have hc : HasCommonComponent (u i) a := by
    by_contra hn
    rw [mixingEntropy_eq_log_two_iff.2 (hsep _ _ hn)] at hi
    exact lt_irrefl _ hi
  exact ⟨hc, hc.mixingDistance_lt_one⟩

end EnsembleSpace
