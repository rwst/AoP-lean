/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.MixingDistance
public import EnsembleSpace.MissingTail.Basic
public import EnsembleSpace.MixingDistanceContinuity
public import EnsembleSpace.MixtureComplete

/-!
# The mixing distance of the space with a missing tail

Example 5 of the note `book-problems/ES4/ES4-op1.tex`, for the space of the finite mixtures of
`m = ∑ᵢ pᵢ δᵢ` and the point masses `δᵢ` (`EnsembleSpace.MissingTail.Basic`). The weight `α` of `m`
respects mixing, has values in `[0, 1]`, and is `1` for `m` and `0` for the partial mixtures `mₙ` of
`∑ᵢ pᵢ δᵢ` and for the `δᵢ`. Hence `D(mₙ, m) = 1` for every `n`, although `mₙ → m`: no dilution
weaker than one to one hides the difference between `m` and its own partial mixtures.

The space is not mixture complete, since the submixture `∑_{i ≥ 1} (pᵢ / (1 - p₀)) δᵢ` of the
convergent mixture does not converge. So it is not compact. The mixing distance is also not lower
semicontinuous: `D(mₙ, δⱼ) = 1 - pⱼ / Pₙ` for `n ≥ j`, which tends to `1 - pⱼ`, but `D(m, δⱼ) = 1`.

## Main results

* `EnsembleSpace.MissingTail.mixingDistance_partialMix_full`: `D(mₙ, m) = 1`;
* `EnsembleSpace.MissingTail.not_continuous_mixingDistance`: `D` is not continuous;
* `EnsembleSpace.MissingTail.not_mixtureComplete`, `EnsembleSpace.MissingTail.not_compactSpace`;
* `EnsembleSpace.MissingTail.eq_full_of_mix_eq`: `m` is an extreme point;
* `EnsembleSpace.MissingTail.full_separate_not_orthogonal`: `m` and `δᵢ` are separate and not
  orthogonal;
* `EnsembleSpace.MissingTail.mixingDistance_eq_tvDist_of_weight_eq_zero`: without a contribution of
  `m`, the mixing distance is the total variation distance;
* `EnsembleSpace.MissingTail.mixingDistance_partialMix_point`: `D(mₙ, δⱼ) = 1 - pⱼ / Pₙ`;
* `EnsembleSpace.MissingTail.not_lowerSemicontinuous_mixingDistance`: `D` is not lower
  semicontinuous;
* `EnsembleSpace.MissingTail.exists_hasMixture_not_continuous`: the example in one statement.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace.MissingTail

open DiscreteClassical MixingMetric

variable {p : Procedure}

/-! ### The weight of `m` as a test -/

/-- The weight of `m` changes by at most the mixing distance. -/
lemma abs_weight_sub_le (x y : FinMixture p) : |weight x - weight y| ≤ mixingDistance x y := by
  simpa using abs_sub_le_mul_mixingDistance weight_mix weight_nonneg weight_le_one x y

/-- An ensemble that does not contain `m` has mixing distance one from `m`. -/
theorem mixingDistance_full_of_weight_eq_zero {x : FinMixture p} (h : weight x = 0) :
    mixingDistance x (full p) = 1 :=
  le_antisymm (mixingDistance_le_one _ _) (by simpa [h] using abs_weight_sub_le x (full p))

/-- Example 5 (b): `D(mₙ, m) = 1` for the partial mixtures `mₙ` of `m = ∑ᵢ pᵢ δᵢ`. -/
theorem mixingDistance_partialMix_full (n : ℕ) :
    mixingDistance (p.toWeights.partialMix (point p) n) (full p) = 1 :=
  mixingDistance_full_of_weight_eq_zero (weight_partialMix_point p.toWeights id n)

/-- Example 5 (e): `D(m, δᵢ) = 1`. -/
lemma mixingDistance_full_point (i : ℕ) : mixingDistance (full p) (point p i) = 1 := by
  rw [mixingDistance_comm, mixingDistance_full_of_weight_eq_zero (weight_point i)]

/-- The topology of the mixing distance is not coarser than the topology of the space. -/
theorem not_continuous_toMixingMetric :
    ¬ Continuous (toMixingMetric : FinMixture p → MixingMetric (FinMixture p)) := fun h ↦ by
  have := tendsto_iff_dist_tendsto_zero.1 ((h.tendsto (full p)).comp hasMixture_full)
  simp only [Function.comp_apply, dist_toMixingMetric, mixingDistance_partialMix_full] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- **Example 5** (b) of `ES4-op1`: the mixing distance is not continuous. -/
theorem not_continuous_mixingDistance :
    ¬ Continuous fun q : FinMixture p × FinMixture p ↦ mixingDistance q.1 q.2 := fun h ↦
  not_continuous_toMixingMetric (continuous_mixingDistance_iff.1 h)

/-! ### The space is not mixture complete -/

variable (p) in
/-- The space is not mixture complete: the submixture `∑_{i ≥ 1} (pᵢ / (1 - p₀)) δᵢ` of the
convergent mixture `∑ᵢ pᵢ δᵢ` does not converge. -/
theorem not_mixtureComplete : ¬ MixtureComplete (FinMixture p) := fun h ↦ by
  refine not_exists_hasMixture_comp (p := p) (addRightEmbedding 1) (fun h' ↦ ?_)
    (p.toWeights.exists_hasMixture_comp h entropy_nonneg hasMixture_full _)
  obtain ⟨k, hk⟩ := h'.ge (mem_univ 0)
  exact k.succ_ne_zero hk

variable (p) in
/-- The space is not compact. -/
theorem not_compactSpace : ¬ CompactSpace (FinMixture p) := fun _ ↦
  not_mixtureComplete p (mixtureComplete_of_compactSpace _)

/-! ### `m` is an extreme point, separate from the point masses -/

/-- Example 5 (d): `m` is an extreme point: it is a mixture only of itself. -/
theorem eq_full_of_mix_eq {t : I} (ht : 0 < (t : ℝ)) {x y : FinMixture p}
    (h : full p = mix t x y) : x = full p := by
  have h' := congrArg weight h
  rw [weight_full, weight_mix, coe_symm_eq] at h'
  refine eq_full_of_weight_eq_one (le_antisymm (weight_le_one x) ?_)
  have h₁ : (1 - (t : ℝ)) * weight y ≤ 1 - t :=
    mul_le_of_le_one_right (sub_nonneg.2 t.2.2) (weight_le_one y)
  exact le_of_mul_le_mul_left (by linarith) ht

/-- Example 5 (d): `m` and the point mass `δᵢ` are separate, that is they have no common component.
They are not orthogonal, so the space is not reducible. -/
theorem full_separate_not_orthogonal (i : ℕ) :
    ¬ HasCommonComponent (full p) (point p i) ∧ ¬ Orthogonal (full p) (point p i) := by
  refine ⟨fun h ↦ h.mixingDistance_lt_one.ne (mixingDistance_full_point i), fun h ↦ ?_⟩
  have := orthogonal_iff_dist.1 h i
  simp [pointMass_apply, (p.pos i).ne'] at this

/-! ### The mixing distance of the mixtures of point masses -/

/-- A distribution of finite support, as a finite mixture of point masses. -/
def ofFiniteSupport (a : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)) (h : (Function.support a).Finite) :
    FinMixture p :=
  ⟨a, 0, Finsupp.ofSupportFinite a h, le_rfl, a.nonneg, fun i ↦ by
    rw [zero_mul, zero_add, Finsupp.ofSupportFinite_coe]⟩

@[simp] lemma dist_ofFiniteSupport (a : Distribution (1 : ℕ → Ioc (0 : ℝ) 1))
    (h : (Function.support a).Finite) : dist (ofFiniteSupport (p := p) a h) = a := rfl

lemma finite_support_posPart {a b : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)}
    (ha : (Function.support a).Finite) (h : 0 < tvDist a b) :
    (Function.support (posPart a b h)).Finite :=
  ha.subset fun i hi hi' ↦ hi <| by
    rw [posPart_apply, hi', max_eq_right (by linarith [b.nonneg i]), mul_zero]

/-- The mixing distance is at least that of the discrete classical space. -/
lemma tvDist_dist_le (x y : FinMixture p) : tvDist (dist x) (dist y) ≤ mixingDistance x y := by
  rw [← mixingDistance_eq_tvDist]
  exact mixingDistance_map_le dist_mix x y

/-- If neither `x` nor `y` contains `m`, their mixing distance is the total variation distance of
the outcomes: the distributions that hide the difference have finite support. -/
theorem mixingDistance_eq_tvDist_of_weight_eq_zero {x y : FinMixture p} (hx : weight x = 0)
    (hy : weight y = 0) : mixingDistance x y = tvDist (dist x) (dist y) := by
  refine le_antisymm ?_ (tvDist_dist_le x y)
  rcases (tvDist_nonneg (dist x) (dist y)).eq_or_lt with hT | hT
  · rw [← hT, dist_injective (eq_of_tvDist_eq_zero hT.symm), mixingDistance_self]
  have hT' : 0 < tvDist (dist y) (dist x) := tvDist_comm (dist x) (dist y) ▸ hT
  refine mixingDistance_le_of_hides hT.le
    ⟨ofFiniteSupport (posPart (dist y) (dist x) hT')
      (finite_support_posPart (weight_eq_zero_iff.1 hy) hT'),
      ofFiniteSupport (posPart (dist x) (dist y) hT)
      (finite_support_posPart (weight_eq_zero_iff.1 hx) hT), dist_injective ?_⟩
  simp only [dilute, dist_mix, dist_ofFiniteSupport]
  exact dilute_posPart hT hT'

/-- Example 5 (e): `D(mₙ, δⱼ) = 1 - pⱼ / Pₙ` for `n ≥ j`. -/
theorem mixingDistance_partialMix_point {j n : ℕ} (h : j ≤ n) :
    mixingDistance (p.toWeights.partialMix (point p) n) (point p j) =
      1 - p.toWeights j / p.toWeights.P n := by
  have h₀ : weight (p.toWeights.partialMix (point p) n) = 0 :=
    weight_partialMix_point p.toWeights id n
  rw [mixingDistance_comm, mixingDistance_eq_tvDist_of_weight_eq_zero (weight_point j) h₀,
    tvDist_eq_tsum_max, tsum_eq_single j]
  · rw [dist_point, pointMass_apply, ite_eq_left rfl, dist_partialMix_point, ite_eq_left h,
      max_eq_left, div_eq_inv_mul]
    rw [sub_nonneg, ← div_eq_inv_mul, div_le_one (p.toWeights.P_pos n)]
    exact Finset.single_le_sum (fun i _ ↦ p.toWeights.nonneg i) (by simpa [Nat.lt_succ_iff] using h)
  · intro i hi
    rw [dist_point, pointMass_apply, ite_eq_right hi, zero_sub, max_eq_right]
    exact neg_nonpos.2 ((dist _).nonneg i)

/-- Example 5 (e): `D(mₙ, δⱼ) → 1 - pⱼ`, while `mₙ → m` and `D(m, δⱼ) = 1`. -/
theorem tendsto_mixingDistance_partialMix_point (j : ℕ) :
    Tendsto (fun n ↦ mixingDistance (p.toWeights.partialMix (point p) n) (point p j)) atTop
      (𝓝 (1 - p.toWeights j)) := by
  have : Tendsto (fun n ↦ 1 - p.toWeights j / p.toWeights.P n) atTop
      (𝓝 (1 - p.toWeights j / 1)) :=
    (tendsto_const_nhds.div p.toWeights.tendsto_P one_ne_zero).const_sub 1
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [mixingDistance_partialMix_point hn]

/-- The mixing distance is not even lower semicontinuous. By Proposition 9 of the note
(`EnsembleSpace.lowerSemicontinuous_mixingDistance`) this needs a space that is not compact. -/
theorem not_lowerSemicontinuous_mixingDistance :
    ¬ LowerSemicontinuous fun q : FinMixture p × FinMixture p ↦ mixingDistance q.1 q.2 :=
  fun h ↦ by
  have h₀ := p.pos 0
  have h₁ := h (full p, point p 0) (1 - p.toWeights 0 / 2) <| by
    change _ < mixingDistance (full p) (point p 0)
    rw [mixingDistance_full_point]
    linarith
  have h₂ := (hasMixture_full.prodMk_nhds (tendsto_const_nhds (x := point p 0))).eventually h₁
  have h₃ := (tendsto_mixingDistance_partialMix_point (p := p) 0).eventually
    (gt_mem_nhds (show 1 - p.toWeights 0 < 1 - p.toWeights 0 / 2 by linarith))
  obtain ⟨n, hn, hn'⟩ := (h₂.and h₃).exists
  exact lt_asymm hn hn'

/-- **Example 5** of `ES4-op1` in one statement: in a part `X` of the discrete classical space over
`ℕ`, with the mixtures, the topology and the Shannon entropy of that space (`f` is the inclusion),
an infinite mixture can converge while its partial mixtures keep the mixing distance one from the
limit, and while one of its submixtures does not converge. -/
theorem exists_hasMixture_not_continuous :
    ∃ (X : Type) (_ : ConvexSpace ℝ X) (_ : TopologicalSpace X) (_ : EnsembleSpace X)
      (f : X → Distribution (1 : ℕ → Ioc (0 : ℝ) 1)),
      (∀ (t : I) (a b : X), f (mix t a b) = mix t (f a) (f b)) ∧ IsEmbedding f ∧
      (∀ a, entropy (f a) = entropy a) ∧
      ∃ (q : Weights) (e : ℕ → X) (m : X), q.HasMixture e m ∧
        (∀ n, mixingDistance (q.partialMix e n) m = 1) ∧
        ∃ g : ℕ ↪ ℕ, ¬ ∃ m', (q.comp g).HasMixture (e ∘ g) m' :=
  ⟨FinMixture .halving, inferInstance, inferInstance, inferInstance, dist, dist_mix,
    isEmbedding_dist, fun _ ↦ rfl, _, _, _, hasMixture_full, mixingDistance_partialMix_full,
    addRightEmbedding 1, not_exists_hasMixture_comp _ fun h ↦ by
      obtain ⟨k, hk⟩ := h.ge (mem_univ 0)
      exact k.succ_ne_zero hk⟩

end EnsembleSpace.MissingTail
