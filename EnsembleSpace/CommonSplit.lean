/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistanceContinuity
import EnsembleSpace.FractionCapacity
import EnsembleSpace.FiniteClassical.BrietHarremoes

/-!
# Common splits

A yes/no question that two preparations answer by themselves bounds their mixing entropy and their
mixing distance from below, in every ensemble space (`book-problems/ES4/ES4-op1-op1.tex`,
Sections 4 and 5).

A *common split* of `a` and `b` is `a = α a₁ + ᾱ a₂`, `b = β b₁ + β̄ b₂` with each of `a₁, b₁`
orthogonal to each of `a₂, b₂`. The note leaves out a part whose coefficient is zero. Here all four
orthogonalities are always required. Nothing is lost if `α ≠ β`: a part of `a` with coefficient zero
can be replaced by the corresponding part of `b`, and conversely.

## Main definitions

* `EnsembleSpace.IsCommonSplit`: Definition 4.
* `EnsembleSpace.IsSeparatingSplit`, `EnsembleSpace.HasSeparatingSplit`: Definition 8.

## Main results

* `EnsembleSpace.add_le_one_of_orthogonal`: Proposition 6(a), orthogonal components of one ensemble
  have weights that add up to at most one.
* `EnsembleSpace.sub_le_mixingDistance`, `EnsembleSpace.Orthogonal.mixingDistance_eq_one`:
  Proposition 6(b).
* `EnsembleSpace.IsCommonSplit.le_mixingEntropy`, `EnsembleSpace.log_two_sub_binEntropy_le_split`:
  Theorem 5.
* `EnsembleSpace.IsCommonSplit.abs_sub_le`: Corollary 7.
* `EnsembleSpace.IsSeparatingSplit.mixingDistance_eq`,
  `EnsembleSpace.HasSeparatingSplit.le_mixingEntropy`: Proposition 9.
* `EnsembleSpace.le_mixingEntropy_of_hasSeparatingSplit`,
  `EnsembleSpace.continuous_mixingDistance_of_hasSeparatingSplit`: Theorem 10.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Set Filter Topology

namespace EnsembleSpace

open MixingMetric

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### Orthogonal parts -/

/-- **Proposition 6(a)** of `ES4-op1-op1`: if `g ⊥ h` are components of one ensemble, with the weights
`μ` and `ν`, then `μ + ν ≤ 1`. -/
theorem add_le_one_of_orthogonal {g h e f : X} {μ ν : I} (hx : mix μ g e = mix ν h f)
    (hgh : Orthogonal g h) : (μ : ℝ) + ν ≤ 1 := by
  rw [mix_symm ν] at hx
  have := le_of_mix_eq_mix hx.symm hgh
  rw [coe_symm_eq] at this
  linarith

/-- **Proposition 6(b)** of `ES4-op1-op1`: `D(a, b) ≥ α - β` for `a = α a₁ + ᾱ a₂` and
`b = β b₁ + β̄ b₂` with `a₁ ⊥ b₂`. -/
theorem sub_le_mixingDistance {a₁ a₂ b₁ b₂ : X} {α β : I} (h : Orthogonal a₁ b₂) :
    (α : ℝ) - β ≤ mixingDistance (mix α a₁ a₂) (mix β b₁ b₂) := by
  refine le_csInf (nonempty_hides _ _) ?_
  rintro k ⟨⟨hk, -⟩, c, d, hcd⟩
  rw [dilute, dilute, mix_symm β] at hcd
  obtain ⟨r, h₁⟩ := exists_mix_mix_eq (toI (1 + k)⁻¹) α a₁ a₂ c
  obtain ⟨s, h₂⟩ := exists_mix_mix_eq (toI (1 + k)⁻¹) (σ β) b₂ b₁ d
  rw [h₁, h₂] at hcd
  have := add_le_one_of_orthogonal hcd h
  simp only [Set.Icc.coe_mul, coe_toI_inv hk, coe_symm_eq] at this
  rw [← mul_add, inv_mul_le_iff₀ (by linarith)] at this
  linarith

/-- Orthogonal ensembles have the mixing distance one, in every ensemble space. -/
theorem Orthogonal.mixingDistance_eq_one {a b : X} (h : Orthogonal a b) :
    mixingDistance a b = 1 := by
  refine le_antisymm (mixingDistance_le_one _ _) ?_
  simpa using sub_le_mixingDistance (α := 1) (β := 0) (a₂ := a) (b₁ := b) h

/-! ### Common splits -/

/-- A mixture of ensembles orthogonal to `x` is orthogonal to `x`, for every coefficient. -/
lemma Orthogonal.mix_right {x y z : X} (hy : Orthogonal x y) (hz : Orthogonal x z) (t : I) :
    Orthogonal x (mix t y z) := by
  rcases t.2.1.eq_or_lt with h | h
  · obtain rfl : t = 0 := Subtype.ext h.symm
    simpa using hz
  rcases t.2.2.eq_or_lt with h' | h'
  · obtain rfl : t = 1 := Subtype.ext h'
    simpa using hy
  exact (isOrthogonalFor_mix_iff t x y z h h').1 ⟨hy, hz⟩

/-- **Definition 4** of `ES4-op1-op1`: a common split `a = α a₁ + ᾱ a₂`, `b = β b₁ + β̄ b₂` of `a` and
`b`. Each of `a₁`, `b₁` is orthogonal to each of `a₂`, `b₂`. -/
structure IsCommonSplit (α β : I) (a b a₁ a₂ b₁ b₂ : X) : Prop where
  eq_left : a = mix α a₁ a₂
  eq_right : b = mix β b₁ b₂
  orthogonal₁₂ : Orthogonal a₁ a₂
  orthogonal₁₂' : Orthogonal a₁ b₂
  orthogonal₂₁ : Orthogonal b₁ a₂
  orthogonal₂₂ : Orthogonal b₁ b₂

variable {α β : I} {a b a₁ a₂ b₁ b₂ : X}

/-- Exchanging the two ensembles. -/
lemma IsCommonSplit.symm (h : IsCommonSplit α β a b a₁ a₂ b₁ b₂) :
    IsCommonSplit β α b a b₁ b₂ a₁ a₂ :=
  ⟨h.eq_right, h.eq_left, h.orthogonal₂₂, h.orthogonal₂₁, h.orthogonal₁₂', h.orthogonal₁₂⟩

/-- **Proposition 6(b)** for a common split. -/
theorem IsCommonSplit.abs_sub_le_mixingDistance (h : IsCommonSplit α β a b a₁ a₂ b₁ b₂) :
    |(α : ℝ) - β| ≤ mixingDistance a b := by
  obtain ⟨rfl, rfl, -, h₁, h₂, -⟩ := h
  refine abs_le'.2 ⟨sub_le_mixingDistance h₁, ?_⟩
  rw [neg_sub, mixingDistance_comm]
  exact sub_le_mixingDistance h₂

/-- **Theorem 5** of `ES4-op1-op1`, first inequality, in nats: the mixing entropy of `a` and `b` is at
least that of the two answers to the question. -/
theorem IsCommonSplit.le_mixingEntropy (h : IsCommonSplit α β a b a₁ a₂ b₁ b₂) :
    binEntropy ((α + β) / 2) - 2⁻¹ * binEntropy α - 2⁻¹ * binEntropy β ≤ mixingEntropy a b := by
  rw [h.eq_left, h.eq_right]
  have hα := α.2
  have hβ := β.2
  by_cases h0 : (α : ℝ) + β = 0
  · have : (α : ℝ) = 0 := by linarith [hα.1, hβ.1]
    have : (β : ℝ) = 0 := by linarith [hα.1, hβ.1]
    simpa [*] using mixingEntropy_nonneg _ _
  by_cases h2 : (α : ℝ) + β = 2
  · have : (α : ℝ) = 1 := by linarith [hα.2, hβ.2]
    have : (β : ℝ) = 1 := by linarith [hα.2, hβ.2]
    simpa [*] using mixingEntropy_nonneg _ _
  have h0' : 0 < (α : ℝ) + β := lt_of_le_of_ne (by linarith [hα.1, hβ.1]) (Ne.symm h0)
  have h2' : 0 < 2 - ((α : ℝ) + β) :=
    lt_of_le_of_ne (by linarith [hα.2, hβ.2]) (fun h ↦ h2 (by linarith))
  set μ : I := toI ((α + β) / 2)
  have hμ : (μ : ℝ) = (α + β) / 2 := coe_toI (by linarith) (by linarith)
  set r : I := toI (α / (α + β))
  have hr : (r : ℝ) = α / (α + β) := coe_toI (div_nonneg hα.1 h0'.le)
    ((div_le_one h0').2 (by linarith [hβ.1]))
  set s : I := toI ((1 - α) / (2 - (α + β)))
  have hs : (s : ℝ) = (1 - α) / (2 - (α + β)) := coe_toI
    (div_nonneg (by linarith [hα.2]) h2'.le) ((div_le_one h2').2 (by linarith [hβ.2]))
  have key : mix half (mix α a₁ a₂) (mix β b₁ b₂) = mix μ (mix r a₁ b₁) (mix s a₂ b₂) := by
    refine LinearExtension.of_injective (R := ℝ) ?_
    simp only [of_mix, coe_symm_eq, hμ, hr, hs, coe_half]
    match_scalars <;> field_simp <;> ring
  have hor : Orthogonal (mix r a₁ b₁) (mix s a₂ b₂) :=
    ((h.orthogonal₁₂.mix_right h.orthogonal₁₂' s).symm.mix_right
      (h.orthogonal₂₁.mix_right h.orthogonal₂₂ s).symm r).symm
  have e₁ := mul_le_mul_of_nonneg_left (entropy_mix_ge r a₁ b₁) μ.2.1
  have e₂ := mul_le_mul_of_nonneg_left (entropy_mix_ge s a₂ b₂) (σ μ).2.1
  have c₁ : (μ : ℝ) * (r * entropy a₁ + σ r * entropy b₁) =
      2⁻¹ * α * entropy a₁ + 2⁻¹ * β * entropy b₁ := by
    simp only [coe_symm_eq, hμ, hr]
    field_simp
    ring
  have c₂ : (σ μ : ℝ) * (s * entropy a₂ + σ s * entropy b₂) =
      2⁻¹ * (1 - α) * entropy a₂ + 2⁻¹ * (1 - β) * entropy b₂ := by
    simp only [coe_symm_eq, hμ, hs]
    field_simp
    ring
  rw [c₁] at e₁
  rw [c₂] at e₂
  rw [mixingEntropy, key, hor μ, h.orthogonal₁₂ α, h.orthogonal₂₂ β, hμ]
  simp only [coe_symm_eq, hμ] at e₁ e₂ ⊢
  linarith

/-- **Theorem 5** of `ES4-op1-op1`, second inequality. It is the classical inequality `MS ≥ ψ(D)` for
two outcomes. -/
theorem log_two_sub_binEntropy_le_split (α β : I) :
    log 2 - binEntropy ((1 + |(α : ℝ) - β|) / 2) ≤
      binEntropy ((α + β) / 2) - 2⁻¹ * binEntropy α - 2⁻¹ * binEntropy β := by
  classical
  let u := StdSimplex.single (R := ℝ) true
  let v := StdSimplex.single (R := ℝ) false
  have huv : Orthogonal u v := FiniteClassical.orthogonal_single (by simp)
  have hu : entropy u = 0 := FiniteClassical.entropy_single true
  have hv : entropy v = 0 := FiniteClassical.entropy_single false
  have hD : |(α : ℝ) - β| ≤ mixingDistance (mix α u v) (mix β u v) :=
    IsCommonSplit.abs_sub_le_mixingDistance ⟨rfl, rfl, huv, huv, huv, huv⟩
  have hmid : mix half (mix α u v) (mix β u v) = mix (toI ((α + β) / 2)) u v := by
    refine LinearExtension.of_injective (R := ℝ) ?_
    simp only [of_mix, coe_symm_eq, coe_half, coe_toI (r := ((α : ℝ) + β) / 2)
      (by linarith [α.2.1, β.2.1]) (by linarith [α.2.2, β.2.2])]
    match_scalars <;> ring
  have h := FiniteClassical.le_mixingEntropy (mix α u v) (mix β u v)
  rw [mixingEntropy, hmid, huv, huv, huv, hu, hv, coe_toI (r := ((α : ℝ) + β) / 2)
      (by linarith [α.2.1, β.2.1]) (by linarith [α.2.2, β.2.2])] at h
  have hm := strictMonoOn_log_two_sub_binEntropy.monotoneOn
    ⟨abs_nonneg _, hD.trans (mixingDistance_le_one _ _)⟩
    ⟨mixingDistance_nonneg _ _, mixingDistance_le_one _ _⟩ hD
  simp only [mul_zero, add_zero] at h hm
  linarith

/-- **Theorem 5** of `ES4-op1-op1`, last inequality, in nats. -/
theorem IsCommonSplit.sq_div_two_le_mixingEntropy (h : IsCommonSplit α β a b a₁ a₂ b₁ b₂) :
    ((α : ℝ) - β) ^ 2 / 2 ≤ mixingEntropy a b := by
  have h₁ := (h.abs_sub_le_mixingDistance).trans (mixingDistance_le_one _ _)
  have h₂ := sq_div_two_le_log_two_sub_binEntropy (u := |(α : ℝ) - β|)
    ⟨by linarith [abs_nonneg ((α : ℝ) - β)], h₁⟩
  rw [sq_abs] at h₂
  exact h₂.trans ((log_two_sub_binEntropy_le_split α β).trans h.le_mixingEntropy)

/-- **Corollary 7** of `ES4-op1-op1`, in nats: `|α - β| ≤ √(2 MS(a, b))`. -/
theorem IsCommonSplit.abs_sub_le (h : IsCommonSplit α β a b a₁ a₂ b₁ b₂) :
    |(α : ℝ) - β| ≤ √(2 * mixingEntropy a b) :=
  abs_le_sqrt (by linarith [h.sq_div_two_le_mixingEntropy])

/-- **Corollary 7** of `ES4-op1-op1`: if `uₙ → a`, the coefficients of all common splits of `uₙ` and
`a` approach each other. -/
theorem tendsto_sub_of_isCommonSplit {ι : Type*} {l : Filter ι} {u : ι → X} {α β : ι → I}
    {a₁ a₂ b₁ b₂ : ι → X} (hu : Tendsto u l (𝓝 a))
    (h : ∀ i, IsCommonSplit (α i) (β i) (u i) a (a₁ i) (a₂ i) (b₁ i) (b₂ i)) :
    Tendsto (fun i ↦ (α i : ℝ) - β i) l (𝓝 0) := by
  refine squeeze_zero_norm (fun i ↦ (h i).abs_sub_le) ?_
  simpa using ((tendsto_mixingEntropy hu).const_mul 2).sqrt

/-! ### Separating splits -/

/-- **Definition 8** of `ES4-op1-op1`: a common split with `λ = α - β > 0` is separating if
`a₁ = (β/α) b₁ + (λ/α) a'` and `b₂ = (ᾱ/β̄) a₂ + (λ/β̄) b'` for ensembles `a'` and `b'`. -/
structure IsSeparatingSplit (α β : I) (a b a₁ a₂ b₁ b₂ : X) : Prop
    extends IsCommonSplit α β a b a₁ a₂ b₁ b₂ where
  lt : (β : ℝ) < α
  exists_left : ∃ (u : I) (a' : X), (α : ℝ) * u = β ∧ a₁ = mix u b₁ a'
  exists_right : ∃ (v : I) (b' : X), (σ β : ℝ) * v = σ α ∧ b₂ = mix v a₂ b'

/-- `a` and `b` have a separating split. -/
def HasSeparatingSplit (a b : X) : Prop :=
  ∃ (α β : I) (a₁ a₂ b₁ b₂ : X), IsSeparatingSplit α β a b a₁ a₂ b₁ b₂

/-- **Proposition 9** of `ES4-op1-op1`: for a separating split `D(a, b) = α - β`. -/
theorem IsSeparatingSplit.mixingDistance_eq (h : IsSeparatingSplit α β a b a₁ a₂ b₁ b₂) :
    mixingDistance a b = α - β := by
  have hl := h.lt
  refine le_antisymm ?_ ((le_abs_self _).trans h.abs_sub_le_mixingDistance)
  obtain ⟨u, a', hu, h₁⟩ := h.exists_left
  obtain ⟨v, b', hv, h₂⟩ := h.exists_right
  -- the surpluses, exchanged, hide the difference
  refine mixingDistance_le_of_hides (by linarith) ⟨b', a', ?_⟩
  rw [h.eq_left, h.eq_right, h₁, h₂]
  refine LinearExtension.of_injective (R := ℝ) ?_
  have hk : (0 : ℝ) ≤ α - β := by linarith
  have hk' : 1 + ((α : ℝ) - β) ≠ 0 := by positivity
  simp only [dilute, of_mix, coe_symm_eq, coe_toI_inv hk] at hv ⊢
  match_scalars <;> field_simp <;>
    first | linear_combination hu | linear_combination -hu | linear_combination hv |
      linear_combination -hv

/-- **Proposition 9** of `ES4-op1-op1`, in nats: `MS(a, b) ≥ ψ(D(a, b))` if there is a separating
split. -/
theorem HasSeparatingSplit.le_mixingEntropy (h : HasSeparatingSplit a b) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  obtain ⟨α, β, a₁, a₂, b₁, b₂, h⟩ := h
  have := log_two_sub_binEntropy_le_split α β
  rw [abs_of_pos (sub_pos.2 h.lt), ← h.mixingDistance_eq] at this
  exact this.trans h.le_mixingEntropy

/-- **Theorem 10** of `ES4-op1-op1`, in nats: if every two distinct ensembles have a separating split,
the Pinsker-type inequality of the standard cases holds. -/
theorem le_mixingEntropy_of_hasSeparatingSplit
    (H : ∀ a b : X, a ≠ b → HasSeparatingSplit a b) (a b : X) :
    log 2 - binEntropy ((1 + mixingDistance a b) / 2) ≤ mixingEntropy a b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [mixingDistance_self, mixingEntropy_self, add_zero, one_div, binEntropy_two_inv, sub_self]
  · exact (H a b hab).le_mixingEntropy

/-- **Theorem 10** of `ES4-op1-op1`: if every two distinct ensembles have a separating split, the mixing
distance is continuous. -/
theorem continuous_toMixingMetric_of_hasSeparatingSplit
    (H : ∀ a b : X, a ≠ b → HasSeparatingSplit a b) :
    Continuous (toMixingMetric : X → MixingMetric X) :=
  continuous_toMixingMetric_of_le (ψ := fun u ↦ log 2 - binEntropy ((1 + u) / 2))
    strictMonoOn_log_two_sub_binEntropy.monotoneOn
    (fun _ hx ↦ log_two_sub_binEntropy_pos hx.1.ne') (le_mixingEntropy_of_hasSeparatingSplit H)

/-- **Theorem 10** of `ES4-op1-op1`, the mixing distance as a function of two ensembles. -/
theorem continuous_mixingDistance_of_hasSeparatingSplit
    (H : ∀ a b : X, a ≠ b → HasSeparatingSplit a b) :
    Continuous fun q : X × X ↦ mixingDistance q.1 q.2 :=
  continuous_mixingDistance_iff.2 (continuous_toMixingMetric_of_hasSeparatingSplit H)

/-- **Theorem 10** of `ES4-op1-op1`, last statement: then every bounded quantity that respects mixing is
continuous, that is, a statistical quantity. -/
theorem continuous_of_affine_of_hasSeparatingSplit
    (H : ∀ a b : X, a ≠ b → HasSeparatingSplit a b) {F : X → ℝ}
    (hF : ∀ (p : I) (a b : X), F (mix p a b) = p * F a + σ p * F b) {lo hi : ℝ}
    (hlo : ∀ x, lo ≤ F x) (hhi : ∀ x, F x ≤ hi) : Continuous F :=
  continuous_of_affine (continuous_toMixingMetric_of_hasSeparatingSplit H) hF hlo hhi

end EnsembleSpace
