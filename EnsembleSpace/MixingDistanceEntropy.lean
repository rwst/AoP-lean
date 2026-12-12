/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy

/-!
# The entropy makes the mixing distance a metric

Results of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`, Section 4) and
of its follow-up `book-problems/ES4/ES4-op1.tex`.

If `p a + p̄ c = p b + p̄ d`, mixing `a` with `b` and `c` with `d` cannot add more entropy than the
random selection with probabilities `(p, p̄)` (Theorem 4 of the note):

  `p MS(a, b) + p̄ MS(c, d) ≤ I(p)`.

With `p = 1/(1+k)` this bounds the mixing entropy by the mixing distance (Corollary 5),

  `MS(a, b) ≤ φ(D(a, b))`,  `φ(k) = (1 + k) I(1/(1+k)) = (1 + k) log (1 + k) - k log k`,

so `D(a, b) = 0` forces `a = b`, and `D` is a metric on every ensemble space. An ensemble space
contains no ray (Corollary 6). Limits for the topology and for `D` agree (Proposition 1 of the
follow-up): if `aₙ → a` and `bₙ → b` in the topology and `D(aₙ, bₙ) → 0`, then `a = b`. The
mixing distance need not be continuous for the topology (Example 4 of the follow-up), so the
metric space `MixingMetric X` is a type synonym, not an instance on `X`.

## Main definitions

* `EnsembleSpace.mixingBound`: the function `φ`.
* `EnsembleSpace.MixingMetric X`: `X` with the mixing distance as metric.

## Main results

* `EnsembleSpace.mixingEntropy_mix_mix_symm`, `EnsembleSpace.mixingEntropy_mix_left_of_orthogonal`:
  the mixing entropy of mixtures of orthogonal ensembles.
* `EnsembleSpace.mul_mixingEntropy_add_le_binEntropy`: Theorem 4.
* `EnsembleSpace.mixingEntropy_le_mixingBound`: Corollary 5, `MS ≤ φ(D)`.
* `EnsembleSpace.mixingDistance_eq_zero_iff`: `D(a, b) = 0 ↔ a = b`.
* `EnsembleSpace.eq_of_forall_exists_mix_eq`: Corollary 6, no rays.
* `EnsembleSpace.eq_of_tendsto_of_tendsto_mixingDistance`: limits for the topology and for `D`
  agree.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Filter Topology Set

namespace EnsembleSpace

section Algebra

variable {X : Type*} [ConvexSpace ℝ X]

/-- `½ (p a + p̄ c) + ½ (p b + p̄ d) = p (½ a + ½ b) + p̄ (½ c + ½ d)`. -/
lemma mix_half_mix_mix (p : I) (a b c d : X) :
    mix half (mix p a c) (mix p b d) = mix p (mix half a b) (mix half c d) := by
  have key : mix half (mix p (pt a) (pt c)) (mix p (pt b) (pt d)) =
      mix p (mix half (pt a) (pt b)) (mix half (pt c) (pt d)) := by
    rw [← StdSimplex.weights_inj]
    simp only [weights_mix, coe_symm_half, coe_half]
    module
  simpa [sConvexComb_mix] using congrArg sConvexComb key

end Algebra

/-! ### The bound function -/

/-- `φ(k) = (1 + k) I(1/(1+k))`, in nats: `(1 + k) log (1 + k) - k log k` for `k ≥ 0`. -/
def mixingBound (k : ℝ) : ℝ := (1 + k) * binEntropy (1 + k)⁻¹

@[simp] lemma mixingBound_zero : mixingBound 0 = 0 := by simp [mixingBound]

lemma continuousAt_mixingBound {k : ℝ} (hk : 0 ≤ k) : ContinuousAt mixingBound k := by
  have h : (1 + k) ≠ 0 := by positivity
  unfold mixingBound
  exact (continuousAt_const.add continuousAt_id).mul
    (binEntropy_continuous.continuousAt.comp ((continuousAt_const.add continuousAt_id).inv₀ h))

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-! ### The mixing entropy of two mixtures -/

/-- Mixing two orthogonal ensembles in the proportions `p : p̄` and `p̄ : p` gives two ensembles of
mixing entropy `log 2 - I(p)`. -/
lemma mixingEntropy_mix_mix_symm {a b : X} (h : Orthogonal a b) (p : I) :
    mixingEntropy (mix p a b) (mix (σ p) a b) = log 2 - binEntropy p := by
  have hσ : σ half = half := Subtype.ext (coe_symm_half.trans coe_half.symm)
  have hmid : mix half (mix p a b) (mix (σ p) a b) = mix half a b := by
    rw [mix_symm (σ p) a b, symm_symm, mix_half_mix_mix, mix_symm half b a, hσ, mix_self]
  rw [mixingEntropy, hmid, h half, h p, h (σ p)]
  simp only [coe_half, binEntropy_two_inv, coe_symm_eq, binEntropy_one_sub]
  ring

/-- A common admixture `c`, orthogonal to `a` and `b`, scales the mixing entropy:
`MS(p a + p̄ c, p b + p̄ c) = p MS(a, b)`. -/
lemma mixingEntropy_mix_left_of_orthogonal {a b c : X} (ha : Orthogonal c a) (hb : Orthogonal c b)
    (p : I) : mixingEntropy (mix p a c) (mix p b c) = p * mixingEntropy a b := by
  have hm : Orthogonal c (mix half a b) :=
    (isOrthogonalFor_mix_iff half c a b (by norm_num) (by norm_num)).1 ⟨ha, hb⟩
  rw [mixingEntropy, mix_half_mix_mix, mix_self, ha.symm p, hb.symm p, hm.symm p, mixingEntropy]
  ring

/-! ### Theorem 4 and Corollary 5 -/

/-- Theorem 4 of the note: if `p a + p̄ c = p b + p̄ d`, then
`p MS(a, b) + p̄ MS(c, d) ≤ I(p)`. -/
theorem mul_mixingEntropy_add_le_binEntropy {p : I} {a b c d : X}
    (h : mix p a c = mix p b d) :
    p * mixingEntropy a b + σ p * mixingEntropy c d ≤ binEntropy p := by
  have hx : mix p a c = mix p (mix half a b) (mix half c d) := by
    rw [← mix_half_mix_mix, ← h, mix_self]
  have h₁ := entropy_mix_ge p (mix half a b) (mix half c d)
  have h₂ := entropy_mix_le p a c
  have h₃ := entropy_mix_le p b d
  rw [← hx] at h₁
  rw [← h] at h₃
  simp only [mixingEntropy]
  linarith

/-- A dilution `k` that hides the difference bounds the mixing entropy by `φ(k)`. -/
lemma mixingEntropy_le_mixingBound_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : X} (h : Hides k a b) :
    mixingEntropy a b ≤ mixingBound k := by
  obtain ⟨c, d, h⟩ := h
  have h1k : 0 < 1 + k := by linarith
  have := mul_mixingEntropy_add_le_binEntropy h
  have hcd := mul_nonneg (σ (toI (1 + k)⁻¹)).2.1 (mixingEntropy_nonneg c d)
  rw [coe_toI_inv hk] at this
  have h2 : (1 + k)⁻¹ * mixingEntropy a b ≤ binEntropy (1 + k)⁻¹ := by linarith
  calc mixingEntropy a b = (1 + k) * ((1 + k)⁻¹ * mixingEntropy a b) := by field_simp
    _ ≤ (1 + k) * binEntropy (1 + k)⁻¹ := by gcongr

/-- Corollary 5 of the note: `MS(a, b) ≤ φ(D(a, b))`. -/
theorem mixingEntropy_le_mixingBound (a b : X) :
    mixingEntropy a b ≤ mixingBound (mixingDistance a b) := by
  set D := mixingDistance a b
  -- dilutions `kₙ` with `D ≤ kₙ < D + 1/(n+1)`
  have hex : ∀ n : ℕ, ∃ k ∈ Icc (0 : ℝ) 1, k < D + 1 / (n + 1) ∧ Hides k a b := fun n ↦
    exists_hides_lt (lt_add_of_pos_right D (by positivity))
  choose k hk hkD hh using hex
  have hlim : Tendsto k atTop (𝓝 D) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ csInf_le (bddBelow_hides a b) ⟨hk n, hh n⟩) (fun n ↦ (hkD n).le)
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := D)).add h0
  exact ge_of_tendsto' ((continuousAt_mixingBound (mixingDistance_nonneg a b)).tendsto.comp hlim)
    fun n ↦ mixingEntropy_le_mixingBound_of_hides (hk n).1 (hh n)

/-- The mixing distance separates ensembles: `D` is a metric on every ensemble space. -/
theorem eq_of_mixingDistance_eq_zero {a b : X} (h : mixingDistance a b = 0) : a = b := by
  have := mixingEntropy_le_mixingBound a b
  rw [h, mixingBound_zero] at this
  exact mixingEntropy_eq_zero_iff.1 (le_antisymm this (mixingEntropy_nonneg a b))

theorem mixingDistance_eq_zero_iff {a b : X} : mixingDistance a b = 0 ↔ a = b :=
  ⟨eq_of_mixingDistance_eq_zero, fun h ↦ h ▸ mixingDistance_self a⟩

lemma mixingDistance_pos {a b : X} (h : a ≠ b) : 0 < mixingDistance a b :=
  (mixingDistance_nonneg a b).lt_of_ne (Ne.symm (mixingDistance_eq_zero_iff.not.2 h))

/-! ### Corollary 6: no rays -/

/-- Corollary 6 of the note: an ensemble space contains no ray. If the affine combinations
`(1 + t) b - t a` exist for all `t ≥ 0`, that is, `b = (1/(1+t)) rₜ + (t/(1+t)) a` for some `rₜ`,
then `a = b`. -/
theorem eq_of_forall_exists_mix_eq {a b : X}
    (h : ∀ t : ℝ, 0 ≤ t → ∃ r : X, b = mix (toI (1 + t)⁻¹) r a) : a = b := by
  refine eq_of_mixingDistance_eq_zero (le_antisymm ?_ (mixingDistance_nonneg a b))
  refine le_of_forall_pos_le_add fun k hk ↦ ?_
  obtain ⟨r, hr⟩ := h k⁻¹ (inv_nonneg.2 hk.le)
  -- `a ⊕ₖ r = b = b ⊕ₖ b`
  refine (mixingDistance_le_of_hides hk.le ⟨r, b, ?_⟩).trans (by simp)
  simp only [dilute, mix_self]
  rw [hr, mix_symm]
  congr 1
  apply Subtype.ext
  have h1 : 0 < 1 + k := by linarith
  rw [coe_symm_eq, coe_toI_inv hk.le, coe_toI_inv (inv_nonneg.2 hk.le)]
  field_simp
  ring

/-! ### Limits for the topology and for the mixing distance agree -/

/-- Proposition 1 of `ES4-op1`: if `aᵢ → a` and `bᵢ → b` in the topology of the ensemble space and
`D(aᵢ, bᵢ) → 0`, then `a = b`. -/
theorem eq_of_tendsto_of_tendsto_mixingDistance {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → X} {a b : X} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hD : Tendsto (fun i ↦ mixingDistance (u i) (v i)) l (𝓝 0)) : a = b := by
  have hMS := (continuous_mixingEntropy.tendsto (a, b)).comp (hu.prodMk_nhds hv)
  have hφ : Tendsto (fun i ↦ mixingBound (mixingDistance (u i) (v i))) l (𝓝 0) := by
    have h0 := (continuousAt_mixingBound (le_refl (0 : ℝ))).tendsto
    rw [mixingBound_zero] at h0
    exact h0.comp hD
  have : mixingEntropy a b ≤ 0 := le_of_tendsto_of_tendsto hMS hφ
    (Eventually.of_forall fun i ↦ mixingEntropy_le_mixingBound (u i) (v i))
  exact mixingEntropy_eq_zero_iff.1 (le_antisymm this (mixingEntropy_nonneg a b))

/-- A family that converges to `a` in the topology and to `b` for the mixing distance has
`a = b`. -/
theorem eq_of_tendsto_of_tendsto_mixingDistance' {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → X} {a b : X} (hu : Tendsto u l (𝓝 a))
    (hD : Tendsto (fun i ↦ mixingDistance (u i) b) l (𝓝 0)) : a = b :=
  eq_of_tendsto_of_tendsto_mixingDistance hu tendsto_const_nhds hD

/-! ### The metric space -/

variable (X) in
/-- An ensemble space with the mixing distance as metric. This is a type synonym: the topology of
the metric need not be the topology of the ensemble space. -/
def MixingMetric : Type _ := X

namespace MixingMetric

/-- The identity map from an ensemble space to its mixing metric space. -/
def toMixingMetric : X ≃ MixingMetric X := Equiv.refl _

instance : MetricSpace (MixingMetric X) where
  dist a b := mixingDistance (toMixingMetric.symm a) (toMixingMetric.symm b)
  dist_self a := mixingDistance_self (toMixingMetric.symm a)
  dist_comm a b := mixingDistance_comm (toMixingMetric.symm a) (toMixingMetric.symm b)
  dist_triangle a b c := mixingDistance_triangle (toMixingMetric.symm a)
    (toMixingMetric.symm b) (toMixingMetric.symm c)
  eq_of_dist_eq_zero h := toMixingMetric.symm.injective (eq_of_mixingDistance_eq_zero h)

lemma dist_toMixingMetric (a b : X) :
    dist (toMixingMetric a) (toMixingMetric b) = mixingDistance a b := rfl

end MixingMetric

end EnsembleSpace
