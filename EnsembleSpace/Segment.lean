/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Differences

/-!
# The segment between two ensembles

The mixtures `p a + p̄ b` of two fixed ensembles, from the chapter *Ensemble spaces* of
*Assumptions of Physics*. If `a ≠ b`, the coefficient `p` is determined by the mixture
(`pm-es-uniqueMixtureCoefficient`), and `p ↦ p a + p̄ b` is a topological embedding of `[0, 1]`.
Along a segment the mixing entropy is superadditive (`pm-es-mixingEntropyIntervalBound`), hence
monotone (`pm-es-mixingEntropyMonotonic`), and near an endpoint it has a bound that depends on the
coefficient only (`pm-es-mixingEntropyUniformBound`).

## Main definitions

* `EnsembleSpace.entropicBall a r`: the ensembles of mixing entropy less than `r` from `a`.

## Main results

* `EnsembleSpace.mix_eq_mix_iff`: `p a + p̄ b = q a + q̄ b` if and only if `a = b` or `p = q`;
* `EnsembleSpace.mix_eq_right_iff`: `p a + p̄ b = b` if and only if `a = b` or `p = 0`;
* `EnsembleSpace.isEmbedding_mix`: segments are embedded;
* `EnsembleSpace.mixingEntropy_add_le`, `EnsembleSpace.mixingEntropy_add_eq_iff`: for
  `c = p a + p̄ b`, `MS(a, c) + MS(c, b) ≤ MS(a, b)`, and the case of equality;
* `EnsembleSpace.mixingEntropy_mix_le`, `EnsembleSpace.mixingEntropy_mix_eq_iff`:
  `MS(a, c) ≤ MS(a, b)`, and the case of equality;
* `EnsembleSpace.mixingEntropy_mix_le_binEntropy`: `MS(a, p a + p̄ c) ≤ I((1 + p)/2) / (1 + p)`;
* `EnsembleSpace.isOpen_entropicBall`.
-/

@[expose] public noncomputable section

open Convexity Real Topology unitInterval

namespace EnsembleSpace

local notation "j" => LinearExtension.of ℝ

section Convex

variable {X : Type*} [ConvexSpace ℝ X] [IsCancellativeConvexSpace ℝ X]

/-- Two mixtures are equal if they are equal in the linear extension. -/
lemma mix_eq_mix_of_smul {p q : I} {a b c d : X}
    (h : (p : ℝ) • j a + (1 - p : ℝ) • j b = (q : ℝ) • j c + (1 - q : ℝ) • j d) :
    mix p a b = mix q c d :=
  LinearExtension.of_injective (R := ℝ) (by simpa only [of_mix, coe_symm_eq] using h)

/-- **The mixing coefficient is unique**: `p a + p̄ b = q a + q̄ b` if and only if `a = b` or
`p = q`. -/
theorem mix_eq_mix_iff {a b : X} {p q : I} : mix p a b = mix q a b ↔ a = b ∨ p = q := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have h' := congrArg (LinearExtension.of ℝ) h
  simp only [of_mix, coe_symm_eq] at h'
  have h0 : ((p : ℝ) - q) • (j a - j b) = 0 := by linear_combination (norm := module) h'
  rcases smul_eq_zero.1 h0 with h0 | h0
  · exact .inr (Subtype.ext (sub_eq_zero.1 h0))
  · exact .inl (LinearExtension.of_injective (R := ℝ) (sub_eq_zero.1 h0))

lemma mix_left_injective {a b : X} (hab : a ≠ b) : Function.Injective fun p : I ↦ mix p a b :=
  fun _ _ h ↦ (mix_eq_mix_iff.1 h).resolve_left hab

/-- A mixture of `a` and `b` equals `b` only if `a = b` or the coefficient of `a` is `0`. -/
theorem mix_eq_right_iff {a b : X} {p : I} : mix p a b = b ↔ a = b ∨ p = 0 := by
  simpa using mix_eq_mix_iff (a := a) (b := b) (p := p) (q := 0)

lemma mix_eq_left_iff {a b : X} {p : I} : mix p a b = a ↔ a = b ∨ p = 1 := by
  simpa using mix_eq_mix_iff (a := a) (b := b) (p := p) (q := 1)

end Convex

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

/-- **Segments are embedded**: for `a ≠ b`, `p ↦ p a + p̄ b` is a homeomorphism of `[0, 1]` onto its
image. -/
theorem isEmbedding_mix {a b : X} (hab : a ≠ b) : IsEmbedding fun p : I ↦ mix p a b :=
  ((continuous_mix_left a b).isClosedEmbedding (mix_left_injective hab)).isEmbedding

/-! ### The mixing entropy along a segment -/

section Interval

variable (p : I) (a b : X)

/-- With `u = ½ a + ½ c` and `v = ½ c + ½ b`, `c = p a + p̄ b` is the mixture `p u + p̄ v`. -/
private lemma mix_eq_mix_half : mix p a b =
    mix p (mix half a (mix p a b)) (mix half (mix p a b) b) := by
  apply LinearExtension.of_injective (R := ℝ)
  simp only [of_mix, coe_symm_eq, coe_half]
  module

/-- The midpoint of `a` and `b` is the mixture `p̄ u + p v`. -/
private lemma mix_half_eq_mix : mix half a b =
    mix (σ p) (mix half a (mix p a b)) (mix half (mix p a b) b) := by
  apply LinearExtension.of_injective (R := ℝ)
  simp only [of_mix, coe_symm_eq, coe_half]
  module

/-- **The mixing entropy on an interval**: for `c = p a + p̄ b`,
`MS(a, c) + MS(c, b) ≤ MS(a, b)`. -/
theorem mixingEntropy_add_le :
    mixingEntropy a (mix p a b) + mixingEntropy (mix p a b) b ≤ mixingEntropy a b := by
  have h₁ := entropy_mix_ge p (mix half a (mix p a b)) (mix half (mix p a b) b)
  have h₂ := entropy_mix_ge (σ p) (mix half a (mix p a b)) (mix half (mix p a b) b)
  rw [← mix_eq_mix_half] at h₁
  rw [← mix_half_eq_mix, symm_symm] at h₂
  simp only [coe_symm_eq] at h₁ h₂
  simp only [mixingEntropy]
  linarith

/-- Equality holds in `MS(a, c) + MS(c, b) ≤ MS(a, b)` if and only if `a = b` or `p ∈ {0, 1}`. -/
theorem mixingEntropy_add_eq_iff :
    mixingEntropy a (mix p a b) + mixingEntropy (mix p a b) b = mixingEntropy a b ↔
      a = b ∨ p = 0 ∨ p = 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> simp⟩
  have h₁ := entropy_mix_ge p (mix half a (mix p a b)) (mix half (mix p a b) b)
  have h₂ := entropy_mix_ge (σ p) (mix half a (mix p a b)) (mix half (mix p a b) b)
  rw [← mix_half_eq_mix, symm_symm] at h₂
  have h₃ := eq_of_entropy_mix_eq p (mix half a (mix p a b)) (mix half (mix p a b) b)
  rw [← mix_eq_mix_half] at h₁ h₃
  simp only [coe_symm_eq] at h₁ h₂ h₃
  simp only [mixingEntropy] at h
  refine (h₃ (by linarith)).imp_left fun huv ↦ ?_
  have h' := congrArg (LinearExtension.of ℝ) huv
  simp only [of_mix, coe_symm_eq, coe_half] at h'
  refine LinearExtension.of_injective (R := ℝ) ?_
  linear_combination (norm := module) (2 : ℝ) • h'

/-- **Monotonicity of the mixing entropy**: a mixture of `a` and `b` is closer to `a` than `b`. -/
theorem mixingEntropy_mix_le : mixingEntropy a (mix p a b) ≤ mixingEntropy a b :=
  (le_add_of_nonneg_right (mixingEntropy_nonneg _ _)).trans (mixingEntropy_add_le p a b)

/-- Equality holds in `MS(a, p a + p̄ b) ≤ MS(a, b)` if and only if `p = 0` or `a = b`. -/
theorem mixingEntropy_mix_eq_iff :
    mixingEntropy a (mix p a b) = mixingEntropy a b ↔ p = 0 ∨ a = b := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have h₁ := mixingEntropy_add_le p a b
  have h₂ : mixingEntropy (mix p a b) b = 0 :=
    le_antisymm (by linarith) (mixingEntropy_nonneg _ _)
  exact (mix_eq_right_iff.1 (mixingEntropy_eq_zero_iff.1 h₂)).symm

/-- **A uniform bound of the mixing entropy**: `MS(a, p a + p̄ b) ≤ I((1 + p)/2) / (1 + p)`. The
bound tends to `0` for `p → 1` and does not depend on `a` and `b`. -/
theorem mixingEntropy_mix_le_binEntropy :
    mixingEntropy a (mix p a b) ≤ (1 + p : ℝ)⁻¹ * binEntropy ((1 + p) / 2) := by
  have hp₀ := p.2.1
  have hp₁ := p.2.2
  have h0 : (0 : ℝ) < 1 + p := by linarith
  -- `e = ½ a + ½ b'`, where `b' = p a + p̄ b`, is `(1 + p)/2 a + (1 - p)/2 b`
  let s : I := ⟨(1 + p) / 2, by linarith, by linarith⟩
  let t : I := ⟨2 * p / (1 + p), by positivity, (div_le_one h0).2 (by linarith)⟩
  have hs : mix half a (mix p a b) = mix s a b := by
    apply LinearExtension.of_injective (R := ℝ)
    simp only [of_mix, coe_symm_eq, coe_half, s]
    module
  have ht : mix p a b = mix t (mix s a b) b := by
    apply LinearExtension.of_injective (R := ℝ)
    simp only [of_mix, coe_symm_eq, s, t]
    match_scalars <;> field_simp
    ring
  have h₁ := entropy_mix_le s a b
  have h₂ := entropy_mix_ge t (mix s a b) b
  rw [← ht] at h₂
  simp only [coe_symm_eq, s, t] at h₁ h₂
  have h₃ : 2 * p * entropy (mix s a b) + (1 - p) * entropy b ≤ (1 + p) * entropy (mix p a b) := by
    have := mul_le_mul_of_nonneg_left h₂ h0.le
    refine le_of_eq_of_le ?_ this
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ h0
  rw [mul_inv_cancel_left₀ h0.ne', mixingEntropy, hs]
  linear_combination h₁ + h₃ / 2

end Interval

/-! ### Entropic balls -/

/-- The entropic open ball: the ensembles `e` with `MS(a, e) < r`. -/
def entropicBall (a : X) (r : ℝ) : Set X := {e | mixingEntropy a e < r}

@[simp] lemma mem_entropicBall {a e : X} {r : ℝ} : e ∈ entropicBall a r ↔ mixingEntropy a e < r :=
  Iff.rfl

/-- **Entropic open balls are open.** -/
theorem isOpen_entropicBall (a : X) (r : ℝ) : IsOpen (entropicBall a r) := by
  have h := (continuous_mixingEntropy (X := X)).comp (g := fun q : X × X ↦ mixingEntropy q.1 q.2)
    (f := fun e : X ↦ (a, e)) (by fun_prop)
  exact h.isOpen_preimage _ (isOpen_Iio (a := r))

end EnsembleSpace
