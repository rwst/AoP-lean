/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Ensemble spaces

The axioms of ensemble, mixture and entropy of the chapter *Ensemble spaces* of
*Assumptions of Physics* (labels `pm-es-axiomEnsemble`, `pm-es-axiomMixture`,
`pm-es-axiomEntropy`).

* **Ensemble.** An ensemble space is a non-empty `T₀`, second countable topological space.
* **Mixture.** Mixing `p a + p̄ b`, `p ∈ [0, 1]`, `p̄ = 1 - p`, is continuous in `(p, a, b)` and
  satisfies identity, idempotence, commutativity and associativity. These are the axioms of a
  convex space for binary combinations; we take Mathlib's `Convexity.ConvexSpace ℝ X`, which
  provides all finite convex combinations, and define `mix p a b` as its binary combination.
  The book's identity, idempotence, commutativity and associativity are `mix_one`, `mix_self`,
  `mix_symm` and `mix_assoc`.
* **Entropy.** A continuous `S : X → ℝ` with
  - strict concavity: `p S(a) + p̄ S(b) ≤ S(p a + p̄ b)`, with equality only if `a = b` or
    `p ∈ {0, 1}`;
  - the upper variability bound `S(p a + p̄ b) ≤ I(p) + p S(a) + p̄ S(b)`; if equality holds for
    one `p ∈ (0, 1)`, it holds for all `p ∈ [0, 1]`, and `a` and `b` are called *orthogonal*;
  - mixtures preserve orthogonality: for `p ∈ (0, 1)`, `a ⊥ b` and `a ⊥ c` if and only if
    `a ⊥ p b + p̄ c`.

The book leaves the universal function `I(p) = I(p, p̄)` open in the axiom and proves that it is
Shannon's entropy up to a positive factor, the unit of entropy (`pm-es-entropyUnique`). We fix the
unit to the nat: `I = Real.binEntropy`, `I(1/2) = log 2`. The book's bits correspond to dividing
`S` by `log 2`. The book's "for any `p ∈ (0, 1)`" in the last axiom is read as "for every".

## Main definitions

* `EnsembleSpace.mix`: the mixture `p a + p̄ b`.
* `EnsembleSpace.IsOrthogonalFor`: equality in the upper variability bound for all `p`.
* `EnsembleSpace`: the class of ensemble spaces, with the entropy `EnsembleSpace.entropy`.
* `EnsembleSpace.Orthogonal`: orthogonality (mutual exclusion) of two ensembles.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

lemma coe_add_coe_symm (p : I) : (p : ℝ) + (σ p : ℝ) = 1 := by
  rw [coe_symm_eq]; ring

/-- The mixture `p a + p̄ b` of two ensembles, `p̄ = 1 - p`. -/
def mix (p : I) (a b : X) : X :=
  convexCombPair (p : ℝ) (σ p : ℝ) p.2.1 (σ p).2.1 (coe_add_coe_symm p) a b

lemma convexCombPair_congr {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hs' : 0 ≤ s') (ht' : 0 ≤ t') (hst' : s' + t' = 1) (h₁ : s = s') (h₂ : t = t') (a b : X) :
    convexCombPair s t hs ht hst a b = convexCombPair s' t' hs' ht' hst' a b := by
  subst h₁ h₂; rfl

lemma mix_eq_convexCombPair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (a b : X) :
    convexCombPair s t hs ht hst a b = mix ⟨s, hs, by linarith⟩ a b :=
  convexCombPair_congr _ _ _ _ _ _ rfl (by simp [coe_symm_eq]; linarith) a b

/-- Identity: `1 a + 0 b = a`. -/
@[simp] lemma mix_one (a b : X) : mix 1 a b = a := by
  rw [mix, convexCombPair_congr _ _ _ zero_le_one le_rfl (add_zero 1) (by simp) (by simp)]
  exact convexCombPair_one

@[simp] lemma mix_zero (a b : X) : mix 0 a b = b := by
  rw [mix, convexCombPair_congr _ _ _ le_rfl zero_le_one (zero_add 1) (by simp) (by simp)]
  exact convexCombPair_zero

/-- Idempotence: `p a + p̄ a = a`. -/
@[simp] lemma mix_self (p : I) (a : X) : mix p a a = a := convexCombPair_same _ _ _

/-- Commutativity: `p a + p̄ b = p̄ b + p a`. -/
lemma mix_symm (p : I) (a b : X) : mix p a b = mix (σ p) b a := by
  rw [mix, convexCombPair_symm, mix]
  exact convexCombPair_congr _ _ _ _ _ _ rfl (by simp) b a

lemma mix_eq_sConvexComb (p : I) (x y : X) :
    mix p x y = sConvexComb (StdSimplex.duple x y p.2.1 (σ p).2.1 (coe_add_coe_symm p)) := rfl

lemma mix_mix_right (r p : I) (x y z : X) :
    mix r x (mix p y z) = sConvexComb (convexCombPair (r : ℝ) (σ r) r.2.1 (σ r).2.1
      (coe_add_coe_symm r) (StdSimplex.single x)
      (StdSimplex.duple y z p.2.1 (σ p).2.1 (coe_add_coe_symm p))) :=
  convexCombPair_convexCombPair_right_eq_sConvexComb _ _ _ _ _ _ x y z

lemma mix_mix_left (r p : I) (x y z : X) :
    mix r (mix p x y) z = sConvexComb (convexCombPair (r : ℝ) (σ r) r.2.1 (σ r).2.1
      (coe_add_coe_symm r) (StdSimplex.duple x y p.2.1 (σ p).2.1 (coe_add_coe_symm p))
      (StdSimplex.single z)) :=
  convexCombPair_convexCombPair_left_eq_sConvexComb _ _ _ _ _ _ x y z

/-- Associativity: `s x + s̄ (s' y + s̄' z) = t (t' x + t̄' y) + t̄ z` whenever the coefficients
of `x` and `y` agree, `s = t t'` and `s̄ s' = t t̄'`. The book's form,
`p₁ e₁ + p̄₁ (p₂/p̄₁ e₂ + p₃/p̄₁ e₃) = p̄₃ (p₁/p̄₃ e₁ + p₂/p̄₃ e₂) + p₃ e₃`, is the case
`s = p₁`, `s' = p₂/p̄₁`, `t = p̄₃`, `t' = p₁/p̄₃`. -/
lemma mix_assoc {s s' t t' : I} (h₁ : (s : ℝ) = t * t') (h₂ : (σ s : ℝ) * s' = t * σ t')
    (x y z : X) : mix s x (mix s' y z) = mix t (mix t' x y) z := by
  classical
  rw [mix_mix_right, mix_mix_left]
  refine congrArg _ (StdSimplex.weights_inj.1 (Finsupp.ext fun w ↦ ?_))
  simp only [StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
    StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, coe_symm_eq] at h₁ h₂ ⊢
  split_ifs <;> nlinarith

/-- Equality in the upper variability bound `S(p a + p̄ b) ≤ I(p) + p S(a) + p̄ S(b)` for all
`p ∈ [0, 1]`: the ensembles `a` and `b` are orthogonal for the entropy `S`. -/
def IsOrthogonalFor (S : X → ℝ) (a b : X) : Prop :=
  ∀ p : I, S (mix p a b) = binEntropy p + p * S a + σ p * S b

end EnsembleSpace

open EnsembleSpace in
/-- An ensemble space (axioms of ensemble, mixture and entropy). The convex structure is the
parameter `ConvexSpace ℝ X`, the topology the parameter `TopologicalSpace X`; the class adds
the topological requirements, the continuity of mixing and the entropy with its axioms. -/
class EnsembleSpace (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X]
    extends T0Space X, SecondCountableTopology X where
  /-- An ensemble space is not empty. -/
  nonempty : Nonempty X
  /-- Mixing is continuous on `[0, 1] × X × X`. -/
  continuous_mix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2
  /-- The entropy, in nats. -/
  entropy : X → ℝ
  continuous_entropy : Continuous entropy
  /-- Concavity. -/
  entropy_mix_ge (p : I) (a b : X) : p * entropy a + σ p * entropy b ≤ entropy (mix p a b)
  /-- Strictness of concavity. -/
  eq_of_entropy_mix_eq (p : I) (a b : X) :
    entropy (mix p a b) = p * entropy a + σ p * entropy b → a = b ∨ p = 0 ∨ p = 1
  /-- Upper variability bound. -/
  entropy_mix_le (p : I) (a b : X) :
    entropy (mix p a b) ≤ binEntropy p + p * entropy a + σ p * entropy b
  /-- Equality in the upper variability bound for one `p ∈ (0, 1)` gives equality for all. -/
  isOrthogonalFor_of_eq (p : I) (a b : X) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    entropy (mix p a b) = binEntropy p + p * entropy a + σ p * entropy b →
      IsOrthogonalFor entropy a b
  /-- Mixtures preserve orthogonality. -/
  isOrthogonalFor_mix_iff (p : I) (a b c : X) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsOrthogonalFor entropy a b ∧ IsOrthogonalFor entropy a c ↔
      IsOrthogonalFor entropy a (mix p b c)

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

instance (priority := 100) : Nonempty X := EnsembleSpace.nonempty

/-- Two ensembles are orthogonal (mutually exclusive) if the entropy of every mixture reaches the
upper variability bound. -/
def Orthogonal (a b : X) : Prop := IsOrthogonalFor entropy a b

lemma continuous_mix_left (a b : X) : Continuous fun p : I ↦ mix p a b :=
  continuous_mix.comp (continuous_id.prodMk (continuous_const (y := (a, b))))

/-- Equality in the concavity inequality holds for equal ensembles. -/
lemma entropy_mix_self (p : I) (a : X) :
    entropy (mix p a a) = p * entropy a + σ p * entropy a := by
  rw [mix_self, ← add_mul, coe_add_coe_symm, one_mul]

/-- Strict concavity, in the book's form: equality holds if and only if `a = b` or
`p ∈ {0, 1}`. -/
lemma entropy_mix_eq_iff (p : I) (a b : X) :
    entropy (mix p a b) = p * entropy a + σ p * entropy b ↔ a = b ∨ p = 0 ∨ p = 1 := by
  refine ⟨eq_of_entropy_mix_eq p a b, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact entropy_mix_self p a
  · simp
  · simp

lemma Orthogonal.symm {a b : X} (h : Orthogonal a b) : Orthogonal b a := by
  intro p
  rw [mix_symm, h (σ p)]
  simp only [coe_symm_eq, binEntropy_one_sub]
  ring

lemma orthogonal_comm {a b : X} : Orthogonal a b ↔ Orthogonal b a :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

end EnsembleSpace
