/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixtureEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import ForMathlib.Analysis.SpecialFunctions.BinaryEntropyCharacterization
import Mathlib.Analysis.Convex.Continuous

/-!
# Uniqueness of the entropy of the mixing coefficients

The axiom of entropy of the chapter *Ensemble spaces* of *Assumptions of Physics*
(`pm-es-axiomEntropy`) asks for a function `I(p, p̄)`, the same for all ensemble spaces, that bounds
the increase of the entropy in a mixture. The class `EnsembleSpace` fixes it to the binary entropy.
Here it is left open, as in the book, and `pm-es-entropyUnique` is proved: `I` is Shannon's entropy
up to a positive factor.

The book assumes infinitely many pairwise orthogonal ensembles. **Three are enough.** For pairwise
orthogonal `a`, `b`, `c` the entropy of `x a + y b + z c` is computed in two ways, by splitting off
`a` first or `b` first. This gives

`I(x) + x̄ I(y / x̄) = I(y) + ȳ I(x / ȳ)`,

the fundamental equation of information, whose continuous symmetric solutions are the multiples of
the binary entropy (`Real.exists_eq_mul_binEntropy`). Two orthogonal ensembles are not enough; see
`EnsembleSpace.LinearEntropy`.

The continuity of the entropy and of mixing is not used, and there is no topology in the theorem:
along the segment between two orthogonal ensembles, the concavity of `S` makes `I` concave, and a
concave function is continuous inside its interval.

## Main definitions

* `EnsembleSpace.IsEntropy J S`: `S` satisfies the axiom of entropy, without continuity, with the
  bound `J` on the entropy of the mixing coefficients;
* `EnsembleSpace.IsEntropy.ensembleSpace`: if `J` is a positive multiple `κ` of the binary entropy
  and the topological axioms hold, then `S / κ` makes the space an `EnsembleSpace`.

## Main results

* `EnsembleSpace.IsEntropy.exists_eq_mul_binEntropy`: **uniqueness of the entropy** from three
  pairwise orthogonal ensembles, two of them distinct;
* `EnsembleSpace.IsEntropy.exists_eq_mul_binEntropy_of_infinite`: the book's form;
* `EnsembleSpace.IsEntropy.map_finMix_eq`: the increase of the entropy in a mixture of finitely
  many pairwise orthogonal ensembles is `-κ ∑ᵢ qᵢ log qᵢ`;
* `EnsembleSpace.IsEntropy.eq_mul_binEntropy_of_half`: the value `I(1/2, 1/2)` fixes the unit;
  `EnsembleSpace.IsEntropy.eq_logb_of_half_eq_one`: if it is `1`, the entropy is in bits;
* `EnsembleSpace.IsEntropy.const_mul`: a change of the unit;
* `EnsembleSpace.IsEntropy.zero_of_subsingleton`: a space with a single ensemble allows `I = 0`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Real Set

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-- Equality in the upper variability bound `S(p a + p̄ b) ≤ J(p) + p S(a) + p̄ S(b)` for all
`p ∈ [0, 1]`. -/
def IsOrthogonalWith (J : I → ℝ) (S : X → ℝ) (a b : X) : Prop :=
  ∀ p : I, S (mix p a b) = J p + p * S a + σ p * S b

/-- The axiom of entropy (`pm-es-axiomEntropy`) for the entropy `S`, with an arbitrary function `J`
of the mixing coefficient in the upper variability bound. Continuity is not included. -/
structure IsEntropy (J : I → ℝ) (S : X → ℝ) : Prop where
  /-- Concavity. -/
  mix_ge (p : I) (a b : X) : p * S a + σ p * S b ≤ S (mix p a b)
  /-- Strictness of concavity. -/
  eq_of_mix_eq (p : I) (a b : X) :
    S (mix p a b) = p * S a + σ p * S b → a = b ∨ p = 0 ∨ p = 1
  /-- Upper variability bound. -/
  mix_le (p : I) (a b : X) : S (mix p a b) ≤ J p + p * S a + σ p * S b
  /-- Equality in the upper variability bound for one `p ∈ (0, 1)` gives equality for all. -/
  isOrthogonalWith_of_eq (p : I) (a b : X) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    S (mix p a b) = J p + p * S a + σ p * S b → IsOrthogonalWith J S a b
  /-- Mixtures preserve orthogonality. -/
  isOrthogonalWith_mix_iff (p : I) (a b c : X) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsOrthogonalWith J S a b ∧ IsOrthogonalWith J S a c ↔ IsOrthogonalWith J S a (mix p b c)

/-- The entropy of an ensemble space satisfies the axiom with the binary entropy. -/
theorem isEntropy_entropy [TopologicalSpace X] [EnsembleSpace X] :
    IsEntropy (fun p ↦ binEntropy p) (entropy : X → ℝ) where
  mix_ge := entropy_mix_ge
  eq_of_mix_eq := eq_of_entropy_mix_eq
  mix_le := entropy_mix_le
  isOrthogonalWith_of_eq := isOrthogonalFor_of_eq
  isOrthogonalWith_mix_iff := isOrthogonalFor_mix_iff

/-- Two ways to split off one of three ensembles:
`s x + s̄ (s' y + s̄' z) = t y + t̄ (t' x + t̄' z)` whenever the coefficients of `x` and `y`
agree. -/
lemma mix_left_comm {s s' t t' : I} (h₁ : (s : ℝ) = σ t * t') (h₂ : (σ s : ℝ) * s' = t)
    (x y z : X) : mix s x (mix s' y z) = mix t y (mix t' x z) := by
  classical
  rw [mix_mix_right, mix_mix_right]
  refine congrArg _ (StdSimplex.weights_inj.1 (Finsupp.ext fun w ↦ ?_))
  simp only [StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
    StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, coe_symm_eq] at h₁ h₂ ⊢
  split_ifs <;> nlinarith

/-- A mixture of two points of a segment. -/
lemma mix_mix_same {p q r t : I} (h : (r : ℝ) = t * p + σ t * q) (a b : X) :
    mix t (mix p a b) (mix q a b) = mix r a b := by
  classical
  rw [mix_eq_sConvexComb p, mix_eq_sConvexComb q, mix_eq_sConvexComb r, ← sConvexComb_mix]
  refine congrArg _ (StdSimplex.weights_inj.1 (Finsupp.ext fun w ↦ ?_))
  simp only [mix, StdSimplex.weights_convexCombPair, StdSimplex.weights_duple, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, coe_symm_eq] at h ⊢
  split_ifs <;> nlinarith

namespace IsEntropy

variable {J : I → ℝ} {S : X → ℝ} {a b c : X}

/-- A change of the unit: `c S` is an entropy for `c J`. -/
theorem const_mul (h : IsEntropy J S) {c : ℝ} (hc : 0 < c) :
    IsEntropy (fun p ↦ c * J p) (fun x ↦ c * S x) := by
  have e (p : I) (x y : ℝ) : (p : ℝ) * (c * x) + σ p * (c * y) = c * (p * x + σ p * y) := by ring
  have e' (p : I) (x y : ℝ) : c * J p + (p : ℝ) * (c * x) + σ p * (c * y) =
      c * (J p + p * x + σ p * y) := by ring
  have ho (a b : X) : IsOrthogonalWith (fun p ↦ c * J p) (fun x ↦ c * S x) a b ↔
      IsOrthogonalWith J S a b := by
    simp only [IsOrthogonalWith, e', mul_right_inj' hc.ne']
  constructor
  · intro p a b
    rw [e]
    exact mul_le_mul_of_nonneg_left (h.mix_ge p a b) hc.le
  · intro p a b hab
    rw [e, mul_right_inj' hc.ne'] at hab
    exact h.eq_of_mix_eq p a b hab
  · intro p a b
    rw [e']
    exact mul_le_mul_of_nonneg_left (h.mix_le p a b) hc.le
  · intro p a b hp₀ hp₁ hab
    rw [e', mul_right_inj' hc.ne'] at hab
    exact (ho a b).2 (h.isOrthogonalWith_of_eq p a b hp₀ hp₁ hab)
  · intro p a b c hp₀ hp₁
    rw [ho, ho, ho]
    exact h.isOrthogonalWith_mix_iff p a b c hp₀ hp₁

/-- On a space with a single ensemble, `J = 0` is possible, and the ensemble is then orthogonal to
itself. So the uniqueness theorem has to ask for two distinct ensembles. -/
theorem zero_of_subsingleton [Subsingleton X] (S : X → ℝ) : IsEntropy (fun _ ↦ 0) S := by
  have key (p : I) (a b : X) : S (mix p a b) = 0 + p * S a + σ p * S b := by
    rw [Subsingleton.elim b a, mix_self, zero_add, ← add_mul, coe_add_coe_symm, one_mul]
  exact
    { mix_ge := fun p a b ↦ by linarith [key p a b]
      eq_of_mix_eq := fun _ a b _ ↦ .inl (Subsingleton.elim a b)
      mix_le := fun p a b ↦ (key p a b).le
      isOrthogonalWith_of_eq := fun _ a b _ _ _ p ↦ key p a b
      isOrthogonalWith_mix_iff := fun _ a b c _ _ ↦
        iff_of_true ⟨fun p ↦ key p a b, fun p ↦ key p a c⟩ fun p ↦ key p a _ }

/-- If there is an orthogonal pair, then `J` is symmetric. -/
lemma symm_apply (h : IsEntropy J S) (hab : IsOrthogonalWith J S a b) (p : I) : J (σ p) = J p := by
  have key (p : I) : J (σ p) ≤ J p := by
    have h1 := h.mix_le p b a
    rw [mix_symm, hab (σ p), symm_symm] at h1
    linarith
  exact (key p).antisymm (by simpa using key (σ p))

lemma orthogonalWith_symm (h : IsEntropy J S) (hab : IsOrthogonalWith J S a b) :
    IsOrthogonalWith J S b a := fun p ↦ by
  rw [mix_symm, hab (σ p), symm_symm, h.symm_apply hab]
  ring

/-- On distinct orthogonal ensembles, `J` is positive inside the interval. -/
lemma pos_of_ne (h : IsEntropy J S) (hab : IsOrthogonalWith J S a b) (hne : a ≠ b) {p : I}
    (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) : 0 < J p := by
  have h1 := h.mix_ge p a b
  refine lt_of_le_of_ne (by linarith [hab p]) fun h0 ↦ ?_
  rcases h.eq_of_mix_eq p a b (by rw [hab p, ← h0]; ring) with h2 | h2 | h2
  exacts [hne h2, hp₀ h2, hp₁ h2]

/-- If there is an orthogonal pair, then `J` is concave. -/
lemma concaveOn (h : IsEntropy J S) (hab : IsOrthogonalWith J S a b) :
    ConcaveOn ℝ (Icc 0 1) (IccExtend zero_le_one J) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hr : s • x + t • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hs ht hst
  have hs1 : s ≤ 1 := by linarith
  obtain rfl : t = 1 - s := by linarith
  have h1 := h.mix_ge ⟨s, hs, hs1⟩ (mix ⟨x, hx⟩ a b) (mix ⟨y, hy⟩ a b)
  rw [mix_mix_same (r := ⟨s • x + (1 - s) • y, hr⟩) (by simp [coe_symm_eq]), hab, hab, hab] at h1
  rw [IccExtend_of_mem _ _ hx, IccExtend_of_mem _ _ hy, IccExtend_of_mem _ _ hr]
  simp only [coe_symm_eq, smul_eq_mul] at h1 ⊢
  linarith

/-- **Uniqueness of the entropy** (`pm-es-entropyUnique`), from three pairwise orthogonal
ensembles: the function `J` of the upper variability bound is `κ` times the binary entropy,
`κ > 0`. -/
theorem exists_eq_mul_binEntropy (h : IsEntropy J S) (hne : a ≠ b)
    (hab : IsOrthogonalWith J S a b) (hac : IsOrthogonalWith J S a c)
    (hbc : IsOrthogonalWith J S b c) : ∃ κ, 0 < κ ∧ ∀ p : I, J p = κ * binEntropy p := by
  have hba := h.orthogonalWith_symm hab
  set f : ℝ → ℝ := IccExtend zero_le_one J
  have hf (p : I) : f p = J p := IccExtend_val _ _ p
  have hcont : ContinuousOn f (Ioo 0 1) := by
    simpa [interior_Icc] using (h.concaveOn hab).continuousOn_interior
  obtain ⟨κ, hκ⟩ := Real.exists_eq_mul_binEntropy hcont
    (fun x hx ↦ by
      have := h.symm_apply hab ⟨x, hx.1.le, hx.2.le⟩
      rwa [← hf, ← hf, coe_symm_eq] at this)
    fun x y hx hy hxy ↦ by
      -- the coefficients of the two ways to split the mixture
      have hx' : 0 < 1 - x := by linarith
      have hy' : 0 < 1 - y := by linarith
      have hq : y / (1 - x) < 1 := (div_lt_one hx').2 (by linarith)
      have hr : x / (1 - y) < 1 := (div_lt_one hy').2 (by linarith)
      have hq0 : 0 < y / (1 - x) := div_pos hy hx'
      have hr0 : 0 < x / (1 - y) := div_pos hx hy'
      let s : I := ⟨x, hx.le, by linarith⟩
      let t : I := ⟨y, hy.le, by linarith⟩
      let s' : I := ⟨y / (1 - x), hq0.le, hq.le⟩
      let t' : I := ⟨x / (1 - y), hr0.le, hr.le⟩
      have hm : mix s a (mix s' b c) = mix t b (mix t' a c) :=
        mix_left_comm (by simp only [coe_symm_eq, s, t, t']; field_simp)
          (by simp only [coe_symm_eq, s, t, s']; field_simp) a b c
      have h1 := (h.isOrthogonalWith_mix_iff s' a b c hq0 hq).1 ⟨hab, hac⟩ s
      have h2 := (h.isOrthogonalWith_mix_iff t' b a c hr0 hr).1 ⟨hba, hbc⟩ t
      rw [hm, h2, hbc s', hac t'] at h1
      have e1 := hf s
      have e2 := hf t
      have e3 := hf s'
      have e4 := hf t'
      simp only [coe_symm_eq, s, t, s', t'] at h1 e1 e2 e3 e4
      rw [e1, e2, e3, e4]
      field_simp at h1 ⊢
      linarith
  have hJ (p : I) (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) : J p = κ * binEntropy p := by
    rw [← hf]
    exact hκ p ⟨unitInterval.pos_iff_ne_zero.2 hp₀, unitInterval.lt_one_iff_ne_one.2 hp₁⟩
  have hhalf : 0 < κ * binEntropy half := by
    have h0 : half ≠ 0 := fun h ↦ by simpa using congrArg Subtype.val h
    have h1 : half ≠ 1 := fun h ↦ by simpa using congrArg Subtype.val h
    rw [← hJ _ h0 h1]
    exact h.pos_of_ne hab hne h0 h1
  refine ⟨κ, pos_of_mul_pos_left hhalf (binEntropy_nonneg half.2.1 half.2.2), fun p ↦ ?_⟩
  by_cases hp₀ : p = 0
  · have := hab 0
    simp only [mix_zero, Icc.coe_zero, symm_zero, Icc.coe_one] at this
    rw [hp₀, Icc.coe_zero, binEntropy_zero]
    linarith
  by_cases hp₁ : p = 1
  · have := hab 1
    simp only [mix_one, Icc.coe_one, symm_one, Icc.coe_zero] at this
    rw [hp₁, Icc.coe_one, binEntropy_one]
    linarith
  exact hJ p hp₀ hp₁

/-- **Uniqueness of the entropy** (`pm-es-entropyUnique`) in the book's form: if there is an
infinite set of pairwise orthogonal ensembles, then `J` is `κ` times the binary entropy, `κ > 0`. -/
theorem exists_eq_mul_binEntropy_of_infinite (h : IsEntropy J S) {A : Set X} (hA : A.Infinite)
    (ho : A.Pairwise (IsOrthogonalWith J S)) :
    ∃ κ, 0 < κ ∧ ∀ p : I, J p = κ * binEntropy p := by
  obtain ⟨t, htA, ht⟩ := hA.exists_subset_card_eq 3
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht
  have ha : a ∈ A := htA (by simp)
  have hb : b ∈ A := htA (by simp)
  have hc : c ∈ A := htA (by simp)
  exact h.exists_eq_mul_binEntropy hab (ho ha hb hab) (ho ha hc hac) (ho hb hc hbc)

/-! ### The unit -/

section Unit

variable {κ : ℝ}

/-- The value `I(1/2, 1/2)` fixes the unit of the entropy. -/
theorem eq_mul_binEntropy_of_half (hJ : ∀ p : I, J p = κ * binEntropy p) (p : I) :
    J p = J half / log 2 * binEntropy p := by
  have : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [hJ, hJ half, coe_half, binEntropy_two_inv, mul_div_assoc, div_self this, mul_one]

/-- `I(1/2, 1/2)` is the maximum of the entropy of the coefficients. -/
theorem le_half (hκ : 0 ≤ κ) (hJ : ∀ p : I, J p = κ * binEntropy p) (p : I) : J p ≤ J half := by
  rw [hJ, hJ half, coe_half, binEntropy_two_inv]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two hκ

/-- If `I(1/2, 1/2) = 1`, then the entropy is in bits: `I(p, p̄) = -p log₂ p - p̄ log₂ p̄`. -/
theorem eq_logb_of_half_eq_one (hJ : ∀ p : I, J p = κ * binEntropy p) (h1 : J half = 1) (p : I) :
    J p = -(p * logb 2 p) - σ p * logb 2 (σ p) := by
  rw [eq_mul_binEntropy_of_half hJ, h1, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog,
    negMulLog, logb, logb, coe_symm_eq]
  ring

end Unit

/-! ### The ensemble space with the entropy in nats -/

variable [TopologicalSpace X] {κ : ℝ}

/-- If `J` is a positive multiple `κ` of the binary entropy and the topological axioms hold, then
`S / κ` makes the space an ensemble space. By `IsEntropy.exists_eq_mul_binEntropy` the condition on
`J` holds as soon as one space, not necessarily this one, has three pairwise orthogonal
ensembles. -/
abbrev ensembleSpace [Nonempty X] [T0Space X] [SecondCountableTopology X] (h : IsEntropy J S)
    (hκ : 0 < κ) (hJ : ∀ p : I, J p = κ * binEntropy p)
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) (hS : Continuous S) :
    EnsembleSpace X :=
  have h' : IsEntropy (fun p ↦ binEntropy p) (fun x ↦ κ⁻¹ * S x) := by
    have e : (fun p : I ↦ binEntropy p) = fun p ↦ κ⁻¹ * J p := by
      funext p
      rw [hJ, inv_mul_cancel_left₀ hκ.ne']
    rw [e]
    exact h.const_mul (inv_pos.2 hκ)
  { nonempty := ‹_›
    continuous_mix := hmix
    entropy := fun x ↦ κ⁻¹ * S x
    continuous_entropy := continuous_const.mul hS
    entropy_mix_ge := h'.mix_ge
    eq_of_entropy_mix_eq := h'.eq_of_mix_eq
    entropy_mix_le := h'.mix_le
    isOrthogonalFor_of_eq := h'.isOrthogonalWith_of_eq
    isOrthogonalFor_mix_iff := h'.isOrthogonalWith_mix_iff }

/-- **Uniqueness of the entropy**, for a mixture of finitely many pairwise orthogonal ensembles:
with `qᵢ = pᵢ / ∑ⱼ pⱼ`, the entropy increases by `-κ ∑ᵢ qᵢ log qᵢ`. -/
theorem map_finMix_eq [T0Space X] [SecondCountableTopology X] (h : IsEntropy J S)
    (hκ : 0 < κ) (hJ : ∀ p : I, J p = κ * binEntropy p)
    (hmix : Continuous fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) (hS : Continuous S)
    {ι : Type*} [DecidableEq ι] {p : ι → ℝ} {e : ι → X} {s : Finset ι} (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 < p i) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsOrthogonalWith J S (e i) (e j)) :
    S (finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs)) =
      κ * ∑ i ∈ s, negMulLog (p i / ∑ j ∈ s, p j) +
        ∑ i ∈ s, p i / (∑ j ∈ s, p j) * S (e i) := by
  have : Nonempty X := ⟨e hs.choose⟩
  let := h.ensembleSpace hκ hJ hmix hS
  have key := (entropy_finMix_eq_iff p e hs hp).2 fun i hi j hj hij q ↦ by
    change κ⁻¹ * S _ = binEntropy q + q * (κ⁻¹ * S _) + σ q * (κ⁻¹ * S _)
    rw [ho i hi j hj hij q, hJ]
    field_simp
  change κ⁻¹ * S _ = _ + ∑ i ∈ s, p i / (∑ j ∈ s, p j) * (κ⁻¹ * S (e i)) at key
  rw [inv_mul_eq_iff_eq_mul₀ hκ.ne', mul_add, Finset.mul_sum] at key
  rw [key, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

end IsEntropy

end EnsembleSpace
