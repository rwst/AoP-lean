/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.DistributionAnnihilation
public import SchwartzEnsembles.QuantumVectorSpace.Completion
public import SchwartzEnsembles.QuantumVectorSpace.FormQuantity

/-!
# The field smeared with a distribution, as a statistical quantity

Proposition 25 (2) and (3) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for a general continuous functional `T` on the one-particle states in
place of the point evaluation. The field at a point is in
`SchwartzEnsembles.FreeField.FieldAtPoint`.

**The averages of the `aⱼ`.** For an ensemble `ρ` over `V` the numbers `E[aⱼ|ρ]` are the amplitudes
of a one-particle state `meanState ρ`: they fall off faster than every power of `hⱼ`. And
`E[a(T)|ρ] = T(meanState ρ)` for every `T`. So the averages of all `a(T)`, and with them those of
all fields `Φ(f) = √(ħ/2) (a(f) + a†(f))`, are given by one smooth state.

**The quantity.** `F(ρ) = √(2ħ) Re T(meanState ρ)` is formally the average of the field `Φ(ζ)` for
the distribution `ζ` that belongs to `T`. It is a statistical quantity: it respects mixing and is
continuous. If `∑ⱼ |T(eⱼ)|² = ∞`, then no observable on `V` has this average, and every measurement
with this mean has an infinite mean square on every ensemble over `V`.

## Main definitions

* `innerFunctional f = ⟨f, ·⟩`, with `a(⟨f, ·⟩) = a(f)`;
* `meanState ρ`: the one-particle state with the amplitudes `E[aⱼ|ρ]`;
* `fieldQuantity T ρ = √(2ħ) Re T(meanState ρ)`.

## Main results

* `expectation_annihilationDist`: `E[a(T)|ρ] = T(meanState ρ)`;
* `expectation_field`: `E[Φ(f)|ρ] = √(2ħ) Re ⟨f, meanState ρ⟩`;
* `hasSum_fieldQuantity`, `respectsMixing_fieldQuantity`, `continuous_fieldQuantity`:
  **a statistical quantity**;
* `not_isObservable_fieldQuantity`, `lintegral_fieldQuantity_eq_top`: **Proposition 25 (3)**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp MeasureTheory
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

/-! ### The functional of a one-particle state -/

/-- The functional `⟨f, ·⟩` on the one-particle states. -/
def innerFunctional (f : OneParticle h) : OneParticle h →ₗ[ℂ] ℂ :=
  (innerSL ℂ (diagonalInclusion h f)).toLinearMap ∘ₗ diagonalInclusion h

omit [IsBoundedBelow h] in
lemma innerFunctional_apply (f g : OneParticle h) :
    innerFunctional f g = ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ := rfl

omit [IsBoundedBelow h] in
@[simp] lemma innerFunctional_mode (j : ι) (g : OneParticle h) :
    innerFunctional (mode h j) g = coeff g j := by
  rw [innerFunctional_apply, diagonalInclusion_basisState, inner_diagonalBasis]
  rfl

lemma continuous_innerFunctional (f : OneParticle h) :
    letI := diagonalTopology h; Continuous (innerFunctional f) := by
  refine continuous_functional_of_le (fun j => (pos h j).le)
    (C := ‖diagonalInclusion h f‖ₑ ^ 2) (ENNReal.pow_ne_top eNorm_ne_top) 0 fun g => ?_
  have h1 : powerSum h 0 (coeff g) = ‖diagonalInclusion h g‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum]
    simp only [powerSum, mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  rw [h1, ← mul_pow]
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [innerFunctional_apply]
  exact norm_inner_le_norm _ _

variable [Countable ι]

/-- `a(⟨f, ·⟩) = a(f)`. -/
theorem annihilationDist_innerFunctional (f : OneParticle h) :
    annihilationDist (innerFunctional f) (continuous_innerFunctional f) = annihilation f := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [coeff_annihilationDist, innerFunctional_apply, inner_eq_tsum, coeff_annihilation_eq]
  exact tsum_congr fun j => by rw [coeff_fibre]

/-! ### The averages -/

variable {T : OneParticle h →ₗ[ℂ] ℂ} (hT : letI := diagonalTopology h; Continuous T)
  (ρ : Ensembles (incl h) (fieldObs h ħ))

omit [Countable ι] in
variable (h ħ) in
lemma one_add_fockOp_pow_mem (m : ℕ) : (1 + fockOp h) ^ m ∈ algebra (fieldObs h ħ) :=
  pow_mem (add_mem (one_mem _) fockOp_mem_algebra) m

omit [Countable ι] in
variable (h ħ) in
lemma smul_one_add_fockOp_pow_mem (c : ℂ) (m : ℕ) :
    c • (1 + fockOp h) ^ m ∈ algebra (fieldObs h ħ) := by
  have h1 := one_add_fockOp_pow_mem h ħ m
  exact Subalgebra.smul_mem _ h1 c

variable (h) in
/-- `‖a(T) ψ‖ ≤ ‖c (1 + D)ᵐ ψ‖`, with a constant `C` that does not depend on `T`. -/
lemma exists_norm_annihilationDist_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : OneParticle h →ₗ[ℂ] ℂ)
    (hT : letI := diagonalTopology h; Continuous T) (K : ℝ≥0∞), K ≠ ⊤ → ∀ k : ℕ,
      (∀ f, ‖T f‖ₑ ^ 2 ≤ K * powerSum h k (coeff f)) → ∀ ψ : FockSpace h,
        ‖incl h (annihilationDist T hT ψ)‖ ≤
          ‖incl h ((((√(K.toReal * C) : ℝ) : ℂ) • (1 + fockOp h) ^ (k + 1)) ψ)‖ := by
  obtain ⟨C, hC, hC'⟩ := exists_powerSum_annihilationDist_le h
  refine ⟨C, hC, fun T hT K hK k hk ψ => ?_⟩
  have h1 := hC' T hT K k hk 0 ψ
  rw [← enorm_sq_one_add_pow fockValue_nonneg, ← enorm_sq_one_add_pow fockValue_nonneg, pow_zero,
    zero_add, one_apply_eq_self, ← ENNReal.ofReal_toReal hK, ← mul_assoc,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (norm_nonneg _)
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- `E[a(T)|ρ] = ∑ᵢ pᵢ ⟨ψᵢ, a(T) ψᵢ⟩`. -/
lemma hasSum_expectation_annihilationDist {κ : Type*} {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {v : κ → FockSpace h}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (incl h (v i)) x) (ρ.1 x)) :
    HasSum (fun i => (p i : ℂ) * ⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ)
      (expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1) := by
  obtain ⟨k, K, hK, hk⟩ := exists_enorm_sq_le (fun j => (pos h j).le) hT
  obtain ⟨C, hC, hC'⟩ := exists_norm_annihilationDist_le h
  have h1 := smul_one_add_fockOp_pow_mem h ħ ((√(K.toReal * C) : ℝ) : ℂ) (k + 1)
  have h2 : ∀ ψ, ‖(incl h ∘ₗ annihilationDist T hT) ψ‖ ≤
      ‖incl h ((((√(K.toReal * C) : ℝ) : ℂ) • (1 + fockOp h) ^ (k + 1)) ψ)‖ := hC' T hT K hK k hk
  exact (isStateSpace_fock (h := h) (ħ := ħ)).hasSum_expectation ρ.2 h1 h2 hp hdec

/-- `E[a(f)|ρ] = ∑ᵢ pᵢ ⟨ψᵢ, a(f) ψᵢ⟩`. -/
lemma hasSum_expectation_annihilation (f : OneParticle h) {κ : Type*} {p : κ → ℝ}
    (hp : ∀ i, 0 ≤ p i) {v : κ → FockSpace h}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (incl h (v i)) x) (ρ.1 x)) :
    HasSum (fun i => (p i : ℂ) * ⟪incl h (v i), incl h (annihilation f (v i))⟫_ℂ)
      (expectation (incl h) (incl h ∘ₗ annihilation f) ρ.1) := by
  rw [← annihilationDist_innerFunctional]
  exact hasSum_expectation_annihilationDist (continuous_innerFunctional f) ρ hp hdec

variable (h) in
/-- `|E[a(T)|ρ]|² ≤ K C M(ρ)`, if `|T(f)|² ≤ K ∑ⱼ (1 + hⱼ)²ᵏ |fⱼ|²`, with a constant `C` that does
not depend on `T`. -/
lemma exists_enorm_expectation_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : OneParticle h →ₗ[ℂ] ℂ)
    (hT : letI := diagonalTopology h; Continuous T) (K : ℝ≥0∞), K ≠ ⊤ → ∀ k : ℕ,
      (∀ f, ‖T f‖ₑ ^ 2 ≤ K * powerSum h k (coeff f)) → ∀ ρ : Ensembles (incl h) (fieldObs h ħ),
        ‖expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1‖ₑ ^ 2 ≤
          K * (ENNReal.ofReal C * meanSq (incl h) (incl h ∘ₗ (1 + fockOp h) ^ (k + 1)) ρ.1) := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_annihilationDist_le h
  refine ⟨C, hC, fun T hT K hK k hk ρ => ?_⟩
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  have hm := one_add_fockOp_pow_mem h ħ (k + 1)
  have hm' := smul_one_add_fockOp_pow_mem h ħ ((√(K.toReal * C) : ℝ) : ℂ) (k + 1)
  have h0 : ∀ ψ, ‖(incl h ∘ₗ annihilationDist T hT) ψ‖ ≤
      ‖incl h ((((√(K.toReal * C) : ℝ) : ℂ) • (1 + fockOp h) ^ (k + 1)) ψ)‖ := hC' T hT K hK k hk
  have h1 := hS.norm_expectation_le ρ.2 hm' h0
  have h2 : meanSq (incl h) (incl h ∘ₗ (((√(K.toReal * C) : ℝ) : ℂ) • (1 + fockOp h) ^ (k + 1)))
      ρ.1 ≠ ⊤ := ρ.2.2 _ hm'
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h3
  have h4 := ENNReal.ofReal_le_ofReal h3
  rw [ENNReal.ofReal_toReal h2, meanSq_smul hS ρ.2 hm, enorm_sqrt_sq (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK, mul_assoc,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h4
  exact h4

omit [Countable ι] in
lemma meanSq_one_add_ne_top (m : ℕ) :
    meanSq (incl h) (incl h ∘ₗ (1 + fockOp h) ^ m) ρ.1 ≠ ⊤ :=
  ρ.2.2 _ (one_add_fockOp_pow_mem h ħ m)

/-- `E[a(T)|ρ] = ∑_{j ∈ s} T(eⱼ) E[aⱼ|ρ] + E[a(Tₛ)|ρ]` with the tail `Tₛ` of `T`. -/
lemma expectation_eq_sum_add (s : Finset ι) :
    expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1 =
      ∑ j ∈ s, T (mode h j) * expectation (incl h) (incl h ∘ₗ annihilation (mode h j)) ρ.1 +
        expectation (incl h)
          (incl h ∘ₗ annihilationDist _ (continuous_tailFunctional hT s)) ρ.1 := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := isStateSpace_fock.exists_decomposition ρ.2
  have hp0 := fun i => (hp i).le
  refine (hasSum_expectation_annihilationDist hT ρ hp0 hdec).unique
    (((hasSum_sum fun j _ => (hasSum_expectation_annihilation ρ (mode h j) hp0 hdec).mul_left
      (T (mode h j))).add (hasSum_expectation_annihilationDist (continuous_tailFunctional hT s) ρ
        hp0 hdec)).congr_fun fun i => ?_)
  rw [annihilationDist_eq_sum_add hT s, map_add, inner_add_right, map_sum, inner_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right]
  ring

/-- `E[a(T)|ρ] = ∑ⱼ T(eⱼ) E[aⱼ|ρ]`. -/
lemma hasSum_expectation_mode :
    HasSum (fun j => T (mode h j) * expectation (incl h) (incl h ∘ₗ annihilation (mode h j)) ρ.1)
      (expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1) := by
  obtain ⟨k, hk0, hk⟩ := exists_tendsto_tailSum hT
  obtain ⟨C, hC, hC'⟩ := exists_enorm_expectation_sq_le (ħ := ħ) h
  have h1 := ENNReal.Tendsto.mul_const hk0 (b := ENNReal.ofReal C *
    meanSq (incl h) (incl h ∘ₗ (1 + fockOp h) ^ (k + 1)) ρ.1) (.inr (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (meanSq_one_add_ne_top ρ _)))
  rw [zero_mul] at h1
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun s => hC' _ (continuous_tailFunctional hT s) _ (hk s) k (enorm_tailFunctional_sq_le hT k s) ρ
  have h3 : Tendsto (fun s : Finset ι => expectation (incl h)
      (incl h ∘ₗ annihilationDist _ (continuous_tailFunctional hT s)) ρ.1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h4 := (Real.continuous_sqrt.tendsto _).comp
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2)
    simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h4
    refine h4.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _)]
  have h5 := (tendsto_const_nhds (x := expectation (incl h)
    (incl h ∘ₗ annihilationDist T hT) ρ.1)).sub h3
  rw [sub_zero] at h5
  refine h5.congr fun s => ?_
  rw [expectation_eq_sum_add hT ρ s, add_sub_cancel_right]

/-- **The averages `E[aⱼ|ρ]` fall off faster than every power of `hⱼ`.** -/
theorem powerSum_expectation_ne_top (k : ℕ) : powerSum h k (fun j =>
    expectation (incl h) (incl h ∘ₗ annihilation (mode h j)) ρ.1) ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hC'⟩ := exists_enorm_expectation_sq_le (ħ := ħ) h
  set c := fun j => expectation (incl h) (incl h ∘ₗ annihilation (mode h j)) ρ.1 with hc
  set M := ENNReal.ofReal C * meanSq (incl h) (incl h ∘ₗ (1 + fockOp h) ^ (k + 1)) ρ.1
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (meanSq_one_add_ne_top ρ _)
  have hw : ∀ j, 0 < (1 + h j) ^ (2 * k) := one_add_pow_pos (fun j => (pos h j).le) k
  refine ne_top_of_le_ne_top hM ?_
  rw [powerSum, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  -- the functional with the amplitudes `(1 + hⱼ)²ᵏ conj (cⱼ)` for `j ∈ s`
  set d : ι → ℂ := fun j =>
    if j ∈ s then (((1 + h j) ^ (2 * k) : ℝ) : ℂ) * conj (c j) else 0 with hd
  set S := ∑ j ∈ s, ENNReal.ofReal ((1 + h j) ^ (2 * k)) * ‖c j‖ₑ ^ 2 with hS
  have hStop : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => by finiteness
  have h1 : dualSum h k d = S := by
    rw [dualSum, tsum_eq_sum (s := s) fun j hj => by simp [hd, hj]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hd, ite_eq_left hj]
    rw [eNorm_mul, RCLike.eNorm_conj, mul_pow, ← ofReal_norm (((1 + h j) ^ (2 * k) : ℝ) : ℂ),
      Complex.norm_of_nonneg (hw j).le, ← ENNReal.ofReal_pow (hw j).le, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (hw j).le)]
    congr 2
    have := (hw j).ne'
    field_simp
  have hdk : ∃ k, dualSum h k d ≠ ⊤ := ⟨k, by rw [h1]; exact hStop⟩
  set T := coeffFunctional (fun j => (pos h j).le) d hdk
  have hT := continuous_coeffFunctional (fun j => (pos h j).le) hdk
  have h2 := hC' T hT S hStop k (fun f => by
    rw [← h1]
    exact enorm_coeffFunctional_sq_le _ hdk hw f) ρ
  have h3 : expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1 = ((S.toReal : ℝ) : ℂ) := by
    rw [← (hasSum_expectation_mode hT ρ).tsum_eq, tsum_eq_sum (s := s) fun j hj => by
      rw [coeffFunctional_basisState]; simp [hd, hj]]
    rw [hS, ENNReal.toReal_sum fun j _ => by finiteness, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeffFunctional_basisState]
    simp only [hd, ite_eq_left hj]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j).le, ENNReal.toReal_pow, toReal_eNorm,
      mul_assoc, Complex.conj_mul']
    push_cast
    rfl
  rw [h3, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hStop,
    sq] at h2
  rcases eq_or_ne S 0 with h0 | h0
  · rw [h0]
    exact zero_le
  · exact (ENNReal.mul_le_mul_iff_right h0 hStop).1 h2

/-- **The one-particle state with the amplitudes `E[aⱼ|ρ]`.** -/
def meanState : OneParticle h :=
  mk (fun j => (pos h j).le) _ (powerSum_expectation_ne_top ρ)

@[simp] lemma coeff_meanState (j : ι) : coeff (meanState ρ) j =
    expectation (incl h) (incl h ∘ₗ annihilation (mode h j)) ρ.1 := by
  rw [meanState, coeff_mk]

/-- **`E[a(T)|ρ] = T(meanState ρ)`** for every continuous functional `T`. -/
theorem expectation_annihilationDist :
    expectation (incl h) (incl h ∘ₗ annihilationDist T hT) ρ.1 = T (meanState ρ) := by
  refine (hasSum_expectation_mode hT ρ).unique ?_
  simpa only [coeff_meanState] using
    hasSum_apply_basisState (fun j => (pos h j).le) hT (meanState ρ)

/-- `E[a(f)|ρ] = ⟨f, meanState ρ⟩`. -/
theorem expectation_annihilation (f : OneParticle h) :
    expectation (incl h) (incl h ∘ₗ annihilation f) ρ.1 =
      ⟪diagonalInclusion h f, diagonalInclusion h (meanState ρ)⟫_ℂ := by
  rw [← annihilationDist_innerFunctional,
    expectation_annihilationDist (continuous_innerFunctional f), innerFunctional_apply]

/-! ### The statistical quantity -/

omit [Countable ι] in
lemma two_mul_sqrt (hħ : 0 ≤ ħ) : √(ħ / 2) * 2 = √(2 * ħ) := by
  rw [show 2 * ħ = ħ / 2 * 2 ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- **The field smeared with the distribution of `T`**: `F(ρ) = √(2ħ) Re T(meanState ρ)`. -/
def fieldQuantity (T : OneParticle h →ₗ[ℂ] ℂ) (ρ : Ensembles (incl h) (fieldObs h ħ)) : ℝ :=
  √(2 * ħ) * (T (meanState ρ)).re

/-- The form `b(χ, ψ) = √(ħ/2) (⟨χ, a(T) ψ⟩ + ⟨a(T) χ, ψ⟩)`. -/
def fieldForm (ħ : ℝ) (T : OneParticle h →ₗ[ℂ] ℂ)
    (hT : letI := diagonalTopology h; Continuous T) : FockSpace h →ₗ⋆[ℂ] FockSpace h →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun χ ψ => ((√(ħ / 2) : ℝ) : ℂ) *
      (⟪incl h χ, incl h (annihilationDist T hT ψ)⟫_ℂ +
        ⟪incl h (annihilationDist T hT χ), incl h ψ⟫_ℂ))
    (fun a b c => by simp only [map_add, inner_add_left]; ring)
    (fun z a b => by simp only [map_smul, inner_smul_left, smul_eq_mul]; ring)
    (fun a b c => by simp only [map_add, inner_add_right]; ring)
    (fun z a b => by simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring)

lemma fieldForm_apply (χ ψ : FockSpace h) : fieldForm ħ T hT χ ψ = ((√(ħ / 2) : ℝ) : ℂ) *
    (⟪incl h χ, incl h (annihilationDist T hT ψ)⟫_ℂ +
      ⟪incl h (annihilationDist T hT χ), incl h ψ⟫_ℂ) := rfl

lemma fieldForm_self (hħ : 0 ≤ ħ) (ψ : FockSpace h) : fieldForm ħ T hT ψ ψ =
    ((√(2 * ħ) * (⟪incl h ψ, incl h (annihilationDist T hT ψ)⟫_ℂ).re : ℝ) : ℂ) := by
  rw [fieldForm_apply, ← inner_conj_symm (incl h (annihilationDist T hT ψ)), Complex.add_conj,
    ← two_mul_sqrt hħ]
  push_cast
  ring

include hT in
/-- **`F(ρ) = √(2ħ) Re ∑ᵢ pᵢ ⟨ψᵢ, a(ζ) ψᵢ⟩`** for every decomposition of `ρ`. -/
theorem hasSum_fieldQuantity {κ : Type*} {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : κ → FockSpace h}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (incl h (v i)) x) (ρ.1 x)) :
    HasSum (fun i => p i * (√(2 * ħ) *
      (⟪incl h (v i), incl h (annihilationDist T hT (v i))⟫_ℂ).re)) (fieldQuantity T ρ) := by
  have h1 := hasSum_expectation_annihilationDist hT ρ hp hdec
  rw [expectation_annihilationDist hT] at h1
  refine ((Complex.hasSum_re h1).mul_left (√(2 * ħ))).congr_fun fun i => ?_
  rw [Complex.re_ofReal_mul]
  ring

include hT in
/-- **The field smeared with a distribution respects mixing.** -/
theorem respectsMixing_fieldQuantity :
    RespectsMixing (fieldQuantity T : Ensembles (incl h) (fieldObs h ħ) → ℝ) :=
  isStateSpace_fock.respectsMixing_of_hasSum (f := fun v => √(2 * ħ) *
    (⟪incl h v, incl h (annihilationDist T hT v)⟫_ℂ).re) fun ρ _ _ _ hp hdec =>
      hasSum_fieldQuantity hT ρ hp hdec

include hT in
/-- **The field smeared with a distribution is continuous** on the ensembles over `V`. -/
theorem continuous_fieldQuantity :
    Continuous (fieldQuantity T : Ensembles (incl h) (fieldObs h ħ) → ℝ) := by
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  obtain ⟨k, K, hK, hk⟩ := exists_enorm_sq_le (fun j => (pos h j).le) hT
  obtain ⟨C, hC, hC'⟩ := exists_enorm_expectation_sq_le (ħ := ħ) h
  have hm := one_add_fockOp_pow_mem h ħ (k + 1)
  have htfae := (hS.statisticalQuantity_tfae (respectsMixing_fieldQuantity (ħ := ħ) hT)).out 1 2
  refine htfae.2 ⟨_, hm, √(2 * ħ) * (1 + K.toReal * C), fun ρ => ?_⟩
  set M := meanSq (incl h) (incl h ∘ₗ (1 + fockOp h) ^ (k + 1)) ρ.1
  have hMtop : M ≠ ⊤ := meanSq_one_add_ne_top ρ _
  have hM : 1 ≤ M.toReal := hS.one_le_toReal_meanSq hm (fun v => by
    have h1 := enorm_sq_one_add_pow fockValue_nonneg v (k + 1)
    have h2 : ‖incl h v‖ₑ ^ 2 ≤ ‖incl h (((1 + fockOp h) ^ (k + 1)) v)‖ₑ ^ 2 := by
      rw [h1, enorm_sq_eq_tsum]
      refine tsum_le_tsum fun n => ?_
      change ‖coeff v n‖ₑ ^ 2 ≤ _
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ?_)
      linarith [fockValue_nonneg (h := h) n]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact le_of_sq_le_sq h2 (norm_nonneg _)) ρ
  have h1 := hC' T hT K hK k hk ρ
  rw [expectation_annihilationDist hT] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hMtop)) h1
  rw [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] at h2
  have h3 : ‖T (meanState ρ)‖ ≤ (1 + K.toReal * C) * M.toReal := by
    have h4 : 0 ≤ K.toReal * C := by positivity
    nlinarith [sq_nonneg (‖T (meanState ρ)‖ - 1), norm_nonneg (T (meanState ρ))]
  rw [fieldQuantity, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h3) (Real.sqrt_nonneg _)

/-- **The averages of the fields**: `E[Φ(f)|ρ] = √(2ħ) Re ⟨f, meanState ρ⟩`. -/
theorem expectation_field (hħ : 0 ≤ ħ) (f : OneParticle h) :
    expectation (incl h) (incl h ∘ₗ field ħ f) ρ.1 = (fieldQuantity (innerFunctional f) ρ : ℂ) := by
  have hS := isStateSpace_fock (h := h) (ħ := ħ)
  have hA : IsObservable (incl h) (incl h ∘ₗ field ħ f) := fun v w => (inner_field f v w).symm
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le hS
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := hS.exists_decomposition ρ.2
  have hp0 := fun i => (hp i).le
  have h1 := (hasSum_fieldQuantity (continuous_innerFunctional f) ρ hp0 hdec).mapL
    Complex.ofRealCLM
  refine (hS.hasSum_expectation ρ.2 hB hAB hp0 hdec).unique (h1.congr_fun fun i => ?_)
  rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, ← fieldForm_self _ hħ, fieldForm_apply,
    annihilationDist_innerFunctional, inner_annihilation, LinearMap.comp_apply, field,
    LinearMap.smul_apply, map_smul, inner_smul_right, LinearMap.add_apply, map_add, inner_add_right]

/-! ### Infinite spread -/

/-- The one-particle state with the amplitudes `ζⱼ = conj (T(eⱼ))` for `j ∈ s`. -/
def partState (T : OneParticle h →ₗ[ℂ] ℂ) (s : Finset ι) : OneParticle h :=
  ∑ j ∈ s, conj (T (mode h j)) • mode h j

omit [IsBoundedBelow h] [Countable ι] in
open Classical in
lemma coeff_partState (s : Finset ι) (j : ι) :
    coeff (partState T s) j = if j ∈ s then conj (T (mode h j)) else 0 := by
  rw [partState, coeff_sum]
  simp only [coeff_smul, coeff_basisState, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- `⟨a(T) |n⟩, ψ⟩ = (a†(ζˢ) ψ)(n)`, if the particles of `|n⟩` are in the modes in `s`. -/
lemma inner_annihilationDist_occ {s : Finset ι} {n : ι →₀ ℕ} (hn : n.support ⊆ s)
    (ψ : FockSpace h) : ⟪incl h (annihilationDist T hT (occ h n)), incl h ψ⟫_ℂ =
      coeff (creation (partState T s) ψ) n := by
  classical
  have h1 : annihilationDist _ (continuous_tailFunctional hT s) (occ h n) = 0 := by
    ext m
    have h2 := hasSum_apply_basisState (fun j => (pos h j).le) hT (fibre m (occ h n))
    rw [coeff_annihilationDist, tailFunctional_apply, coeff_zero, ← h2.tsum_eq,
      tsum_eq_sum (s := s) fun j hj => ?_, sub_self]
    have h3 : m + single j 1 ≠ n := fun h => hj (hn (Finsupp.mem_support_iff.2 (by simp [← h])))
    rw [coeff_fibre, coeff_basisState, ite_eq_right h3, mul_zero, mul_zero]
  rw [annihilationDist_eq_sum_add hT s, h1, add_zero, map_sum, sum_inner, coeff_creation_eq]
  simp only [coeff_partState]
  rw [Finset.sum_subset hn fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj]; simp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, inner_smul_left, inner_annihilation, diagonalInclusion_basisState,
    inner_diagonalBasis, ite_eq_left hj]
  exact congrArg _ (coeff_creation_mode j ψ n)

open Classical in
/-- The part of the state `ψ` without particles in the modes outside of `s`. -/
def partOf (s : Finset ι) (ψ : FockSpace h) : FockSpace h :=
  mk fockValue_nonneg (fun n => if n.support ⊆ s then coeff ψ n else 0) fun k =>
    ne_top_of_le_ne_top (powerSum_ne_top fockValue_nonneg ψ k) (tsum_le_tsum fun n => by
      refine mul_le_mul_right ?_ _
      beta_reduce
      split_ifs
      · exact le_rfl
      · simp)

omit [Countable ι] in
open Classical in
lemma coeff_partOf (s : Finset ι) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (partOf s ψ) n = if n.support ⊆ s then coeff ψ n else 0 := by
  rw [partOf, coeff_mk]

omit [Countable ι] in
open Classical in
lemma coeff_creation_partOf (s : Finset ι) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (creation (partState T s) (partOf s ψ)) n =
      if n.support ⊆ s then coeff (creation (partState T s) ψ) n else 0 := by
  rw [coeff_creation_eq, coeff_creation_eq]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_partOf, ite_eq_left ((Finsupp.support_mono tsub_le_self).trans hn)]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_partState, coeff_partOf]
    split_ifs with hjs h1
    · refine absurd (fun i hi => ?_) hn
      by_cases hij : j = i
      · exact hij ▸ hjs
      · refine h1 (Finsupp.mem_support_iff.2 ?_)
        have h2 := Finsupp.mem_support_iff.1 hi
        rwa [Finsupp.tsub_apply, single_eq_of_ne' hij, tsub_zero]
    all_goals simp

/-- **The core of Proposition 25 (3)**: if `∑ⱼ |ζⱼ|² = ∞`, then for no state `ψ ≠ 0` is the form
`b(·, ψ)` given by a vector of the Hilbert space. -/
theorem not_exists_fieldForm_eq_inner (hħ : 0 < ħ) (htop : ∑' j, ‖T (mode h j)‖ₑ ^ 2 = ⊤)
    {ψ : FockSpace h} (hψ : incl h ψ ≠ 0) :
    ¬ ∃ y : ℓ²(ι →₀ ℕ, ℂ), ∀ χ, fieldForm ħ T hT χ ψ = ⟪incl h χ, y⟫_ℂ := by
  classical
  rintro ⟨y, hy⟩
  have hq : ((√(ħ / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨n₀, hn₀⟩ : ∃ n, coeff ψ n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hψ (lp.ext (funext hall))
  -- the vector `a†(ζ) ψ` would be in the Hilbert space
  set z : ℓ²(ι →₀ ℕ, ℂ) := (((√(ħ / 2) : ℝ) : ℂ))⁻¹ • y - incl h (annihilationDist T hT ψ) with hz
  have h1 : ∀ (s : Finset ι) (n : ι →₀ ℕ), n.support ⊆ s →
      coeff (creation (partState T s) ψ) n = z n := fun s n hn => by
    have h2 := hy (occ h n)
    rw [fieldForm_apply, inner_annihilationDist_occ hT hn, diagonalInclusion_basisState,
      inner_diagonalBasis, inner_diagonalBasis] at h2
    rw [hz, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h2,
      inv_mul_cancel_left₀ hq, add_sub_cancel_left]
  have h2 : ∀ s : Finset ι, n₀.support ⊆ s →
      (∑ j ∈ s, ‖T (mode h j)‖ₑ ^ 2) * ‖coeff ψ n₀‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 := fun s hs => by
    have h3 := norm_creation_sq (partState T s) (partOf s ψ)
    have h4 : ‖diagonalInclusion h (partState T s)‖ₑ ^ 2 * ‖incl h (partOf s ψ)‖ₑ ^ 2 ≤
        ‖incl h (creation (partState T s) (partOf s ψ))‖ₑ ^ 2 := by
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h3]
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine le_trans (mul_le_mul' (le_of_eq ?_) ?_) (h4.trans ?_)
    · rw [enorm_sq_eq_tsum, tsum_eq_sum (s := s) fun j hj => ?_]
      · refine Finset.sum_congr rfl fun j hj => ?_
        change _ = ‖coeff _ j‖ₑ ^ 2
        rw [coeff_partState, ite_eq_left hj, RCLike.eNorm_conj]
      · change ‖coeff _ j‖ₑ ^ 2 = 0
        rw [coeff_partState, ite_eq_right hj]
        simp
    · rw [enorm_sq_eq_tsum]
      refine le_trans (le_of_eq ?_) (le_tsum _ n₀)
      change _ = ‖coeff _ n₀‖ₑ ^ 2
      rw [coeff_partOf, ite_eq_left hs]
    · rw [enorm_sq_eq_tsum, enorm_sq_eq_tsum]
      refine tsum_le_tsum fun n => ?_
      change ‖coeff _ n‖ₑ ^ 2 ≤ _
      rw [coeff_creation_partOf]
      split_ifs with hn
      · rw [h1 s n hn]
      · simp
  have h3 : (∑' j, ‖T (mode h j)‖ₑ ^ 2) * ‖coeff ψ n₀‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 := by
    rw [_root_.tsum_eq_iSup_sum, ENNReal.iSup_mul]
    exact iSup_le fun s => (mul_le_mul_left (Finset.sum_le_sum_of_subset
      (Finset.subset_union_left (s₂ := n₀.support))) _).trans (h2 _ Finset.subset_union_right)
  rw [htop, ENNReal.top_mul (pow_ne_zero _ (eNorm_ne_zero.2 hn₀)), top_le_iff] at h3
  exact ENNReal.pow_ne_top eNorm_ne_top h3

omit [IsBoundedBelow h] [Countable ι] in
lemma incl_injective : Function.Injective (incl h) := fun x y hxy => by
  ext n
  exact congrArg (fun z : ℓ²(ι →₀ ℕ, ℂ) => z n) hxy

include hT in
/-- **Proposition 25 (3)**: if `∑ⱼ |ζⱼ|² = ∞`, then there is no observable `A` on `V` with
`F(ρ) = E[A|ρ]` for all ensembles `ρ` over `V`. -/
theorem not_isObservable_fieldQuantity (hħ : 0 < ħ) (htop : ∑' j, ‖T (mode h j)‖ₑ ^ 2 = ⊤) :
    ¬ ∃ A : FockSpace h →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ), IsObservable (incl h) A ∧
      ∀ ρ : Ensembles (incl h) (fieldObs h ħ),
        (fieldQuantity T ρ : ℂ) = expectation (incl h) A ρ.1 := by
  rintro ⟨A, hA, hFA⟩
  have h0 : incl h (occ h 0) ≠ 0 := fun h1 => by
    have h2 := (diagonalBasis (ι →₀ ℕ)).orthonormal.1 0
    rw [← diagonalInclusion_basisState (a := fockValue h), h1, norm_zero] at h2
    exact zero_ne_one h2
  refine not_exists_fieldForm_eq_inner hT hħ htop h0 ⟨A (occ h 0), fun χ => ?_⟩
  refine isStateSpace_fock.form_eq_inner_of_isObservable (F := fieldQuantity T)
    (fun ρ _ p v hp hdec => (hasSum_fieldQuantity hT ρ hp hdec).congr_fun fun i => ?_)
    (fun v => ?_) (fun v hv => ?_) hA hFA χ _
  · rw [fieldForm_self hT hħ.le, Complex.ofReal_re]
  · rw [fieldForm_self hT hħ.le, Complex.ofReal_re]
  · rw [incl_injective (hv.trans (map_zero _).symm)]
    simp

include hT in
/-- **Proposition 25 (3)**: if `∑ⱼ |ζⱼ|² = ∞` and the outcomes of a measurement have the mean `F(ρ)`
on every ensemble `ρ` over `V`, then their mean square is infinite on every ensemble over `V`. -/
theorem lintegral_fieldQuantity_eq_top (hħ : 0 < ħ) (htop : ∑' j, ‖T (mode h j)‖ₑ ^ 2 = ⊤)
    {μ : Ensembles (incl h) (fieldObs h ħ) → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ fieldQuantity T ρ = ∫ x, x ∂μ ρ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ = ⊤ := by
  refine isStateSpace_fock.form_lintegral_eq_top (F := fieldQuantity T) (b := fieldForm ħ T hT)
    (fun ρ _ p v hp hdec => (hasSum_fieldQuantity hT ρ hp hdec).congr_fun fun i => ?_)
    (fun v => ?_) (fun v hv => ?_) (fun ψ hψ => not_exists_fieldForm_eq_inner hT hħ htop hψ) hμ hm ρ
  · rw [fieldForm_self hT hħ.le, Complex.ofReal_re]
  · rw [fieldForm_self hT hħ.le, Complex.ofReal_re]
  · rw [incl_injective (hv.trans (map_zero _).symm)]
    simp

end QuantumEnsembles.FreeField
