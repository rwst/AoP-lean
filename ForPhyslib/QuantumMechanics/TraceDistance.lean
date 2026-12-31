/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.TraceNorm
public import ForPhyslib.QuantumMechanics.VonNeumannEntropy
import ForPhyslib.QuantumMechanics.EntropyOfMixing
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.TraceAlgebra

/-!
# The trace distance of density operators

## i. Overview

The trace distance `T(ρ, σ) = ½ tr |ρ - σ|` of two density operators on a Hilbert space of any
dimension is the trace of the positive part `(ρ - σ)⁺`, and of the negative part `(ρ - σ)⁻`.

* **Yes/no tests.** For an effect `0 ≤ A ≤ 1` the probabilities of "yes" satisfy
  `tr Aρ - tr Aσ ≤ T(ρ, σ)`, with equality for the projector `P` onto the closed range of
  `(ρ - σ)⁺`.
* **The parts have finite entropy.** If `S(ρ) < ∞`, the density operator `(ρ - σ)⁺ / T` has finite
  entropy. In general `(ρ - σ)⁺ ≤ ρ` is false. But `P ρ P = (ρ - σ)⁺ + P σ P`, so `(ρ - σ)⁺` is
  below `P ρ P + (1 - P) ρ (1 - P) = ½ ρ + ½ U ρ U†` with the unitary `U = 2P - 1`. This mixture
  has finite entropy, because `S(U ρ U†) = S(ρ)`, and an operator below it is, up to its trace, a
  component of it. Both steps use that a mixture has finite entropy iff its components have.

## ii. Key results

- `QuantumMechanics.traceDistance`: `½ tr |ρ - σ|`.
- `QuantumMechanics.posTrace_posPart_sub`, `posTrace_negPart_sub`: `tr (ρ - σ)^± = T(ρ, σ)`.
- `QuantumMechanics.re_trace_mul_sub_le_traceDistance`: `tr Aρ - tr Aσ ≤ T(ρ, σ)` for effects.
- `QuantumMechanics.re_trace_proj_mul`: the state `x` is found with the probability `⟨x, ρ x⟩`.
- `QuantumMechanics.isGreatest_re_trace_mul_sub`: `T(ρ, σ)` is the largest difference over
  projectors.
- `QuantumMechanics.ofReal_mul_vonNeumannEntropy_le`: `s d ≤ τ` gives `s S(d) ≤ S(τ)`.
- `QuantumMechanics.vonNeumannEntropy_ne_top_of_smul_le`: `s d ≤ τ` with `s > 0` and `S(τ) < ∞`
  give `S(d) < ∞`.
- `QuantumMechanics.vonNeumannEntropy_inv_smul_posPart_ne_top`: the positive part has finite
  entropy.

## iii. Table of contents

- A. Traces of products
- B. The trace distance
- C. The projector onto the positive part
- D. The parts have finite entropy
- E. Yes/no tests

## iv. References

- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), §9.2.1.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal ComplexOrder
open PhyslibAlpha.ProbabilisticTheory ContinuousLinearMap
open ContinuousLinearMap (posTrace posTrace_add posTrace_smul posTrace_mul_star
  posTrace_eq_tsum_norm_sqrt_sq posTrace_eq_zero_iff)

namespace QuantumMechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ σ τ d A P : E →L[ℂ] E}

/-! ## A. Traces of products -/

/-- Conjugation by a contraction does not increase the trace of a positive operator. -/
theorem posTrace_conj_le {K : E →L[ℂ] E} (hK : ‖K‖ ≤ 1) (hA : 0 ≤ A) :
    posTrace (K * A * star K) ≤ posTrace A := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ E
  have h : K * A * star K = (K * CFC.sqrt A) * star (K * CFC.sqrt A) := by
    rw [star_mul, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA]
    simp only [mul_assoc]
  rw [h, posTrace_mul_star _ b, posTrace_eq_tsum_norm_sqrt_sq hA b]
  refine tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact (K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hK)

lemma isTraceClass_mul_left (A : E →L[ℂ] E) (hρ : IsTraceClass ρ) : IsTraceClass (A * ρ) := by
  simpa using isTraceClass_mul_mul (A := A) (B := 1) hρ

/-- The probability `tr Aρ` is the trace of the positive operator `√A ρ √A`. -/
theorem trace_mul_eq_posTrace (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : IsTraceClass ρ) :
    trace (A * ρ) (isTraceClass_mul_left A h) =
      ((posTrace (CFC.sqrt A * ρ * CFC.sqrt A)).toReal : ℂ) := by
  have hsa : star (CFC.sqrt A) = CFC.sqrt A := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have h0 : 0 ≤ CFC.sqrt A * ρ * CFC.sqrt A := by
    have := star_right_conjugate_nonneg hρ (CFC.sqrt A)
    rwa [hsa] at this
  rw [← trace_eq_posTrace h0 (isTraceClass_mul_mul h)]
  have hc := trace_mul_cycle (A := CFC.sqrt A) (isTraceClass_mul_left (CFC.sqrt A) h)
  rw [← hc]
  congr 1
  rw [← mul_assoc, CFC.sqrt_mul_sqrt_self A hA]

/-! ## B. The trace distance -/

/-- The trace distance `½ tr |ρ - σ|`. -/
def traceDistance (ρ σ : E →L[ℂ] E) : ℝ := (traceENorm (ρ - σ)).toReal / 2

lemma traceDistance_nonneg (ρ σ : E →L[ℂ] E) : 0 ≤ traceDistance ρ σ :=
  div_nonneg ENNReal.toReal_nonneg zero_le_two

lemma traceDistance_comm (ρ σ : E →L[ℂ] E) : traceDistance ρ σ = traceDistance σ ρ := by
  rw [traceDistance, traceDistance, traceENorm_sub_comm]

@[simp] lemma traceDistance_self (ρ : E →L[ℂ] E) : traceDistance ρ ρ = 0 := by
  simp [traceDistance]

lemma isSelfAdjoint_sub (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    IsSelfAdjoint (ρ - σ) := hρ.isSelfAdjoint.sub hσ.isSelfAdjoint

/-- `ρ + (ρ - σ)⁻ = σ + (ρ - σ)⁺`. -/
lemma add_negPart_eq_add_posPart (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    ρ + (ρ - σ)⁻ = σ + (ρ - σ)⁺ := by
  have h := CFC.posPart_sub_negPart (ρ - σ) (isSelfAdjoint_sub hρ hσ)
  rw [eq_comm, sub_eq_sub_iff_add_eq_add] at h
  rw [h, add_comm]

/-- `tr (ρ - σ)⁺ = ½ tr |ρ - σ|`. -/
theorem posTrace_posPart_sub (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    posTrace (ρ - σ)⁺ = ENNReal.ofReal (traceDistance ρ σ) := by
  have hsa := isSelfAdjoint_sub hρ hσ
  have h := isTraceClass_sub hρ.isTraceClass hσ.isTraceClass
  have hP := posTrace_ne_top (CFC.posPart_nonneg (ρ - σ))
    (isTraceClass_posPart_of_isSelfAdjoint hsa h)
  have hPN : posTrace (ρ - σ)⁻ = posTrace (ρ - σ)⁺ := by
    have := congrArg posTrace (add_negPart_eq_add_posPart hρ hσ)
    rw [posTrace_add hρ.nonneg (CFC.negPart_nonneg _), posTrace_add hσ.nonneg
      (CFC.posPart_nonneg _), hρ.posTrace_eq_one, hσ.posTrace_eq_one] at this
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp this
  rw [traceDistance, traceENorm_eq_ofReal h, ENNReal.toReal_ofReal (traceNorm_nonneg _ _),
    traceNorm_eq_posPart_add_negPart hsa h, hPN, add_self_div_two, ENNReal.ofReal_toReal hP]

/-- `tr (ρ - σ)⁻ = ½ tr |ρ - σ|`. -/
theorem posTrace_negPart_sub (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    posTrace (ρ - σ)⁻ = ENNReal.ofReal (traceDistance ρ σ) := by
  rw [← CFC.posPart_neg, neg_sub, posTrace_posPart_sub hσ hρ, traceDistance_comm]

theorem traceDistance_eq_zero_iff (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceDistance ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => ?_, fun h => by rw [h, traceDistance_self]⟩
  have hP := posTrace_posPart_sub hρ hσ
  have hN := posTrace_negPart_sub hρ hσ
  rw [h, ENNReal.ofReal_zero] at hP hN
  have := add_negPart_eq_add_posPart hρ hσ
  rwa [(posTrace_eq_zero_iff (CFC.posPart_nonneg (ρ - σ))).mp hP,
    (posTrace_eq_zero_iff (CFC.negPart_nonneg (ρ - σ))).mp hN, add_zero, add_zero] at this

/-- `(ρ - σ)⁺ / T(ρ, σ)` is a density operator. -/
theorem isDensityOperator_inv_smul_posPart (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h : 0 < traceDistance ρ σ) :
    IsDensityOperator ((((traceDistance ρ σ)⁻¹ : ℝ) : ℂ) • (ρ - σ)⁺) :=
  isDensityOperator_inv_smul (CFC.posPart_nonneg _) h (posTrace_posPart_sub hρ hσ)

/-! ## C. The projector onto the positive part -/

/-- The projector onto the closed range of the positive part `A⁺`. -/
def posProj (A : E →L[ℂ] E) : E →L[ℂ] E := (A⁺).range.topologicalClosure.starProjection

lemma isStarProjection_posProj (A : E →L[ℂ] E) : IsStarProjection (posProj A) :=
  isStarProjection_starProjection

lemma star_posProj (A : E →L[ℂ] E) : star (posProj A) = posProj A :=
  (isStarProjection_posProj A).isSelfAdjoint.star_eq

/-- `P A⁺ = A⁺`. -/
lemma posProj_mul_posPart (A : E →L[ℂ] E) : posProj A * A⁺ = A⁺ := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

/-- `P A⁻ = 0`, since `A⁺ A⁻ = 0`. -/
lemma posProj_mul_negPart (A : E →L[ℂ] E) : posProj A * A⁻ = 0 := by
  ext x
  refine (Submodule.starProjection_apply_eq_zero_iff _).mpr ?_
  rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker,
    ← star_eq_adjoint, (CFC.posPart_nonneg A).isSelfAdjoint.star_eq]
  exact congrArg (· x) (CFC.posPart_mul_negPart A)

lemma posPart_mul_posProj (A : E →L[ℂ] E) : A⁺ * posProj A = A⁺ := by
  have := congrArg star (posProj_mul_posPart A)
  rwa [star_mul, star_posProj, (CFC.posPart_nonneg A).isSelfAdjoint.star_eq] at this

/-- `P ρ P = (ρ - σ)⁺ + P σ P` for the projector `P` onto the closed range of `(ρ - σ)⁺`. -/
lemma posProj_mul_mul_posProj (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    posProj (ρ - σ) * ρ * posProj (ρ - σ) =
      (ρ - σ)⁺ + posProj (ρ - σ) * σ * posProj (ρ - σ) := by
  have h := congrArg (fun X => posProj (ρ - σ) * X * posProj (ρ - σ))
    (add_negPart_eq_add_posPart hρ hσ)
  simp only [mul_add, add_mul, posProj_mul_negPart, add_zero, posProj_mul_posPart,
    posPart_mul_posProj] at h
  rw [h, add_comm]

/-! ## D. The parts have finite entropy -/

/-- If `s d ≤ τ` for density operators, then `s S(d) ≤ S(τ)`: `d` is a component of weight `s` of
the mixture `τ`. -/
theorem ofReal_mul_vonNeumannEntropy_le (hd : IsDensityOperator d) (hτ : IsDensityOperator τ)
    {s : ℝ} (hs : 0 < s) (hle : (s : ℂ) • d ≤ τ) :
    ENNReal.ofReal s * vonNeumannEntropy d ≤ vonNeumannEntropy τ := by
  have hsd : 0 ≤ (s : ℂ) • d := smul_nonneg (by exact_mod_cast hs.le) hd.nonneg
  have hR0 : 0 ≤ τ - (s : ℂ) • d := sub_nonneg.mpr hle
  have htr : ENNReal.ofReal s + posTrace (τ - (s : ℂ) • d) = 1 := by
    have h := posTrace_add hsd hR0
    rwa [add_sub_cancel, hτ.posTrace_eq_one, posTrace_smul hs.le, hd.posTrace_eq_one, mul_one,
      eq_comm] at h
  have hs1 : s ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ← htr]
    exact le_self_add
  have hRtr : posTrace (τ - (s : ℂ) • d) = ENNReal.ofReal (1 - s) := by
    rw [ENNReal.ofReal_sub _ hs.le, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact htr)
  rcases hs1.eq_or_lt with rfl | hs1
  · rw [sub_self, ENNReal.ofReal_zero, posTrace_eq_zero_iff hR0, Complex.ofReal_one, one_smul,
      sub_eq_zero] at hRtr
    rw [← hRtr, ENNReal.ofReal_one, one_mul]
  · have hq : 0 < 1 - s := sub_pos.mpr hs1
    have hmix : τ = (s : ℂ) • d + ((1 - s : ℝ) : ℂ) •
        ((((1 - s)⁻¹ : ℝ) : ℂ) • (τ - (s : ℂ) • d)) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne', Complex.ofReal_one, one_smul,
        add_sub_cancel]
    conv_rhs => rw [hmix]
    exact le_self_add.trans (le_vonNeumannEntropy_smul_add_smul hd
      (isDensityOperator_inv_smul hR0 hq hRtr) hs.le hs1.le)

/-- If `s d ≤ τ` for density operators and `s > 0`, then `d` has finite entropy when `τ` has. -/
theorem vonNeumannEntropy_ne_top_of_smul_le (hd : IsDensityOperator d) (hτ : IsDensityOperator τ)
    {s : ℝ} (hs : 0 < s) (hle : (s : ℂ) • d ≤ τ) (hS : vonNeumannEntropy τ ≠ ⊤) :
    vonNeumannEntropy d ≠ ⊤ := fun h =>
  hS (top_le_iff.1 (by simpa [h, ENNReal.mul_top, hs] using
    ofReal_mul_vonNeumannEntropy_le hd hτ hs hle))

/-- For a projector `P`, `P ρ P + (1 - P) ρ (1 - P)` is the equal mixture of `ρ` and `U ρ U†` with
`U = 2P - 1`. -/
lemma conj_add_conj_one_sub_eq (hP : IsStarProjection P) (ρ : E →L[ℂ] E) :
    P * ρ * P + (1 - P) * ρ * (1 - P) = (((2⁻¹ : ℝ) : ℂ)) • ρ +
      ((1 - 2⁻¹ : ℝ) : ℂ) • ((2 * P - 1) * ρ * star (2 * P - 1)) := by
  have hst : star (2 * P - 1) = 2 * P - 1 := by
    rw [star_sub, star_mul, star_one, star_ofNat, hP.isSelfAdjoint.star_eq, mul_two, two_mul]
  have h2 : ((1 - 2⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  have h3 : (2 * P - 1) * ρ * (2 * P - 1) + ρ =
      (2 : ℂ) • (P * ρ * P + (1 - P) * ρ * (1 - P)) := by
    rw [two_smul]
    noncomm_ring
  rw [hst, h2, ← smul_add, add_comm ρ, h3, smul_smul]
  norm_num

lemma star_mul_self_two_mul_sub_one (hP : IsStarProjection P) :
    star (2 * P - 1) * (2 * P - 1) = 1 := by
  have hst : star (2 * P - 1) = 2 * P - 1 := by
    rw [star_sub, star_mul, star_one, star_ofNat, hP.isSelfAdjoint.star_eq, mul_two, two_mul]
  have h : (2 * P - 1) * (2 * P - 1) = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
  rw [hst, h, hP.isIdempotentElem.eq, sub_self, zero_add]

/-- A measurement of a projector `P` without reading the result keeps the entropy finite. -/
theorem vonNeumannEntropy_conj_add_conj_one_sub_ne_top (hρ : IsDensityOperator ρ)
    (hS : vonNeumannEntropy ρ ≠ ⊤) (hP : IsStarProjection P) :
    IsDensityOperator (P * ρ * P + (1 - P) * ρ * (1 - P)) ∧
      vonNeumannEntropy (P * ρ * P + (1 - P) * ρ * (1 - P)) ≠ ⊤ := by
  have hU := star_mul_self_two_mul_sub_one hP
  have hρ' := hρ.conj hU
  rw [conj_add_conj_one_sub_eq hP]
  exact ⟨hρ.smul_add_smul hρ' (by norm_num) (by norm_num),
    vonNeumannEntropy_smul_add_smul_ne_top hρ hρ' hS (by rwa [hρ.vonNeumannEntropy_conj hU])
      (by norm_num) (by norm_num)⟩

/-- **The normalized positive part `(ρ - σ)⁺ / T(ρ, σ)` has finite entropy when `ρ` has.** -/
theorem vonNeumannEntropy_inv_smul_posPart_ne_top (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hS : vonNeumannEntropy ρ ≠ ⊤) (h : 0 < traceDistance ρ σ) :
    vonNeumannEntropy ((((traceDistance ρ σ)⁻¹ : ℝ) : ℂ) • (ρ - σ)⁺) ≠ ⊤ := by
  have hP := isStarProjection_posProj (ρ - σ)
  obtain ⟨hd, hfin⟩ := vonNeumannEntropy_conj_add_conj_one_sub_ne_top hρ hS hP
  refine vonNeumannEntropy_ne_top_of_smul_le (isDensityOperator_inv_smul_posPart hρ hσ h) hd h ?_
    hfin
  have conj_nonneg : ∀ {Q X : E →L[ℂ] E}, IsStarProjection Q → 0 ≤ X → 0 ≤ Q * X * Q :=
    fun {Q X} hQ hX => by
      have := star_right_conjugate_nonneg hX Q
      rwa [hQ.isSelfAdjoint.star_eq] at this
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul,
    posProj_mul_mul_posProj hρ hσ, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (conj_nonneg hP hσ.nonneg)
    (conj_nonneg hP.one_sub hρ.nonneg))

/-! ## E. Yes/no tests -/

/-- For an effect `0 ≤ A ≤ 1`, the probabilities `tr Aρ` and `tr Aσ` of "yes" differ by at most the
trace distance. -/
theorem re_trace_mul_sub_le_traceDistance (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    (trace (A * ρ) (isTraceClass_mul_left A hρ.isTraceClass)).re -
      (trace (A * σ) (isTraceClass_mul_left A hσ.isTraceClass)).re ≤ traceDistance ρ σ := by
  set K := CFC.sqrt A
  have hKs : star K = K := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hK : ‖K‖ ≤ 1 := by
    have h1 : ‖K‖ * ‖K‖ = ‖A‖ := by
      rw [← CStarRing.norm_star_mul_self, hKs, CFC.sqrt_mul_sqrt_self A hA]
    have h2 : ‖A‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A hA).mpr hA1
    nlinarith [norm_nonneg K]
  have hle : ∀ {X : E →L[ℂ] E}, 0 ≤ X → posTrace (K * X * K) ≤ posTrace X := fun {X} hX => by
    simpa only [hKs] using posTrace_conj_le hK hX
  have h0 : ∀ {X : E →L[ℂ] E}, 0 ≤ X → 0 ≤ K * X * K := fun {X} hX => by
    simpa only [hKs] using star_right_conjugate_nonneg hX K
  have h := congrArg (fun X => posTrace (K * X * K)) (add_negPart_eq_add_posPart hρ hσ)
  simp only [mul_add, add_mul] at h
  rw [posTrace_add (h0 hρ.nonneg) (h0 (CFC.negPart_nonneg _)),
    posTrace_add (h0 hσ.nonneg) (h0 (CFC.posPart_nonneg _))] at h
  have hb : posTrace (K * ρ * K) ≤ posTrace (K * σ * K) + ENNReal.ofReal (traceDistance ρ σ) := by
    rw [← posTrace_posPart_sub hρ hσ]
    calc _ ≤ posTrace (K * ρ * K) + posTrace (K * (ρ - σ)⁻ * K) := le_self_add
      _ = _ := h
      _ ≤ _ := by gcongr; exact hle (CFC.posPart_nonneg _)
  have hσf : posTrace (K * σ * K) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [hσ.posTrace_eq_one]) (hle hσ.nonneg)
  rw [trace_mul_eq_posTrace hA hρ.nonneg hρ.isTraceClass,
    trace_mul_eq_posTrace hA hσ.nonneg hσ.isTraceClass, Complex.ofReal_re,
    Complex.ofReal_re, sub_le_iff_le_add']
  have := ENNReal.toReal_mono (by finiteness) hb
  rwa [ENNReal.toReal_add hσf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (traceDistance_nonneg ρ σ)] at this

lemma isStarProjection_proj {x : E} (hx : ‖x‖ = 1) : IsStarProjection (Wigner.proj x) :=
  ⟨InnerProductSpace.isIdempotentElem_rankOne_self hx, (proj_nonneg x).isSelfAdjoint⟩

lemma re_trace_mul_of_isStarProjection (hP : IsStarProjection P) (hρ : IsDensityOperator ρ) :
    (trace (P * ρ) (isTraceClass_mul_left P hρ.isTraceClass)).re =
      (posTrace (P * ρ * P)).toReal := by
  rw [trace_mul_eq_posTrace hP.nonneg hρ.nonneg hρ.isTraceClass, Complex.ofReal_re]
  have : CFC.sqrt P = P := by
    rw [CFC.sqrt_eq_iff P P hP.nonneg hP.nonneg, hP.isIdempotentElem.eq]
  rw [this]

/-- The probability `tr |x⟩⟨x|ρ` of finding the pure state `x` is `⟨x, ρ x⟩`. -/
theorem re_trace_proj_mul (hρ : IsDensityOperator ρ) {x : E} (hx : ‖x‖ = 1) :
    (trace (Wigner.proj x * ρ) (isTraceClass_mul_left _ hρ.isTraceClass)).re =
      (⟪x, ρ x⟫_ℂ).re := by
  have h0 : 0 ≤ (⟪x, ρ x⟫_ℂ).re := ContinuousLinearMap.re_inner_apply_nonneg hρ.nonneg x
  have h : Wigner.proj x * ρ * Wigner.proj x =
      (((⟪x, ρ x⟫_ℂ).re : ℝ) : ℂ) • Wigner.proj x := by
    rw [ofReal_re_inner_apply hρ.nonneg]
    ext v
    simp [InnerProductSpace.rankOne_apply, smul_smul, mul_comm]
  rw [re_trace_mul_of_isStarProjection (isStarProjection_proj hx) hρ, h,
    posTrace_smul h0, ContinuousLinearMap.posTrace_rankOne_self, hx]
  simp [h0]

/-- The projector onto the closed range of `(ρ - σ)⁺` reaches the trace distance. -/
theorem re_trace_posProj_mul_sub (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (trace (posProj (ρ - σ) * ρ) (isTraceClass_mul_left _ hρ.isTraceClass)).re -
      (trace (posProj (ρ - σ) * σ) (isTraceClass_mul_left _ hσ.isTraceClass)).re =
        traceDistance ρ σ := by
  have hP := isStarProjection_posProj (ρ - σ)
  have h0 : 0 ≤ posProj (ρ - σ) * σ * posProj (ρ - σ) := by
    have := star_right_conjugate_nonneg hσ.nonneg (posProj (ρ - σ))
    rwa [star_posProj] at this
  have hf : posTrace (posProj (ρ - σ) * σ * posProj (ρ - σ)) ≠ ⊤ :=
    posTrace_ne_top h0 (isTraceClass_mul_mul hσ.isTraceClass)
  rw [re_trace_mul_of_isStarProjection hP hρ, re_trace_mul_of_isStarProjection hP hσ,
    posProj_mul_mul_posProj hρ hσ, posTrace_add (CFC.posPart_nonneg _) h0,
    posTrace_posPart_sub hρ hσ, ENNReal.toReal_add ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal (traceDistance_nonneg ρ σ), add_sub_cancel_right]

/-- **The trace distance is the largest difference of the probabilities of "yes"** that `ρ` and `σ`
give in a projective measurement. -/
theorem isGreatest_re_trace_mul_sub (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    IsGreatest ((fun P : E →L[ℂ] E =>
      (trace (P * ρ) (isTraceClass_mul_left P hρ.isTraceClass)).re -
        (trace (P * σ) (isTraceClass_mul_left P hσ.isTraceClass)).re) '' {P | IsStarProjection P})
      (traceDistance ρ σ) :=
  ⟨⟨_, isStarProjection_posProj _, re_trace_posProj_mul_sub hρ hσ⟩, by
    rintro _ ⟨P, hP, rfl⟩
    exact re_trace_mul_sub_le_traceDistance hρ hσ hP.nonneg hP.le_one⟩

end QuantumMechanics
