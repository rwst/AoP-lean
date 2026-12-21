/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingDistance
public import EnsembleSpace.Submodel
public import ForPhyslib.QuantumMechanics.EntropyOfMixing
public import ForPhyslib.QuantumMechanics.TraceDistance
public import SchwartzEnsembles.QuantumVectorSpace.PositivePart

/-!
# The mixing distance of the ensembles over a quantum vector space

Corollary 4 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`): in the ensembles `D(V)` over a quantum vector space `V`, and in
the ensembles `D_S(V)` over `V` of finite entropy, the mixing distance is the trace distance,
`D(ρ, σ) = ½ ‖ρ - σ‖₁`, and the least dilution is attained.

The argument is the one for all density operators (`EnsembleSpace.Quantum.MixingDistance`), for any
convex set `S` of density operators that contains the normalized parts `(ρ - σ)₊ / T(ρ, σ)` of the
differences of its elements: if `ρ ⊕ₖ c = σ ⊕ₖ d`, then `ρ - σ = k (d - c)` and `k ≥ T(ρ, σ)`; and
`ρ ⊕_T (ρ - σ)₋/T = σ ⊕_T (ρ - σ)₊/T`. By Lemma 3 the ensembles over `V` have this property, and
so have those of finite entropy.

## Main definitions

* `IsPartClosed S`: `S` is a convex set of density operators with the normalized parts of its
  differences;
* `ensembleSet j X`, `finiteEntropySet j X`: `D(V)` and `D_S(V)` as sets of operators.

## Main results

* `IsPartClosed.mixingDistance_eq`, `IsPartClosed.hides_mixingDistance`: the mixing distance in `S`;
* `IsStateSpace.isPartClosed_ensembleSet`, `IsStateSpace.isPartClosed_finiteEntropySet`;
* `IsStateSpace.mixingDistance_ensembleSet`, `IsStateSpace.mixingDistance_finiteEntropySet`:
  **Corollary 4**.
-/

open Convexity unitInterval Set QuantumMechanics ProbabilisticTheory EnsembleSpace
open ContinuousLinearMap (posTrace)
open scoped ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A convex set of density operators that contains the normalized positive part
`(ρ - τ)₊ / T(ρ, τ)` of the difference of any two of its elements. -/
structure IsPartClosed (S : Set (H →L[ℂ] H)) : Prop where
  isDensityOperator : ∀ ρ ∈ S, IsDensityOperator ρ
  convex : letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H); IsConvexSet ℝ S
  posPart_mem : ∀ ρ ∈ S, ∀ τ ∈ S, 0 < traceDistance ρ τ →
    (((traceDistance ρ τ)⁻¹ : ℝ) : ℂ) • (ρ - τ)⁺ ∈ S

namespace IsPartClosed

variable {S : Set (H →L[ℂ] H)} (hS : IsPartClosed S)
include hS

/-- Dilution in `S` is the convex combination of operators. -/
lemma val_dilute {k : ℝ} (hk : 0 ≤ k) (a c : S) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype S hS.convex
    (dilute k a c : S).1 = (1 + k)⁻¹ • (a.1 + k • c.1) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  let := ConvexSpace.subtype S hS.convex
  have h1k : 1 + k ≠ 0 := by positivity
  rw [dilute, val_mix_subtype S hS.convex, mix, convexCombPair_eq_sum, coe_symm_eq,
    coe_toI_inv hk, smul_add, smul_smul]
  congr 2
  field_simp
  ring

/-- A dilution that hides the difference of `a` and `b` is at least their trace distance. -/
lemma traceDistance_le_of_hides {k : ℝ} (hk : 0 ≤ k) {a b : S}
    (h : letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
      letI := ConvexSpace.subtype S hS.convex
      Hides k a b) : traceDistance a.1 b.1 ≤ k := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  let := ConvexSpace.subtype S hS.convex
  obtain ⟨c, d, h⟩ := h
  have h' := congrArg Subtype.val h
  rw [hS.val_dilute hk, hS.val_dilute hk] at h'
  have e : a.1 + k • c.1 = b.1 + k • d.1 :=
    smul_right_injective _ (inv_ne_zero (by positivity : (1 + k) ≠ 0)) h'
  have e' : a.1 - b.1 = (k : ℂ) • (d.1 - c.1) := by
    rw [Complex.coe_smul, smul_sub, sub_eq_sub_iff_add_eq_add, e, add_comm]
  have hc := hS.isDensityOperator c.1 c.2
  have hd := hS.isDensityOperator d.1 d.2
  rw [traceDistance, e', div_le_iff₀ two_pos,
    traceENorm_smul _ (isTraceClass_sub hd.isTraceClass hc.isTraceClass)]
  have h2 : (traceENorm (d.1 - c.1)).toReal ≤ 2 := by
    have := traceENorm_sub_le_add d.1 c.1
    rw [hd.traceENorm_eq_one, hc.traceENorm_eq_one, one_add_one_eq_two] at this
    exact ENNReal.toReal_mono ENNReal.ofNat_ne_top this
  rw [ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left h2 hk

/-- The trace distance hides the difference: with `T = T(a, b) > 0` and `A = a - b`,
`a ⊕_T (A₋ / T) = b ⊕_T (A₊ / T)`, and both parts are in `S`. -/
lemma hides_traceDistance (a b : S) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype S hS.convex
    Hides (traceDistance a.1 b.1) a b := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  let := ConvexSpace.subtype S hS.convex
  have ha := hS.isDensityOperator a.1 a.2
  have hb := hS.isDensityOperator b.1 b.2
  rcases (traceDistance_nonneg a.1 b.1).eq_or_lt with hT | hT
  · have : a = b := Subtype.ext ((traceDistance_eq_zero_iff ha hb).1 hT.symm)
    rw [← hT, this]
    exact hides_zero_self b
  have hT' : 0 < traceDistance b.1 a.1 := traceDistance_comm a.1 b.1 ▸ hT
  let c : S := ⟨_, hS.posPart_mem b.1 b.2 a.1 a.2 hT'⟩
  let d : S := ⟨_, hS.posPart_mem a.1 a.2 b.1 b.2 hT⟩
  refine ⟨c, d, Subtype.ext ?_⟩
  rw [hS.val_dilute hT.le, hS.val_dilute hT.le]
  congr 1
  have hc : traceDistance a.1 b.1 • c.1 = (a.1 - b.1)⁻ := by
    simp only [c]
    rw [Complex.coe_smul, traceDistance_comm b.1, smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
      ← CFC.posPart_neg, neg_sub]
  have hd : traceDistance a.1 b.1 • d.1 = (a.1 - b.1)⁺ := by
    simp only [d]
    rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  rw [hc, hd]
  exact add_negPart_eq_add_posPart ha hb

/-- **The mixing distance in `S` is the trace distance.** -/
theorem mixingDistance_eq (a b : S) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype S hS.convex
    mixingDistance a b = traceDistance a.1 b.1 := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  let := ConvexSpace.subtype S hS.convex
  exact le_antisymm
    (mixingDistance_le_of_hides (traceDistance_nonneg _ _) (hS.hides_traceDistance a b))
    (le_csInf (nonempty_hides a b) fun _ hk ↦ hS.traceDistance_le_of_hides hk.1.1 hk.2)

/-- The infimum in the definition of the mixing distance is attained in `S`. -/
theorem hides_mixingDistance (a b : S) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype S hS.convex
    Hides (mixingDistance a b) a b := by
  rw [hS.mixingDistance_eq]
  exact hS.hides_traceDistance a b

end IsPartClosed

/-! ### The ensembles over a quantum vector space -/

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- `D(V)`: the ensembles over `V`, as a set of operators. -/
def ensembleSet (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : Set (H →L[ℂ] H) :=
  {ρ | IsEnsemble j X ρ}

/-- `D_S(V)`: the ensembles over `V` of finite entropy, as a set of operators. -/
def finiteEntropySet (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : Set (H →L[ℂ] H) :=
  {ρ | IsEnsemble j X ρ ∧ vonNeumannEntropy ρ ≠ ⊤}

namespace IsStateSpace

variable (h : IsStateSpace j X)
include h

/-- The normalized positive part of `ρ - τ`, for ensembles over `V`, is an ensemble over `V`. -/
lemma isEnsemble_posPart_sub {ρ τ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) (hτ : IsEnsemble j X τ)
    (hT : 0 < traceDistance ρ τ) :
    IsEnsemble j X ((((traceDistance ρ τ)⁻¹ : ℝ) : ℂ) • (ρ - τ)⁺) := by
  have := h.isEnsemble_inv_smul_posPart hρ hτ 1 1 hT (by
    simpa using posTrace_posPart_sub hρ.1 hτ.1)
  simpa using this

lemma convex_ensembleSet :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    IsConvexSet ℝ (ensembleSet j X) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  refine .of_convexCombPair_mem fun p q hp hq hpq ρ hρ τ hτ ↦ ?_
  rw [convexCombPair_eq_sum]
  exact convex_isEnsemble h hρ hτ hp hq hpq

/-- `D(V)` contains the normalized parts of its differences. -/
theorem isPartClosed_ensembleSet : IsPartClosed (ensembleSet j X) :=
  ⟨fun _ hρ => hρ.1, h.convex_ensembleSet, fun _ hρ _ hτ hT => h.isEnsemble_posPart_sub hρ hτ hT⟩

/-- `D_S(V)` contains the normalized parts of its differences. -/
theorem isPartClosed_finiteEntropySet : IsPartClosed (finiteEntropySet j X) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
  refine ⟨fun _ hρ => hρ.1.1, .of_convexCombPair_mem fun p q hp hq hpq ρ hρ τ hτ ↦ ?_,
    fun ρ hρ τ hτ hT => ⟨h.isEnsemble_posPart_sub hρ.1 hτ.1 hT,
      vonNeumannEntropy_inv_smul_posPart_ne_top hρ.1.1 hτ.1.1 hρ.2 hT⟩⟩
  obtain rfl : q = 1 - p := by linarith
  have hp1 : p ≤ 1 := by linarith
  rw [convexCombPair_eq_sum]
  refine ⟨convex_isEnsemble h hρ.1 hτ.1 hp hq hpq, ?_⟩
  rw [← Complex.coe_smul p ρ, ← Complex.coe_smul (1 - p) τ]
  exact vonNeumannEntropy_smul_add_smul_ne_top hρ.1.1 hτ.1.1 hρ.2 hτ.2 hp hp1

/-- **Corollary 4** for `D(V)`: the mixing distance is the trace distance. -/
theorem mixingDistance_ensembleSet (a b : ensembleSet j X) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype _ h.convex_ensembleSet
    mixingDistance a b = traceDistance a.1 b.1 :=
  h.isPartClosed_ensembleSet.mixingDistance_eq a b

/-- **Corollary 4** for `D_S(V)`: the mixing distance is the trace distance. -/
theorem mixingDistance_finiteEntropySet (a b : finiteEntropySet j X) :
    letI := ConvexSpace.ofModule (R := ℝ) (M := H →L[ℂ] H)
    letI := ConvexSpace.subtype _ h.isPartClosed_finiteEntropySet.convex
    mixingDistance a b = traceDistance a.1 b.1 :=
  h.isPartClosed_finiteEntropySet.mixingDistance_eq a b

end IsStateSpace

end QuantumEnsembles
