/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.ProbabilisticTheory.HilbertSpace.TraceClass.Diagonal
public import SchwartzEnsembles.QuantumVectorSpace.Ensemble

/-!
# The positive and negative parts of a difference of ensembles

Lemma 3 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `ρ, σ` be ensembles over a quantum vector space `V`,
`r, s ≥ 0` and `T = r ρ - s σ`, with the positive and negative parts `T = T₊ - T₋`.

**Lemma 3.** `T₊` and `T₋` are multiples of ensembles over `V`, and `M_A(T₊) ≤ ‖A† A T‖₁` for every
`A ∈ 𝒜`.

**The proof.** `T₊ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with orthonormal `φᵢ` and `qᵢ > 0`. Since `T₋ T₊ = 0`, the `φᵢ`
are eigenvectors of `T` with the eigenvalues `qᵢ`, and since `T` maps `H` into `V`, so are the `φᵢ`:
`φᵢ = j vᵢ`. Let `K` be the trace-class extension of `A† A T`. Then
`qᵢ ‖A vᵢ‖² = ⟨φᵢ, K φᵢ⟩`, and these diagonal elements sum to at most `‖K‖₁`. `T₋` is the positive
part of `s σ - r ρ`.

The entropy statement of the lemma, for `T = ρ - σ`, is
`QuantumMechanics.vonNeumannEntropy_inv_smul_posPart_ne_top`.

## Main results

* `exists_posPart_decomposition`: `T₊ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with eigenvectors `φᵢ` of `T`;
* `IsStateSpace.exists_isProduct_sub`: `A T` extends to a trace-class operator;
* `IsStateSpace.meanSq_posPart_le`: **Lemma 3**, `M_A(T₊) ≤ ‖A† A T‖₁`;
* `IsStateSpace.isEnsemble_inv_smul_posPart`: **Lemma 3**, `T₊ / tr T₊` is an ensemble over `V`;
* `IsStateSpace.meanSq_posPart_le_of_isProduct`,
  `IsStateSpace.isEnsemble_inv_smul_posPart_of_isProduct`: the same for every self-adjoint
  trace-class `T` such that `A T` extends to a trace-class operator for every `A ∈ 𝒜`.
-/

open QuantumMechanics QuantumVectorSpaces ProbabilisticTheory TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {ρ σ : H →L[ℂ] H}

/-- **The positive part of a self-adjoint trace-class operator** `T`: `T₊ = ∑ᵢ qᵢ |φᵢ⟩⟨φᵢ|` with
orthonormal eigenvectors `φᵢ` of `T` and eigenvalues `qᵢ > 0`. -/
theorem exists_posPart_decomposition {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hTc : IsTraceClass T) :
    ∃ (κ : Type u) (_ : Countable κ) (q : κ → ℝ) (φ : κ → H), Orthonormal ℂ φ ∧
      (∀ i, 0 < q i) ∧ (∀ i, T (φ i) = (q i : ℂ) • φ i) ∧
        ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (T⁺ x) := by
  have hP : 0 ≤ T⁺ := CFC.posPart_nonneg T
  have hPc : IsTraceClass T⁺ := isTraceClass_posPart_of_isSelfAdjoint hT hTc
  set t := (posTrace T⁺).toReal with ht_def
  have htr : posTrace T⁺ = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal (posTrace_ne_top hP hPc)).symm
  rcases (ENNReal.toReal_nonneg (a := posTrace T⁺)).eq_or_lt with h0 | ht
  · -- `T₊ = 0`
    have hz : T⁺ = 0 := (ContinuousLinearMap.posTrace_eq_zero_iff hP).1 (by
      rw [htr, show t = 0 from ht_def.trans h0.symm, ENNReal.ofReal_zero])
    refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim,
      ⟨fun i => i.elim, fun i => i.elim⟩, fun i => i.elim, fun i => i.elim, fun x => ?_⟩
    rw [hz, zero_apply]
    exact hasSum_empty
  have hτ := isDensityOperator_inv_smul hP ht htr
  obtain ⟨κ, hκ, p, φ, hφ, hp, hev, hdec⟩ := hτ.exists_spectral_decomposition
  have hT' : T⁺ = ((t : ℝ) : ℂ) • (((t⁻¹ : ℝ) : ℂ) • T⁺) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
  have hq : ∀ i, 0 < t * p i := fun i => mul_pos ht (hp i)
  have hpos : ∀ i, T⁺ (φ i) = ((t * p i : ℝ) : ℂ) • φ i := fun i => by
    conv_lhs => rw [hT']
    rw [smul_apply, hev i, smul_smul, Complex.ofReal_mul]
  refine ⟨κ, hκ, fun i => t * p i, φ, hφ, hq, fun i => ?_, fun x => ?_⟩
  · have hneg : T⁻ (φ i) = 0 := by
      have h1 : T⁻ (T⁺ (φ i)) = 0 := by
        rw [← mul_apply_eq_comp, CFC.negPart_mul_posPart,
          zero_apply]
      rw [hpos i, map_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (hq i).ne')
    rw [← CFC.posPart_sub_negPart T hT, sub_apply, hpos i, hneg, sub_zero]
  · have := (hdec x).const_smul ((t : ℝ) : ℂ)
    rw [← smul_apply, ← hT'] at this
    refine this.congr_fun fun i => ?_
    simp only [smul_smul, Complex.ofReal_mul]

namespace IsStateSpace

section Product

variable (h : IsStateSpace j X) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hTc : IsTraceClass T)
include h hT hTc

/-- The bound of Lemma 3 for a self-adjoint trace-class operator `T`: `M_A(T₊) ≤ ‖A† A T‖₁`, where
`K` is the trace-class extension of `A† A T`. -/
theorem meanSq_posPart_le_of_isProduct {A A' : Module.End ℂ V} (hA : A ∈ algebra X)
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) {K : H →L[ℂ] H} (hK : IsTraceClass K)
    (hP : IsProduct j (j ∘ₗ (A' * A)) T K) : meanSq j (j ∘ₗ A) T⁺ ≤ traceENorm K := by
  obtain ⟨κ, _, q, φ, hφ, hq, hev, hdec⟩ := exists_posPart_decomposition hT hTc
  choose w hw hw' using fun i => hP (φ i)
  set v : κ → V := fun i => ((q i : ℂ))⁻¹ • w i
  have hqc : ∀ i, (q i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hq i).ne'
  have hwv : ∀ i, w i = (q i : ℂ) • v i := fun i => by
    simp only [v, smul_smul, mul_inv_cancel₀ (hqc i), one_smul]
  have hjv : ∀ i, j (v i) = φ i := fun i => by
    simp only [v, map_smul, hw i, hev i, smul_smul, inv_mul_cancel₀ (hqc i), one_smul]
  rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hq i).le) hdec (v := v) fun i _ => hjv i,
    traceENorm_eq_ofReal hK]
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (tsum_ofReal_re_inner_le hK hφ)
  have hKφ : K (φ i) = (q i : ℂ) • j (A' (A (v i))) := by
    rw [← hw' i, hwv i, LinearMap.comp_apply, map_smul, map_smul, mul_apply_eq_comp]
  rw [hKφ, ← hjv i, inner_smul_right, ← hadj, inner_self_eq_norm_sq_to_K]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hq i).le]
  congr 1
  simp [← Complex.ofReal_pow]

/-- If `A T` extends to a trace-class operator for every `A ∈ 𝒜`, then the normalized positive part
`T₊ / tr T₊` is an ensemble over `V`. -/
theorem isEnsemble_inv_smul_posPart_of_isProduct
    (hK : ∀ A ∈ algebra X, ∃ K, IsTraceClass K ∧ IsProduct j (j ∘ₗ A) T K) {t : ℝ} (ht : 0 < t)
    (htr : posTrace T⁺ = ENNReal.ofReal t) : IsEnsemble j X (((t⁻¹ : ℝ) : ℂ) • T⁺) := by
  refine ⟨isDensityOperator_inv_smul (CFC.posPart_nonneg _) ht htr, fun A hA => ?_⟩
  obtain ⟨κ, _, q, φ, hφ, hq, hev, hdec⟩ := exists_posPart_decomposition hT hTc
  have hjv : ∀ i, ∃ v, j v = φ i := fun i => by
    obtain ⟨K, -, hK⟩ := hK 1 (one_mem _)
    obtain ⟨w, hw, -⟩ := hK (φ i)
    have hqc : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hq i).ne'
    refine ⟨((q i : ℂ))⁻¹ • w, ?_⟩
    rw [map_smul, hw, hev i, smul_smul, inv_mul_cancel₀ hqc, one_smul]
  choose v hv using hjv
  have hdec' : ∀ x, HasSum (fun i => ((t⁻¹ * q i : ℝ) : ℂ) • Wigner.proj (φ i) x)
      ((((t⁻¹ : ℝ) : ℂ) • T⁺) x) := fun x => by
    rw [smul_apply]
    refine ((hdec x).const_smul (((t⁻¹ : ℝ) : ℂ))).congr_fun fun i => ?_
    simp only [smul_smul, Complex.ofReal_mul]
  have hpos : ∀ i, 0 ≤ t⁻¹ * q i := fun i => mul_nonneg (inv_nonneg.2 ht.le) (hq i).le
  obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
  obtain ⟨K, hK, hP⟩ := hK _ (mul_mem hA' hA)
  have hle := h.meanSq_posPart_le_of_isProduct hT hTc hA hadj hK hP
  rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hq i).le) hdec (v := v) fun i _ => hv i] at hle
  rw [h.meanSq_eq_tsum_of_mem hA hpos hdec' (v := v) fun i _ => hv i]
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 ht.le), mul_assoc]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (traceENorm_ne_top_iff.2 hK) hle)

end Product

variable (h : IsStateSpace j X) (hρ : IsEnsemble j X ρ) (hσ : IsEnsemble j X σ) (r s : ℝ)
include h hρ hσ

/-- `T = r ρ - s σ` maps `H` into `V`. -/
lemma exists_apply_eq_sub (ψ : H) : ∃ w, j w = ((r : ℂ) • ρ - (s : ℂ) • σ) ψ := by
  obtain ⟨a, ha⟩ := hρ.exists_apply_eq h ψ
  obtain ⟨b, hb⟩ := hσ.exists_apply_eq h ψ
  exact ⟨(r : ℂ) • a - (s : ℂ) • b, by simp [ha, hb]⟩

/-- `B T` extends to a trace-class operator, for `T = r ρ - s σ` and `B` bounded by an element of
the algebra. -/
lemma exists_isProduct_sub {B : V →ₗ[ℂ] H} {A : Module.End ℂ V} (hA : A ∈ algebra X)
    (hB : ∀ v, ‖B v‖ ≤ ‖j (A v)‖) :
    ∃ K, IsTraceClass K ∧ IsProduct j B ((r : ℂ) • ρ - (s : ℂ) • σ) K := by
  obtain ⟨K₁, hK₁, h₁, -⟩ := hρ.exists_isProduct h hA hB
  obtain ⟨K₂, hK₂, h₂, -⟩ := hσ.exists_isProduct h hA hB
  refine ⟨(r : ℂ) • K₁ - (s : ℂ) • K₂,
    isTraceClass_sub (isTraceClass_smul _ hK₁) (isTraceClass_smul _ hK₂), fun ψ => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h₁ ψ
  obtain ⟨b, hb, hb'⟩ := h₂ ψ
  exact ⟨(r : ℂ) • a - (s : ℂ) • b, by simp [ha, hb], by simp [ha', hb']⟩

omit h in
lemma isSelfAdjoint_sub_smul : IsSelfAdjoint ((r : ℂ) • ρ - (s : ℂ) • σ) :=
  ((show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r).smul
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1.nonneg).isSelfAdjoint).sub
    ((show IsSelfAdjoint (s : ℂ) from Complex.conj_ofReal s).smul
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ.1.nonneg).isSelfAdjoint)

omit h in
lemma isTraceClass_sub_smul : IsTraceClass ((r : ℂ) • ρ - (s : ℂ) • σ) :=
  isTraceClass_sub (isTraceClass_smul _ hρ.1.isTraceClass) (isTraceClass_smul _ hσ.1.isTraceClass)

/-- **Lemma 3**, the bound: `M_A(T₊) ≤ ‖A† A T‖₁` for `T = r ρ - s σ`, where `K` is the trace-class
extension of `A† A T`. -/
theorem meanSq_posPart_le {A A' : Module.End ℂ V} (hA : A ∈ algebra X)
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) {K : H →L[ℂ] H} (hK : IsTraceClass K)
    (hP : IsProduct j (j ∘ₗ (A' * A)) ((r : ℂ) • ρ - (s : ℂ) • σ) K) :
    meanSq j (j ∘ₗ A) ((r : ℂ) • ρ - (s : ℂ) • σ)⁺ ≤ traceENorm K :=
  h.meanSq_posPart_le_of_isProduct (isSelfAdjoint_sub_smul hρ hσ r s)
    (isTraceClass_sub_smul hρ hσ r s) hA hadj hK hP

/-- **Lemma 3**: the normalized positive part `T₊ / tr T₊` of `T = r ρ - s σ` is an ensemble
over `V`. The negative part is the positive part of `s σ - r ρ`. -/
theorem isEnsemble_inv_smul_posPart {t : ℝ} (ht : 0 < t)
    (htr : posTrace ((r : ℂ) • ρ - (s : ℂ) • σ)⁺ = ENNReal.ofReal t) :
    IsEnsemble j X (((t⁻¹ : ℝ) : ℂ) • ((r : ℂ) • ρ - (s : ℂ) • σ)⁺) :=
  h.isEnsemble_inv_smul_posPart_of_isProduct (isSelfAdjoint_sub_smul hρ hσ r s)
    (isTraceClass_sub_smul hρ hσ r s)
    (fun _ hA => exists_isProduct_sub h hρ hσ r s hA fun _ => le_rfl) ht htr

end IsStateSpace

end QuantumEnsembles
