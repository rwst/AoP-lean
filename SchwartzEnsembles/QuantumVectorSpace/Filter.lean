/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Completion

/-!
# An ensemble after a filter

The note "Statistical quantities and observables" (`book-problems/QM3/QM3-op2.tex`) uses the
operator `C ρ C†`, for an ensemble `ρ` over a quantum vector space `V` and `C` in the algebra `𝒜` of
the defining observables. It is the ensemble `ρ` after a filter that changes `ψ` to `C ψ`:
for `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` it is `∑ᵢ pᵢ |C vᵢ⟩⟨C vᵢ|`, a positive trace class operator with the trace
`M_C(ρ)`.

The definition here does not refer to a decomposition: `S = C ρ C†` if `S ψ = C (ρ (C† ψ))` for
every `ψ` in the domain of the Hilbert space adjoint `C†` of `C : V → H`.

## Main definitions

* `IsFiltered j C ρ S`: `S` is the operator `C ρ C†`;
* `filtered j C ρ`: the operator `C ρ C†`, for `C : V → H`.

## Main results

* `IsFiltered.unique`, `IsStateSpace.isFiltered_filtered`: `C ρ C†` exists, and is unique;
* `IsStateSpace.hasSum_filtered`: `C ρ C† = ∑ᵢ pᵢ |C vᵢ⟩⟨C vᵢ|` for every decomposition;
* `IsStateSpace.isTraceClass_filtered`, `filtered_nonneg`, `posTrace_filtered`;
* `IsStateSpace.hasSum_trace_mul_filtered`: `tr (G C ρ C†) = ∑ᵢ pᵢ ⟨C vᵢ, G (C vᵢ)⟩`;
* `IsStateSpace.filtered_eq_conj`: if `‖A v‖ ≤ ‖C v‖` on `V`, then `A ρ A† = T (C ρ C†) T†` with a
  contraction `T`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory
open TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `S = C ρ C†` for an operator `C : V → H`: if `χ = C† ψ`, then `ρ χ` is in `V`, and `S ψ` is `C`
applied to it. -/
def IsFiltered (j C : V →ₗ[ℂ] H) (ρ S : H →L[ℂ] H) : Prop :=
  ∀ ψ χ, (∀ v, ⟪C v, ψ⟫_ℂ = ⟪j v, χ⟫_ℂ) → ∃ u, j u = ρ χ ∧ C u = S ψ

open Classical in
/-- **The ensemble `ρ` after the filter `C`**: the operator `C ρ C†`, if it is defined. -/
def filtered (j C : V →ₗ[ℂ] H) (ρ : H →L[ℂ] H) : H →L[ℂ] H :=
  if h : ∃ S, IsFiltered j C ρ S then h.choose else 0

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {ρ : H →L[ℂ] H} {p : κ → ℝ} {A : Module.End ℂ V}

/-- If `j v = j w`, then `j (A v) = j (A w)` for `A ∈ 𝒜`. -/
lemma IsStateSpace.apply_eq_apply (h : IsStateSpace j X) (hA : A ∈ algebra X) {v w : V}
    (hvw : j v = j w) : j (A v) = j (A w) := by
  obtain ⟨A', -, hadj⟩ := exists_adjoint h.inner_obs hA
  refine sub_eq_zero.1 (h.denseRange.eq_zero_of_inner_left ℂ fun u => ?_)
  rw [inner_sub_left, hadj, hadj, hvw, sub_self]

/-- `C ρ C†` is unique, for `C ∈ 𝒜`. -/
theorem IsFiltered.unique (h : IsStateSpace j X) (hA : A ∈ algebra X) {S S' : H →L[ℂ] H}
    (hS : IsFiltered j (j ∘ₗ A) ρ S) (hS' : IsFiltered j (j ∘ₗ A) ρ S') : S = S' := by
  obtain ⟨A', -, hadj⟩ := exists_adjoint h.inner_obs hA
  refine DFunLike.coe_injective (h.denseRange.equalizer S.continuous S'.continuous
    (funext fun w => ?_))
  obtain ⟨u, hu, h1⟩ := hS (j w) (j (A' w)) fun v => hadj v w
  obtain ⟨u', hu', h1'⟩ := hS' (j w) (j (A' w)) fun v => hadj v w
  rw [Function.comp_apply, Function.comp_apply, ← h1, ← h1']
  exact h.apply_eq_apply hA (hu.trans hu'.symm)

/-- An operator with a decomposition into states is positive. -/
lemma nonneg_of_hasSum_proj {T : H →L[ℂ] H} {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) {ψ : κ → H}
    (h : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (ψ i) x) (T x)) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h1 : HasSum (fun i => ((q i * ‖⟪ψ i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, T x⟫_ℂ := by
    refine ((h x).mapL (innerSL ℂ x)).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, Wigner.inner_proj_apply]
    push_cast
    rfl
  have h2 := Complex.hasSum_re h1
  have h3 := Complex.hasSum_im h1
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h2 h3
  have h4 : 0 ≤ (⟪x, T x⟫_ℂ).re := h2.nonneg fun i => by have := hq i; positivity
  have h5 : (⟪x, T x⟫_ℂ).im = 0 := h3.unique hasSum_zero
  rw [← inner_conj_symm (T x) x, Complex.conj_eq_iff_im.2 h5]
  exact ⟨Complex.ext rfl (by simp [h5]), h4⟩

namespace IsStateSpace

variable [CompleteSpace H]

/-- `∑ᵢ pᵢ ‖A vᵢ‖² < ∞`, and the sum is `M_A(ρ)`. -/
lemma hasSum_weight_mul_norm_sq (h : IsStateSpace j X) (hE : IsEnsemble j X ρ)
    (hA : A ∈ algebra X) (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) :
    HasSum (fun i => p i * ‖j (A (v i))‖ ^ 2) (meanSq j (j ∘ₗ A) ρ).toReal := by
  have h0 : ∀ i, 0 ≤ p i * ‖j (A (v i))‖ ^ 2 := fun i => by have := hp i; positivity
  have h1 : meanSq j (j ∘ₗ A) ρ = ∑' i, ENNReal.ofReal (p i * ‖j (A (v i))‖ ^ 2) := by
    rw [h.meanSq_eq_tsum_of_mem hA hp hdec fun _ _ => rfl]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_mul (hp i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum := (summable_iff_tsum_ofReal_ne_top h0).2 (h1 ▸ hE.2 A hA)
  rw [h1, ← ENNReal.ofReal_tsum_of_nonneg h0 hsum, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  exact hsum.hasSum

/-- **The operator `C ρ C†`** exists, and is `∑ᵢ pᵢ |C vᵢ⟩⟨C vᵢ|` if `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|`. -/
theorem exists_isFiltered (h : IsStateSpace j X) (hE : IsEnsemble j X ρ) (hA : A ∈ algebra X)
    (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) :
    ∃ S, IsTraceClass S ∧ IsFiltered j (j ∘ₗ A) ρ S ∧
      ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (A (v i))) x) (S x) := by
  have hs : Summable fun i => ‖(p i : ℂ) • j (A (v i))‖ * ‖j (A (v i))‖ := by
    refine (h.hasSum_weight_mul_norm_sq hE hA hp hdec).summable.congr fun i => ?_
    rw [norm_smul, Complex.norm_of_nonneg (hp i), mul_assoc, sq]
  obtain ⟨S, hS, hSx, -, -⟩ := exists_hasSum_rankOne hs
  have hsum : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (A (v i))) x) (S x) := fun x =>
    (hSx x).congr_fun fun i => by rw [Wigner.proj_apply, smul_comm]
  refine ⟨S, hS, fun ψ χ hχ => ?_, hsum⟩
  obtain ⟨u, hu⟩ := hE.exists_apply_eq h χ
  obtain ⟨A', -, hadj⟩ := exists_adjoint h.inner_obs hA
  refine ⟨u, hu, sub_eq_zero.1 (h.denseRange.eq_zero_of_inner_left ℂ fun w => ?_)⟩
  rw [inner_sub_left, sub_eq_zero, ← inner_conj_symm, ← inner_conj_symm (S ψ)]
  congr 1
  rw [LinearMap.comp_apply, ← inner_conj_symm, hadj, inner_conj_symm, hu]
  have h1 := (hdec χ).mapL (innerSL ℂ (j (A' w)))
  have h2 := (hsum ψ).mapL (innerSL ℂ (j w))
  refine h1.unique (h2.congr_fun fun i => ?_)
  simp only [innerSL_apply_apply, Wigner.proj_apply, inner_smul_right]
  rw [← hχ, LinearMap.comp_apply, ← inner_conj_symm (j w), hadj, inner_conj_symm]

section Filtered

variable (h : IsStateSpace j X) (hE : IsEnsemble j X ρ) (hA : A ∈ algebra X)

include h hE hA

theorem isFiltered_filtered : IsFiltered j (j ∘ₗ A) ρ (filtered j (j ∘ₗ A) ρ) := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  obtain ⟨S, -, hS, -⟩ := h.exists_isFiltered hE hA (fun i => (hp i).le) hdec
  have hex : ∃ S, IsFiltered j (j ∘ₗ A) ρ S := ⟨S, hS⟩
  rw [filtered, dite_eq_left hex]
  exact hex.choose_spec

/-- `C ρ C† = ∑ᵢ pᵢ |C vᵢ⟩⟨C vᵢ|` if `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` with `pᵢ ≥ 0` and `vᵢ ∈ V`. -/
theorem hasSum_filtered (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) (x : H) :
    HasSum (fun i => (p i : ℂ) • Wigner.proj (j (A (v i))) x) (filtered j (j ∘ₗ A) ρ x) := by
  obtain ⟨S, -, hS, h1⟩ := h.exists_isFiltered hE hA hp hdec
  rw [← hS.unique h hA (h.isFiltered_filtered hE hA)]
  exact h1 x

theorem isTraceClass_filtered : IsTraceClass (filtered j (j ∘ₗ A) ρ) := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  obtain ⟨S, hSt, hS, -⟩ := h.exists_isFiltered hE hA (fun i => (hp i).le) hdec
  rwa [← hS.unique h hA (h.isFiltered_filtered hE hA)]

lemma isTraceClass_mul_filtered (G : H →L[ℂ] H) : IsTraceClass (G * filtered j (j ∘ₗ A) ρ) :=
  isTraceClass_mul_coe G (ofOperator _ (h.isTraceClass_filtered hE hA))

theorem filtered_nonneg : 0 ≤ filtered j (j ∘ₗ A) ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  exact nonneg_of_hasSum_proj (fun i => (hp i).le)
    (h.hasSum_filtered hE hA (fun i => (hp i).le) hdec)

/-- `tr (C ρ C†) = M_C(ρ)`. -/
theorem posTrace_filtered : posTrace (filtered j (j ∘ₗ A) ρ) = meanSq j (j ∘ₗ A) ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  have hp0 := fun i => (hp i).le
  have h1 := posTrace_conj_eq_tsum hp0 (h.hasSum_filtered hE hA hp0 hdec) 1
  rw [one_mul, star_one, mul_one] at h1
  rw [h1, h.meanSq_eq_tsum_of_mem hA hp0 hdec fun _ _ => rfl]
  rfl

/-- `tr (G C ρ C†) = ∑ᵢ pᵢ ⟨C vᵢ, G (C vᵢ)⟩`. -/
theorem hasSum_trace_mul_filtered (G : H →L[ℂ] H) (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) :
    HasSum (fun i => (p i : ℂ) * ⟪j (A (v i)), G (j (A (v i)))⟫_ℂ)
      (trace (G * filtered j (j ∘ₗ A) ρ) (h.isTraceClass_mul_filtered hE hA G)) := by
  have hsq := (h.hasSum_weight_mul_norm_sq hE hA hp hdec).summable
  have hs : Summable fun i => ‖(p i : ℂ) • G (j (A (v i)))‖ * ‖j (A (v i))‖ := by
    refine (hsq.mul_left ‖G‖).of_nonneg_of_le (fun i => by positivity) fun i => ?_
    rw [norm_smul, Complex.norm_of_nonneg (hp i), sq]
    have := hp i
    calc p i * ‖G (j (A (v i)))‖ * ‖j (A (v i))‖
        ≤ p i * (‖G‖ * ‖j (A (v i))‖) * ‖j (A (v i))‖ := by gcongr; exact G.le_opNorm _
      _ = _ := by ring
  obtain ⟨T, hT, hTx, -, htr⟩ := exists_hasSum_rankOne hs
  have hTS : T = G * filtered j (j ∘ₗ A) ρ := by
    ext x
    refine (hTx x).unique (((h.hasSum_filtered hE hA hp hdec x).mapL G).congr_fun fun i => ?_)
    rw [Wigner.proj_apply, map_smul, map_smul, smul_comm]
  rw [trace_transport hTS hT] at htr
  exact htr.congr_fun fun i => by rw [inner_smul_right]

omit hA in
/-- `A ρ A† = T (C ρ C†) T†` if `A v = T (C v)` on `V`. So if finitely many of the distances
`‖A ρ A† - A σ A†‖₁` matter, one of them suffices. -/
theorem filtered_eq_conj {C : Module.End ℂ V} (hA : A ∈ algebra X) (hC : C ∈ algebra X)
    {T : H →L[ℂ] H} (hT : ∀ v, T (j (C v)) = j (A v)) :
    filtered j (j ∘ₗ A) ρ = T * filtered j (j ∘ₗ C) ρ * star T := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  have hp0 := fun i => (hp i).le
  ext x
  refine (h.hasSum_filtered hE hA hp0 hdec x).unique
    (((h.hasSum_filtered hE hC hp0 hdec (star T x)).mapL T).congr_fun fun i => ?_)
  rw [Wigner.proj_apply, Wigner.proj_apply, map_smul, map_smul, hT,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hT]

/-- `⟨v, C ρ C† w⟩ = ⟨C† v, ρ C† w⟩` for `v, w ∈ V`. -/
theorem inner_filtered_apply {A' : Module.End ℂ V}
    (hadj : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A' w)⟫_ℂ) (v w : V) :
    ⟪j v, filtered j (j ∘ₗ A) ρ (j w)⟫_ℂ = ⟪j (A' v), ρ (j (A' w))⟫_ℂ := by
  obtain ⟨u, hu, h1⟩ := h.isFiltered_filtered hE hA (j w) (j (A' w)) fun v => hadj v w
  rw [← h1, ← hu, LinearMap.comp_apply, ← inner_conj_symm, hadj, inner_conj_symm]

end Filtered

end IsStateSpace

end QuantumEnsembles
