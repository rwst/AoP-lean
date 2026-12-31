/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralForm
public import QuantumEnsembles.DensityAtPoint
public import QuantumEnsembles.Moments

/-!
# Hamiltonians given by a form

Let `V` be a quantum vector space in `H`, `A₀` an operator on `V` and `e` a linear functional on
`V` with `|e(v)|² ≤ c ‖v‖ ‖A₀ v‖`. The form `‖A₀ ψ‖² + |e(ψ)|²` belongs to a self-adjoint operator
`H_e ≥ 0`: with `D v = (A₀ v, e(v)) ∈ H ⊕ ℂ`, the closure `D̄` exists and `H_e = D̄† D̄` (von
Neumann). This is the Hamiltonian of a point interaction in Example 11 of the note "Statistical
quantities and observables" (`book-problems/QM3/QM3-op2.tex`), with `A₀ = P / √(2m)` and
`e(ψ) = √g ψ(x₀)`.

The vectors of `V` are in the domain of `D̄`, so the mean of `H_e` in the state `ψ ∈ V` is the form:
`∫ λ dμ_ψ = ‖A₀ ψ‖² + |e(ψ)|²` (`WOTSpectralMeasure.integral_diagonalMeasure_eq_norm_sq`), and on
an ensemble `E[H_e | ρ] = M_{A₀}(ρ) + F(ρ)` with the density `F(ρ) = ∑ᵢ pᵢ |e(ψᵢ)|²` of
Proposition 10. But if `ψ ∈ V` is in the domain of `H_e` and `e(ψ) ≠ 0`, then `e = ⟨w, ·⟩` with
`w ∈ H`: `conj (e φ) e(ψ) = ⟨φ, H_e ψ - A₀†A₀ ψ⟩`. So if `e` is not of this form, the mean square of
`H_e` is infinite on every ensemble with `F(ρ) ≠ 0`.

## Main definitions

* `formMap j A₀ e`: `D v = (A₀ v, e(v))`;
* `formOp j A₀ e`: its closure `D̄`, an operator from `H` to `H ⊕ ℂ`;
* `formHamiltonian j A₀ e`: `H_e = D̄† D̄`.

## Main results

* `isSelfAdjoint_formHamiltonian`: `H_e` is self-adjoint;
* `integral_diagonalMeasure_formHamiltonian`: `∫ λ dμ_ψ = ‖A₀ ψ‖² + |e(ψ)|²` for `ψ ∈ V`;
* `exists_inner_eq_of_mem_domain_formHamiltonian`: `ψ ∈ D(H_e)` and `e(ψ) ≠ 0` give `e = ⟨w, ·⟩`;
* `IsStateSpace.integral_formRV`: `E[H_e | ρ] = M_{A₀}(ρ) + F(ρ)`, for the random variable
  `IsStateSpace.formRV` of `H_e`;
* `IsStateSpace.lintegral_sq_formRV`: the mean square is infinite if `F(ρ) ≠ 0` and `e` is not
  `⟨w, ·⟩`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces PhyslibAlpha.ProbabilisticTheory
  MeasureTheory
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics (cayleyRealSpectralMeasure
  cayleyRealSpectralMeasure_eq_maximal)
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

section Form

variable (j) (A₀ : Module.End ℂ V) (e : V →ₗ[ℂ] ℂ)

/-- `D v = (A₀ v, e(v)) ∈ H ⊕ ℂ`. -/
def formMap : V →ₗ[ℂ] WithLp 2 (H × ℂ) :=
  (WithLp.linearEquiv 2 ℂ (H × ℂ)).symm.toLinearMap ∘ₗ ((j ∘ₗ A₀).prod e)

omit [CompleteSpace H] in
@[simp] lemma formMap_apply (v : V) : formMap j A₀ e v = WithLp.toLp 2 (j (A₀ v), e v) := rfl

/-- The closure `D̄` of `D`, an operator from `H` to `H ⊕ ℂ`. -/
def formOp : H →ₗ.[ℂ] WithLp 2 (H × ℂ) :=
  (LinearMap.range (j.prod (formMap j A₀ e))).topologicalClosure.toLinearPMap

/-- The Hamiltonian `H_e = D̄† D̄` of the form `‖A₀ ψ‖² + |e(ψ)|²`. -/
def formHamiltonian : H →ₗ.[ℂ] H := (formOp j A₀ e).adjointComp

variable {j A₀ e} {A₀' : Module.End ℂ V}
  (hj : DenseRange j) (hA : ∀ v w, ⟪j (A₀ v), j w⟫_ℂ = ⟪j v, j (A₀' w)⟫_ℂ)
  (he : ∃ c : ℝ, ∀ v, ‖e v‖ ^ 2 ≤ c * (‖j v‖ * ‖j (A₀ v)‖))
include hj hA he

omit [CompleteSpace H] in
/-- `D` is closable: its closed graph is the graph of `D̄`. -/
lemma graph_formOp :
    (formOp j A₀ e).graph = (LinearMap.range (j.prod (formMap j A₀ e))).topologicalClosure := by
  refine Submodule.toLinearPMap_graph_eq _ fun p hp hp0 => ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hp
  obtain ⟨x, hx, hlim⟩ := hp
  choose v hv using hx
  have h1 : Tendsto (fun n => j (v n)) atTop (𝓝 0) := by
    have := (continuous_fst.tendsto p).comp hlim
    rw [hp0] at this
    exact this.congr fun n => by simp [← hv n]
  have h2 : Tendsto (fun n => formMap j A₀ e (v n)) atTop (𝓝 p.2) :=
    ((continuous_snd.tendsto p).comp hlim).congr fun n => by simp [← hv n]
  have h3 : Tendsto (fun n => j (A₀ (v n))) atTop (𝓝 (WithLp.ofLp p.2).1) :=
    ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H ℂ)).tendsto _).comp h2
  have h4 : Tendsto (fun n => e (v n)) atTop (𝓝 (WithLp.ofLp p.2).2) :=
    ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H ℂ)).tendsto _).comp h2
  have hu : (WithLp.ofLp p.2).1 = 0 := hj.eq_zero_of_inner_left ℂ fun w => by
    have h5 := h3.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j w))
    have h6 := h1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j (A₀' w)))
    rw [inner_zero_left] at h6
    exact tendsto_nhds_unique h5 (h6.congr fun n => (hA _ _).symm)
  have hz : (WithLp.ofLp p.2).2 = 0 := by
    obtain ⟨c, hc⟩ := he
    have h7 : Tendsto (fun n => c * (‖j (v n)‖ * ‖j (A₀ (v n))‖)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := c) |>.mul (h1.norm.mul h3.norm)
    have h8 : Tendsto (fun n => ‖e (v n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => hc _) h7
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (tendsto_nhds_unique (h4.norm.pow 2) h8))
  exact (WithLp.ofLp_eq_zero 2).1 (Prod.ext hu hz)

omit [CompleteSpace H] in
lemma isClosed_formOp : (formOp j A₀ e).IsClosed := by
  rw [LinearPMap.IsClosed, graph_formOp hj hA he]
  exact Submodule.isClosed_topologicalClosure _

omit [CompleteSpace H] in
/-- `D̄` extends `D`. -/
lemma exists_mem_formOp (v : V) :
    ∃ h : j v ∈ (formOp j A₀ e).domain, formOp j A₀ e ⟨j v, h⟩ = formMap j A₀ e v := by
  have : (j v, formMap j A₀ e v) ∈ (formOp j A₀ e).graph := by
    rw [graph_formOp hj hA he]
    exact Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  obtain ⟨⟨y, hy⟩, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 this
  obtain rfl : y = j v := h1
  exact ⟨hy, h2⟩

omit [CompleteSpace H] in
lemma mem_domain_formOp (v : V) : j v ∈ (formOp j A₀ e).domain :=
  (exists_mem_formOp hj hA he v).1

omit [CompleteSpace H] in
lemma formOp_apply (v : V) (h : j v ∈ (formOp j A₀ e).domain) :
    formOp j A₀ e ⟨j v, h⟩ = formMap j A₀ e v :=
  (exists_mem_formOp hj hA he v).2

omit [CompleteSpace H] in
lemma dense_domain_formOp : Dense ((formOp j A₀ e).domain : Set H) :=
  hj.mono (Set.range_subset_iff.2 fun v => mem_domain_formOp hj hA he v)

/-- **`H_e` is self-adjoint** (von Neumann). -/
theorem isSelfAdjoint_formHamiltonian : IsSelfAdjoint (formHamiltonian j A₀ e) :=
  LinearPMap.isSelfAdjoint_adjointComp _ (isClosed_formOp hj hA he) (dense_domain_formOp hj hA he)

/-- **The mean of `H_e` in a state of `V`** is the form: `∫ λ dμ_ψ = ‖A₀ ψ‖² + |e(ψ)|²`. -/
theorem integral_diagonalMeasure_formHamiltonian (v : V) :
    let μS := cayleyRealSpectralMeasure _ (isSelfAdjoint_formHamiltonian hj hA he)
    Integrable (fun r : ℝ => r) (μS.diagonalMeasure (j v)) ∧
      ∫ r, r ∂μS.diagonalMeasure (j v) = ‖j (A₀ v)‖ ^ 2 + ‖e v‖ ^ 2 := by
  intro μS
  have h := integral_diagonalMeasure_eq_norm_sq μS (cayleyRealSpectralMeasure_eq_maximal _ _)
    (dense_domain_formOp hj hA he) (isClosed_formOp hj hA he).isClosable
    ⟨j v, mem_domain_formOp hj hA he v⟩
  rwa [formOp_apply hj hA he, WithLp.prod_norm_sq_eq_of_L2] at h

/-- **A state of `V` in the domain of `H_e`.** If `ψ ∈ V` is in the domain of `H_e` and
`e(ψ) ≠ 0`, then `e = ⟨w, ·⟩` with `w ∈ H`. -/
theorem exists_inner_eq_of_mem_domain_formHamiltonian {v : V}
    (hv : j v ∈ (formHamiltonian j A₀ e).domain) (hev : e v ≠ 0) :
    ∃ w : H, ∀ φ, e φ = ⟪w, j φ⟫_ℂ := by
  obtain ⟨hx, hTx⟩ := LinearPMap.mem_adjointComp_domain.1 hv
  set T := formOp j A₀ e
  let y : H := T.adjoint ⟨_, hTx⟩
  refine exists_eq_inner_of_densityForm (y := y - j (A₀' (A₀ v))) hev fun φ => ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint (dense_domain_formOp hj hA he) ⟨_, hTx⟩
    ⟨j φ, mem_domain_formOp hj hA he φ⟩
  rw [formOp_apply hj hA he φ] at h1
  change ⟪y, j φ⟫_ℂ = ⟪T ⟨j v, hx⟩, formMap j A₀ e φ⟫_ℂ at h1
  rw [formOp_apply hj hA he v, formMap_apply, formMap_apply, WithLp.prod_inner_apply] at h1
  rw [densityForm_apply, inner_sub_right, ← inner_conj_symm (j φ) y, h1, map_add,
    inner_conj_symm, inner_conj_symm, hA φ (A₀ v), RCLike.inner_apply]
  ring

end Form

section Ensemble

variable {A₀ A₀' : Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (h : IsStateSpace j X) (hA : ∀ v w, ⟪j (A₀ v), j w⟫_ℂ = ⟪j v, j (A₀' w)⟫_ℂ)
  (he : ∃ c : ℝ, ∀ v, ‖e v‖ ^ 2 ≤ c * (‖j v‖ * ‖j (A₀ v)‖))
  {F : Ensembles j X → ℝ}
  (hF : ∀ (ρ : Ensembles j X) {κ : Type u} (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) →
    (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) →
      HasSum (fun i => p i * ‖e (v i)‖ ^ 2) (F ρ))
include hA he

/-- The distribution of the values of `H_e` on the ensembles over `V`. -/
abbrev IsStateSpace.formRV : Ensembles j X → Measure ℝ :=
  spectralRV h (formHamiltonian j A₀ e) (isSelfAdjoint_formHamiltonian h.denseRange hA he)

omit hA he in
include hF in
lemma IsStateSpace.densityFn_nonneg (h' : IsStateSpace j X) (ρ : Ensembles j X) : 0 ≤ F ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h'.exists_decomposition ρ.2
  exact (hF ρ p v (fun i => (hp i).le) hdec).nonneg fun i => mul_nonneg (hp i).le (sq_nonneg _)

include hF in
/-- `∫ λ dμ_ρ = M_{A₀}(ρ) + F(ρ)` in `[0, ∞]`. -/
theorem IsStateSpace.lintegral_formRV (hA₀ : A₀ ∈ algebra X) (ρ : Ensembles j X) :
    ∫⁻ x, ENNReal.ofReal x ∂h.formRV hA he ρ =
      meanSq j (j ∘ₗ A₀) ρ.1 + ENNReal.ofReal (F ρ) := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  have hsa := isSelfAdjoint_formHamiltonian h.denseRange hA he
  have hterm : ∀ i, ∫⁻ x, ENNReal.ofReal x ∂(cayleyRealSpectralMeasure _ hsa).diagonalMeasure
      (j (v i)) =
      ‖j (A₀ (v i))‖ₑ ^ 2 + ENNReal.ofReal (‖e (v i)‖ ^ 2) := fun i => by
    refine (lintegral_diagonalMeasure_eq_norm_sq _ (T := formOp j A₀ e)
      (cayleyRealSpectralMeasure_eq_maximal _ hsa) (dense_domain_formOp h.denseRange hA he)
      (isClosed_formOp h.denseRange hA he).isClosable
      ⟨j (v i), mem_domain_formOp h.denseRange hA he (v i)⟩).trans ?_
    rw [formOp_apply h.denseRange hA he, WithLp.prod_norm_sq_eq_of_L2,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [IsStateSpace.formRV, spectralRV_eq_sum h _ hsa ρ hp0 hdec, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, hterm, smul_eq_mul, mul_add]
  rw [tsum_add, h.meanSq_eq_tsum_of_mem hA₀ hp0 hdec (v := v) fun _ _ => rfl]
  congr 1
  have hs := hF ρ p v hp0 hdec
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hp0 i) (sq_nonneg _))
    hs.summable]
  exact tsum_congr fun i => (ENNReal.ofReal_mul (hp0 i)).symm

/-- `H_e ≥ 0`: the values are almost surely nonnegative. -/
lemma IsStateSpace.ae_nonneg_formRV (ρ : Ensembles j X) : ∀ᵐ x ∂h.formRV hA he ρ, 0 ≤ x := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hsa := isSelfAdjoint_formHamiltonian h.denseRange hA he
  refine (measure_eq_zero_iff_ae_notMem (s := Set.Iio 0)).1 ?_ |>.mono fun x hx => not_lt.1 hx
  rw [IsStateSpace.formRV, spectralRV_eq_sum h _ hsa ρ (fun i => (hp i).le) hdec,
    Measure.sum_apply _ measurableSet_Iio]
  refine tsum_eq_zero_iff.2 fun i => ?_
  rw [smul_apply, diagonalMeasure_Iio_eq_zero _ (T := formOp j A₀ e)
    (cayleyRealSpectralMeasure_eq_maximal _ hsa) (dense_domain_formOp h.denseRange hA he),
    smul_zero]

include hF in
/-- **The mean of `H_e`**: `E[H_e | ρ] = M_{A₀}(ρ) + F(ρ)`. -/
theorem IsStateSpace.integral_formRV (hA₀ : A₀ ∈ algebra X) (ρ : Ensembles j X) :
    Integrable (fun x => x) (h.formRV hA he ρ) ∧
      ∫ x, x ∂h.formRV hA he ρ = (meanSq j (j ∘ₗ A₀) ρ.1).toReal + F ρ := by
  have h0 := h.ae_nonneg_formRV hA he ρ
  have h1 := h.lintegral_formRV hA he hF hA₀ ρ
  have hfin : meanSq j (j ∘ₗ A₀) ρ.1 ≠ ⊤ := ρ.2.2 A₀ hA₀
  refine ⟨⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 ?_⟩, ?_⟩
  · rw [h1]; exact ENNReal.add_lt_top.2 ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩
  · rw [integral_eq_lintegral_of_nonneg_ae h0 measurable_id.aestronglyMeasurable, h1,
      ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (IsStateSpace.densityFn_nonneg hF h ρ)]

include hF in
/-- **The spread of `H_e`.** If `e` is not `⟨w, ·⟩`, the mean square of `H_e` is infinite on every
ensemble with `F(ρ) ≠ 0`: a state `ψ` of the decomposition with `e(ψ) ≠ 0` is not in the domain. -/
theorem IsStateSpace.lintegral_sq_formRV (hne : ¬ ∃ w : H, ∀ φ, e φ = ⟪w, j φ⟫_ℂ)
    {ρ : Ensembles j X} (hρ : F ρ ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂h.formRV hA he ρ = ⊤ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hsa := isSelfAdjoint_formHamiltonian h.denseRange hA he
  obtain ⟨i, hi⟩ : ∃ i, e (v i) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hρ ((hF ρ p v (fun i => (hp i).le) hdec).unique ?_)
    simp [hall]
  set μS := cayleyRealSpectralMeasure _ hsa
  have hnot : j (v i) ∉ (maximalSpectralIntegral μS).domain := by
    rw [cayleyRealSpectralMeasure_eq_maximal]
    exact fun hmem => hne (exists_inner_eq_of_mem_domain_formHamiltonian h.denseRange hA he hmem hi)
  rw [mem_domain_iff_lintegral_ne_top, not_not] at hnot
  rw [IsStateSpace.formRV, spectralRV_eq_sum h _ hsa ρ (fun i => (hp i).le) hdec,
    lintegral_sum_measure]
  refine eq_top_iff.2 (le_trans ?_ (le_tsum _ i))
  rw [lintegral_smul_measure, hnot, smul_eq_mul, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hp i)).ne']

end Ensemble

end QuantumEnsembles
