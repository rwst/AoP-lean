/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.NoncommutativeScheffe
public import ForPhyslib.QuantumMechanics.TraceDistance
public import SchwartzEnsembles.QuantumVectorSpace.Filter

/-!
# The topology of the ensembles over a quantum vector space

Lemma 1 of the note "Statistical quantities and observables" (`book-problems/QM3/QM3-op2.tex`).

Let `V` be a quantum vector space, `D(V)` the ensembles over `V`, and `𝒜` the algebra of the
defining observables. The topology `τ_V` on `D(V)` is the coarsest one for which the trace distance
and all the means `M_A`, `A ∈ 𝒜`, are continuous.

**Lemma 1.** `τ_V` is the topology of the distances `‖C ρ C† - C σ C†‖₁` with `C ∈ 𝒜`. A sequence
`ρⱼ` converges to `ρ` in `τ_V` if and only if it converges in trace norm and `M_A(ρⱼ)` is bounded
for every `A ∈ 𝒜`.

**The proof.** The note cuts off at `C† C ≤ L` and uses the means of `(C† C)† C† C`. Here, let
`ρⱼ → ρ` in trace norm with `M_C(ρⱼ) → M_C(ρ)`. Then `C ρⱼ C†` converges weakly to `C ρ C†`, and the
traces converge. By the non-commutative Scheffé lemma it converges in trace norm.

## Main definitions

* `Ensembles j X`: the ensembles `D(V)` as a type, with the topology `τ_V`.

## Main results

* `Ensembles.tendsto_iff`: convergence in `τ_V`; `Ensembles.tendsto_traceTopology_iff`: the same for
  the topology of the trace distance;
* `IsStateSpace.tendsto_traceENorm_filtered`: `C ρⱼ C† → C ρ C†` in trace norm;
* `IsStateSpace.topology_eq`: **Lemma 1**, the distances `‖C ρ C† - C σ C†‖₁`;
* `IsStateSpace.tendsto_iff_bounded`: **Lemma 1**, sequences.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory
open TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι β : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The ensembles `D(V)` over `V`**, as a type. It is not a subtype of the bounded operators,
because that has another topology. -/
@[ext]
structure Ensembles (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) where
  /-- The density operator of the ensemble. -/
  op : H →L[ℂ] H
  isEnsemble : IsEnsemble j X op

variable {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- The topology of the trace distance on the ensembles over `V`: the coarsest topology for which
`ρ ↦ ½ ‖ρ - σ‖₁` is continuous for every ensemble `σ`. -/
@[instance_reducible]
def traceTopology (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : TopologicalSpace (Ensembles j X) :=
  ⨅ σ : Ensembles j X,
    TopologicalSpace.induced (fun ρ : Ensembles j X => traceDistance ρ.1 σ.1) inferInstance

/-- **The topology `τ_V`**: the coarsest topology for which `ρ ↦ ½ ‖ρ - σ‖₁` is continuous for every
ensemble `σ`, and `M_A` for every `A ∈ 𝒜`. -/
@[instance_reducible]
def stateTopology (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : TopologicalSpace (Ensembles j X) :=
  traceTopology j X ⊓
    ⨅ A : algebra X,
      TopologicalSpace.induced (fun ρ : Ensembles j X => meanSq j (j ∘ₗ A.1) ρ.1) inferInstance

-- the next two lemmas come before the instance, which would otherwise be found for these topologies
private lemma nhds_traceTopology (ρ : Ensembles j X) : @nhds _ (traceTopology j X) ρ =
    ⨅ σ : Ensembles j X, comap (fun ρ => traceDistance ρ.1 σ.1) (𝓝 (traceDistance ρ.1 σ.1)) := by
  rw [traceTopology, nhds_iInf]
  simp only [nhds_induced]

private lemma nhds_stateTopology (ρ : Ensembles j X) : @nhds _ (stateTopology j X) ρ =
    @nhds _ (traceTopology j X) ρ ⊓
      ⨅ A : algebra X, comap (fun ρ : Ensembles j X => meanSq j (j ∘ₗ A.1) ρ.1)
        (𝓝 (meanSq j (j ∘ₗ A.1) ρ.1)) := by
  rw [stateTopology, nhds_inf]
  congr 1
  rw [nhds_iInf]
  simp only [nhds_induced]

instance : TopologicalSpace (Ensembles j X) := stateTopology j X

/-- Convergence of a family of ensembles in trace norm, in the two notations. -/
lemma tendsto_traceDistance_zero_iff {l : Filter β} {u : β → H →L[ℂ] H} {ρ : H →L[ℂ] H}
    (hu : ∀ a, IsTraceClass (u a)) (hρ : IsTraceClass ρ) :
    Tendsto (fun a => traceDistance (u a) ρ) l (𝓝 0) ↔
      Tendsto (fun a => traceENorm (u a - ρ)) l (𝓝 0) := by
  rw [← ENNReal.tendsto_toReal_zero_iff fun a =>
    traceENorm_ne_top_iff.2 (isTraceClass_sub (hu a) hρ)]
  constructor
  · intro h
    simpa [traceDistance, mul_div_cancel₀] using h.const_mul 2
  · intro h
    simpa [traceDistance] using h.div_const 2

/-- The triangle inequality for the trace distance. -/
lemma abs_traceDistance_sub_le {ρ σ τ : H →L[ℂ] H} (hρ : IsTraceClass ρ) (hσ : IsTraceClass σ)
    (hτ : IsTraceClass τ) : |traceDistance ρ τ - traceDistance σ τ| ≤ traceDistance ρ σ := by
  have key : ∀ {ρ σ τ : H →L[ℂ] H}, IsTraceClass ρ → IsTraceClass σ → IsTraceClass τ →
      traceDistance ρ τ ≤ traceDistance ρ σ + traceDistance σ τ := fun {ρ σ τ} hρ hσ hτ => by
    have h1 := traceENorm_ne_top_iff.2 (isTraceClass_sub hρ hσ)
    have h2 := traceENorm_ne_top_iff.2 (isTraceClass_sub hσ hτ)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (traceENorm_sub_le ρ σ τ)
    rw [ENNReal.toReal_add h1 h2] at h3
    rw [traceDistance, traceDistance, traceDistance]
    linarith
  rw [abs_sub_le_iff]
  have h1 := key hρ hσ hτ
  have h2 := key hσ hρ hτ
  rw [traceDistance_comm σ ρ] at h2
  constructor <;> linarith

namespace Ensembles

lemma isTraceClass (ρ : Ensembles j X) : IsTraceClass ρ.1 := ρ.2.1.isTraceClass

/-- Convergence in the topology of the trace distance is convergence in trace norm. -/
theorem tendsto_traceTopology_iff {l : Filter β} {u : β → Ensembles j X} {ρ : Ensembles j X} :
    Tendsto u l (@nhds _ (traceTopology j X) ρ) ↔
      Tendsto (fun a => traceENorm ((u a).1 - ρ.1)) l (𝓝 0) := by
  rw [nhds_traceTopology, tendsto_iInf]
  simp only [tendsto_comap_iff]
  rw [← tendsto_traceDistance_zero_iff (fun a => (u a).isTraceClass) ρ.isTraceClass]
  constructor
  · intro h
    have h1 := h ρ
    rwa [(traceDistance_eq_zero_iff ρ.2.1 ρ.2.1).2 rfl] at h1
  · intro h σ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun a =>
      abs_traceDistance_sub_le (u a).isTraceClass ρ.isTraceClass σ.isTraceClass) h

/-- **Convergence in `τ_V`**: convergence in trace norm, and `M_A(ρ_a) → M_A(ρ)` for every
`A ∈ 𝒜`. -/
theorem tendsto_iff {l : Filter β} {u : β → Ensembles j X} {ρ : Ensembles j X} :
    Tendsto u l (𝓝 ρ) ↔ Tendsto (fun a => traceENorm ((u a).1 - ρ.1)) l (𝓝 0) ∧
      ∀ A ∈ algebra X,
        Tendsto (fun a => meanSq j (j ∘ₗ A) (u a).1) l (𝓝 (meanSq j (j ∘ₗ A) ρ.1)) := by
  rw [show 𝓝 ρ = _ from nhds_stateTopology ρ, tendsto_inf, tendsto_traceTopology_iff, tendsto_iInf]
  simp only [tendsto_comap_iff]
  exact and_congr Iff.rfl Subtype.forall

end Ensembles

namespace IsStateSpace

variable {A : Module.End ℂ V}

/-- `M_C(ρ) ≥ 1` if `‖v‖ ≤ ‖C v‖` on `V`. -/
lemma one_le_meanSq {C : Module.End ℂ V} (h : IsStateSpace j X) {ρ : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) (hC : ∀ v, ‖j v‖ ≤ ‖j (C v)‖) : 1 ≤ meanSq j (j ∘ₗ C) ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hρ
  rw [← tsum_weight_mul_enorm_sq hρ.1 (fun i => (hp i).le) hdec,
    show (∑' i, ENNReal.ofReal (p i) * ‖j (v i)‖ₑ ^ 2) = meanSq j (j ∘ₗ (1 : Module.End ℂ V)) ρ from
      (h.meanSq_eq_tsum_of_mem (one_mem _) (fun i => (hp i).le) hdec fun _ _ => rfl).symm]
  exact meanSq_mono hC ρ

lemma one_le_toReal_meanSq {C : Module.End ℂ V} (h : IsStateSpace j X) (hC : C ∈ algebra X)
    (hC1 : ∀ v, ‖j v‖ ≤ ‖j (C v)‖) (ρ : Ensembles j X) :
    1 ≤ (meanSq j (j ∘ₗ C) ρ.1).toReal := by
  simpa using ENNReal.toReal_mono (ρ.2.2 C hC) (h.one_le_meanSq ρ.2 hC1)

/-- `C ρ_a C† → C ρ C†` in trace norm, if `ρ_a → ρ` in trace norm and `M_C(ρ_a) → M_C(ρ)`. Here `C`
satisfies `‖v‖ ≤ ‖C v‖`. -/
lemma tendsto_traceENorm_filtered_of_meanSq (h : IsStateSpace j X) {C : Module.End ℂ V}
    (hC : C ∈ algebra X) (hC1 : ∀ v, ‖j v‖ ≤ ‖j (C v)‖) {l : Filter β}
    {u : β → Ensembles j X} {ρ : Ensembles j X}
    (hlim : Tendsto (fun a => traceENorm ((u a).1 - ρ.1)) l (𝓝 0))
    (hM : Tendsto (fun a => meanSq j (j ∘ₗ C) (u a).1) l (𝓝 (meanSq j (j ∘ₗ C) ρ.1))) :
    Tendsto (fun a => traceENorm (filtered j (j ∘ₗ C) (u a).1 - filtered j (j ∘ₗ C) ρ.1)) l
      (𝓝 0) := by
  obtain ⟨C', -, hadj⟩ := exists_adjoint h.inner_obs hC
  set m : Ensembles j X → ℝ := fun σ => (meanSq j (j ∘ₗ C) σ.1).toReal
  have hm0 : ∀ σ : Ensembles j X, 0 < m σ := fun σ =>
    ENNReal.toReal_pos (one_pos.trans_le (h.one_le_meanSq σ.2 hC1)).ne' (σ.2.2 C hC)
  have hm : Tendsto (fun a => m (u a)) l (𝓝 (m ρ)) :=
    (ENNReal.tendsto_toReal (ρ.2.2 C hC)).comp hM
  have hcoe : Tendsto (fun a => ((m (u a) : ℝ) : ℂ)) l (𝓝 ((m ρ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hm
  have hcoe' : Tendsto (fun a => (((m (u a))⁻¹ : ℝ) : ℂ)) l (𝓝 (((m ρ)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ (hm0 ρ).ne')
  -- the normalized operators are density operators
  have hd : ∀ σ : Ensembles j X,
      IsDensityOperator ((((m σ)⁻¹ : ℝ) : ℂ) • filtered j (j ∘ₗ C) σ.1) := fun σ =>
    isDensityOperator_inv_smul (h.filtered_nonneg σ.2 hC) (hm0 σ) (by
      rw [h.posTrace_filtered σ.2 hC, ENNReal.ofReal_toReal (σ.2.2 C hC)])
  have hop := tendsto_of_tendsto_traceENorm hlim
  have h1 := tendsto_traceENorm_of_tendsto_inner_of_dense (fun a => hd (u a)) (hd ρ)
    h.denseRange (l := l) (by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      simp only [_root_.smul_apply, inner_smul_right, h.inner_filtered_apply (u _).2 hC hadj,
        h.inner_filtered_apply ρ.2 hC hadj]
      exact hcoe'.mul (((continuous_const.inner (continuous_eval_const _)).tendsto ρ.1).comp hop))
  rw [← tendsto_ofOperator_iff (fun a => (hd (u a)).isTraceClass) (hd ρ).isTraceClass] at h1
  rw [← tendsto_ofOperator_iff (fun a => h.isTraceClass_filtered (u a).2 hC)
    (h.isTraceClass_filtered ρ.2 hC)]
  have h2 := hcoe.smul h1
  have h3 : ∀ σ : Ensembles j X, ((m σ : ℝ) : ℂ) • ofOperator _ (hd σ).isTraceClass =
      ofOperator _ (h.isTraceClass_filtered σ.2 hC) := fun σ => Subtype.ext (by
    change ((m σ : ℝ) : ℂ) • ((((m σ)⁻¹ : ℝ) : ℂ) • filtered j (j ∘ₗ C) σ.1) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hm0 σ).ne', Complex.ofReal_one, one_smul]
    rfl)
  simpa only [h3] using h2

/-- **`C ρ C†` is continuous for `τ_V`**, with the trace norm on the values, for every `C ∈ 𝒜`. -/
theorem tendsto_traceENorm_filtered (h : IsStateSpace j X) (hA : A ∈ algebra X) {l : Filter β}
    {u : β → Ensembles j X} {ρ : Ensembles j X} (hu : Tendsto u l (𝓝 ρ)) :
    Tendsto (fun a => traceENorm (filtered j (j ∘ₗ A) (u a).1 - filtered j (j ∘ₗ A) ρ.1)) l
      (𝓝 0) := by
  obtain ⟨h1, h2⟩ := Ensembles.tendsto_iff.1 hu
  obtain ⟨C, hC, hb⟩ := h.exists_dominating {()} (A := fun _ => A) fun _ _ => hA
  obtain ⟨T, hT, hTC⟩ := exists_contraction (D := j ∘ₗ C) (B := j ∘ₗ A) fun v =>
    (hb v).2 () (Finset.mem_singleton_self _)
  have h3 := h.tendsto_traceENorm_filtered_of_meanSq hC (fun v => (hb v).1) h1 (h2 C hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul h3 (a := ‖T‖ₑ * ‖star T‖ₑ) (.inr (by finiteness))))
    (fun _ => zero_le) fun a => ?_
  rw [h.filtered_eq_conj (u a).2 hA hC hTC, h.filtered_eq_conj ρ.2 hA hC hTC, ← sub_mul, ← mul_sub]
  refine (traceENorm_mul_mul_le _ _ (isTraceClass_sub (h.isTraceClass_filtered (u a).2 hC)
    (h.isTraceClass_filtered ρ.2 hC))).trans (le_of_eq (by ring))

/-- `1 ρ 1† = ρ`. -/
lemma filtered_one (h : IsStateSpace j X) {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) :
    filtered j (j ∘ₗ (1 : Module.End ℂ V)) ρ = ρ := by
  refine (h.isFiltered_filtered hρ (one_mem _)).unique h (one_mem _) fun ψ χ hχ => ?_
  obtain rfl : ψ = χ := sub_eq_zero.1 (h.denseRange.eq_zero_of_inner_right ℂ fun v => by
    rw [inner_sub_right, ← hχ]; exact sub_self _)
  obtain ⟨w, hw⟩ := hρ.exists_apply_eq h ψ
  exact ⟨w, hw, hw⟩

/-- `|M_A(ρ) - M_A(σ)| ≤ ‖A ρ A† - A σ A†‖₁`, in the form `M_A(ρ) ≤ M_A(σ) + ‖A ρ A† - A σ A†‖₁`. -/
lemma meanSq_le_add_traceENorm (h : IsStateSpace j X) (hA : A ∈ algebra X) {ρ σ : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) (hσ : IsEnsemble j X σ) : meanSq j (j ∘ₗ A) ρ ≤
      meanSq j (j ∘ₗ A) σ + traceENorm (filtered j (j ∘ₗ A) ρ - filtered j (j ∘ₗ A) σ) := by
  rw [← h.posTrace_filtered hρ hA, ← h.posTrace_filtered hσ hA,
    ← traceENorm_of_nonneg (h.filtered_nonneg hρ hA),
    ← traceENorm_of_nonneg (h.filtered_nonneg hσ hA), add_comm]
  simpa using traceENorm_add_le (filtered j (j ∘ₗ A) ρ - filtered j (j ∘ₗ A) σ)
    (filtered j (j ∘ₗ A) σ)

/-- Convergence in `τ_V` is convergence of `C ρ_a C†` in trace norm for every `C ∈ 𝒜`. -/
theorem tendsto_iff_filtered (h : IsStateSpace j X) {l : Filter β} {u : β → Ensembles j X}
    {ρ : Ensembles j X} : Tendsto u l (𝓝 ρ) ↔ ∀ A ∈ algebra X,
      Tendsto (fun a => traceENorm (filtered j (j ∘ₗ A) (u a).1 - filtered j (j ∘ₗ A) ρ.1)) l
        (𝓝 0) := by
  refine ⟨fun hu A hA => h.tendsto_traceENorm_filtered hA hu, fun hf =>
    Ensembles.tendsto_iff.2 ⟨?_, fun A hA => ?_⟩⟩
  · have h1 := hf 1 (one_mem _)
    rw [h.filtered_one ρ.2] at h1
    exact h1.congr fun a => by rw [h.filtered_one (u a).2]
  · have hfin := ρ.2.2 A hA
    have h1 := hf A hA
    have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := meanSq j (j ∘ₗ A) ρ.1)) h1 (.inl hfin)
    have h3 := (tendsto_const_nhds (x := meanSq j (j ∘ₗ A) ρ.1)).add h1
    rw [tsub_zero] at h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h3 (fun a => ?_) fun a => ?_
    · refine tsub_le_iff_right.2 ((h.meanSq_le_add_traceENorm hA ρ.2 (u a).2).trans ?_)
      rw [traceENorm_sub_comm]
    · exact h.meanSq_le_add_traceENorm hA (u a).2 ρ.2

/-- **Lemma 1, the topology.** `τ_V` is the topology of the distances `‖C ρ C† - C σ C†‖₁` with
`C ∈ 𝒜`: the coarsest one for which they are continuous in `ρ`. -/
theorem topology_eq (h : IsStateSpace j X) : (inferInstance : TopologicalSpace (Ensembles j X)) =
    ⨅ (A : algebra X) (σ : Ensembles j X), .induced (fun ρ =>
      traceENorm (filtered j (j ∘ₗ A.1) ρ.1 - filtered j (j ∘ₗ A.1) σ.1)) inferInstance := by
  refine le_antisymm (le_iInf₂ fun A σ => ?_) ?_
  · rw [← continuous_iff_le_induced, continuous_iff_continuousAt]
    intro ρ
    have h1 := h.tendsto_traceENorm_filtered A.2 (tendsto_id (x := 𝓝 ρ))
    rw [← tendsto_ofOperator_iff (fun a => h.isTraceClass_filtered a.2 A.2)
      (h.isTraceClass_filtered ρ.2 A.2)] at h1
    have h2 : ∀ τ : Ensembles j X,
        traceENorm (filtered j (j ∘ₗ A.1) τ.1 - filtered j (j ∘ₗ A.1) σ.1) =
        ENNReal.ofReal ‖ofOperator _ (h.isTraceClass_filtered τ.2 A.2) -
          ofOperator _ (h.isTraceClass_filtered σ.2 A.2)‖ := fun τ =>
      traceENorm_eq_ofReal (isTraceClass_sub (h.isTraceClass_filtered τ.2 A.2)
        (h.isTraceClass_filtered σ.2 A.2))
    simp only [ContinuousAt, h2]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.sub_const _).norm
  · refine le_of_nhds_le_nhds fun ρ => ?_
    refine (h.tendsto_iff_filtered (l := @nhds _ (_) ρ) (u := id)).2 fun A hA => ?_
    rw [nhds_iInf]
    refine Tendsto.mono_left ?_ (iInf_le _ ⟨A, hA⟩)
    rw [nhds_iInf]
    refine Tendsto.mono_left ?_ (iInf_le _ ρ)
    rw [nhds_induced]
    have h1 := tendsto_comap (f := fun σ : Ensembles j X =>
      traceENorm (filtered j (j ∘ₗ A) σ.1 - filtered j (j ∘ₗ A) ρ.1))
      (x := 𝓝 (traceENorm (filtered j (j ∘ₗ A) ρ.1 - filtered j (j ∘ₗ A) ρ.1)))
    rw [sub_self, traceENorm_zero] at h1 ⊢
    exact h1

/-- **Lemma 1, sequences.** A sequence of ensembles converges to `ρ` in `τ_V` if and only if it
converges in trace norm and `M_A(ρₙ)` is bounded for every `A ∈ 𝒜`. -/
theorem tendsto_iff_bounded (h : IsStateSpace j X) {u : ℕ → Ensembles j X} {ρ : Ensembles j X} :
    Tendsto u atTop (𝓝 ρ) ↔ Tendsto (fun n => traceENorm ((u n).1 - ρ.1)) atTop (𝓝 0) ∧
      ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ n, meanSq j (j ∘ₗ A) (u n).1 ≤ D := by
  rw [Ensembles.tendsto_iff]
  refine and_congr_right fun hlim => ⟨fun hM A hA => ?_, fun hb A hA => ?_⟩
  · obtain ⟨D, hD⟩ := ((ENNReal.tendsto_toReal (ρ.2.2 A hA)).comp (hM A hA)).bddAbove_range
    refine ⟨D.toNNReal, fun n => ?_⟩
    rw [← ENNReal.ofReal_toReal ((u n).2.2 A hA)]
    exact ENNReal.ofReal_le_ofReal (hD ⟨n, rfl⟩)
  · -- `M_A(ρₙ)` is the expectation of `A† A`
    obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
    have h1 := (isObservable_adjoint_mul hadj).tendsto_expectation h (fun n => (u n).2) ρ.2 hlim hb
    simp only [h.expectation_adjoint_mul (u _).2 hA hA' hadj,
      h.expectation_adjoint_mul ρ.2 hA hA' hadj] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    simp only [Function.comp_def, Complex.ofReal_re] at h2
    exact (ENNReal.tendsto_toReal_iff (fun n => (u n).2.2 A hA) (ρ.2.2 A hA)).1 h2

end IsStateSpace

end QuantumEnsembles
