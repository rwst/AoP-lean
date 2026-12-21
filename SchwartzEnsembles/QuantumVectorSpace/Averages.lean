/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Topology

/-!
# The topology of averages

Theorem 1 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `V` be a quantum vector space and `D(V)` the ensembles over
`V`. An *observable on `V`* is a linear `A : V → H` with `⟨v, A w⟩ = ⟨A v, w⟩`; it has a finite
average `E[A | ρ]` on every ensemble over `V`.

**Theorem 1.** The topology `τ_V`, in which the trace distance and all means `M_A`, `A ∈ 𝒜`, are
continuous, is the coarsest topology on `D(V)` for which `ρ ↦ E[A | ρ]` is continuous for every
observable `A` on `V`.

**The proof.** The averages are continuous for `τ_V` by Theorem 5 of the note "Ensembles for quantum
vector spaces". Conversely, `M_A` is the average of the observable `A† A`. The projectors `|w⟩⟨w|`
are observables, with the averages `⟨w, ρ w⟩`, and by polarization every matrix element
`⟨u, ρ v⟩` is continuous. The note then cuts off with a finite-rank projector and estimates the
rest. Here the non-commutative Scheffé lemma gives the convergence in trace norm directly: density
operators whose matrix elements converge to those of a density operator converge in trace norm.

## Main definitions

* `averageTopology j X`: the coarsest topology in which every average is continuous.

## Main results

* `IsStateSpace.expectation_proj`: `E[|w⟩⟨w| | ρ] = ⟨w, ρ w⟩`;
* `IsStateSpace.continuous_expectation`: the averages are continuous for `τ_V`;
* `IsStateSpace.topology_eq_averageTopology`: **Theorem 1**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- **The topology of averages**: the coarsest topology on `D(V)` for which `ρ ↦ E[A | ρ]` is
continuous for every observable `A` on `V`. -/
@[instance_reducible]
def averageTopology (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) :
    TopologicalSpace (Ensembles j X) :=
  ⨅ A : {A : V →ₗ[ℂ] H // IsObservable j A},
    .induced (fun ρ : Ensembles j X => expectation j A.1 ρ.1) inferInstance

omit [CompleteSpace H] in
/-- The projector `|w⟩⟨w|` is an observable on `V`. -/
theorem isObservable_proj (w : H) :
    IsObservable j ((Wigner.proj w : H →L[ℂ] H).toLinearMap ∘ₗ j) := fun v u => by
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Wigner.proj_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

namespace IsStateSpace

/-- **The average of a projector.** `E[|w⟩⟨w| | ρ] = ⟨w, ρ w⟩`. -/
theorem expectation_proj (h : IsStateSpace j X) {ρ : H →L[ℂ] H} (hE : IsEnsemble j X ρ) (w : H) :
    expectation j ((Wigner.proj w : H →L[ℂ] H).toLinearMap ∘ₗ j) ρ = ⟪w, ρ w⟫_ℂ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hE
  have hA : ((‖w‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ V) ∈ algebra X :=
    Subalgebra.smul_mem _ (one_mem _) _
  have h1 := h.hasSum_expectation hE hA (B := (Wigner.proj w : H →L[ℂ] H).toLinearMap ∘ₗ j)
    (fun u => by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Wigner.proj_apply,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc ‖⟪w, j u⟫_ℂ‖ * ‖w‖ ≤ ‖w‖ * ‖j u‖ * ‖w‖ := by gcongr; exact norm_inner_le_norm _ _
        _ = ‖w‖ ^ 2 * ‖j u‖ := by ring)
    (fun i => (hp i).le) hdec
  have h2 := (hdec w).mapL (innerSL ℂ w)
  refine h1.unique (h2.congr_fun fun i => ?_)
  simp only [innerSL_apply_apply, Wigner.proj_apply,
    inner_smul_right, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ← inner_conj_symm (j (v i)) w]
  ring

/-- **The averages are continuous for `τ_V`.** -/
theorem continuous_expectation (h : IsStateSpace j X) {A : V →ₗ[ℂ] H} (hA : IsObservable j A) :
    Continuous fun ρ : Ensembles j X => expectation j A ρ.1 := by
  rw [continuous_iff_continuousAt]
  intro ρ
  obtain ⟨h1, h2⟩ := Ensembles.tendsto_iff.1 (tendsto_id (x := 𝓝 ρ))
  refine hA.tendsto_expectation_of_eventually h (ρ := fun a : Ensembles j X => a.1)
    (fun a => a.2) ρ.2 h1 fun B hB => ⟨(meanSq j (j ∘ₗ B) ρ.1).toNNReal + 1, ?_⟩
  have hfin := ρ.2.2 B hB
  have hlt : meanSq j (j ∘ₗ B) ρ.1 < (((meanSq j (j ∘ₗ B) ρ.1).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin, ENNReal.coe_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  exact ((h2 B hB).eventually (eventually_lt_nhds hlt)).mono fun _ ha => ha.le

/-- The averages are continuous for the topology of averages. -/
private lemma continuous_expectation_average {A : V →ₗ[ℂ] H} (hA : IsObservable j A) :
    Continuous[averageTopology j X, _] fun ρ : Ensembles j X => expectation j A ρ.1 :=
  continuous_iInf_dom (i := ⟨A, hA⟩) continuous_induced_dom

/-- **Theorem 1.** `τ_V` is the coarsest topology on the ensembles over `V` for which the average of
every observable on `V` is continuous. -/
theorem topology_eq_averageTopology (h : IsStateSpace j X) :
    (inferInstance : TopologicalSpace (Ensembles j X)) = averageTopology j X := by
  refine le_antisymm (le_iInf fun A => continuous_iff_le_induced.1
    (h.continuous_expectation A.2)) ?_
  change averageTopology j X ≤ stateTopology j X
  let : TopologicalSpace (Ensembles j X) := averageTopology j X
  refine le_inf (le_iInf fun σ => continuous_iff_le_induced.1 ?_)
    (le_iInf fun A => continuous_iff_le_induced.1 ?_)
  · -- the trace distance, by the non-commutative Scheffé lemma
    have hdiag : ∀ w : H, Continuous fun a : Ensembles j X => ⟪w, a.1 w⟫_ℂ := fun w =>
      (continuous_expectation_average (isObservable_proj w)).congr fun a =>
        h.expectation_proj a.2 w
    have hsym : ∀ (a : Ensembles j X) (z : H), ⟪a.1 z, z⟫_ℂ = ⟪z, a.1 z⟫_ℂ := fun a z =>
      (ContinuousLinearMap.nonneg_iff_isPositive.mp a.2.1.nonneg).isSymmetric z z
    have hmat : ∀ u v : H, Continuous fun a : Ensembles j X => ⟪u, a.1 v⟫_ℂ := fun u v => by
      have e : ∀ a : Ensembles j X, ⟪u, a.1 v⟫_ℂ =
          (⟪u + v, a.1 (u + v)⟫_ℂ - ⟪u - v, a.1 (u - v)⟫_ℂ -
            Complex.I * ⟪u + Complex.I • v, a.1 (u + Complex.I • v)⟫_ℂ +
              Complex.I * ⟪u - Complex.I • v, a.1 (u - Complex.I • v)⟫_ℂ) / 4 := fun a => by
        have := inner_map_polarization' (a.1 : H →ₗ[ℂ] H) u v
        simp only [ContinuousLinearMap.coe_coe, hsym] at this
        rw [← this]
        exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp a.2.1.nonneg).isSymmetric u v).symm
      simp_rw [e]
      exact ((((hdiag _).sub (hdiag _)).sub (continuous_const.mul (hdiag _))).add
        (continuous_const.mul (hdiag _))).div_const _
    rw [continuous_iff_continuousAt]
    intro ρ
    have hs := tendsto_traceENorm_of_tendsto_inner (l := 𝓝 ρ)
      (ρ' := fun a : Ensembles j X => a.1) (fun a => a.2.1) ρ.2.1
      fun u v => (hmat u v).continuousAt
    have hd := (tendsto_traceDistance_zero_iff
      (fun a : Ensembles j X => a.isTraceClass) ρ.isTraceClass).2 hs
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) hd)
    rw [Real.dist_eq]
    exact abs_traceDistance_sub_le a.isTraceClass ρ.isTraceClass σ.isTraceClass
  · -- the means `M_A = E[A† A | ρ]`
    obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs A.2
    refine (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_expectation_average (isObservable_adjoint_mul hadj)))).congr fun a => ?_
    simp only [Function.comp_apply, h.expectation_adjoint_mul a.2 A.2 hA' hadj,
      Complex.ofReal_re, ENNReal.ofReal_toReal (a.2.2 A A.2)]

end IsStateSpace

end QuantumEnsembles
