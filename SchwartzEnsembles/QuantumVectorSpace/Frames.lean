/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Axioms
import ForPhyslib.QuantumMechanics.UnitaryEquivalence

/-!
# Changes of frame act continuously on the ensembles

Proposition 16 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`), for every quantum vector space `V`.

Let the defining observables span the generators of a unitary representation `U` of a connected Lie
group `G`, and let `U(g) V ⊆ V`. The proof uses only the following consequence, and this is the
assumption `IsFrameAction` here:

* `g ↦ U(g) ψ` is continuous for every `ψ ∈ V`,
* `U(g) V ⊆ V`,
* `U(g)† X_a U(g) = ∑_b c_{ab}(g) X_b` on `V`, with continuous functions `c_{ab}`. For the
  generators of a Lie group this is the adjoint action.

`G` can be any topological space. The file `PhaseSpaceFrames` proves the assumption for the
translations in position and momentum together with the phases.

**Proposition 16.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for
`τ_V`. It respects mixing and leaves the entropy unchanged. So it is also continuous on `D_S(V)` for
`τ_VS`.

**The proof.** By induction on `A ∈ 𝒜`, `U(g)† A U(g)` is a polynomial of the `X_a` with
coefficients that are continuous in `g`. So `‖A U(g) v‖ ≤ f(g) ‖C v‖` with a continuous `f` and some
`C ∈ 𝒜`, and `M_A(U(g) ρ U(g)†) ≤ f(g)² M_C(ρ)`. The means are bounded along a convergent family,
and `U(g) ρ U(g)†` converges in trace norm, because `U` is strongly continuous.

## Main definitions

* `IsFrameAction j X U c`: the assumptions on `U`;
* `IsFrameAction.act`, `IsFrameAction.actFinite`: the map `ρ ↦ U(g) ρ U(g)†` on `D(V)` and `D_S(V)`.

## Main results

* `IsStateSpace.tendsto_iff_eventually_bounded`: convergence in `τ_V` along a filter;
* `IsFrameAction.meanSq_conj_le`: the bound of `M_A(U(g) ρ U(g)†)`;
* `IsFrameAction.continuous_act`, `IsFrameAction.act_mix`, `IsFrameAction.entropy_act`,
  `IsFrameAction.continuous_actFinite`: **Proposition 16**.
-/

open Convexity Filter Topology unitInterval QuantumMechanics QuantumVectorSpaces
open ProbabilisticTheory EnsembleSpace TraceClass
open scoped InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι β G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-! ### Convergence along a filter -/

/-- Ensembles converge to `ρ` in `τ_V` along a filter if they converge in trace norm and every `M_A`
is eventually bounded. -/
theorem IsStateSpace.tendsto_iff_eventually_bounded [CompleteSpace H] (h : IsStateSpace j X)
    {l : Filter β} {u : β → Ensembles j X} {ρ : Ensembles j X} :
    Tendsto u l (𝓝 ρ) ↔ Tendsto (fun a => traceENorm ((u a).1 - ρ.1)) l (𝓝 0) ∧
      ∀ A ∈ algebra X, ∃ D : ℝ≥0, ∀ᶠ a in l, meanSq j (j ∘ₗ A) (u a).1 ≤ D := by
  rw [Ensembles.tendsto_iff]
  refine and_congr_right fun hlim => ⟨fun hM A hA => ?_, fun hb A hA => ?_⟩
  · refine ⟨(meanSq j (j ∘ₗ A) ρ.1).toNNReal + 1, ?_⟩
    refine ((hM A hA).eventually (gt_mem_nhds ?_)).mono fun _ => le_of_lt
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ρ.2.2 A hA)]
    exact ENNReal.lt_add_right (ρ.2.2 A hA) (by simp)
  · -- `M_A(ρₙ)` is the expectation of `A† A`
    obtain ⟨A', hA', hadj⟩ := exists_adjoint h.inner_obs hA
    have h1 := (isObservable_adjoint_mul hadj).tendsto_expectation_of_eventually h
      (fun n => (u n).2) ρ.2 hlim hb
    simp only [h.expectation_adjoint_mul (u _).2 hA hA' hadj,
      h.expectation_adjoint_mul ρ.2 hA hA' hadj] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    simp only [Function.comp_def, Complex.ofReal_re] at h2
    exact (ENNReal.tendsto_toReal_iff (fun n => (u n).2.2 A hA) (ρ.2.2 A hA)).1 h2

/-! ### Operators with bounds that are locally uniform in `g` -/

variable [TopologicalSpace G]

/-- A family `F(g)` of operators on `V` such that for every `D ∈ 𝒜` there are `C ∈ 𝒜` and a
continuous function `f` with `‖D F(g) v‖ ≤ f(g) ‖C v‖`. -/
def IsControlled (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (F : G → Module.End ℂ V) : Prop :=
  ∀ D ∈ algebra X, ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧
    ∀ g v, ‖j (D (F g v))‖ ≤ f g * ‖j (C v)‖

lemma isControlled_smul {B : Module.End ℂ V} (hB : B ∈ algebra X) {c : G → ℂ}
    (hc : Continuous c) : IsControlled j X fun g => c g • B := fun D hD =>
  ⟨D * B, mul_mem hD hB, fun g => ‖c g‖, hc.norm, fun g => norm_nonneg _, fun g v => by
    rw [LinearMap.smul_apply, map_smul, map_smul, norm_smul]
    rfl⟩

lemma IsControlled.add [CompleteSpace H] (h : IsStateSpace j X) {F F' : G → Module.End ℂ V}
    (hF : IsControlled j X F) (hF' : IsControlled j X F') :
    IsControlled j X fun g => F g + F' g := fun D hD => by
  obtain ⟨C, hC, f, hf, hf0, hCf⟩ := hF D hD
  obtain ⟨C', hC', f', hf', hf0', hCf'⟩ := hF' D hD
  obtain ⟨B, hB, hb⟩ := h.exists_dominating Finset.univ (A := fun i : Bool => cond i C C')
    fun i _ => by cases i <;> assumption
  refine ⟨B, hB, fun g => f g + f' g, hf.add hf', fun g => add_nonneg (hf0 g) (hf0' g),
    fun g v => ?_⟩
  rw [LinearMap.add_apply, map_add, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hCf g v).trans (mul_le_mul_of_nonneg_left ((hb v).2 true (Finset.mem_univ _)) (hf0 g)))
    ((hCf' g v).trans (mul_le_mul_of_nonneg_left ((hb v).2 false (Finset.mem_univ _)) (hf0' g))))

lemma IsControlled.mul {F F' : G → Module.End ℂ V} (hF : IsControlled j X F)
    (hF' : IsControlled j X F') : IsControlled j X fun g => F g * F' g := fun D hD => by
  obtain ⟨C, hC, f, hf, hf0, hCf⟩ := hF D hD
  obtain ⟨C', hC', f', hf', hf0', hCf'⟩ := hF' C hC
  exact ⟨C', hC', fun g => f g * f' g, hf.mul hf', fun g => mul_nonneg (hf0 g) (hf0' g),
    fun g v => (hCf g (F' g v)).trans
      ((mul_le_mul_of_nonneg_left (hCf' g v) (hf0 g)).trans_eq (mul_assoc _ _ _).symm)⟩

lemma isControlled_sum [CompleteSpace H] (h : IsStateSpace j X) {κ : Type*} (s : Finset κ)
    {F : κ → G → Module.End ℂ V} (hF : ∀ i, IsControlled j X (F i)) :
    IsControlled j X fun g => ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := isControlled_smul (j := j) (one_mem (algebra X)) (continuous_const (y := (0 : ℂ)))
      (G := G)
    simpa only [zero_smul, Finset.sum_empty] using h0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add h ih

/-! ### The assumptions -/

/-- **The assumptions of Proposition 16.** The unitaries `U(g)` depend strongly continuously on `g`,
map `V` to itself, and `U(g)† X_a U(g) = ∑_b c_{ab}(g) X_b` on `V` with continuous coefficients. -/
structure IsFrameAction [Fintype ι] (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (U : G → H ≃ₗᵢ[ℂ] H)
    (c : ι → ι → G → ℂ) : Prop where
  continuous_apply (v : V) : Continuous fun g => U g (j v)
  exists_eq (g : G) (v : V) : ∃ w, j w = U g (j v)
  continuous_coeff (a b : ι) : Continuous (c a b)
  obs_apply (a : ι) (g : G) (v w : V) : j w = U g (j v) →
    j (X a w) = U g (j (∑ b, c a b g • X b v))

/-- `U |φ⟩⟨φ| U† = |U φ⟩⟨U φ|`. -/
lemma conjStarAlgEquiv_proj_apply [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) (φ x : H) :
    e (Wigner.proj φ (e.symm x)) = Wigner.proj (e φ) x := by
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul,
    ← e.inner_map_map, e.apply_symm_apply]

namespace IsFrameAction

variable [Fintype ι] {U : G → H ≃ₗᵢ[ℂ] H} {c : ι → ι → G → ℂ} (hU : IsFrameAction j X U c)
include hU

/-- `U` is strongly continuous on `H`. -/
lemma continuous_apply_all (hj : DenseRange j) (x : H) : Continuous fun g => U g x := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hj x)
  choose v hv using hu
  refine TendstoUniformly.continuous (F := fun n g => U g (u n)) (p := atTop) ?_
    (Frequently.of_forall fun n => by simpa only [← hv n] using hU.continuous_apply (v n))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn g
  rwa [(U g).dist_map, dist_comm]

variable [CompleteSpace H] (h : IsStateSpace j X)
include h

/-- `A U(g) v = U(g) F(g) v` on `V`, with a family `F` of polynomials of the observables whose
coefficients depend continuously on `g`. -/
lemma exists_isControlled {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
      ∀ g v w, j w = U g (j v) → j (A w) = U g (j (F g v)) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨a, rfl⟩ := hA
    refine ⟨fun g => ∑ b, c a b g • X b, isControlled_sum h _ fun b =>
      isControlled_smul (Algebra.subset_adjoin ⟨b, rfl⟩) (hU.continuous_coeff a b),
      fun g v w hw => ?_⟩
    rw [hU.obs_apply a g v w hw, LinearMap.sum_apply]
    rfl
  | algebraMap r =>
    refine ⟨fun _ => r • 1, isControlled_smul (one_mem _) continuous_const, fun g v w hw => ?_⟩
    rw [Module.algebraMap_end_apply, map_smul, hw, LinearMap.smul_apply, map_smul, map_smul]
    rfl
  | add A B _ _ hA hB =>
    obtain ⟨F, hF, h1⟩ := hA
    obtain ⟨F', hF', h2⟩ := hB
    refine ⟨_, hF.add h hF', fun g v w hw => ?_⟩
    rw [LinearMap.add_apply, map_add, h1 g v w hw, h2 g v w hw, LinearMap.add_apply, map_add,
      map_add]
  | mul A B _ _ hA hB =>
    obtain ⟨F, hF, h1⟩ := hA
    obtain ⟨F', hF', h2⟩ := hB
    exact ⟨_, hF.mul hF', fun g v w hw => h1 g _ _ (h2 g v w hw)⟩

/-- For every `A ∈ 𝒜` there are `C ∈ 𝒜` and a continuous `f` with `‖A U(g) v‖ ≤ f(g) ‖C v‖`. -/
lemma exists_norm_le {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧
      ∀ g v w, j w = U g (j v) → ‖j (A w)‖ ≤ f g * ‖j (C v)‖ := by
  obtain ⟨F, hF, h1⟩ := hU.exists_isControlled h hA
  obtain ⟨C, hC, f, hf, hf0, h2⟩ := hF 1 (one_mem _)
  exact ⟨C, hC, f, hf, hf0, fun g v w hw => by
    rw [h1 g v w hw, (U g).norm_map]
    exact h2 g v⟩

/-- **The means in another frame**: `M_A(U(g) ρ U(g)†) ≤ f(g)² M_C(ρ)`, with a continuous function
`f` and `C ∈ 𝒜` that depend only on `A`. -/
theorem meanSq_conj_le {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧ ∀ g ρ, IsEnsemble j X ρ →
      meanSq j (j ∘ₗ A) ((U g).conjStarAlgEquiv ρ) ≤
        ENNReal.ofReal (f g ^ 2) * meanSq j (j ∘ₗ C) ρ := by
  obtain ⟨C, hC, f, hf, hf0, hle⟩ := hU.exists_norm_le h hA
  refine ⟨C, hC, f, hf, hf0, fun g ρ hρ => ?_⟩
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hρ
  choose w hw using fun i => hU.exists_eq g (v i)
  have hdec' : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (U g (j (v i))) x)
      ((U g).conjStarAlgEquiv ρ x) := fun x => by
    refine ((hdec ((U g).symm x)).mapL
      (U g).toContinuousLinearEquiv.toContinuousLinearMap).congr_fun fun i => ?_
    rw [map_smul, ← conjStarAlgEquiv_proj_apply]
    rfl
  rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hp i).le) hdec' fun i _ => hw i,
    h.meanSq_eq_tsum_of_mem hC (fun i => (hp i).le) hdec fun _ _ => rfl, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [mul_left_comm, ENNReal.ofReal_pow (hf0 g), ← mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hf0 g)]
  exact ENNReal.ofReal_le_ofReal (hle g _ _ (hw i))

/-- `U(g) ρ U(g)†` is an ensemble over `V`. -/
theorem isEnsemble_conj (g : G) {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) :
    IsEnsemble j X ((U g).conjStarAlgEquiv ρ) := by
  refine ⟨hρ.1.conjStarAlgEquiv, fun A hA => ?_⟩
  obtain ⟨C, hC, f, -, -, hle⟩ := hU.meanSq_conj_le h hA
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hρ.2 C hC)) (hle g ρ hρ)

/-- **The change of frame** `ρ ↦ U(g) ρ U(g)†` on `D(V)`. -/
def act (g : G) (ρ : Ensembles j X) : Ensembles j X := ⟨_, hU.isEnsemble_conj h g ρ.2⟩

/-- **The change of frame** on `D_S(V)`. -/
def actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) : h.FiniteEntropyEnsembles :=
  ⟨(U g).conjStarAlgEquiv ρ.1, hU.isEnsemble_conj h g ρ.2.1, by
    rw [ρ.2.1.1.vonNeumannEntropy_conjStarAlgEquiv]
    exact ρ.2.2⟩

/-! ### Proposition 16 -/

omit h hU [Fintype ι] [TopologicalSpace G] in
/-- `U(g) ρ U(g)†` in terms of products of operators. -/
lemma conjStarAlgEquiv_eq (e : H ≃ₗᵢ[ℂ] H) (ρ : H →L[ℂ] H) :
    e.conjStarAlgEquiv ρ = (e.toContinuousLinearEquiv : H →L[ℂ] H) * ρ *
      star (e.toContinuousLinearEquiv : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

omit h hU [Fintype ι] [TopologicalSpace G] in
lemma conjStarAlgEquiv_smul_add_smul (e : H ≃ₗᵢ[ℂ] H) (s t : ℝ) (ρ τ : H →L[ℂ] H) :
    e.conjStarAlgEquiv (s • ρ + t • τ) = s • e.conjStarAlgEquiv ρ + t • e.conjStarAlgEquiv τ := by
  simp only [conjStarAlgEquiv_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

omit h hU [Fintype ι] [TopologicalSpace G] [CompleteSpace H] in
lemma norm_coe_le (e : H ≃ₗᵢ[ℂ] H) : ‖(e.toContinuousLinearEquiv : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (e.norm_map x).le

/-- **Proposition 16.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for
`τ_V`. -/
theorem continuous_act : Continuous fun q : G × Ensembles j X => hU.act h q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, ρ₀⟩ => ?_
  have hg : Tendsto (fun q : G × Ensembles j X => q.1) (𝓝 (g₀, ρ₀)) (𝓝 g₀) := continuousAt_fst
  have hρ : Tendsto (fun q : G × Ensembles j X => q.2) (𝓝 (g₀, ρ₀)) (𝓝 ρ₀) := continuousAt_snd
  obtain ⟨h1, h2⟩ := h.tendsto_iff_eventually_bounded.1 hρ
  refine h.tendsto_iff_eventually_bounded.2 ⟨?_, fun A hA => ?_⟩
  · -- the trace norm
    have h3 := tendsto_traceENorm_conj
      (U := fun q : G × Ensembles j X => ((U q.1).toContinuousLinearEquiv : H →L[ℂ] H))
      (U₀ := ((U g₀).toContinuousLinearEquiv : H →L[ℂ] H)) (fun q => norm_coe_le _)
      (norm_coe_le _) (fun x => ((hU.continuous_apply_all h.denseRange x).tendsto g₀).comp hg)
      ρ₀.2.1
    have h4 := h1.add h3
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun q => ?_
    change traceENorm ((U q.1).conjStarAlgEquiv q.2.1 - (U g₀).conjStarAlgEquiv ρ₀.1) ≤ _
    have h5 : (U q.1).conjStarAlgEquiv q.2.1 - (U g₀).conjStarAlgEquiv ρ₀.1 =
        ((U q.1).toContinuousLinearEquiv : H →L[ℂ] H) * (q.2.1 - ρ₀.1) *
          star ((U q.1).toContinuousLinearEquiv : H →L[ℂ] H) +
        (((U q.1).toContinuousLinearEquiv : H →L[ℂ] H) * ρ₀.1 *
          star ((U q.1).toContinuousLinearEquiv : H →L[ℂ] H) -
        ((U g₀).toContinuousLinearEquiv : H →L[ℂ] H) * ρ₀.1 *
          star ((U g₀).toContinuousLinearEquiv : H →L[ℂ] H)) := by
      rw [conjStarAlgEquiv_eq, conjStarAlgEquiv_eq, mul_sub, sub_mul]
      abel
    rw [h5]
    refine (traceENorm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (traceENorm_mul_mul_le _ _ (isTraceClass_sub q.2.isTraceClass ρ₀.isTraceClass)).trans ?_
    have h6 : ‖((U q.1).toContinuousLinearEquiv : H →L[ℂ] H)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (norm_coe_le _)
    have h7 : ‖star ((U q.1).toContinuousLinearEquiv : H →L[ℂ] H)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_star]
      exact ENNReal.ofReal_le_one.2 (norm_coe_le _)
    calc _ ≤ 1 * traceENorm (q.2.1 - ρ₀.1) * 1 := by gcongr
      _ = _ := by rw [one_mul, mul_one]
  · -- the means
    obtain ⟨C, hC, f, hf, hf0, hle⟩ := hU.meanSq_conj_le h hA
    obtain ⟨D, hD⟩ := h2 C hC
    refine ⟨((f g₀ + 1) ^ 2).toNNReal * D, ?_⟩
    filter_upwards [hD, ((hf.tendsto g₀).comp hg).eventually (gt_mem_nhds (lt_add_one _))]
      with q hq hfq
    refine (hle q.1 q.2.1 q.2.2).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 _) (le_of_lt hfq) 2)) hq

/-- **Proposition 16.** A change of frame respects mixing. -/
theorem act_mix (g : G) (p : I) (ρ τ : Ensembles j X) :
    letI := h.convexSpaceEnsembles
    hU.act h g (mix p ρ τ) = mix p (hU.act h g ρ) (hU.act h g τ) := by
  let := h.convexSpaceEnsembles
  have h1 : ∀ ω : Ensembles j X, (hU.act h g ω).op = (U g).conjStarAlgEquiv ω.op := fun _ => rfl
  have h2 := h.op_mix p (hU.act h g ρ) (hU.act h g τ)
  refine Ensembles.ext ((h1 _).trans (Eq.trans ?_ h2.symm))
  rw [h.op_mix p ρ τ, conjStarAlgEquiv_smul_add_smul, h1, h1]

/-- **Proposition 16.** A change of frame leaves the entropy unchanged. -/
theorem entropy_act (g : G) (ρ : Ensembles j X) :
    vonNeumannEntropy (hU.act h g ρ).1 = vonNeumannEntropy ρ.1 :=
  ρ.2.1.vonNeumannEntropy_conjStarAlgEquiv

lemma toEnsembles_actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) :
    h.toEnsembles (hU.actFinite h g ρ) = hU.act h g (h.toEnsembles ρ) := rfl

lemma finiteEntropy_actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) :
    h.finiteEntropy (hU.actFinite h g ρ) = h.finiteEntropy ρ :=
  congrArg ENNReal.toReal ρ.2.1.1.vonNeumannEntropy_conjStarAlgEquiv

/-- **Proposition 16**, for the ensemble space `D_S(V)`: the change of frame is continuous for
`τ_VS`. -/
theorem continuous_actFinite :
    Continuous fun q : G × h.FiniteEntropyEnsembles => hU.actFinite h q.1 q.2 := by
  have h1 : Continuous fun q : G × h.FiniteEntropyEnsembles =>
      h.toEnsembles (hU.actFinite h q.1 q.2) :=
    ((hU.continuous_act h).comp (continuous_fst.prodMk
      (h.continuous_toEnsembles.comp continuous_snd))).congr fun q =>
        (hU.toEnsembles_actFinite h q.1 q.2).symm
  have h2 : Continuous fun q : G × h.FiniteEntropyEnsembles =>
      h.finiteEntropy (hU.actFinite h q.1 q.2) :=
    (h.continuous_finiteEntropy.comp continuous_snd).congr fun q =>
      (hU.finiteEntropy_actFinite h q.1 q.2).symm
  exact h.isEmbedding_toEnsembles_prod.continuous_iff.2 (h1.prodMk h2)

/-- A change of frame of `D_S(V)` respects mixing. -/
theorem actFinite_mix (g : G) (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    hU.actFinite h g (mix p ρ τ) = mix p (hU.actFinite h g ρ) (hU.actFinite h g τ) := by
  refine h.toEnsembles_injective ?_
  exact ((hU.toEnsembles_actFinite h g _).trans ((congrArg _ (h.toEnsembles_mix p ρ τ)).trans
    (hU.act_mix h g p _ _))).trans
      (h.toEnsembles_mix p (hU.actFinite h g ρ) (hU.actFinite h g τ)).symm

end IsFrameAction

end QuantumEnsembles
