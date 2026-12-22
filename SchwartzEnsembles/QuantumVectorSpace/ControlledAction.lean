/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Axioms
public import SchwartzEnsembles.QuantumVectorSpace.UnitaryGroup
import ForPhyslib.QuantumMechanics.UnitaryEquivalence

/-!
# Transformations that act continuously on the ensembles

Let `U(g)`, `g ∈ G`, be unitary operators that map the quantum vector space `V` to itself. The note
"The ensemble space of a quantum vector space" (`book-problems/QM3/QM3-op3.tex`) shows in
Proposition 16 that `ρ ↦ U(g) ρ U(g)†` acts continuously on the ensembles if the defining
observables span the generators of `U`. Then `U(g)† A U(g)` is again a polynomial of the defining
observables. This excludes most time evolutions: `U(t)† x U(t)` is a polynomial of `x` and `p` for a
free particle in Newtonian mechanics, but not for a relativistic one, whose velocity is not a
polynomial of the momentum.

Here the same conclusion is proved under a weaker assumption, `IsControlledAction`:

* `g ↦ U(g) ψ` is continuous for every `ψ ∈ V`,
* `U(g) V ⊆ V`,
* for every `A ∈ 𝒜` there is `C ∈ 𝒜` with `‖A U(g) v‖ ≤ M ‖C v‖` for all `v ∈ V` and all `g` in a
  neighborhood of a given point of `G`.

The last condition says that the operators `U(g)` are continuous on `V`, locally uniformly in `g`.
`G` can be any topological space.

**Theorem.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for `τ_V`. It
respects mixing and leaves the entropy unchanged. So it is also continuous on `D_S(V)` for `τ_VS`.

**The orbits in `V`.** `g ↦ U(g) v` is continuous also for the topology of `V`, not only in the
norm. If `U` is a one-parameter group with the generator `A ∈ End(V)`, then `t ↦ U(t) v` is
differentiable in `V`, with the derivative `A U(t) v / (iħ)`. Both follow from
`‖D v‖² = ⟨v, D† D v⟩ ≤ ‖v‖ ‖D† D v‖`: a family that is bounded in `V` and converges in the norm
converges in `V`.

## Main definitions

* `IsControlledAction j X U`: the assumptions on `U`;
* `IsControlled j X F`: a family of operators on `V` with bounds that are locally uniform in `g`;
* `IsControlledAction.act`, `IsControlledAction.actFinite`: the map `ρ ↦ U(g) ρ U(g)†` on `D(V)` and
  on `D_S(V)`.

## Main results

* `IsStateSpace.tendsto_iff_eventually_bounded`: convergence in `τ_V` along a filter;
* `IsControlledAction.continuous_act`, `IsControlledAction.act_mix`,
  `IsControlledAction.entropy_act`, `IsControlledAction.continuous_actFinite`: **the theorem**;
* `IsControlledAction.of_exists_eq`: the assumptions follow if `X_a U(g) = U(g) F_a(g)` with
  controlled families `F_a`;
* `IsControlledAction.mul`, `IsControlledAction.comp`: products, and other parameters;
* `IsControlledAction.continuous_orbit`: the orbits are continuous in `V`;
* `IsControlledAction.tendsto_apply_prod`: `(g, v) ↦ U(g) v` is continuous from `G × V` to `V`;
* `IsStateSpace.hasDerivAt_apply`: a curve in `V` that is differentiable in the norm, with a
  derivative that is bounded in `V`, is differentiable in `V`;
* `IsGeneratedOn.hasDerivAt_orbit`: the Schrödinger equation holds in `V`.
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

/-! ### Conjugation with a unitary operator -/

/-- `U |φ⟩⟨φ| U† = |U φ⟩⟨U φ|`. -/
lemma conjStarAlgEquiv_proj_apply [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) (φ x : H) :
    e (Wigner.proj φ (e.symm x)) = Wigner.proj (e φ) x := by
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul,
    ← e.inner_map_map, e.apply_symm_apply]

/-- `U(g) ρ U(g)†` in terms of products of operators. -/
lemma conjStarAlgEquiv_eq [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) (ρ : H →L[ℂ] H) :
    e.conjStarAlgEquiv ρ = (e.toContinuousLinearEquiv : H →L[ℂ] H) * ρ *
      star (e.toContinuousLinearEquiv : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

lemma conjStarAlgEquiv_smul_add_smul [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) (s t : ℝ)
    (ρ τ : H →L[ℂ] H) :
    e.conjStarAlgEquiv (s • ρ + t • τ) = s • e.conjStarAlgEquiv ρ + t • e.conjStarAlgEquiv τ := by
  simp only [conjStarAlgEquiv_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

lemma norm_coe_le (e : H ≃ₗᵢ[ℂ] H) : ‖(e.toContinuousLinearEquiv : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (e.norm_map x).le

/-- **The means after a transformation**: if a unitary `e` maps `V` to itself and
`‖A e v‖ ≤ M ‖C v‖` on `V`, then `M_A(e ρ e†) ≤ M² M_C(ρ)` for every ensemble `ρ`. -/
theorem IsStateSpace.meanSq_conj_le [CompleteSpace H] (h : IsStateSpace j X) {e : H ≃ₗᵢ[ℂ] H}
    (he : ∀ v, ∃ w, j w = e (j v)) {A C : Module.End ℂ V} (hA : A ∈ algebra X)
    (hC : C ∈ algebra X) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v w, j w = e (j v) → ‖j (A w)‖ ≤ M * ‖j (C v)‖) {ρ : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) :
    meanSq j (j ∘ₗ A) (e.conjStarAlgEquiv ρ) ≤ ENNReal.ofReal (M ^ 2) * meanSq j (j ∘ₗ C) ρ := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hρ
  choose w hw using fun i => he (v i)
  have hdec' : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (e (j (v i))) x)
      (e.conjStarAlgEquiv ρ x) := fun x => by
    refine ((hdec (e.symm x)).mapL
      e.toContinuousLinearEquiv.toContinuousLinearMap).congr_fun fun i => ?_
    rw [map_smul, ← conjStarAlgEquiv_proj_apply]
    rfl
  rw [h.meanSq_eq_tsum_of_mem hA (fun i => (hp i).le) hdec' fun i _ => hw i,
    h.meanSq_eq_tsum_of_mem hC (fun i => (hp i).le) hdec fun _ _ => rfl, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [mul_left_comm, ENNReal.ofReal_pow hM, ← mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hle _ _ (hw i))

/-! ### Curves in `V` -/

/-- **A bounded family that converges in the norm converges in `V`**: `‖D u‖² ≤ ‖u‖ ‖D† D u‖`. -/
theorem IsStateSpace.tendsto_apply (h : IsStateSpace j X) {l : Filter β} {u : β → V} {v : V}
    (hu : Tendsto (fun a => j (u a)) l (𝓝 (j v)))
    (hb : ∀ D ∈ algebra X, ∃ M : ℝ, ∀ᶠ a in l, ‖j (D (u a))‖ ≤ M) {D : Module.End ℂ V}
    (hD : D ∈ algebra X) : Tendsto (fun a => j (D (u a))) l (𝓝 (j (D v))) := by
  obtain ⟨D', hD', hadj⟩ := exists_adjoint h.inner_obs hD
  obtain ⟨M, hM⟩ := hb _ (mul_mem hD' hD)
  have h1 : Tendsto (fun a => ‖j (u a) - j v‖ * (M + ‖j ((D' * D) v)‖)) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).mul_const (M + ‖j ((D' * D) v)‖)
  have h2 : Tendsto (fun a => ‖j (D (u a)) - j (D v)‖ ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => sq_nonneg _) (hM.mono fun a ha => ?_)
    have h3 : ‖j (D (u a)) - j (D v)‖ ^ 2 = RCLike.re ⟪j (u a - v), j ((D' * D) (u a - v))⟫_ℂ := by
      rw [mul_apply_eq_comp, ← hadj, ← map_sub, ← map_sub, ← norm_sq_eq_re_inner]
    rw [h3, ← map_sub]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [map_sub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left ha _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (h2.sqrt.congr fun a => Real.sqrt_sq (norm_nonneg _)).trans_eq ?_
  rw [Real.sqrt_zero]

/-- **Differentiability in `V`.** Let the curve `x` in `V` have the derivative `y`, also in `V`, for
the norm. If `y` is bounded in `V` near `t₀`, then `x` is differentiable at `t₀` for the topology of
`V`: `D x` has the derivative `D y` for every `D ∈ 𝒜`. -/
theorem IsStateSpace.hasDerivAt_apply (h : IsStateSpace j X) {x y : ℝ → V} {t₀ : ℝ}
    (hx : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s => j (x s)) (j (y t)) t)
    (hb : ∀ D ∈ algebra X, ∃ M : ℝ, ∀ᶠ t in 𝓝 t₀, ‖j (D (y t))‖ ≤ M) {D : Module.End ℂ V}
    (hD : D ∈ algebra X) : HasDerivAt (fun s => j (D (x s))) (j (D (y t₀))) t₀ := by
  -- the difference quotients
  let q : ℝ → V := fun t => ((t - t₀ : ℝ) : ℂ)⁻¹ • (x t - x t₀)
  have hq : ∀ (E : Module.End ℂ V) t,
      j (E (q t)) = slope (fun s => j (E (x s))) t₀ t := fun E t => by
    rw [slope_def_module, ← Complex.coe_smul, Complex.ofReal_inv, map_smul, map_smul, map_sub,
      map_sub]
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.tendsto_apply (u := q) ?_ (fun E hE => ?_) hD).congr (hq D)
  · exact (hasDerivAt_iff_tendsto_slope.1 hx.self_of_nhds).congr fun t => (hq 1 t).symm
  -- they are bounded in `V`
  obtain ⟨E', hE', hadj⟩ := exists_adjoint h.inner_obs hE
  obtain ⟨M, hM⟩ := hb E hE
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hx.and hM)
  refine ⟨M, eventually_nhdsWithin_of_eventually_nhds
    (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun t ht => ?_⟩)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hball t ht).2
  set φ := E (q t)
  have h1 : ‖⟪j φ, j (E (x t))⟫_ℂ - ⟪j φ, j (E (x t₀))⟫_ℂ‖ ≤ ‖j φ‖ * M * ‖t - t₀‖ := by
    refine (convex_ball t₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => ⟪j φ, j (E (x s))⟫_ℂ) (f' := fun s => ⟪j φ, j (E (y s))⟫_ℂ)
      (fun s hs => ?_) (fun s hs => ?_) (Metric.mem_ball_self hε) ht
    · have h2 : ∀ v, ⟪j φ, j (E v)⟫_ℂ = ⟪j (E' φ), j v⟫_ℂ := fun v => by
        rw [← inner_conj_symm, hadj, inner_conj_symm]
      simp only [h2]
      exact ((innerSL ℂ (j (E' φ))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (hball s hs).1 |>.hasDerivWithinAt
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hball s hs).2 (norm_nonneg _))
  rcases eq_or_ne t t₀ with rfl | hne
  · simpa [φ, q] using hM0
  have h3 : ‖j φ‖ * ‖j φ‖ ≤ ‖j φ‖ * M := by
    have h4 : ((t - t₀ : ℝ) : ℂ) • j φ = j (E (x t)) - j (E (x t₀)) := by
      rw [← map_smul, ← map_smul, smul_inv_smul₀ (by exact_mod_cast sub_ne_zero.2 hne), map_sub,
        map_sub]
    rw [← inner_sub_right, ← h4, inner_smul_right, norm_mul, Complex.norm_real,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) (norm_pos_iff.2 (sub_ne_zero.2 hne))
  rcases (norm_nonneg (j φ)).eq_or_lt with h0 | h0
  · rw [← h0]; exact hM0
  · exact le_of_mul_le_mul_left h3 h0

/-! ### The assumptions -/

/-- **Transformations with locally uniform bounds.** The unitaries `U(g)` depend strongly
continuously on `g`, map `V` to itself, and for every `A ∈ 𝒜` there is `C ∈ 𝒜` with
`‖A U(g) v‖ ≤ M ‖C v‖` for all `g` in a neighborhood of a given point. -/
structure IsControlledAction (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (U : G → H ≃ₗᵢ[ℂ] H) :
    Prop where
  continuous_apply (v : V) : Continuous fun g => U g (j v)
  exists_eq (g : G) (v : V) : ∃ w, j w = U g (j v)
  exists_norm_le (A : Module.End ℂ V) (hA : A ∈ algebra X) (g₀ : G) : ∃ C ∈ algebra X, ∃ M : ℝ,
    0 ≤ M ∧ ∀ᶠ g in 𝓝 g₀, ∀ v w, j w = U g (j v) → ‖j (A w)‖ ≤ M * ‖j (C v)‖

namespace IsControlledAction

variable {U : G → H ≃ₗᵢ[ℂ] H}

/-- The function `f` in the bound `‖A U(g) v‖ ≤ f(g) ‖C v‖` need only be continuous. -/
theorem of_continuous_bound (h1 : ∀ v, Continuous fun g => U g (j v))
    (h2 : ∀ g v, ∃ w, j w = U g (j v))
    (h3 : ∀ A ∈ algebra X, ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧
      ∀ g v w, j w = U g (j v) → ‖j (A w)‖ ≤ f g * ‖j (C v)‖) : IsControlledAction j X U where
  continuous_apply := h1
  exists_eq := h2
  exists_norm_le A hA g₀ := by
    obtain ⟨C, hC, f, hf, hle⟩ := h3 A hA
    refine ⟨C, hC, |f g₀| + 1, by positivity,
      ((hf.tendsto g₀).eventually (gt_mem_nhds (lt_add_one _))).mono fun g hg v w hw => ?_⟩
    exact (hle g v w hw).trans (mul_le_mul_of_nonneg_right
      (hg.le.trans (add_le_add_left (le_abs_self _) _)) (norm_nonneg _))

/-- If `X_a U(g) = U(g) F_a(g)` on `V` with controlled families `F_a`, for the defining observables,
then the same holds for every `A ∈ 𝒜`. -/
theorem exists_isControlled [CompleteSpace H] (h : IsStateSpace j X)
    (hF : ∀ a, ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
      ∀ g v w, j w = U g (j v) → j (X a w) = U g (j (F g v))) {A : Module.End ℂ V}
    (hA : A ∈ algebra X) : ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
      ∀ g v w, j w = U g (j v) → j (A w) = U g (j (F g v)) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨a, rfl⟩ := hA
    exact hF a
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

/-- For every `A ∈ 𝒜` there are `C ∈ 𝒜` and a continuous `f` with `‖A U(g) v‖ ≤ f(g) ‖C v‖`, if
`X_a U(g) = U(g) F_a(g)` on `V` with controlled families `F_a`. -/
theorem exists_continuous_bound [CompleteSpace H] (h : IsStateSpace j X)
    (hF : ∀ a, ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
      ∀ g v w, j w = U g (j v) → j (X a w) = U g (j (F g v))) {A : Module.End ℂ V}
    (hA : A ∈ algebra X) : ∃ C ∈ algebra X, ∃ f : G → ℝ, Continuous f ∧ (∀ g, 0 ≤ f g) ∧
      ∀ g v w, j w = U g (j v) → ‖j (A w)‖ ≤ f g * ‖j (C v)‖ := by
  obtain ⟨F, hF, h1⟩ := exists_isControlled h hF hA
  obtain ⟨C, hC, f, hf, hf0, h2⟩ := hF 1 (one_mem _)
  exact ⟨C, hC, f, hf, hf0, fun g v w hw => by
    rw [h1 g v w hw, (U g).norm_map]
    exact h2 g v⟩

/-- **A criterion.** It is enough that `X_a U(g) = U(g) F_a(g)` on `V` for the defining observables,
with controlled families `F_a`. -/
theorem of_exists_eq [CompleteSpace H] (h : IsStateSpace j X)
    (h1 : ∀ v, Continuous fun g => U g (j v)) (h2 : ∀ g v, ∃ w, j w = U g (j v))
    (hF : ∀ a, ∃ F : G → Module.End ℂ V, IsControlled j X F ∧
      ∀ g v w, j w = U g (j v) → j (X a w) = U g (j (F g v))) : IsControlledAction j X U :=
  of_continuous_bound h1 h2 fun _ hA =>
    have ⟨C, hC, f, hf, _, hle⟩ := exists_continuous_bound h hF hA
    ⟨C, hC, f, hf, hle⟩

variable (hU : IsControlledAction j X U)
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

/-- **Other parameters**: `U ∘ f` for a continuous map `f`. -/
theorem comp {G' : Type*} [TopologicalSpace G'] {f : G' → G} (hf : Continuous f) :
    IsControlledAction j X fun g => U (f g) where
  continuous_apply v := (hU.continuous_apply v).comp hf
  exists_eq g := hU.exists_eq (f g)
  exists_norm_le A hA g₀ :=
    have ⟨C, hC, M, hM, hle⟩ := hU.exists_norm_le A hA (f g₀)
    ⟨C, hC, M, hM, (hf.tendsto g₀).eventually hle⟩

/-- **Products** `U(g) U'(g)`. -/
theorem mul (hj : DenseRange j) {U' : G → H ≃ₗᵢ[ℂ] H} (hU' : IsControlledAction j X U') :
    IsControlledAction j X fun g => (U' g).trans (U g) where
  continuous_apply v := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    have h1 := (hU.continuous_apply_all hj (U' g₀ (j v))).tendsto g₀
    have h2 := (hU'.continuous_apply v).tendsto g₀
    have h3 : Tendsto (fun g => U g (U' g (j v)) - U g (U' g₀ (j v))) (𝓝 g₀) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_iff_norm_sub_tendsto_zero.1 h2).congr fun g => ?_)
      rw [← map_sub, (U g).norm_map]
    have h4 := h3.add h1
    rw [zero_add] at h4
    exact h4.congr fun g => sub_add_cancel _ _
  exists_eq g v := by
    obtain ⟨w, hw⟩ := hU'.exists_eq g v
    obtain ⟨u, hu⟩ := hU.exists_eq g w
    exact ⟨u, by rw [hu, hw]; rfl⟩
  exists_norm_le A hA g₀ := by
    obtain ⟨C, hC, M, hM, h1⟩ := hU.exists_norm_le A hA g₀
    obtain ⟨C', hC', M', hM', h2⟩ := hU'.exists_norm_le C hC g₀
    refine ⟨C', hC', M * M', mul_nonneg hM hM', ?_⟩
    filter_upwards [h1, h2] with g hg1 hg2 v u hu
    obtain ⟨w, hw⟩ := hU'.exists_eq g v
    rw [mul_assoc]
    exact (hg1 w u (by rw [hu, hw]; rfl)).trans (mul_le_mul_of_nonneg_left (hg2 v w hw) hM)

/-! ### The orbits in `V` -/

/-- **The orbits are continuous in `V`**: `g ↦ D U(g) v` is continuous for every `D ∈ 𝒜`. -/
theorem continuous_orbit (h : IsStateSpace j X) {v : V} {w : G → V}
    (hw : ∀ g, j (w g) = U g (j v)) {D : Module.End ℂ V} (hD : D ∈ algebra X) :
    Continuous fun g => j (D (w g)) :=
  continuous_iff_continuousAt.2 fun g₀ => h.tendsto_apply
    (by simpa only [hw] using (hU.continuous_apply v).tendsto g₀) (fun E hE => by
      obtain ⟨C, -, M, -, hle⟩ := hU.exists_norm_le E hE g₀
      exact ⟨M * ‖j (C v)‖, hle.mono fun g hg => hg v _ (hw g)⟩) hD

/-- **The action on `V`**: if `g → g₀` and `v → v₀` in `V`, then `U(g) v → U(g₀) v₀` in `V`. -/
theorem tendsto_apply_prod (h : IsStateSpace j X) {l : Filter β} {g : β → G} {g₀ : G} {v w : β → V}
    {v₀ w₀ : V} (hg : Tendsto g l (𝓝 g₀))
    (hv : ∀ C ∈ algebra X, Tendsto (fun a => j (C (v a))) l (𝓝 (j (C v₀))))
    (hw : ∀ a, j (w a) = U (g a) (j (v a))) (hw₀ : j w₀ = U g₀ (j v₀)) {D : Module.End ℂ V}
    (hD : D ∈ algebra X) : Tendsto (fun a => j (D (w a))) l (𝓝 (j (D w₀))) := by
  refine h.tendsto_apply ?_ (fun E hE => ?_) hD
  · have h1 : Tendsto (fun a => U (g a) (j (v a) - j v₀)) l (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simpa only [LinearIsometryEquiv.norm_map, one_apply_eq_self] using
        tendsto_iff_norm_sub_tendsto_zero.1 (hv 1 (one_mem _))
    have h2 := h1.add (((hU.continuous_apply v₀).tendsto g₀).comp hg)
    rw [zero_add, ← hw₀] at h2
    refine h2.congr fun a => ?_
    rw [Function.comp_apply, ← map_add, sub_add_cancel, hw]
  · obtain ⟨C, hC, M, hM, hle⟩ := hU.exists_norm_le E hE g₀
    refine ⟨M * (‖j (C v₀)‖ + 1), ?_⟩
    filter_upwards [hg.eventually hle, (hv C hC).norm.eventually_lt_const (lt_add_one _)]
      with a h1 h2
    exact (h1 _ _ (hw a)).trans (mul_le_mul_of_nonneg_left h2.le hM)

/-! ### The action on the ensembles -/

variable [CompleteSpace H] (h : IsStateSpace j X)
include h

/-- **The means after a transformation**: `M_A(U(g) ρ U(g)†) ≤ M² M_C(ρ)` for all `g` in a
neighborhood of a given point and all ensembles `ρ`, with `M` and `C ∈ 𝒜` that do not depend on
`ρ`. -/
theorem meanSq_conj_le {A : Module.End ℂ V} (hA : A ∈ algebra X) (g₀ : G) :
    ∃ C ∈ algebra X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ g in 𝓝 g₀, ∀ ρ, IsEnsemble j X ρ →
      meanSq j (j ∘ₗ A) ((U g).conjStarAlgEquiv ρ) ≤
        ENNReal.ofReal (M ^ 2) * meanSq j (j ∘ₗ C) ρ := by
  obtain ⟨C, hC, M, hM, hle⟩ := hU.exists_norm_le A hA g₀
  exact ⟨C, hC, M, hM, hle.mono fun g hg ρ hρ =>
    h.meanSq_conj_le (hU.exists_eq g) hA hC hM hg hρ⟩

/-- `U(g) ρ U(g)†` is an ensemble over `V`. -/
theorem isEnsemble_conj (g : G) {ρ : H →L[ℂ] H} (hρ : IsEnsemble j X ρ) :
    IsEnsemble j X ((U g).conjStarAlgEquiv ρ) := by
  refine ⟨hρ.1.conjStarAlgEquiv, fun A hA => ?_⟩
  obtain ⟨C, hC, M, -, hle⟩ := hU.meanSq_conj_le h hA g
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hρ.2 C hC))
    (hle.self_of_nhds ρ hρ)

/-- **The transformation** `ρ ↦ U(g) ρ U(g)†` of `D(V)`. -/
def act (g : G) (ρ : Ensembles j X) : Ensembles j X := ⟨_, hU.isEnsemble_conj h g ρ.2⟩

/-- **The transformation** of `D_S(V)`. -/
def actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) : h.FiniteEntropyEnsembles :=
  ⟨(U g).conjStarAlgEquiv ρ.1, hU.isEnsemble_conj h g ρ.2.1, by
    rw [ρ.2.1.1.vonNeumannEntropy_conjStarAlgEquiv]
    exact ρ.2.2⟩

/-- The transformations compose like the unitaries: if `U(g₁) U(g₂) = U(g₃)`, then the
transformation with `g₃` is the one with `g₂` followed by the one with `g₁`. -/
theorem act_act {g₁ g₂ g₃ : G} (hg : ∀ x, U g₁ (U g₂ x) = U g₃ x) (ρ : Ensembles j X) :
    hU.act h g₁ (hU.act h g₂ ρ) = hU.act h g₃ ρ := by
  refine Ensembles.ext (ContinuousLinearMap.ext fun x => ?_)
  have h1 : ∀ y, (U g₃).symm y = (U g₂).symm ((U g₁).symm y) := fun y => by
    rw [LinearIsometryEquiv.symm_apply_eq, ← hg, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  change U g₁ (U g₂ (ρ.1 ((U g₂).symm ((U g₁).symm x)))) = U g₃ (ρ.1 ((U g₃).symm x))
  rw [hg, h1]

/-- **The theorem.** The map `(g, ρ) ↦ U(g) ρ U(g)†` from `G × D(V)` to `D(V)` is continuous for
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
    obtain ⟨C, hC, M, -, hle⟩ := hU.meanSq_conj_le h hA g₀
    obtain ⟨D, hD⟩ := h2 C hC
    refine ⟨(M ^ 2).toNNReal * D, ?_⟩
    filter_upwards [hD, hg.eventually hle] with q hq hq'
    refine (hq' q.2.1 q.2.2).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul' le_rfl hq

/-- **The theorem.** A transformation respects mixing. -/
theorem act_mix (g : G) (p : I) (ρ τ : Ensembles j X) :
    letI := h.convexSpaceEnsembles
    hU.act h g (mix p ρ τ) = mix p (hU.act h g ρ) (hU.act h g τ) := by
  let := h.convexSpaceEnsembles
  have h1 : ∀ ω : Ensembles j X, (hU.act h g ω).op = (U g).conjStarAlgEquiv ω.op := fun _ => rfl
  have h2 := h.op_mix p (hU.act h g ρ) (hU.act h g τ)
  refine Ensembles.ext ((h1 _).trans (Eq.trans ?_ h2.symm))
  rw [h.op_mix p ρ τ, conjStarAlgEquiv_smul_add_smul, h1, h1]

/-- **The theorem.** A transformation leaves the entropy unchanged. -/
theorem entropy_act (g : G) (ρ : Ensembles j X) :
    vonNeumannEntropy (hU.act h g ρ).1 = vonNeumannEntropy ρ.1 :=
  ρ.2.1.vonNeumannEntropy_conjStarAlgEquiv

lemma toEnsembles_actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) :
    h.toEnsembles (hU.actFinite h g ρ) = hU.act h g (h.toEnsembles ρ) := rfl

lemma finiteEntropy_actFinite (g : G) (ρ : h.FiniteEntropyEnsembles) :
    h.finiteEntropy (hU.actFinite h g ρ) = h.finiteEntropy ρ :=
  congrArg ENNReal.toReal ρ.2.1.1.vonNeumannEntropy_conjStarAlgEquiv

/-- **The theorem**, for the ensemble space `D_S(V)`: the transformation is continuous for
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

/-- A transformation of `D_S(V)` respects mixing. -/
theorem actFinite_mix (g : G) (p : I) (ρ τ : h.FiniteEntropyEnsembles) :
    hU.actFinite h g (mix p ρ τ) = mix p (hU.actFinite h g ρ) (hU.actFinite h g τ) := by
  refine h.toEnsembles_injective ?_
  exact ((hU.toEnsembles_actFinite h g _).trans ((congrArg _ (h.toEnsembles_mix p ρ τ)).trans
    (hU.act_mix h g p _ _))).trans
      (h.toEnsembles_mix p (hU.actFinite h g ρ) (hU.actFinite h g τ)).symm

end IsControlledAction

/-- **The Schrödinger equation in `V`.** Let `A` generate the unitary group `U` on `V`, and let the
operators `U(t)` be continuous on `V`, locally uniformly in `t`. Then the orbits `w(t) = U(t) v` are
differentiable for the topology of `V`, with the derivative `A w(t) / (iħ)`. -/
theorem IsGeneratedOn.hasDerivAt_orbit [CompleteSpace H] {ħ : ℝ} (hħ : ħ ≠ 0)
    {A : Module.End ℂ V} {U : StronglyContinuousUnitaryGroup H} (hA : IsGeneratedOn ħ j A U)
    (hU : IsControlledAction j X (groupEquiv U)) (h : IsStateSpace j X) {v : V} {w : ℝ → V}
    (hw : ∀ t, j (w t) = U t (j v)) (t : ℝ) {D : Module.End ℂ V} (hD : D ∈ algebra X) :
    HasDerivAt (fun s => j (D (w s))) ((Complex.I * ħ)⁻¹ • j (D (A (w t)))) t := by
  have h1 := h.hasDerivAt_apply (x := w) (y := fun s => (Complex.I * ħ)⁻¹ • A (w s)) (t₀ := t)
    (.of_forall fun s => ?_) (fun E hE => ?_) hD
  · simpa only [map_smul] using h1
  · rw [map_smul, hA.apply_apply hħ (hw s)]
    simpa only [hw] using hA.hasDerivAt s v
  · obtain ⟨C, -, M, -, hle⟩ := hU.exists_norm_le E hE t
    refine ⟨‖(Complex.I * ħ : ℂ)⁻¹‖ * (M * ‖j (C (A v))‖), hle.mono fun s hs => ?_⟩
    rw [map_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hs (A v) _ (hA.apply_apply hħ (hw s))) (norm_nonneg _)

end QuantumEnsembles
