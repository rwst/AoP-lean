/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.Semigroups.Resolvent.Identity
public import TauCeti.Analysis.Semigroups.Generator.Uniqueness
public import TauCeti.Analysis.Semigroups.Similarity

/-!
# The cogenerator of a semigroup of isometries

For a C₀-semigroup `S` with growth bound `(ω, M)`, `ω < 1`, the *cogenerator* is
`T = I - 2 R(1) = I - 2 ∫₀^∞ e^{-t} S(t) dt`, where `R(1) = (I - A)⁻¹` is the Laplace-transform
resolvent of the generator `A` at `1`. With `y = R(1) x` one has `x = y - A y` and
`T x = -(y + A y)`, so `T = (A + I)(A - I)⁻¹` is the Cayley transform of `A`.

If every `S t` is an isometry of a real inner product space, then `⟪A y, y⟫ = 0` on the domain
of `A`, since `‖S t y‖²` is constant, and hence `‖y + A y‖ = ‖y - A y‖`: the cogenerator is an
isometry. This is the first step of Cooper's model of a semigroup of isometries, which runs
through the Wold decomposition of `T` (`WoldShift.lean`). A complex Hilbert space is covered
through its underlying real inner product space (`InnerProductSpace.complexToReal`).

## Main definitions

* `StronglyContinuousSemigroup.cogenerator`: the cogenerator `I - 2 R(1)`.

## Main results

* `StronglyContinuousSemigroup.hasGrowthBound_of_norm_map`: a semigroup of isometries has growth
  bound `(0, 1)`.
* `StronglyContinuousSemigroup.inner_generator_apply_self`: for a semigroup of isometries,
  `⟪A y, y⟫ = 0` on the domain.
* `StronglyContinuousSemigroup.cogenerator_apply_eq`: `T x = -(y + A y)` with `y = R(1) x`.
* `StronglyContinuousSemigroup.norm_cogenerator_apply`: the cogenerator of a semigroup of
  isometries is an isometry.
* `StronglyContinuousSemigroup.cogenerator_realOperator_comm`: `T` commutes with every `S t`.

## References

* J. L. B. Cooper, *One-parameter semigroups of isometric operators in Hilbert space*,
  Ann. of Math. 48 (1947), 827–842.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Section III.8.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal

namespace LinearPMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An operator is determined by its resolvent at a single point: the graph of `A` is
`{(R y, λ R y - y)}`. -/
theorem eq_of_isResolventAt {A B : X →ₗ.[ℝ] X} {lambda : ℝ} {R : X →L[ℝ] X}
    (hA : IsResolventAt A lambda R) (hB : IsResolventAt B lambda R) : A = B := by
  have key : ∀ {A B : X →ₗ.[ℝ] X}, IsResolventAt A lambda R → IsResolventAt B lambda R →
      A.graph ≤ B.graph := by
    intro A B hA hB p hp
    have h1 := (isResolventAt_iff_forall_mem_graph.mp hA).2 p hp
    have h2 := (isResolventAt_iff_forall_mem_graph.mp hB).1 (lambda • p.1 - p.2)
    rw [h1, sub_sub_cancel] at h2
    exact h2
  exact eq_of_eq_graph (le_antisymm (key hA hB) (key hB hA))

end LinearPMap

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A semigroup of isometries has growth bound `(0, 1)`. -/
lemma hasGrowthBound_of_norm_map {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) : S.HasGrowthBound 0 1 := by
  refine hasGrowthBound_of_bound le_rfl fun t _ => ?_
  rw [zero_mul, Real.exp_zero, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [realOperator_def, hS, one_mul]

/-- The cogenerator `I - 2 R(1)` of a C₀-semigroup with growth bound `(ω, M)`, `ω < 1`. -/
noncomputable def cogenerator (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (2 : ℝ) • S.resolvent hb 1 hω

lemma cogenerator_apply (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (x : X) :
    S.cogenerator hb hω x = x - (2 : ℝ) • S.resolvent hb 1 hω x := rfl

/-- The cogenerator determines the resolvent at `1`. -/
lemma resolvent_eq_of_cogenerator_eq {S S' : StronglyContinuousSemigroup X} {ω M ω' M' : ℝ}
    {hb : S.HasGrowthBound ω M} {hω : ω < 1} {hb' : S'.HasGrowthBound ω' M'} {hω' : ω' < 1}
    (h : S.cogenerator hb hω = S'.cogenerator hb' hω') :
    S.resolvent hb 1 hω = S'.resolvent hb' 1 hω' := by
  ext x
  have hx := DFunLike.congr_fun h x
  rw [cogenerator_apply, cogenerator_apply, sub_right_inj] at hx
  exact smul_right_injective X two_ne_zero hx

/-- The resolvent of the transported semigroup `e ∘ S ∘ e⁻¹` is `e ∘ R ∘ e⁻¹`. -/
lemma resolvent_similar_apply [CompleteSpace X] [CompleteSpace Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) {ω M ω' M' lambda : ℝ}
    (hb : S.HasGrowthBound ω M) (hlam : ω < lambda) (hb' : (S.similar e).HasGrowthBound ω' M')
    (hlam' : ω' < lambda) (y : Y) :
    (S.similar e).resolvent hb' lambda hlam' y = e (S.resolvent hb lambda hlam (e.symm y)) := by
  rw [resolvent_apply, resolvent_apply, ← ContinuousLinearEquiv.coe_coe,
    ← ContinuousLinearMap.integral_comp_comm _
      (S.integrableOn_resolvent_integrand hb lambda hlam (e.symm y))]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp

/-- The cogenerator of the transported semigroup `e ∘ S ∘ e⁻¹` is `e ∘ T ∘ e⁻¹`. -/
lemma cogenerator_similar_apply [CompleteSpace X] [CompleteSpace Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) {ω M ω' M' : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (hb' : (S.similar e).HasGrowthBound ω' M')
    (hω' : ω' < 1) (y : Y) :
    (S.similar e).cogenerator hb' hω' y = e (S.cogenerator hb hω (e.symm y)) := by
  rw [cogenerator_apply, cogenerator_apply, resolvent_similar_apply S e hb hω, map_sub,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]

variable [CompleteSpace X]

/-- `T` commutes with every `S t`. -/
lemma cogenerator_realOperator_comm (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (t : ℝ) (x : X) :
    S.cogenerator hb hω (S.realOperator t x) = S.realOperator t (S.cogenerator hb hω x) := by
  rw [cogenerator_apply, cogenerator_apply, S.resolvent_realOperator_comm, map_sub, map_smul]

/-- The cogenerator is the Cayley transform `(A + I)(A - I)⁻¹` of the generator: with
`y = R(1) x`, `T x = -(y + A y)`. -/
theorem cogenerator_apply_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (x : X) :
    S.cogenerator hb hω x = -(S.resolvent hb 1 hω x +
      S.generator ⟨S.resolvent hb 1 hω x,
        S.generator_domain ▸ S.resolvent_mem_domain hb 1 hω x⟩) := by
  have h := S.resolventRightInv hb 1 hω x
  rw [one_smul] at h
  rw [cogenerator_apply]
  nth_rewrite 1 [← h]
  module

/-- The Cayley transform on the domain: `T (y - A y) = -(y + A y)`. -/
theorem cogenerator_apply_sub_generator (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (y : S.generator.domain) :
    S.cogenerator hb hω ((y : X) - S.generator y) = -((y : X) + S.generator y) := by
  have h := (S.isResolventAt_generator hb hω).apply_smul_sub y
  rw [one_smul] at h
  rw [cogenerator_apply, h]
  module

/-- **The cogenerator determines the semigroup.** -/
theorem eq_of_cogenerator_eq {S S' : StronglyContinuousSemigroup X} {ω M ω' M' : ℝ}
    {hb : S.HasGrowthBound ω M} {hω : ω < 1} {hb' : S'.HasGrowthBound ω' M'} {hω' : ω' < 1}
    (h : S.cogenerator hb hω = S'.cogenerator hb' hω') : S = S' := by
  have hR := S.isResolventAt_generator hb hω
  rw [resolvent_eq_of_cogenerator_eq h] at hR
  exact eq_of_generator_eq (LinearPMap.eq_of_isResolventAt hR (S'.isResolventAt_generator hb' hω'))

/-- **A unitary that intertwines the cogenerators intertwines the semigroups.** For C₀-semigroups
`S` on `X` and `S'` on `Y` and a linear isometric equivalence `e : X ≃ Y` with `e T = T' e`,
`e S t = S' t e` for every `t`. -/
theorem apply_eq_of_cogenerator_comm [CompleteSpace Y] {S : StronglyContinuousSemigroup X}
    {S' : StronglyContinuousSemigroup Y} {ω M ω' M' : ℝ} (hb : S.HasGrowthBound ω M)
    (hω : ω < 1) (hb' : S'.HasGrowthBound ω' M') (hω' : ω' < 1) (e : X ≃ₗᵢ[ℝ] Y)
    (h : ∀ x, e (S.cogenerator hb hω x) = S'.cogenerator hb' hω' (e x)) (t : ℝ≥0) (x : X) :
    e (S t x) = S' t (e x) := by
  set S'' := S'.similar e.symm.toContinuousLinearEquiv
  have hb'' : S''.HasGrowthBound ω' M' := by
    refine hasGrowthBound_of_bound hb'.one_le fun t ht => ?_
    have hM : 0 ≤ M' * Real.exp (ω' * t) :=
      mul_nonneg (zero_le_one.trans hb'.one_le) (Real.exp_pos _).le
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
    rw [similar_realOperator_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map]
    exact ((S'.realOperator t).le_opNorm _).trans
      (mul_le_mul (hb'.bound t ht) (le_of_eq (by exact e.norm_map x)) (norm_nonneg _) hM)
  have hT : S.cogenerator hb hω = S''.cogenerator hb'' hω' := by
    ext x
    rw [cogenerator_similar_apply S' _ hb' hω' hb'' hω']
    simp [← h]
  have hS := eq_of_cogenerator_eq hT
  rw [hS, similar_apply_apply]
  simp

end Normed

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- For a semigroup of isometries, `⟪A y, y⟫ = 0` on the domain of the generator `A`: the
derivative at `0` of the constant `‖S t y‖²`. -/
theorem inner_generator_apply_self {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) (y : S.generator.domain) :
    ⟪S.generator y, (y : X)⟫_ℝ = 0 := by
  set v : ℝ → X := fun t => S.realOperator t y - y
  set a := S.generator y
  -- `‖y + v t‖ = ‖y‖` gives `2 ⟪y, v t⟫ + ‖v t‖² = 0`; divide by `t` and let `t → 0⁺`.
  have hq : Tendsto (fun t : ℝ => (1 / t) • v t) (𝓝[>] 0) (𝓝 a) :=
    S.generator_tendsto ⟨y, S.generator_domain ▸ y.2⟩
  have hv : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have := (S.realOperator_continuousAt_zero (y : X)).sub_const (y : X)
    simp only [realOperator_zero, ContinuousLinearMap.id_apply, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => 2 * ⟪(y : X), (1 / t) • v t⟫_ℝ + ⟪v t, (1 / t) • v t⟫_ℝ)
      (𝓝[>] 0) (𝓝 (2 * ⟪(y : X), a⟫_ℝ + ⟪(0 : X), a⟫_ℝ)) :=
    ((tendsto_const_nhds.inner hq).const_mul 2).add (hv.inner hq)
  have hzero : ∀ t, 2 * ⟪(y : X), (1 / t) • v t⟫_ℝ + ⟪v t, (1 / t) • v t⟫_ℝ = 0 := by
    intro t
    have hn : ‖(y : X) + v t‖ ^ 2 = ‖(y : X)‖ ^ 2 := by
      simp only [v, add_sub_cancel, realOperator_def, hS]
    rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq (v t)] at hn
    rw [real_inner_smul_right, real_inner_smul_right]
    linear_combination (1 / t) * hn
  simp only [hzero, inner_zero_left, add_zero] at hlim
  rw [real_inner_comm]
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

variable [CompleteSpace X]

/-- **The cogenerator of a semigroup of isometries is an isometry.** -/
theorem norm_cogenerator_apply {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hω : ω < 1) (x : X) : ‖S.cogenerator hb hω x‖ = ‖x‖ := by
  set y : S.generator.domain :=
    ⟨S.resolvent hb 1 hω x, S.generator_domain ▸ S.resolvent_mem_domain hb 1 hω x⟩
  have hx : x = (y : X) - S.generator y := by
    have h := S.resolventRightInv hb 1 hω x
    rw [one_smul] at h
    exact h.symm
  have h0 := real_inner_comm (y : X) (S.generator y) ▸ inner_generator_apply_self hS y
  rw [cogenerator_apply_eq, norm_neg]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(y : X) + S.generator y‖ ^ 2 = ‖x‖ ^ 2
  rw [hx, norm_add_sq_real, norm_sub_sq_real, h0]
  ring

end Hilbert

end TauCeti.Semigroups.StronglyContinuousSemigroup
