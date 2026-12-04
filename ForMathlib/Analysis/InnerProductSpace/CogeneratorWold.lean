/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.Cogenerator
public import ForMathlib.Analysis.InnerProductSpace.WoldShift
public import TauCeti.Analysis.Semigroups.Restrict
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generator.Neg
public import TauCeti.Analysis.Semigroups.Group.InverseSemigroups
public import TauCeti.Analysis.Semigroups.Group.Generator

/-!
# The Wold decomposition of a semigroup of isometries through its cogenerator

Let `S` be a C₀-semigroup of isometries on a real Hilbert space, with generator `A` and
cogenerator `T = I - 2 R(1)`, an isometry (`Cogenerator.lean`). The unitary part of the powers of
`T`, `⋂ n, range (T ^ n)`, equals the unitary part of the semigroup, `⋂ t, range (S t)`, so the two
pure parts coincide. With the Wold decomposition of `T` (`WoldShift.lean`), the pure part of the
semigroup is `ℓ²(ℕ, W)`, `W = (range T)ᗮ`, with `T` acting as the unilateral shift.

Both inclusions restrict `S` to the respective unitary part, a closed invariant subspace, and use:

* if the cogenerator is onto, every `S t` is onto: `-A` is m-dissipative, since `⟪A y, y⟫ = 0`
  and `T x = -(y + A y)` with `y = R(1) x` makes `I + A` onto, so by Lumer–Phillips `-A`
  generates a semigroup, which inverts `S` (`surjective_of_surjective_cogenerator`);
* if every `S t` is onto, the cogenerator is onto: the adjoints `S t†` form the inverse semigroup
  (`adjointOfSurjective`), whose generator is `-A` by gluing the two into a group, and its
  resolvent at `1` makes `I + A` onto, hence `T` onto (`surjective_cogenerator_of_surjective`).

## Main results

* `StronglyContinuousSemigroup.woldUnitaryPart_pow_cogenerator`: the unitary parts of `T` and of
  `S` coincide; `woldPurePart_pow_cogenerator`: so do the pure parts.
* `StronglyContinuousSemigroup.cogeneratorShiftEquiv`: the pure part of `S` is `ℓ²(ℕ, W)`, and
  `cogenerator_cogeneratorShiftEquiv`: `T` is the unilateral right shift there.

## References

* J. L. B. Cooper, *One-parameter semigroups of isometric operators in Hilbert space*,
  Ann. of Math. 48 (1947), 827–842.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Sections III.8–III.9.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal lp

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A C₀-semigroup of isometries is a semigroup of isometries in the sense of the Wold
decomposition. -/
lemma isIsometrySemigroup {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) : IsIsometrySemigroup fun t : ℝ≥0 => S t where
  norm_map := hS
  map_add s t := S.map_add s t

lemma norm_restrict_apply {S : StronglyContinuousSemigroup X} {K : Submodule ℝ X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K)
    (t : ℝ≥0) (x : K) : ‖S.restrict hK t x‖ = ‖x‖ := by
  change ‖((S.restrict hK t x : K) : X)‖ = ‖(x : X)‖
  rw [coe_restrict_apply, hS]

variable [CompleteSpace X]

/-! ### Restriction to a closed invariant subspace -/

section Restrict

variable {K : Submodule ℝ X} [CompleteSpace K]

lemma coe_resolvent_restrict_apply (S : StronglyContinuousSemigroup X)
    (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K) {ω M ω' M' lambda : ℝ} (hb : S.HasGrowthBound ω M)
    (hlam : ω < lambda) (hbK : (S.restrict hK).HasGrowthBound ω' M') (hlam' : ω' < lambda)
    (x : K) :
    ((S.restrict hK).resolvent hbK lambda hlam' x : X) = S.resolvent hb lambda hlam x := by
  rw [resolvent_apply, resolvent_apply]
  change K.subtypeL _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _
    ((S.restrict hK).integrableOn_resolvent_integrand hbK lambda hlam' x)]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [coe_realOperator_restrict_apply]

lemma coe_cogenerator_restrict_apply (S : StronglyContinuousSemigroup X)
    (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K) {ω M ω' M' : ℝ} (hb : S.HasGrowthBound ω M)
    (hω : ω < 1) (hbK : (S.restrict hK).HasGrowthBound ω' M') (hω' : ω' < 1) (x : K) :
    ((S.restrict hK).cogenerator hbK hω' x : X) = S.cogenerator hb hω x := by
  rw [cogenerator_apply, cogenerator_apply, Submodule.coe_sub, Submodule.coe_smul,
    coe_resolvent_restrict_apply S hK hb hω]

end Restrict

/-! ### Onto cogenerator iff onto semigroup -/

/-- **If the cogenerator is onto, so is every `S t`.** By Lumer–Phillips, `-A` generates a
contraction semigroup, which is a right inverse of `S`. -/
theorem surjective_of_surjective_cogenerator {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖)
    (hT : Function.Surjective (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))
    (t : ℝ≥0) : Function.Surjective (S t) := by
  set hb := hasGrowthBound_of_norm_map hS
  have hdiss : IsDissipative (-S.generator) := by
    refine (isDissipative_iff_real_inner_nonpos _).mpr fun x => ?_
    rw [LinearPMap.neg_apply, inner_neg_left, inner_generator_apply_self hS x, neg_zero]
  have hrange : Function.Surjective
      fun x : (-S.generator).domain => (1 : ℝ) • (x : X) - (-S.generator) x := by
    intro w
    obtain ⟨z, rfl⟩ := hT w
    set y : S.generator.domain := ⟨S.resolvent hb 1 zero_lt_one z,
      S.generator_domain ▸ S.resolvent_mem_domain hb 1 zero_lt_one z⟩
    refine ⟨-y, ?_⟩
    beta_reduce
    rw [cogenerator_apply_eq, LinearPMap.neg_apply, LinearPMap.map_neg, one_smul,
      Submodule.coe_neg, neg_neg]
    exact (neg_add' _ _).symm
  have hdense : Dense ((-S.generator).domain : Set X) := by
    rw [LinearPMap.neg_domain, S.generator_domain]
    exact S.dense_domain
  obtain ⟨W, hW⟩ :=
    (hdiss.isMDissipative one_pos hrange).exists_contractionSemigroup_generator_eq hdense
  exact fun x => ⟨W t x, apply_apply_eq_self_of_generator_eq_neg hW t x⟩

section Adjoint

variable {S : StronglyContinuousSemigroup X} (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖)
  (hsurj : ∀ t, Function.Surjective (S t))
include hS hsurj

lemma apply_adjoint_apply (t : ℝ≥0) (x : X) : S t (adjoint (S t) x) = x := by
  obtain ⟨y, rfl⟩ := hsurj t x
  exact congrArg (S t) ((isIsometrySemigroup hS).adjoint_apply_apply t y)

/-- The adjoints of a C₀-semigroup of unitaries form a C₀-semigroup, its inverse. -/
noncomputable def adjointOfSurjective : StronglyContinuousSemigroup X where
  toFun t := adjoint (S t)
  map_zero' := by rw [S.map_zero, adjoint_id]
  map_add' s t := by rw [add_comm, S.map_add, adjoint_comp]
  continuousAt_zero' x := by
    have h0 : adjoint (S 0) x = x := by rw [S.map_zero, adjoint_id]; rfl
    change ContinuousAt (fun t => adjoint (S t) x) 0
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    have hc := S.continuousAt_zero x
    rw [ContinuousAt, S.map_zero_apply, tendsto_iff_norm_sub_tendsto_zero] at hc
    refine hc.congr fun t => ?_
    rw [← hS t (adjoint (S t) x - x), map_sub, apply_adjoint_apply hS hsurj, norm_sub_rev]

lemma adjointOfSurjective_apply (t : ℝ≥0) :
    adjointOfSurjective hS hsurj t = adjoint (S t) := rfl

/-- The generator of the inverse semigroup is `-A`. -/
theorem generator_adjointOfSurjective :
    (adjointOfSurjective hS hsurj).generator = -S.generator := by
  have hST : ∀ t, (S t).comp (adjointOfSurjective hS hsurj t) = ContinuousLinearMap.id ℝ X :=
    fun t => ContinuousLinearMap.ext fun x => apply_adjoint_apply hS hsurj t x
  have hTS : ∀ t, (adjointOfSurjective hS hsurj t).comp (S t) = ContinuousLinearMap.id ℝ X :=
    fun t => ContinuousLinearMap.ext fun x => (isIsometrySemigroup hS).adjoint_apply_apply t x
  have h := (S.toGroupOfInverse _ hST hTS).reflect_generator
  rwa [StronglyContinuousGroup.generator_def, StronglyContinuousGroup.generator_def,
    toGroupOfInverse_reflect_toSemigroup, toGroupOfInverse_toSemigroup] at h

/-- **If every `S t` is onto, so is the cogenerator.** The resolvent of the inverse semigroup at
`1` makes `I + A` onto. -/
theorem surjective_cogenerator_of_surjective :
    Function.Surjective (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one) := by
  set W := adjointOfSurjective hS hsurj
  have hW : ∀ (t : ℝ≥0) (x : X), ‖W t x‖ = ‖x‖ := fun t x => by
    rw [← hS t, adjointOfSurjective_apply, apply_adjoint_apply hS hsurj]
  have hR := W.isResolventAt_generator (hasGrowthBound_of_norm_map hW) zero_lt_one
  rw [generator_adjointOfSurjective] at hR
  intro x
  set u : S.generator.domain := ⟨_, hR.mem_domain x⟩
  have hu := hR.smul_sub_apply x
  rw [one_smul, LinearPMap.neg_apply, sub_neg_eq_add] at hu
  refine ⟨-((u : X) - S.generator u), ?_⟩
  rw [map_neg, cogenerator_apply_sub_generator, neg_neg]
  exact hu

end Adjoint

/-! ### The unitary and pure parts -/

/-- **The unitary parts of a C₀-semigroup of isometries and of its cogenerator coincide.** -/
theorem woldUnitaryPart_pow_cogenerator {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) :
    (woldUnitaryPart fun n : ℕ => S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one ^ n)
      = woldUnitaryPart fun t : ℝ≥0 => S t := by
  set hb := hasGrowthBound_of_norm_map hS
  set T := S.cogenerator hb zero_lt_one
  have hT : ∀ x, ‖T x‖ = ‖x‖ := norm_cogenerator_apply hS hb zero_lt_one
  have hVS := isIsometrySemigroup hS
  have hVT := ContinuousLinearMap.isIsometrySemigroup_pow hT
  have hcomm (t : ℝ≥0) (x : X) : T (S t x) = S t (T x) := by
    simpa only [realOperator_coe] using cogenerator_realOperator_comm S hb zero_lt_one t x
  have hcommpow (n : ℕ) (t : ℝ≥0) (x : X) : (T ^ n) (S t x) = S t ((T ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hcomm]
  apply le_antisymm
  · -- On the unitary part of `T`, the restricted cogenerator is onto, so every `S t` is.
    set K := woldUnitaryPart fun n : ℕ => T ^ n
    have hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K := fun t x hx => by
      simp only [K, woldUnitaryPart, Submodule.mem_iInf] at hx ⊢
      intro n
      obtain ⟨y, rfl⟩ := hx n
      exact ⟨S t y, hcommpow n t y⟩
    have : CompleteSpace K := hVT.isClosed_woldUnitaryPart.completeSpace_coe
    have hSK := norm_restrict_apply hS hK
    have hTK : Function.Surjective
        ((S.restrict hK).cogenerator (hasGrowthBound_of_norm_map hSK) zero_lt_one) := by
      intro x
      obtain ⟨y, hy, hyx⟩ := hVT.exists_mem_woldUnitaryPart x.2 1
      refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
      rw [coe_cogenerator_restrict_apply S hK hb zero_lt_one]
      simpa using hyx
    intro x hx
    refine Submodule.mem_iInf _ |>.mpr fun t => ?_
    obtain ⟨y, hy⟩ := surjective_of_surjective_cogenerator hSK hTK t ⟨x, hx⟩
    exact ⟨y, by simpa using congrArg Subtype.val hy⟩
  · -- On the unitary part of `S`, every `S t` is onto, so the restricted cogenerator is.
    set K := woldUnitaryPart fun t : ℝ≥0 => S t
    have hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K := fun t x hx => hVS.map_mem_woldUnitaryPart hx t
    have : CompleteSpace K := hVS.isClosed_woldUnitaryPart.completeSpace_coe
    have hSK := norm_restrict_apply hS hK
    have hsurj : ∀ t, Function.Surjective (S.restrict hK t) := fun t x => by
      obtain ⟨y, hy, hyx⟩ := hVS.exists_mem_woldUnitaryPart x.2 t
      exact ⟨⟨y, hy⟩, Subtype.ext (by rw [coe_restrict_apply]; exact hyx)⟩
    have hTK := surjective_cogenerator_of_surjective hSK hsurj
    have key (n : ℕ) : ∀ x ∈ K, ∃ y ∈ K, (T ^ n) y = x := by
      induction n with
      | zero => exact fun x hx => ⟨x, hx, by simp⟩
      | succ n ih =>
        intro x hx
        obtain ⟨y, hy, rfl⟩ := ih x hx
        obtain ⟨z, hz⟩ := hTK ⟨y, hy⟩
        refine ⟨z, z.2, ?_⟩
        have hz' := congrArg Subtype.val hz
        rw [coe_cogenerator_restrict_apply S hK hb zero_lt_one] at hz'
        rw [pow_succ, mul_apply_eq_comp, hz']
    intro x hx
    refine Submodule.mem_iInf _ |>.mpr fun n => ?_
    obtain ⟨y, -, hy⟩ := key n x hx
    exact ⟨y, hy⟩

/-- **The pure parts of a C₀-semigroup of isometries and of its cogenerator coincide.** -/
theorem woldPurePart_pow_cogenerator {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) :
    (woldPurePart fun n : ℕ => S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one ^ n)
      = woldPurePart fun t : ℝ≥0 => S t := by
  rw [woldPurePart, woldPurePart, woldUnitaryPart_pow_cogenerator hS]

/-! ### The shift model of the cogenerator on the pure part -/

/-- The pure part of a C₀-semigroup of isometries is `ℓ²(ℕ, W)`, `W` the wandering subspace of
its cogenerator: `f ↦ ∑ n, T ^ n (f n)`. -/
noncomputable def cogeneratorShiftEquiv {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖) :
    ℓ^2(ℕ, wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))
      ≃ₗᵢ[ℝ] woldPurePart fun t : ℝ≥0 => S t :=
  (woldShiftEquiv (norm_cogenerator_apply hS _ zero_lt_one)).trans
    (LinearIsometryEquiv.ofEq _ _ (woldPurePart_pow_cogenerator hS))

/-- On the pure part, the cogenerator is the unilateral right shift. -/
theorem cogenerator_cogeneratorShiftEquiv {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (x : X), ‖S t x‖ = ‖x‖)
    (f : ℓ^2(ℕ, wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))) :
    S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one (cogeneratorShiftEquiv hS f) =
      cogeneratorShiftEquiv hS (lp.rightShift ℝ _ 2 f) :=
  apply_woldShiftEquiv _ f

end TauCeti.Semigroups.StronglyContinuousSemigroup
