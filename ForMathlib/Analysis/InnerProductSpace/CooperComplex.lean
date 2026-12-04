/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.Cooper
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Cooper's theorem for complex Hilbert spaces

TauCeti's C₀-semigroups are real-linear. On a complex Hilbert space `H` a semigroup `S` of
isometries is complex-linear when every `S t` commutes with complex scalars
(`StronglyContinuousSemigroup.IsComplexLinear`), as the evolutions of quantum mechanics are.
Cooper's theorem in `Cooper.lean` applies to `H` as a real Hilbert space, through
`InnerProductSpace.complexToReal`, and gives a real-linear unitary. This file shows that it is
complex-linear.

Then the cogenerator is complex-linear (`complexCogenerator`), so its wandering subspace `W` and the
pure part of `S` are complex subspaces; the real and the complex orthogonal complement of a
complex subspace coincide (`mem_orthogonal_restrictScalars_iff`). Cooper's unitary is
`f ↦ ∑ n, ℓₙ ⊗ fₙ` after `x ↦ (fₙ)` with `x = ∑ n, Tⁿ fₙ`; since `T` commutes with complex
scalars and the Laguerre functions `ℓₙ` are real-valued, it commutes with complex scalars too
(`cooperMapR_smul`).

## Main definitions

* `CooperModel.halfLineLpC K`: `L²((0, ∞); K)` for a complex Hilbert space `K`, as a complex
  subspace of `L²(ℝ; K)`.
* `StronglyContinuousSemigroup.complexCogenerator`: the cogenerator as a complex-linear map.
* `StronglyContinuousSemigroup.cooperEquivC`: the complex-linear unitary from the pure part onto
  `L²((0, ∞); W)`.

## Main results

* `StronglyContinuousSemigroup.cogenerator_smul_of_isComplexLinear`: the cogenerator of a
  complex-linear semigroup is complex-linear.
* `StronglyContinuousSemigroup.cooperEquivC_apply`: **Cooper's theorem, complex form**: the
  unitary carries `S t` to translation by `t`.

## References

* J. L. B. Cooper, *One-parameter semigroups of isometric operators in Hilbert space*,
  Ann. of Math. 48 (1947), 827–842.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Section III.9.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal lp

namespace CooperModel

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `L²((0, ∞); K)` for a complex Hilbert space `K`, as the complex subspace of `L²(ℝ; K)` of
functions vanishing on `(-∞, 0]`. -/
def halfLineLpC : Submodule ℂ (Lp K 2 (volume : Measure ℝ)) where
  carrier := {f | ∀ᵐ x, x ∉ Ioi (0 : ℝ) → f x = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx h hx
    rw [h, Pi.add_apply, hfx hx, hgx hx, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero K 2 (volume : Measure ℝ)] with x h _
    rw [h, Pi.zero_apply]
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x hfx h hx
    rw [h, Pi.smul_apply, hfx hx, smul_zero]

variable {K} in
lemma mem_halfLineLpC {f : Lp K 2 (volume : Measure ℝ)} :
    f ∈ halfLineLpC K ↔ ∀ᵐ x, x ∉ Ioi (0 : ℝ) → f x = 0 := Iff.rfl

/-- Pointwise postcomposition with a linear isometry commutes with translation. -/
lemma compLpₗᵢ_translateLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (h : ℝ)
    (u : Lp E 2 (volume : Measure ℝ)) :
    e.compLpₗᵢ 2 volume (volume.translateLp 2 h u) =
      volume.translateLp 2 h (e.compLpₗᵢ 2 volume u) := by
  apply Lp.ext
  filter_upwards [LinearIsometryEquiv.coeFn_compLpₗᵢ e (volume.translateLp 2 h u),
    Measure.coeFn_translateLp (mu := volume) h u,
    Measure.coeFn_translateLp (mu := volume) h (e.compLpₗᵢ 2 volume u),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (LinearIsometryEquiv.coeFn_compLpₗᵢ e u)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4.symm

end CooperModel

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open CooperModel ContinuousLinearMap

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X}

omit [CompleteSpace X] in
lemma resolvent_smul_of_isComplexLinear (hC : S.IsComplexLinear) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (lambda : ℝ) (hlam : ω < lambda) (c : ℂ) (x : X) :
    S.resolvent hb lambda hlam (c • x) = c • S.resolvent hb lambda hlam x := by
  rw [resolvent_apply, resolvent_apply, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [hC.realOperator_map_smul]
  rw [smul_comm]

omit [CompleteSpace X] in
/-- The cogenerator of a complex-linear semigroup is complex-linear. -/
lemma cogenerator_smul_of_isComplexLinear (hC : S.IsComplexLinear) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (c : ℂ) (x : X) :
    S.cogenerator hb hω (c • x) = c • S.cogenerator hb hω x := by
  rw [cogenerator_apply, cogenerator_apply, resolvent_smul_of_isComplexLinear hC, smul_sub,
    smul_comm (2 : ℝ) c]

/-- The cogenerator of a complex-linear semigroup, as a complex-linear map. -/
noncomputable def complexCogenerator (S : StronglyContinuousSemigroup X)
    (hC : S.IsComplexLinear) {ω M : ℝ} (hb : S.HasGrowthBound ω M) (hω : ω < 1) :
    X →L[ℂ] X where
  toFun := S.cogenerator hb hω
  map_add' := _root_.map_add _
  map_smul' := cogenerator_smul_of_isComplexLinear hC hb hω
  cont := (S.cogenerator hb hω).continuous

omit [CompleteSpace X] in
@[simp]
lemma complexCogenerator_apply (hC : S.IsComplexLinear) {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hω : ω < 1) (x : X) : S.complexCogenerator hC hb hω x = S.cogenerator hb hω x := rfl

end Normed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] InnerProductSpace.complexToReal

omit [CompleteSpace H] in
/-- The real orthogonal complement of a complex subspace is its complex orthogonal complement. -/
lemma mem_orthogonal_restrictScalars_iff (A : Submodule ℂ H) (x : H) :
    x ∈ (A.restrictScalars ℝ)ᗮ ↔ x ∈ Aᗮ := by
  simp only [Submodule.mem_orthogonal, Submodule.restrictScalars_mem]
  constructor
  · intro h a ha
    have h1 : (⟪a, x⟫_ℂ).re = 0 := h a ha
    have h2 : (⟪Complex.I • a, x⟫_ℂ).re = 0 := h _ (A.smul_mem _ ha)
    rw [inner_smul_left] at h2
    apply Complex.ext
    · exact h1
    · simpa using h2
  · intro h a ha
    change (⟪a, x⟫_ℂ).re = 0
    rw [h a ha, Complex.zero_re]

variable {S : StronglyContinuousSemigroup H}

omit [CompleteSpace H] in
lemma restrictScalars_woldUnitaryPart (hC : S.IsComplexLinear) :
    (woldUnitaryPart fun t : ℝ≥0 => S.complexLinearOperator hC t).restrictScalars ℝ =
      woldUnitaryPart fun t : ℝ≥0 => S t := by
  ext x
  simp [woldUnitaryPart, Submodule.mem_iInf]

omit [CompleteSpace H] in
lemma mem_woldPurePart_complex_iff (hC : S.IsComplexLinear) (x : H) :
    x ∈ woldPurePart (fun t : ℝ≥0 => S.complexLinearOperator hC t) ↔
      x ∈ woldPurePart fun t : ℝ≥0 => S t := by
  rw [woldPurePart, woldPurePart, ← restrictScalars_woldUnitaryPart hC,
    mem_orthogonal_restrictScalars_iff]

omit [CompleteSpace H] in
lemma mem_wanderingSubspace_complex_iff (hC : S.IsComplexLinear) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hω : ω < 1) (x : H) :
    x ∈ wanderingSubspace (S.complexCogenerator hC hb hω) ↔
      x ∈ wanderingSubspace (S.cogenerator hb hω) := by
  have : (LinearMap.range (S.complexCogenerator hC hb hω : H →ₗ[ℂ] H)).restrictScalars ℝ =
      LinearMap.range (S.cogenerator hb hω : H →ₗ[ℝ] H) := by
    ext y
    simp
  rw [wanderingSubspace, wanderingSubspace, ← this, mem_orthogonal_restrictScalars_iff]


section Cooper

variable (hS : ∀ (t : ℝ≥0) (x : H), ‖S t x‖ = ‖x‖) (hC : S.IsComplexLinear)

omit [CompleteSpace H] in
include hC in
lemma pow_cogenerator_smul (n : ℕ) (c : ℂ) (x : H) :
    (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one ^ n) (c • x) =
      c • (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
      cogenerator_smul_of_isComplexLinear hC, ih]

omit [CompleteSpace H] in
include hC in
lemma smul_mem_wanderingSubspace (c : ℂ) {w : H}
    (hw : w ∈ wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one)) :
    c • w ∈ wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one) :=
  (mem_wanderingSubspace_complex_iff hC _ _ _).mp
    (Submodule.smul_mem _ c ((mem_wanderingSubspace_complex_iff hC _ _ _).mpr hw))

/-- The real wandering subspace, identified with the complex one. -/
noncomputable def wanderingEquiv :
    wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one) ≃ₗᵢ[ℝ]
      wanderingSubspace (S.complexCogenerator hC (hasGrowthBound_of_norm_map hS) zero_lt_one) where
  toFun w := ⟨w, (mem_wanderingSubspace_complex_iff hC _ _ w).mpr w.2⟩
  invFun w := ⟨w, (mem_wanderingSubspace_complex_iff hC _ _ w).mp w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- The real pure part, identified with the complex one. -/
noncomputable def pureEquiv :
    woldPurePart (fun t : ℝ≥0 => S.complexLinearOperator hC t) ≃ₗᵢ[ℝ]
      woldPurePart fun t : ℝ≥0 => S t where
  toFun x := ⟨x, (mem_woldPurePart_complex_iff hC x).mp x.2⟩
  invFun x := ⟨x, (mem_woldPurePart_complex_iff hC x).mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- The real-linear isometry underlying the complex form of Cooper's theorem. -/
noncomputable def cooperMapR :
    woldPurePart (fun t : ℝ≥0 => S.complexLinearOperator hC t) →ₗᵢ[ℝ]
      Lp (wanderingSubspace (S.complexCogenerator hC (hasGrowthBound_of_norm_map hS) zero_lt_one))
        2 (volume : Measure ℝ) :=
  ((wanderingEquiv hS hC).compLpₗᵢ 2 volume).toLinearIsometry.comp
    ((halfLineLp _).subtypeₗᵢ.comp ((pureEquiv hC).trans (cooperEquiv hS)).toLinearIsometry)

lemma cooperMapR_apply (x : woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t) :
    cooperMapR hS hC x = (wanderingEquiv hS hC).compLpₗᵢ 2 volume
      (cooperEquiv hS (pureEquiv hC x) : Lp _ 2 (volume : Measure ℝ)) := rfl

lemma hasSum_cogeneratorShiftEquiv
    (f : ℓ^2(ℕ, wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))) :
    HasSum (fun n => (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one ^ n) (f n : H))
      (cogeneratorShiftEquiv hS f : H) :=
  hasSum_woldShift _ f

lemma cooperEquiv_cogeneratorShiftEquiv
    (f : ℓ^2(ℕ, wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))) :
    cooperEquiv hS (cogeneratorShiftEquiv hS f) = laguerreShiftEquiv f := by
  simp [cooperEquiv]

omit [CompleteSpace H] in
lemma compLp_laguerreLp_smul (n : ℕ) (c : ℂ)
    (w : wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one)) :
    (wanderingEquiv hS hC).compLpₗᵢ 2 volume
        (laguerreLp n ⟨c • (w : H), smul_mem_wanderingSubspace hS hC c w.2⟩) =
      c • (wanderingEquiv hS hC).compLpₗᵢ 2 volume (laguerreLp n w) := by
  set w' : wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one) :=
    ⟨c • (w : H), smul_mem_wanderingSubspace hS hC c w.2⟩
  apply Lp.ext
  filter_upwards [LinearIsometryEquiv.coeFn_compLpₗᵢ (wanderingEquiv hS hC) (laguerreLp n w'),
    laguerreLp_ae n w',
    Lp.coeFn_smul c ((wanderingEquiv hS hC).compLpₗᵢ 2 volume (laguerreLp n w)),
    LinearIsometryEquiv.coeFn_compLpₗᵢ (wanderingEquiv hS hC) (laguerreLp n w),
    laguerreLp_ae n w] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, h5]
  apply Subtype.ext
  change ((Ioi (0 : ℝ)).indicator (laguerreFun n) x) • (c • (w : H)) =
    c • ((Ioi (0 : ℝ)).indicator (laguerreFun n) x • (w : H))
  rw [smul_comm]

/-- The real-linear isometry is complex-linear. -/
lemma cooperMapR_smul (c : ℂ) (x : woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t) :
    cooperMapR hS hC (c • x) = c • cooperMapR hS hC x := by
  set f := (cogeneratorShiftEquiv hS).symm (pureEquiv hC x)
  have hg : Memℓp (fun n => (⟨c • (f n : H), smul_mem_wanderingSubspace hS hC c (f n).2⟩ :
      wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one))) 2 := by
    refine memℓp_norm_iff.mp ?_
    convert (memℓp_norm_iff.mpr (lp.memℓp f)).const_mul ‖c‖ using 2 with n
    change ‖c • (f n : H)‖ = _
    rw [norm_smul]
    rfl
  set g := (⟨_, hg⟩ :
    ℓ^2(ℕ, wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS) zero_lt_one)))
  have hx : (cogeneratorShiftEquiv hS f : H) = x :=
    congrArg Subtype.val ((cogeneratorShiftEquiv hS).apply_symm_apply (pureEquiv hC x))
  have hΨ : cogeneratorShiftEquiv hS g = pureEquiv hC (c • x) := by
    apply Subtype.ext
    have h2 := (hasSum_cogeneratorShiftEquiv hS f).const_smul c
    rw [hx] at h2
    refine (hasSum_cogeneratorShiftEquiv hS g).unique (h2.congr_fun fun n => ?_)
    exact pow_cogenerator_smul hS hC n c (f n)
  set L : halfLineLp (wanderingSubspace (S.cogenerator (hasGrowthBound_of_norm_map hS)
      zero_lt_one)) →L[ℝ] Lp _ 2 (volume : Measure ℝ) :=
    ((wanderingEquiv hS hC).compLpₗᵢ 2 volume).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (halfLineLp _).subtypeL
  have h1 : cooperMapR hS hC (c • x) = L (laguerreShiftEquiv g) := by
    rw [cooperMapR_apply, ← hΨ, cooperEquiv_cogeneratorShiftEquiv]
    rfl
  have h0 : cooperMapR hS hC x = L (laguerreShiftEquiv f) := by
    rw [cooperMapR_apply, ← cooperEquiv_cogeneratorShiftEquiv,
      (cogeneratorShiftEquiv hS).apply_symm_apply]
    rfl
  rw [h1, h0]
  refine (L.hasSum (hasSum_laguerreShiftEquiv g)).unique
    (((L.hasSum (hasSum_laguerreShiftEquiv f)).const_smul c).congr_fun fun n => ?_)
  exact compLp_laguerreLp_smul hS hC n c (f n)

lemma cooperMapR_mem (x : woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t) :
    cooperMapR hS hC x ∈ halfLineLpC _ := by
  rw [cooperMapR_apply]
  refine mem_halfLineLpC.mpr ?_
  filter_upwards [LinearIsometryEquiv.coeFn_compLpₗᵢ (wanderingEquiv hS hC)
      (cooperEquiv hS (pureEquiv hC x) : Lp _ 2 (volume : Measure ℝ)),
    (cooperEquiv hS (pureEquiv hC x)).2] with y h1 h2 hy
  rw [h1, h2 hy, _root_.map_zero]

/-- The complex-linear isometry of Cooper's theorem. -/
noncomputable def cooperIsometryC :
    woldPurePart (fun t : ℝ≥0 => S.complexLinearOperator hC t) →ₗᵢ[ℂ]
      halfLineLpC (wanderingSubspace
        (S.complexCogenerator hC (hasGrowthBound_of_norm_map hS) zero_lt_one)) where
  toFun x := ⟨cooperMapR hS hC x, cooperMapR_mem hS hC x⟩
  map_add' x y := Subtype.ext (_root_.map_add (cooperMapR hS hC) x y)
  map_smul' c x := Subtype.ext (cooperMapR_smul hS hC c x)
  norm_map' x := (cooperMapR hS hC).norm_map x

lemma cooperIsometryC_surjective : Function.Surjective (cooperIsometryC hS hC) := by
  rintro ⟨y, hy⟩
  set Λ := (wanderingEquiv hS hC).compLpₗᵢ 2 (volume : Measure ℝ)
  have hu : Λ.symm y ∈ halfLineLp _ := by
    rw [LinearIsometryEquiv.compLpₗᵢ_symm]
    refine mem_halfLineLp.mpr ?_
    filter_upwards [LinearIsometryEquiv.coeFn_compLpₗᵢ (wanderingEquiv hS hC).symm y, hy]
      with z h1 h2 hz
    rw [h1, h2 hz, _root_.map_zero]
  refine ⟨(pureEquiv hC).symm ((cooperEquiv hS).symm ⟨Λ.symm y, hu⟩), Subtype.ext ?_⟩
  change cooperMapR hS hC _ = y
  rw [cooperMapR_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact Λ.apply_symm_apply y

/-- **Cooper's theorem, complex form**, the equivalence: the pure part of a complex-linear
C₀-semigroup of isometries on a complex Hilbert space is `L²((0, ∞); W)`, `W` the wandering
subspace of the cogenerator, by a complex-linear unitary. -/
noncomputable def cooperEquivC :
    woldPurePart (fun t : ℝ≥0 => S.complexLinearOperator hC t) ≃ₗᵢ[ℂ]
      halfLineLpC (wanderingSubspace
        (S.complexCogenerator hC (hasGrowthBound_of_norm_map hS) zero_lt_one)) :=
  LinearIsometryEquiv.ofSurjective (cooperIsometryC hS hC) (cooperIsometryC_surjective hS hC)

omit [CompleteSpace H] in
include hS in
lemma mem_woldPurePart_complex_apply (t : ℝ≥0)
    (x : woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t) :
    S t x ∈ woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t :=
  (mem_woldPurePart_complex_iff hC _).mpr
    ((isIsometrySemigroup hS).map_mem_woldPurePart ((mem_woldPurePart_complex_iff hC x).mp x.2) t)

/-- **Cooper's theorem, complex form.** On its pure part, a complex-linear C₀-semigroup of
isometries on a complex Hilbert space is unitarily equivalent, by a complex-linear unitary, to
the right shift on `L²((0, ∞); W)`: `S t` becomes translation by `t`. -/
theorem cooperEquivC_apply (t : ℝ≥0)
    (x : woldPurePart fun t : ℝ≥0 => S.complexLinearOperator hC t) :
    (cooperEquivC hS hC ⟨S t x, mem_woldPurePart_complex_apply hS hC t x⟩).1 =
      volume.translateLp 2 (-(t : ℝ)) (cooperEquivC hS hC x).1 := by
  change cooperMapR hS hC _ = volume.translateLp 2 (-(t : ℝ)) (cooperMapR hS hC x)
  have e1 : pureEquiv hC ⟨S t x, mem_woldPurePart_complex_apply hS hC t x⟩ =
      ⟨S t (pureEquiv hC x), (isIsometrySemigroup hS).map_mem_woldPurePart (pureEquiv hC x).2 t⟩ :=
    rfl
  rw [cooperMapR_apply, cooperMapR_apply, e1, cooperEquiv_apply, coe_rightShiftSemigroup,
    translationSemigroup_apply, compLpₗᵢ_translateLp]

end Cooper

end Hilbert

end TauCeti.Semigroups.StronglyContinuousSemigroup
