/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz
import SchwartzEnsembles.QuantumVectorSpace.SchwartzActions

/-!
# The generators of unitary groups on the Schwartz space

Let `U(t)` be a one-parameter group of unitary operators on `L²(ℝⁿ)` that acts on `𝓢(ℝⁿ)` in the
sense of `ControlledAction`. This file shows that its generator can be read off from the derivative
at the points: if `B` is a continuous map of `𝓢(ℝⁿ)` to itself and

`d/dt (U(t) f)(x) = (B f)(x) / (iħ)` at `t = 0`, for every `x` and every `f ∈ 𝓢(ℝⁿ)`,

then `B` generates the group, and has a self-adjoint closure.

**The proof.** By the group property the derivative at the time `t` is `(B U(t) f)(x) / (iħ)`. The
functions `B U(t) f` for `|t| < δ` have a common bound that decreases faster than every power of
`|x|`, since `U(t)` is bounded on `𝓢(ℝⁿ)` locally uniformly in `t`. By the mean value theorem it
bounds the difference quotients too, so they converge in `L²`.

## Main definitions

* `IsControlledAction.toGroup`: the unitary group of an action of `ℝ`.

## Main results

* `isGeneratedOn_schwartz_of_hasDerivAt`: the criterion.
-/

open Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles
open scoped InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

/-! ### The unitary group of an action of `ℝ` -/

section Group

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- The unitary group of an action of `ℝ`. -/
def IsControlledAction.toGroup (hU : IsControlledAction j X U) (hj : DenseRange j)
    (hadd : ∀ s t x, U (s + t) x = U s (U t x)) : StronglyContinuousUnitaryGroup H where
  toFun t := (U t).toContinuousLinearEquiv
  mem_unitary t := (Unitary.linearIsometryEquiv.symm (U t)).2
  map_zero := ContinuousLinearMap.ext fun x => (U 0).injective <| by
    change U 0 (U 0 x) = U 0 x
    rw [← hadd, add_zero]
  map_add s t := ContinuousLinearMap.ext fun x => hadd s t x
  continuous_apply x := hU.continuous_apply_all hj x

lemma IsControlledAction.groupEquiv_toGroup (hU : IsControlledAction j X U) (hj : DenseRange j)
    (hadd : ∀ s t x, U (s + t) x = U s (U t x)) : groupEquiv (hU.toGroup hj hadd) = U :=
  funext fun _ => LinearIsometryEquiv.ext fun _ => rfl

end Group

/-! ### The criterion -/

variable {n : ℕ} {ħ : ℝ}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-- The values of `B U(t) f` have a common bound for small `t`, which decreases faster than any
power. -/
private lemma exists_eventually_le (hħ : ħ ≠ 0) {U : ℝ → L2 (Fin n) ≃ₗᵢ[ℂ] L2 (Fin n)}
    (hU : IsControlledAction (schwartzInclusion n) (obsN n ħ) U) {L : ℝ → 𝓢ₙ → 𝓢ₙ}
    (hL : ∀ t f, schwartzInclusion n (L t f) = U t (schwartzInclusion n f)) (B : 𝓢ₙ →L[ℂ] 𝓢ₙ)
    (f : 𝓢ₙ) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (1 + ‖x‖) ^ k * ‖B (L t f) x‖ ≤ M := by
  -- the seminorms of `B g` are bounded by finitely many seminorms of `g`
  let q : Seminorm ℝ 𝓢ₙ :=
    (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ)
  have hq : Continuous q := by
    refine Finset.sup_induction (p := fun q : Seminorm ℝ 𝓢ₙ => Continuous q) continuous_zero
      (fun p hp q hq => hp.max hq) fun m _ =>
        (schwartz_withSeminorms ℝ _ _).continuous_seminorm m
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin n)) ℂ)
    (q.comp (B.restrictScalars ℝ).toLinearMap) (hq.comp B.continuous)
  obtain ⟨A, hA, h1⟩ := exists_sup_seminorm_le (n := n) hħ s
  obtain ⟨A', -, M, -, h2⟩ := hU.exists_norm_le A hA 0
  refine ⟨2 ^ k * (C * (M * ‖schwartzInclusion n (A' f)‖)), h2.mono fun t ht x => ?_⟩
  have h3 := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl (B (L t f)) x
  rw [norm_iteratedFDeriv_zero] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ((hC (L t f)).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left ((h1 _).trans (ht f _ (hL t f))) C.2

/-- **The generator of a unitary group on the Schwartz space** is given by the derivatives of
`(U(t) f)(x)` at `t = 0`, for all `x`. -/
theorem isGeneratedOn_schwartz_of_hasDerivAt (hħ : ħ ≠ 0)
    {U : StronglyContinuousUnitaryGroup (L2 (Fin n))}
    (hU : IsControlledAction (schwartzInclusion n) (obsN n ħ) (groupEquiv U)) {L : ℝ → 𝓢ₙ → 𝓢ₙ}
    (hL : ∀ t f, schwartzInclusion n (L t f) = U t (schwartzInclusion n f)) {B : Module.End ℂ 𝓢ₙ}
    (hB : Continuous B)
    (hd : ∀ f x, HasDerivAt (fun t => L t f x) ((Complex.I * ħ)⁻¹ * B f x) 0) :
    IsGeneratedOn ħ (schwartzInclusion n) B U where
  exists_eq t f := ⟨L t f, hL t f⟩
  hasDerivAt_zero f := by
    have hinj : Function.Injective (schwartzInclusion n) :=
      injective_toLp (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume
    have h0 : L 0 f = f := hinj (by rw [hL, U.map_zero]; rfl)
    have hadd : ∀ s t, L (s + t) f = L s (L t f) := fun s t => hinj (by
      rw [hL, hL, hL, U.map_add]; rfl)
    let B' : 𝓢ₙ →L[ℂ] 𝓢ₙ := ⟨B, hB⟩
    let z : ℂ := (Complex.I * ħ)⁻¹
    -- the derivative at the time `t`
    have h1 : ∀ x t, HasDerivAt (fun t => L t f x) (z * B (L t f) x) t := fun x t => by
      have h2 := hd (L t f) x
      rw [← sub_self t] at h2
      refine (h2.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
      change L s f x = L (s - t) (L t f) x
      rw [← hadd, sub_add_cancel]
    -- the difference quotients
    let Q : ℝ → 𝓢ₙ := fun t => ((t⁻¹ : ℝ) : ℂ) • (L t f - f)
    have hQ : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, (1 + ‖x‖) ^ k * ‖Q t x‖ ≤ M :=
      fun k => by
      obtain ⟨M, hM⟩ := exists_eventually_le hħ hU hL B' f k
      obtain ⟨δ, hδ, hM⟩ := Metric.eventually_nhds_iff_ball.1 hM
      refine ⟨‖z‖ * M, eventually_nhdsWithin_iff.2 (eventually_of_mem (Metric.ball_mem_nhds 0 hδ)
        fun t ht ht0 x => ?_)⟩
      have ht0 : t ≠ 0 := ht0
      have hx : 0 < (1 + ‖x‖) ^ k := by positivity
      have h2 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => L t f x) (C := ‖z‖ * (M / (1 + ‖x‖) ^ k))
        (fun s _ => (h1 x s).hasDerivWithinAt) (fun s hs => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [le_div_iff₀' hx]
          exact hM s hs x) (Metric.mem_ball_self hδ) ht
      rw [h0, sub_zero] at h2
      have h3 : Q t x = ((t⁻¹ : ℝ) : ℂ) * (L t f x - f x) := rfl
      rw [h3, norm_mul, Complex.norm_real, norm_inv]
      have h4 : 0 < ‖t‖ := norm_pos_iff.2 ht0
      calc (1 + ‖x‖) ^ k * (‖t‖⁻¹ * ‖L t f x - f x‖)
          ≤ (1 + ‖x‖) ^ k * (‖t‖⁻¹ * (‖z‖ * (M / (1 + ‖x‖) ^ k) * ‖t‖)) := by gcongr
        _ = ‖z‖ * M := by field_simp
    have hlim := tendsto_toLp_of_eventually_le (p := 2) (by norm_num)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hQ (g := z • B f) fun x => by
        refine ((hasDerivAt_iff_tendsto_slope_zero.1 (h1 x 0)).congr fun t => ?_).trans_eq ?_
        · rw [zero_add, h0]
          change t⁻¹ • (L t f x - f x) = ((t⁻¹ : ℝ) : ℂ) * (L t f x - f x)
          rw [Complex.real_smul]
        · rw [h0]
          rfl
    refine hasDerivAt_iff_tendsto_slope_zero.2 ((hlim.congr fun t => ?_).trans_eq ?_)
    · rw [zero_add, U.map_zero, ← hL]
      change schwartzInclusion n (((t⁻¹ : ℝ) : ℂ) • (L t f - f)) =
        t⁻¹ • (schwartzInclusion n (L t f) - schwartzInclusion n f)
      rw [map_smul, map_sub, Complex.coe_smul]
      rfl
    · change 𝓝 (schwartzInclusion n (z • B f)) = _
      rw [map_smul]

end QuantumEnsembles
