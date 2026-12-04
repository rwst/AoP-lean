/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.WoldDecomposition
public import TauCeti.Analysis.Normed.Lp.Shift

/-!
# The pure part of an isometry is a unilateral shift

Let `T` be an isometry of a Hilbert space `E`, and let `W = (range T)ᗮ` be its *wandering subspace*.
The subspaces `T ^ n W` are mutually orthogonal, and their closed span is the pure part of the
semigroup `n ↦ T ^ n`, the orthogonal complement of `⋂ n, range (T ^ n)`. Hence
`f ↦ ∑ n, T ^ n (f n)` is a linear isometric equivalence from `ℓ²(ℕ, W)` onto the pure part, and it
carries the unilateral right shift to `T`. Together with `WoldDecomposition.lean`, where `T` is
shown to be onto on the unitary part, this is the Wold decomposition of an isometry: a unitary
operator plus a unilateral shift of multiplicity `dim W`.

## Main definitions

* `ContinuousLinearMap.wanderingSubspace T`: the orthogonal complement of the range of `T`.
* `ContinuousLinearMap.woldShiftEquiv hT`: the equivalence `ℓ²(ℕ, W) ≃ₗᵢ woldPurePart (T ^ ·)`,
  `f ↦ ∑ n, T ^ n (f n)`.

## Main results

* `ContinuousLinearMap.isIsometrySemigroup_pow`: the powers of an isometry form a semigroup of
  isometries.
* `ContinuousLinearMap.orthogonalFamily_powWandering`: the subspaces `T ^ n W` are mutually
  orthogonal.
* `ContinuousLinearMap.topologicalClosure_iSup_powWandering`: their closed span is the pure part.
* `ContinuousLinearMap.apply_woldShiftEquiv`: `T (U f) = U (rightShift f)`.
* `ContinuousLinearMap.woldPurePart_eq_top_iff`: the unitary part is zero iff `T` is a unilateral
  shift on all of `E`; then `woldShiftEquivOfPure` identifies `E` with `ℓ²(ℕ, W)`.

## References

* H. Wold, *A study in the analysis of stationary time series*, Almqvist & Wiksell, 1938.
* B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic analysis of operators on Hilbert
  space*, 2nd ed., Springer, 2010, Theorem I.1.1.
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace ENNReal lp

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace ContinuousLinearMap

variable {T : E →L[𝕜] E}

/-- The powers of an isometry form a semigroup of isometries. -/
lemma isIsometrySemigroup_pow (hT : ∀ x, ‖T x‖ = ‖x‖) :
    IsIsometrySemigroup fun n : ℕ => T ^ n where
  norm_map n x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hT, ih]
  map_add s t := pow_add T s t

variable (T) in
/-- The wandering subspace of `T`: the orthogonal complement of its range. -/
def wanderingSubspace : Submodule 𝕜 E := (LinearMap.range (T : E →ₗ[𝕜] E))ᗮ

instance [CompleteSpace E] : CompleteSpace (wanderingSubspace T) := by
  unfold wanderingSubspace; infer_instance

/-- `T ^ n` on the wandering subspace, as a linear isometry into `E`. -/
def powWandering (hT : ∀ x, ‖T x‖ = ‖x‖) (n : ℕ) : wanderingSubspace T →ₗᵢ[𝕜] E :=
  ((isIsometrySemigroup_pow hT).toLinearIsometry n).comp (wanderingSubspace T).subtypeₗᵢ

@[simp]
lemma powWandering_apply (hT : ∀ x, ‖T x‖ = ‖x‖) (n : ℕ) (w : wanderingSubspace T) :
    powWandering hT n w = (T ^ n) w := rfl

/-- A wandering vector is orthogonal to everything that `T` moves strictly further. -/
lemma inner_pow_apply_pow_add_succ_apply (hT : ∀ x, ‖T x‖ = ‖x‖) {v : E}
    (hv : v ∈ wanderingSubspace T) (i k : ℕ) (y : E) :
    ⟪(T ^ i) v, (T ^ (i + (k + 1))) y⟫_𝕜 = 0 := by
  rw [pow_add, mul_apply_eq_comp, (isIsometrySemigroup_pow hT).inner_map_map, pow_succ',
    mul_apply_eq_comp]
  exact inner_eq_zero_symm.mp (hv _ ⟨_, rfl⟩)

/-- The subspaces `T ^ n W` are mutually orthogonal. -/
theorem orthogonalFamily_powWandering (hT : ∀ x, ‖T x‖ = ‖x‖) :
    OrthogonalFamily 𝕜 (fun _ : ℕ => wanderingSubspace T) (powWandering hT) := by
  have key : ∀ i j : ℕ, i < j → ∀ v w : wanderingSubspace T,
      ⟪powWandering hT i v, powWandering hT j w⟫_𝕜 = 0 := by
    intro i j hij v w
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [powWandering_apply, powWandering_apply, add_assoc]
    exact inner_pow_apply_pow_add_succ_apply hT v.2 i k w
  intro i j hij v w
  rcases hij.lt_or_gt with h | h
  · exact key i j h v w
  · exact inner_eq_zero_symm.mp (key j i h w v)

/-- `T ^ n W` lies in the pure part. -/
lemma pow_apply_mem_woldPurePart (hT : ∀ x, ‖T x‖ = ‖x‖) {w : E}
    (hw : w ∈ wanderingSubspace T) (n : ℕ) : (T ^ n) w ∈ woldPurePart fun m : ℕ => T ^ m := by
  intro u hu
  obtain ⟨y, rfl⟩ := (Submodule.mem_iInf _ |>.mp hu) (n + (0 + 1))
  exact inner_eq_zero_symm.mp (inner_pow_apply_pow_add_succ_apply hT hw n 0 y)

/-- A vector orthogonal to every `T ^ n W` lies in the range of every `T ^ n`. -/
lemma mem_woldUnitaryPart_of_orthogonal [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) {x : E}
    (hx : x ∈ (⨆ n, LinearMap.range (powWandering hT n).toLinearMap)ᗮ) :
    x ∈ woldUnitaryPart fun m : ℕ => T ^ m := by
  have hV := isIsometrySemigroup_pow hT
  have horth (n : ℕ) (w : wanderingSubspace T) : ⟪(T ^ n) w, x⟫_𝕜 = 0 :=
    hx _ (mem_iSup_of_mem n ⟨w, rfl⟩)
  refine Submodule.mem_iInf _ |>.mpr fun n => ?_
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih
    have hy : y ∈ (wanderingSubspace T)ᗮ := fun w hw => by
      rw [← hV.inner_map_map n]
      exact horth n ⟨w, hw⟩
    have hclosed : IsClosed (LinearMap.range (T : E →ₗ[𝕜] E) : Set E) := by
      simpa using hV.isClosed_range 1
    rw [wanderingSubspace, orthogonal_orthogonal_eq_closure,
      hclosed.submodule_topologicalClosure_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by simp [pow_succ]⟩

/-- The closed span of the subspaces `T ^ n W` is the pure part. -/
theorem topologicalClosure_iSup_powWandering [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) :
    (⨆ n, LinearMap.range (powWandering hT n).toLinearMap).topologicalClosure =
      woldPurePart fun m : ℕ => T ^ m := by
  refine le_antisymm ?_ ?_
  · refine topologicalClosure_minimal _ (iSup_le fun n => ?_) (isClosed_orthogonal _)
    rintro _ ⟨w, rfl⟩
    exact pow_apply_mem_woldPurePart hT w.2 n
  · rw [← orthogonal_orthogonal_eq_closure, woldPurePart]
    exact orthogonal_le fun x hx => mem_woldUnitaryPart_of_orthogonal hT hx

/-- `f ↦ ∑ n, T ^ n (f n)`, the linear isometry from `ℓ²(ℕ, W)` into `E`. -/
noncomputable def woldShift [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) :
    ℓ^2(ℕ, wanderingSubspace T) →ₗᵢ[𝕜] E :=
  (orthogonalFamily_powWandering hT).linearIsometry

lemma hasSum_woldShift [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (f : ℓ^2(ℕ, wanderingSubspace T)) :
    HasSum (fun n => (T ^ n) (f n : E)) (woldShift hT f) :=
  (orthogonalFamily_powWandering hT).hasSum_linearIsometry f

lemma range_woldShift [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) :
    LinearMap.range (woldShift hT).toLinearMap = woldPurePart fun m : ℕ => T ^ m := by
  rw [woldShift, (orthogonalFamily_powWandering hT).range_linearIsometry,
    topologicalClosure_iSup_powWandering]

/-- **Wold decomposition, pure part.** The linear isometric equivalence `f ↦ ∑ n, T ^ n (f n)`
from `ℓ²(ℕ, W)` onto the pure part of an isometry `T`, `W` its wandering subspace. -/
noncomputable def woldShiftEquiv [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) :
    ℓ^2(ℕ, wanderingSubspace T) ≃ₗᵢ[𝕜] woldPurePart fun m : ℕ => T ^ m :=
  (woldShift hT).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (range_woldShift hT))

@[simp]
lemma coe_woldShiftEquiv_apply [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (f : ℓ^2(ℕ, wanderingSubspace T)) : (woldShiftEquiv hT f : E) = woldShift hT f := rfl

@[simp]
lemma woldShift_single [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) (n : ℕ)
    (w : wanderingSubspace T) : woldShift hT (lp.single 2 n w) = (T ^ n) w := by
  classical
  exact (orthogonalFamily_powWandering hT).linearIsometry_apply_single w

/-- **Wold decomposition, pure part.** Under `woldShiftEquiv`, the isometry `T` is the unilateral
right shift. -/
theorem apply_woldShift [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (f : ℓ^2(ℕ, wanderingSubspace T)) :
    T (woldShift hT f) = woldShift hT (lp.rightShift 𝕜 (wanderingSubspace T) 2 f) := by
  have h₁ := T.hasSum (hasSum_woldShift hT f)
  have h₂ := (hasSum_nat_add_iff' 1).mpr
    (hasSum_woldShift hT (lp.rightShift 𝕜 (wanderingSubspace T) 2 f))
  simp only [lp.rightShift_apply_succ, Finset.range_one, Finset.sum_singleton,
    lp.rightShift_apply_zero, ZeroMemClass.coe_zero, map_zero, sub_zero] at h₂
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  rw [pow_succ', mul_apply_eq_comp]

theorem apply_woldShiftEquiv [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (f : ℓ^2(ℕ, wanderingSubspace T)) :
    T (woldShiftEquiv hT f) = woldShiftEquiv hT (lp.rightShift 𝕜 (wanderingSubspace T) 2 f) :=
  apply_woldShift hT f

/-- An isometry is a unilateral shift on all of `E` iff its unitary part is zero, that is,
iff `⋂ n, range (T ^ n) = 0`. -/
theorem woldPurePart_eq_top_iff [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖) :
    (woldPurePart fun m : ℕ => T ^ m) = ⊤ ↔ (woldUnitaryPart fun m : ℕ => T ^ m) = ⊥ := by
  rw [← (isIsometrySemigroup_pow hT).orthogonal_woldPurePart, orthogonal_eq_bot_iff]

/-- For a pure isometry, the equivalence `f ↦ ∑ n, T ^ n (f n)` of `ℓ²(ℕ, W)` with all of `E`. -/
noncomputable def woldShiftEquivOfPure [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (h : (woldUnitaryPart fun m : ℕ => T ^ m) = ⊥) : ℓ^2(ℕ, wanderingSubspace T) ≃ₗᵢ[𝕜] E :=
  (woldShiftEquiv hT).trans <| LinearIsometryEquiv.ofTop _ _ ((woldPurePart_eq_top_iff hT).mpr h)

lemma woldShiftEquivOfPure_apply [CompleteSpace E] (hT : ∀ x, ‖T x‖ = ‖x‖)
    (h : (woldUnitaryPart fun m : ℕ => T ^ m) = ⊥) (f : ℓ^2(ℕ, wanderingSubspace T)) :
    woldShiftEquivOfPure hT h f = woldShift hT f := rfl

end ContinuousLinearMap
