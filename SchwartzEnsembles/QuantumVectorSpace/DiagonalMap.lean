/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.DiagonalSpace

/-!
# A smaller space inside the space of a diagonal observable

Let `K` and `G` be diagonal observables with the values `aᵢ ≥ 0` and `gᵢ ≥ 0`, such that
`1 + aᵢ ≤ C (1 + gᵢ)ᵐ`. Then the states on which all powers of `G` are finite are among those on
which all powers of `K` are finite: `diagonalSpace g ⊆ diagonalSpace a`. This file studies the
inclusion and the restriction of operators from the larger space to the smaller one.

## Main definitions

* `diagonalMap hag`: the inclusion `diagonalSpace g → diagonalSpace a`;
* `restrictDiagonal hag T hT`: the restriction of `T`, if it is bounded in the powers of `1 + G`.

## Main results

* `continuous_diagonalMap`: the inclusion is continuous;
* `continuous_restrictDiagonal`: the restrictions are continuous;
* `closureOp_eq_of_diagonalMap`: the closure of an operator does not change if it is restricted to
  the smaller space. So restrictions of generators are generators.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles

open diagonalSpace

universe u

variable {κ : Type u} {a g : κ → ℝ}

/-- `1 + aᵢ ≤ C (1 + gᵢ)ᵐ` for some `C` and `m`: the observable with the values `a` is bounded by a
power of the one with the values `g`. -/
structure IsPowerBounded (a g : κ → ℝ) : Prop where
  nonneg_left : ∀ i, 0 ≤ a i
  nonneg_right : ∀ i, 0 ≤ g i
  exists_le : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ i, 1 + a i ≤ C * (1 + g i) ^ m

namespace IsPowerBounded

lemma exists_powerSum_le (hag : IsPowerBounded a g) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ k ψ, powerSum a k ψ ≤ ENNReal.ofReal (C ^ (2 * k)) * powerSum g (m * k) ψ := by
  obtain ⟨C, m, hC, h⟩ := hag.exists_le
  refine ⟨C, m, hC, fun k ψ => ?_⟩
  rw [powerSum, powerSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hC _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : 0 ≤ 1 + a i := by linarith [hag.nonneg_left i]
  calc (1 + a i) ^ (2 * k) ≤ (C * (1 + g i) ^ m) ^ (2 * k) := pow_le_pow_left₀ h1 (h i) _
    _ = C ^ (2 * k) * (1 + g i) ^ (2 * (m * k)) := by rw [mul_pow, ← pow_mul]; congr 2; ring

end IsPowerBounded

/-- **The inclusion** of the space of `G` in the space of `K`. -/
def diagonalMap (hag : IsPowerBounded a g) : diagonalSpace g →ₗ[ℂ] diagonalSpace a where
  toFun x := mk hag.nonneg_left (coeff x) fun k => by
    obtain ⟨C, m, -, h⟩ := hag.exists_powerSum_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (powerSum_ne_top hag.nonneg_right x _)) (h k _)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

variable (hag : IsPowerBounded a g)

@[simp] lemma coeff_diagonalMap (x : diagonalSpace g) (i : κ) :
    coeff (diagonalMap hag x) i = coeff x i := by
  simp only [diagonalMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- The inclusion does not change the state. -/
@[simp] lemma diagonalInclusion_diagonalMap (x : diagonalSpace g) :
    diagonalInclusion a (diagonalMap hag x) = diagonalInclusion g x :=
  lp.ext (funext fun i => coeff_diagonalMap hag x i)

lemma diagonalMap_injective : Function.Injective (diagonalMap hag) := fun x y h => by
  ext i
  rw [← coeff_diagonalMap hag, h, coeff_diagonalMap]

@[simp] lemma diagonalMap_basisState (i : κ) :
    diagonalMap hag (basisState g i) = basisState a i := by
  classical
  ext l
  rw [coeff_diagonalMap, coeff_basisState, coeff_basisState]

/-- **The restriction** to the space of `G` of an operator `T` on the space of `K`, if it is bounded
in the powers of `1 + G`. -/
def restrictDiagonal (T : Module.End ℂ (diagonalSpace a))
    (hT : ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ x : diagonalSpace g,
      powerSum g k (coeff (T (diagonalMap hag x))) ≤ ENNReal.ofReal C * powerSum g m (coeff x)) :
    Module.End ℂ (diagonalSpace g) where
  toFun x := mk hag.nonneg_right (coeff (T (diagonalMap hag x))) fun k => by
    obtain ⟨m, C, h⟩ := hT k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (powerSum_ne_top hag.nonneg_right x _)) (h x)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

variable {T : Module.End ℂ (diagonalSpace a)}
  (hT : ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ x : diagonalSpace g,
    powerSum g k (coeff (T (diagonalMap hag x))) ≤ ENNReal.ofReal C * powerSum g m (coeff x))

@[simp] lemma coeff_restrictDiagonal (x : diagonalSpace g) (i : κ) :
    coeff (restrictDiagonal hag T hT x) i = coeff (T (diagonalMap hag x)) i := by
  simp only [restrictDiagonal, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- The restriction is given by the same operator. -/
@[simp] lemma diagonalMap_restrictDiagonal (x : diagonalSpace g) :
    diagonalMap hag (restrictDiagonal hag T hT x) = T (diagonalMap hag x) := by
  ext i
  rw [coeff_diagonalMap, coeff_restrictDiagonal]

variable [Countable κ]

/-- **The inclusion is continuous.** -/
theorem continuous_diagonalMap :
    Continuous[topology (core (diagonalInclusion g)) fun _ : Unit => diagonalOp g,
      topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a] (diagonalMap hag) := by
  let := topology (core (diagonalInclusion g)) fun _ : Unit => diagonalOp g
  let := topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
  have hp := withSeminorms (core (diagonalInclusion g)) fun _ : Unit => diagonalOp g
  have hq := withSeminorms (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
  refine WithSeminorms.continuous_of_isBounded hp hq (diagonalMap hag) fun A => ?_
  obtain ⟨k, D, hD, hk⟩ := (isFullGenerator_diagonal hag.nonneg_left).exists_norm_le_pow
    isStateSpace_diagonal A.2
  obtain ⟨C, m, hC, h⟩ := hag.exists_powerSum_le
  refine ⟨{⟨_, pow_mem one_add_mem_algebra (m * k)⟩}, ⟨D * C ^ k, by positivity⟩, fun x => ?_⟩
  rw [Finset.sup_singleton, Seminorm.comp_apply, seminormFamily_core_apply]
  change _ ≤ D * C ^ k * seminormFamily _ _ _ x
  rw [seminormFamily_core_apply]
  have h1 := h k (coeff (diagonalMap hag x))
  have h2 : coeff (diagonalMap hag x) = coeff x := funext (coeff_diagonalMap hag x)
  rw [← enorm_sq_one_add_pow hag.nonneg_left, h2, ← enorm_sq_one_add_pow hag.nonneg_right,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  refine (hk _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  refine le_of_sq_le_sq (h3.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm k 2]

/-- **The restrictions are continuous.** -/
theorem continuous_restrictDiagonal :
    letI := topology (core (diagonalInclusion g)) fun _ : Unit => diagonalOp g
    Continuous (restrictDiagonal hag T hT) := by
  refine continuous_of_powerSum_le hag.nonneg_right fun k => ?_
  obtain ⟨m, C, h⟩ := hT k
  refine ⟨m, C, fun x => ?_⟩
  rw [show coeff (restrictDiagonal hag T hT x) = _ from funext (coeff_restrictDiagonal hag hT x)]
  exact h x

include hag in
/-- **The closure of an operator is the closure of its restriction** to the smaller space, if the
operator is continuous on the larger one. -/
theorem closureOp_eq_of_diagonalMap {S : Module.End ℂ (diagonalSpace g)}
    (hST : ∀ x, diagonalMap hag (S x) = T (diagonalMap hag x)) (hTc :
      letI := topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
      Continuous T) :
    closureOp (diagonalInclusion g) (diagonalInclusion g ∘ₗ S) =
      closureOp (diagonalInclusion a) (diagonalInclusion a ∘ₗ T) := by
  have hr : ∀ x : diagonalSpace g, diagonalInclusion g (S x) =
      diagonalInclusion a (T (diagonalMap hag x)) := fun x => by
    rw [← diagonalInclusion_diagonalMap hag, hST]
  unfold closureOp
  congr 1
  refine le_antisymm (Submodule.topologicalClosure_mono ?_) ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨diagonalMap hag x, ?_⟩
    simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply, hr,
      diagonalInclusion_diagonalMap]
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x, rfl⟩
    -- the finite combinations of the basis states are dense
    have h1 := tendsto_sum_basisState hag.nonneg_left x
    have h2 := (@Continuous.tendsto _ _ (_) (_) _ hTc x).comp h1
    have h3 := (tendsto_topology_iff.1 h1 1 (one_mem _)).prodMk_nhds
      (tendsto_topology_iff.1 h2 1 (one_mem _))
    refine mem_closure_of_tendsto h3 (.of_forall fun s => ?_)
    refine ⟨∑ i ∈ s, coeff x i • basisState g i, ?_⟩
    have h4 : diagonalMap hag (∑ i ∈ s, coeff x i • basisState g i) =
        ∑ i ∈ s, coeff x i • basisState a i := by
      simp only [map_sum, map_smul, diagonalMap_basisState]
    simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply, hr,
      one_apply_eq_self, Function.comp_apply, ← diagonalInclusion_diagonalMap hag, h4]

end QuantumEnsembles
