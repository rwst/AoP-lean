/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.SpacetimeField
public import QFT.FreeField.WickConstruction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The free scalar field commutes at space-like distance

For `F, G ∈ 𝓢(ℝ⁴)` the commutator of the averaged fields `φ[F]`, `φ[G]` of the file
`SpacetimeField` is a number,

`[φ[F], φ[G]] = (ħ/2) (⟨w_F̄, w_G⟩ - ⟨w_Ḡ, w_F⟩)`.

Let every point `(t, x)` of the support of `F` be at space-like distance of every point `(s, y)` of
the support of `G`: `c |t - s| < |x - y|`. Then the two inner products are equal and the fields
commute on `V`. Since `φ[Ḡ]` is the adjoint of `φ[G]` on `V` and `Ḡ` has the support of `G`, the
field `φ[F]` then commutes with the adjoint of `φ[G]` too.

## The proof

That `⟨w_F̄, w_G⟩` is symmetric at space-like distance is not proved from scratch. It is taken from
the library on axiomatic quantum field theory of the package `lean4` (see `lakefile.toml`), where
`QFT.freeKG_localCommutativity` states it for the functions `QFT.freeKGW μ` of the scalar field of
mass `μ` in units with `ħ = c = 1`. This file shows that its function of two points is ours:

`⟨w_F̄, w_G⟩ = 2 (2π)⁻³ c⁻³ W₂(F ⊗ G)`, with `x⁰ = c t` and `μ = |m| c / ħ`.

Here `W₂(f) = ∫ d³q (2E(q))⁻¹ ∫ f(x₀, x₁) e^{-i q·(x₀ - x₁)} d⁴x₀ d⁴x₁` with `E(q) = √(μ² + q²)` and
`q·x = E x⁰ - q·x`, and
`ŵ_F(p) = ω(p)^{-1/2} (2πħ)^{-3/2} ∫ e^{i(ω(p) t - p·x/ħ)} F(t, x) dt d³x`. The changes of variables
are `x⁰ = c t` and `p = ħ q`, so that `ω(p) = c E(q)`.

That `(ħ/2) ⟨w_F̄, w_G⟩` is the average `⟨Ω, φ[F] φ[G] Ω⟩` in the vacuum is proved in
`FreeField.VacuumExpectation` (`inner_vacuum_spacetimeField_mul`).

## Main definitions

* `tensor F G`: the function `(a, b) ↦ F(a) G(b)`;
* `fromMinkowski hc`: the time and the position of the point with the coordinates `(c t, x)`;
* `pairFn hc F G`: `F ⊗ G` as a function of two points of space-time in these coordinates;
* `SpacelikeSeparated c A B`: every point of `A` is at space-like distance of every point of `B`.

## Main results

* `inner_spacetimeState_eq_freeKGW`: the comparison of the two functions of two points;
* `inner_spacetimeState_comm`: `⟨w_F̄, w_G⟩ = ⟨w_Ḡ, w_F⟩` at space-like distance;
* `spacetimeField_mul_sub`: the commutator of two averaged fields is a number;
* `spacetimeField_commute`: **the free scalar field commutes at space-like distance**;
* `spacetimeField_commute_conj`: it commutes with the adjoint field too.
-/

open Complex MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity WithLp
open scoped InnerProductSpace SchwartzMap ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ⁴)` of complex functions `F(t, x)` of the time and the position. -/
local notation "𝓢₄" => 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The product of two functions -/

section Tensor

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The function `(a, b) ↦ F(a) G(b)`. -/
def tensor (F : 𝓢(D, ℂ)) (G : 𝓢(E, ℂ)) : 𝓢(D × E, ℂ) :=
  prodSMul (postcompCLM (𝕜 := ℝ) Complex.reCLM F) G +
    I • prodSMul (postcompCLM (𝕜 := ℝ) Complex.imCLM F) G

lemma tensor_apply (F : 𝓢(D, ℂ)) (G : 𝓢(E, ℂ)) (z : D × E) : tensor F G z = F z.1 * G z.2 := by
  rw [tensor, add_apply, smul_apply, prodSMul_apply, prodSMul_apply, postcompCLM_apply,
    postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, real_smul, real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (F z.1)]
  ring

end Tensor

/-! ### The coordinates of space-time -/

/-- The time and the position of the point with the coordinates `(c t, x¹, x², x³)`. -/
def fromMinkowski (hc : 0 < c) : (Fin 4 → ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (c⁻¹ * y 0, toLp 2 fun i : Fin 3 => y ((0 : Fin 4).succAbove i))
      map_add' := fun y z => by
        refine Prod.ext (by simp [mul_add]) ?_
        ext i
        simp
      map_smul' := fun a y => by
        refine Prod.ext (by simp [mul_left_comm]) ?_
        ext i
        simp
      invFun := fun q => ![c * q.1, q.2 0, q.2 1, q.2 2]
      left_inv := fun y => by
        funext j
        fin_cases j <;> simp [hc.ne']
      right_inv := fun q => by
        refine Prod.ext (by simp [hc.ne']) ?_
        ext i
        fin_cases i <;> rfl }

lemma fromMinkowski_apply (hc : 0 < c) (y : Fin 4 → ℝ) :
    fromMinkowski hc y = (c⁻¹ * y 0, toLp 2 fun i : Fin 3 => y ((0 : Fin 4).succAbove i)) := rfl

/-- The change of variables `x⁰ = c t`. -/
lemma integral_comp_fromMinkowski (hc : 0 < c) (g : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ) :
    ∫ y : Fin 4 → ℝ, g (fromMinkowski hc y) =
      c * ∫ z, g z ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  let e₁ : (Fin 4 → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he₁ : MeasurePreserving e₁ volume ((volume : Measure ℝ).prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm)
  let e₂ : ℝ × EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).prodCongr (MeasurableEquiv.refl _)
  have he₂ : Measure.map e₂ ((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal c • ((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
    have h1 := Measure.map_prod_map (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (measurable_const_mul c⁻¹) measurable_id
    rw [Real.map_volume_mul_left (inv_ne_zero hc.ne'), Measure.map_id, inv_inv, abs_of_pos hc,
      Measure.prod_smul_left] at h1
    exact h1.symm
  have h2 : ∀ y, g (fromMinkowski hc y) = (fun z => g (e₂ z)) (e₁ y) := fun y => rfl
  simp only [h2]
  rw [he₁.integral_comp' fun z => g (e₂ z), ← integral_map_equiv e₂ g, he₂, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, real_smul]

/-- The integral over two points of space-time of a product. -/
lemma integral_pair (f₀ f₁ : (Fin 4 → ℝ) → ℂ) :
    ∫ x : Fin 2 → Fin 4 → ℝ, f₀ (x 0) * f₁ (x 1) = (∫ y, f₀ y) * ∫ y, f₁ y := by
  rw [← integral_prod_mul f₀ f₁]
  exact (volume_preserving_finTwoArrow (Fin 4 → ℝ)).integral_comp' fun z => f₀ z.1 * f₁ z.2

/-! ### The mass shell -/

/-- The mass as an inverse length, `μ = |m| c / ħ`. -/
def inverseLength (c m ħ : ℝ) : ℝ := |m| * c / ħ

lemma inverseLength_pos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) : 0 < inverseLength c m ħ :=
  div_pos (mul_pos (abs_pos.2 hm) hc) hħ

/-- The momentum `ħ q` of a particle with the wave vector `q`. -/
def momentumOf (ħ : ℝ) (q : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := ħ • toLp 2 q

/-- `ω(ħ q) = c √(μ² + q²)`. -/
lemma frequency_momentumOf (hc : 0 < c) (hħ : 0 < ħ) (q : Fin 3 → ℝ) :
    frequency c m ħ (momentumOf ħ q) = c * QFT.massShellEnergy (inverseLength c m ħ) q := by
  have h1 : ‖momentumOf ħ q‖ ^ 2 = ħ ^ 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
    rw [momentumOf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : c * QFT.massShellEnergy (inverseLength c m ħ) q =
      √(c ^ 2 * (inverseLength c m ħ ^ 2 + QFT.massShellSpatialSq q)) := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, QFT.massShellEnergy]
  have h3 : frequency c m ħ (momentumOf ħ q) =
      √((c ^ 2 * ‖momentumOf ħ q‖ ^ 2 + m ^ 2 * c ^ 4) / ħ ^ 2) := by
    rw [Real.sqrt_div' _ (sq_nonneg ħ), Real.sqrt_sq hħ.le]
    rfl
  rw [h2, h3, h1, inverseLength, QFT.massShellSpatialSq]
  congr 1
  have := hħ.ne'
  field_simp
  rw [sq_abs]
  ring

/-- The phase of a plane wave: `E x⁰ - q·x = ω t - p·x / ħ` with `p = ħ q` and `x⁰ = c t`. -/
lemma minkowskiInner_massShellVec (hc : 0 < c) (hħ : 0 < ħ) (q : Fin 3 → ℝ) (y : Fin 4 → ℝ) :
    Geometry.minkowskiInner (QFT.massShellVec (inverseLength c m ħ) q) y =
      frequency c m ħ (momentumOf ħ q) * (fromMinkowski hc y).1 -
        ⟪momentumOf ħ q, (fromMinkowski hc y).2⟫_ℝ / ħ := by
  rw [frequency_momentumOf hc hħ, Geometry.minkowskiInner_explicit, fromMinkowski_apply, momentumOf,
    real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
  have := hc.ne'
  have := hħ.ne'
  simp [QFT.massShellVec, Fin.succAbove]
  field_simp
  ring

/-! ### The Fourier transform on the mass shell -/

section Shell

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The plane wave `e^{i(ω(p) t - p·x/ħ)}`. -/
def planeWave (c m ħ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (z : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  cexp ((frequency c m ħ p * z.1 - ⟪p, z.2⟫_ℝ / ħ : ℝ) * I)

lemma continuous_planeWave (p : EuclideanSpace ℝ (Fin 3)) : Continuous (planeWave c m ħ p) := by
  unfold planeWave
  fun_prop

lemma norm_planeWave (p : EuclideanSpace ℝ (Fin 3)) (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ‖planeWave c m ħ p z‖ = 1 := norm_exp_ofReal_mul_I _

/-- `(2πħ)^{-3/2} ∫ e^{i(ω(p) t - p·x/ħ)} G(t, x) dt d³x`, as an integral over space-time. -/
theorem shellTransform_eq_integral_prod (G : 𝓢₄) (p : EuclideanSpace ℝ (Fin 3)) :
    shellTransform hc hm hħ G p = (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ z, planeWave c m ħ p z * G z ∂((volume : Measure ℝ).prod volume) := by
  have h1 : Integrable (fun z => planeWave c m ħ p z * G z)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
    (G.integrable (μ := (volume : Measure ℝ).prod volume)).bdd_mul (c := 1)
      (continuous_planeWave p).aestronglyMeasurable (.of_forall fun z => (norm_planeWave p z).le)
  rw [integral_prod _ h1, shellTransform_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [toMomentum_eq_integral hħ]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sliceRightCLM_apply, planeWave]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Fourier transform with the Minkowski product, at a point of the mass shell. -/
theorem integral_fromMinkowski_planeWave (G : 𝓢₄) (q : Fin 3 → ℝ) :
    (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ∫ y : Fin 4 → ℝ, G (fromMinkowski hc y) *
      cexp (I * (Geometry.minkowskiInner (QFT.massShellVec (inverseLength c m ħ) q) y : ℝ)) =
        c * shellTransform hc hm hħ G (momentumOf ħ q) := by
  have h1 : ∀ y : Fin 4 → ℝ, G (fromMinkowski hc y) *
      cexp (I * (Geometry.minkowskiInner (QFT.massShellVec (inverseLength c m ħ) q) y : ℝ)) =
        (fun z => planeWave c m ħ (momentumOf ħ q) z * G z) (fromMinkowski hc y) := fun y => by
    rw [minkowskiInner_massShellVec hc hħ, mul_comm, mul_comm I]
    rfl
  simp only [h1]
  rw [integral_comp_fromMinkowski hc fun z => planeWave c m ħ (momentumOf ħ q) z * G z,
    shellTransform_eq_integral_prod]
  ring

end Shell

/-! ### The product of two functions of space-time -/

/-- The function `(x₀, x₁) ↦ F(t₀, x₀) G(t₁, x₁)` of two points of space-time, in the coordinates
`x⁰ = c t`. -/
def pairFn (hc : 0 < c) (F G : 𝓢₄) : 𝓢(Fin 2 → Fin 4 → ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
    ((ContinuousLinearEquiv.finTwoArrow ℝ (Fin 4 → ℝ)).trans
      ((fromMinkowski hc).prodCongr (fromMinkowski hc))) (tensor F G)

lemma pairFn_apply (hc : 0 < c) (F G : 𝓢₄) (x : Fin 2 → Fin 4 → ℝ) :
    pairFn hc F G x = F (fromMinkowski hc (x 0)) * G (fromMinkowski hc (x 1)) := by
  rw [pairFn, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, tensor_apply]
  rfl

lemma pairFn_swap (hc : 0 < c) (F G : 𝓢₄) (x : Fin 2 → Fin 4 → ℝ) :
    pairFn hc G F (x ∘ Equiv.swap 0 1) = pairFn hc F G x := by
  rw [pairFn_apply, pairFn_apply, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mul_comm]

lemma tsupport_pairFn_subset (hc : 0 < c) (F G : 𝓢₄) :
    tsupport (pairFn hc F G) ⊆
      {x | fromMinkowski hc (x 0) ∈ tsupport F ∧ fromMinkowski hc (x 1) ∈ tsupport G} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · rw [Function.mem_support, pairFn_apply] at hx
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  · exact ((isClosed_tsupport _).preimage
      ((fromMinkowski hc).continuous.comp (continuous_apply 0))).inter
        ((isClosed_tsupport _).preimage ((fromMinkowski hc).continuous.comp (continuous_apply 1)))

/-! ### Comparison of the two-point functions -/

section Compare

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The Fourier transform of `F ⊗ G` at the momenta `(q, -q)` on the mass shell. -/
theorem minkowskiFourier_pairFn (F G : 𝓢₄) (q : Fin 3 → ℝ) :
    (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      QFT.minkowskiFourier (pairFn hc F G)
        (QFT.twoPointMomentum (QFT.massShellVec (inverseLength c m ħ) q)) =
      c * c * conj (shellTransform hc hm hħ (conjCLM F) (momentumOf ħ q)) *
        shellTransform hc hm hħ G (momentumOf ħ q) := by
  set P := QFT.massShellVec (inverseLength c m ħ) q
  have h1 : ∀ x : Fin 2 → Fin 4 → ℝ, pairFn hc F G x * cexp (-(I *
      ((∑ k, Geometry.minkowskiInner (QFT.twoPointMomentum P k) (x k) : ℝ) : ℂ))) =
        (fun y => conj (conjCLM F (fromMinkowski hc y) *
          cexp (I * (Geometry.minkowskiInner P y : ℝ)))) (x 0) *
        (fun y => G (fromMinkowski hc y) * cexp (I * (Geometry.minkowskiInner P y : ℝ))) (x 1) :=
    fun x => by
      have h2 : Geometry.minkowskiInner (-P) (x 1) = -Geometry.minkowskiInner P (x 1) := by
        simp only [Geometry.minkowskiInner_explicit, Pi.neg_apply]
        ring
      simp only [pairFn_apply, Fin.sum_univ_two, QFT.twoPointMomentum_zero,
        QFT.twoPointMomentum_one, h2, map_mul, conjCLM_apply, conj_conj, ← Complex.exp_conj,
        conj_I, conj_ofReal]
      push_cast
      rw [show -(I * (Geometry.minkowskiInner P (x 0) + -Geometry.minkowskiInner P (x 1) : ℂ)) =
        -I * Geometry.minkowskiInner P (x 0) + I * Geometry.minkowskiInner P (x 1) by ring,
        Complex.exp_add]
      ring
  have key : ∀ a b : ℂ, (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (conj a * b) =
        conj ((((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * a) *
          ((((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * b) := fun a b => by
    rw [map_mul, conj_ofReal]
    ring
  unfold QFT.minkowskiFourier
  simp only [h1]
  rw [integral_pair (fun y => conj (conjCLM F (fromMinkowski hc y) *
      cexp (I * (Geometry.minkowskiInner P y : ℝ))))
    (fun y => G (fromMinkowski hc y) * cexp (I * (Geometry.minkowskiInner P y : ℝ))),
    integral_conj, key, integral_fromMinkowski_planeWave hc hm hħ,
    integral_fromMinkowski_planeWave hc hm hħ, map_mul, conj_ofReal]
  ring

/-- The integral over the momenta `p = ħ q`. -/
lemma integral_momentumOf (hħ : 0 < ħ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    ∫ p, f p = ħ ^ 3 * ∫ q : Fin 3 → ℝ, f (momentumOf ħ q) := by
  have h1 : ∫ q : Fin 3 → ℝ, f (momentumOf ħ q) = ∫ p : EuclideanSpace ℝ (Fin 3), f (ħ • p) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp'
      fun p => f (ħ • p)
  rw [h1, Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    real_smul]
  have := hħ.ne'
  push_cast
  field_simp

private lemma rpow_mul_self (hħ : 0 < ħ) : (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) *
    (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) * (ħ ^ 3 * (2 * Real.pi) ^ 3) = 1 := by
  have ha : 0 < 2 * Real.pi * ħ := by positivity
  rw [← Real.rpow_add ha, show (-(3 / 2 : ℝ) + -(3 / 2)) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg ha.le, Real.rpow_natCast, mul_pow]
  field_simp

/-- **The two-point function of the free field is the one of the library on axiomatic quantum
field theory**: with `x⁰ = c t` and the mass `μ = |m| c / ħ`,
`⟨w_F̄, w_G⟩ = 2 (2π)⁻³ c⁻³ W₂(F ⊗ G)`. -/
theorem inner_spacetimeState_eq_freeKGW (F G : 𝓢₄) :
    ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
      diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ =
        ((2 / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) *
          QFT.freeKGW (inverseLength c m ħ) (inverseLength_pos hc hm hħ) 2 (fun _ => ())
            (pairFn hc F G) := by
  have hμ := inverseLength_pos hc hm hħ
  rw [← inner_fromModes hħ, spacetimeState, spacetimeState, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, QFT.freeKGW, QFT.wickMassShellW_two hμ,
    QFT.massShellTwoPointW_two_apply]
  refine (inner_toL2_toL2_eq _ _ volume).trans ?_
  rw [integral_momentumOf hħ, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hE := QFT.massShellEnergy_pos hμ q
  have hω : 0 < frequency c m ħ (momentumOf ħ q) := frequency_pos hc hm hħ _
  have h1 := minkowskiFourier_pairFn hc hm hħ F G q
  have h2 := rpow_mul_self hħ
  have h3 : frequency c m ħ (momentumOf ħ q) ^ (-(1 / 2) : ℝ) *
      frequency c m ħ (momentumOf ħ q) ^ (-(1 / 2) : ℝ) =
        (c * QFT.massShellEnergy (inverseLength c m ħ) q)⁻¹ := by
    rw [← Real.rpow_add hω, show (-(1 / 2 : ℝ) + -(1 / 2)) = -1 by norm_num, Real.rpow_neg_one,
      frequency_momentumOf hc hħ]
  simp only [RCLike.inner_apply, omegaPow_apply hc hm hħ, map_mul, conj_ofReal,
    QFT.massShellWeight, QFT.massiveKGCoeff, mul_one]
  set K : ℝ := (2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ))
  set ω : ℝ := frequency c m ħ (momentumOf ħ q) ^ (-(1 / 2) : ℝ)
  set E : ℝ := QFT.massShellEnergy (inverseLength c m ħ) q
  set X := conj (shellTransform hc hm hħ (conjCLM F) (momentumOf ħ q))
  set Y := shellTransform hc hm hħ G (momentumOf ħ q)
  set M := QFT.minkowskiFourier (pairFn hc F G)
    (QFT.twoPointMomentum (QFT.massShellVec (inverseLength c m ħ) q))
  have hK : (K : ℂ) * K ≠ 0 := by
    have : K ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact mul_ne_zero (ofReal_ne_zero.2 this) (ofReal_ne_zero.2 this)
  have h2' : (K : ℂ) * K * ((ħ : ℂ) ^ 3 * (2 * Real.pi) ^ 3) = 1 := by exact_mod_cast h2
  have h3' : (ω : ℂ) * ω = ((c : ℂ) * E)⁻¹ := by exact_mod_cast h3
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hE' : (E : ℂ) ≠ 0 := ofReal_ne_zero.2 hE.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine mul_left_cancel₀ hK ?_
  calc (K : ℂ) * K * ((ħ : ℂ) ^ 3 * (ω * Y * (ω * X)))
      = (K * K * ((ħ : ℂ) ^ 3 * (2 * Real.pi) ^ 3)) * ((ω * ω) * (X * Y)) /
          (2 * Real.pi) ^ 3 := by
        field_simp
    _ = ((c : ℂ) * E)⁻¹ * (X * Y) / (2 * Real.pi) ^ 3 := by rw [h2', h3', one_mul]
    _ = ((2 / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) * ((2 * (E : ℂ))⁻¹ * (c * c * X * Y)) := by
        push_cast
        field_simp
    _ = (K : ℂ) * K * (((2 / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) * ((2 * (E : ℂ))⁻¹ * M)) := by
        rw [← h1]
        ring

end Compare

/-! ### Locality -/

/-- Every point of `A` is at space-like distance of every point of `B`: `c |t - s| < |x - y|`. -/
def SpacelikeSeparated (c : ℝ) (A B : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, c * |a.1 - b.1| < ‖a.2 - b.2‖

lemma SpacelikeSeparated.symm {A B : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (h : SpacelikeSeparated c A B) : SpacelikeSeparated c B A := fun b hb a ha => by
  rw [abs_sub_comm, norm_sub_rev]
  exact h a ha b hb

lemma is_spacelike_sub (hc : 0 < c) {y z : Fin 4 → ℝ}
    (h : c * |(fromMinkowski hc y).1 - (fromMinkowski hc z).1| <
      ‖(fromMinkowski hc y).2 - (fromMinkowski hc z).2‖) : Geometry.is_spacelike (y - z) := by
  have h1 : c * |(fromMinkowski hc y).1 - (fromMinkowski hc z).1| = |y 0 - z 0| := by
    rw [fromMinkowski_apply, fromMinkowski_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc),
      mul_inv_cancel_left₀ hc.ne']
  have h2 : ‖(fromMinkowski hc y).2 - (fromMinkowski hc z).2‖ ^ 2 =
      (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2 + (y 3 - z 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [fromMinkowski_apply, Fin.succAbove, Real.norm_eq_abs, sq_abs]
  rw [h1] at h
  have h3 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  rw [sq_abs, h2] at h3
  rw [Geometry.is_spacelike, Geometry.minkowskiInner_explicit]
  simp only [Pi.sub_apply]
  nlinarith

section Locality

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- **The two-point function is symmetric at space-like distance**: if every point of the support
of `F` is at space-like distance of every point of the support of `G`, then
`⟨w_F̄, w_G⟩ = ⟨w_Ḡ, w_F⟩`. -/
theorem inner_spacetimeState_comm (F G : 𝓢₄)
    (hFG : SpacelikeSeparated c (tsupport F) (tsupport G)) :
    ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
      diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ =
    ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM G)),
      diagonalInclusion modeValue (spacetimeState hc hm hħ F)⟫_ℂ := by
  rw [inner_spacetimeState_eq_freeKGW, inner_spacetimeState_eq_freeKGW]
  congr 1
  have h1 := QFT.freeKG_localCommutativity (inverseLength_pos hc hm hħ) 2 0 (by norm_num)
    (fun _ => ()) (pairFn hc F G) (pairFn hc G F)
    (fun x hx => is_spacelike_sub hc
      (hFG _ (tsupport_pairFn_subset hc F G hx).1 _ (tsupport_pairFn_subset hc F G hx).2))
    (pairFn_swap hc F G)
  rw [one_mul] at h1
  exact h1

/-- The commutator of two averaged fields is a number:
`[φ[F], φ[G]] = (ħ/2) (⟨w_F̄, w_G⟩ - ⟨w_Ḡ, w_F⟩)`. -/
theorem spacetimeField_mul_sub (F G : 𝓢₄) :
    spacetimeField hc hm hħ F * spacetimeField hc hm hħ G -
      spacetimeField hc hm hħ G * spacetimeField hc hm hħ F =
        (((ħ / 2 : ℝ) : ℂ) *
          (⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
              diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ -
            ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM G)),
              diagonalInclusion modeValue (spacetimeState hc hm hħ F)⟫_ℂ)) •
          (1 : Module.End ℂ (FockSpace modeValue)) := by
  have h1 := annihilation_mul_creation (spacetimeState hc hm hħ (conjCLM F))
    (spacetimeState hc hm hħ G)
  have h2 := annihilation_mul_creation (spacetimeState hc hm hħ (conjCLM G))
    (spacetimeState hc hm hħ F)
  have h3 := annihilation_mul_annihilation (spacetimeState hc hm hħ (conjCLM F))
    (spacetimeState hc hm hħ (conjCLM G))
  have h4 := creation_mul_creation (spacetimeState hc hm hħ F) (spacetimeState hc hm hħ G)
  have h6 : ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) = ((ħ / 2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  set a := annihilation (spacetimeState hc hm hħ (conjCLM F))
  set b := creation (spacetimeState hc hm hħ F)
  set a' := annihilation (spacetimeState hc hm hħ (conjCLM G))
  set b' := creation (spacetimeState hc hm hħ G)
  set s : ℂ := ((√(ħ / 2) : ℝ) : ℂ)
  have e1 : a * a' - a' * a = 0 := sub_eq_zero.2 h3
  have e2 : b * b' - b' * b = 0 := sub_eq_zero.2 h4
  have h5 : (s • (b + a)) * (s • (b' + a')) - (s • (b' + a')) * (s • (b + a)) =
      (s * s) • ((a * b' - b' * a) - (a' * b - b * a') + (a * a' - a' * a) +
        (b * b' - b' * b)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
    module
  rw [spacetimeField, spacetimeField, h5, e1, e2, add_zero, add_zero, h1, h2, ← h6]
  module

/-- **The free scalar field commutes at space-like distance**: if every point of the support of
`F` is at space-like distance of every point of the support of `G`, then
`φ[F] φ[G] = φ[G] φ[F]` on the space `V`. -/
theorem spacetimeField_commute (F G : 𝓢₄)
    (hFG : SpacelikeSeparated c (tsupport F) (tsupport G)) :
    spacetimeField hc hm hħ F * spacetimeField hc hm hħ G =
      spacetimeField hc hm hħ G * spacetimeField hc hm hħ F :=
  sub_eq_zero.1 (by
    rw [spacetimeField_mul_sub, inner_spacetimeState_comm hc hm hħ F G hFG, sub_self, mul_zero,
      zero_smul])

lemma tsupport_conjCLM (G : 𝓢₄) : tsupport (conjCLM G) = tsupport G := by
  have h1 : Function.support (conjCLM G) = Function.support G := by
    ext z
    simp [conjCLM_apply]
  rw [tsupport, tsupport, h1]

/-- **The field commutes with the adjoint field at space-like distance**: `φ[Ḡ]` is the adjoint
of `φ[G]` on `V` (`inner_spacetimeField_conj`), and it commutes with `φ[F]` under the same
condition. -/
theorem spacetimeField_commute_conj (F G : 𝓢₄)
    (hFG : SpacelikeSeparated c (tsupport F) (tsupport G)) :
    spacetimeField hc hm hħ F * spacetimeField hc hm hħ (conjCLM G) =
      spacetimeField hc hm hħ (conjCLM G) * spacetimeField hc hm hħ F :=
  spacetimeField_commute hc hm hħ F (conjCLM G) (by rwa [tsupport_conjCLM])

end Locality

end QuantumEnsembles.FreeField
