/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.Locality
public import FreeField.WickTheorem

/-!
# The vacuum expectation values of a free field of mass `m`

The library on axiomatic quantum field theory of the package `lean4` (see `lakefile.toml`) defines
for a mass `m`, a sign `η` and coefficient functions `C` the family of distributions
`QFT.wickMassShellW m η C`. Its member for `n` points is the sum over the pairings `P` of the
points, with the sign `η^{cross P}`, of products of the two-point function
`QFT.massShellTwoPointW m C`, one for every pair. The library proves the spectrum condition, the
covariance and the locality of this family, under conditions on `C`.

This file connects that family with fields that are operators. On a product
`(f₀ ⊗ ⋯ ⊗ f_{n-1})(x) = ∏ᵢ fᵢ(xᵢ)` of test functions the family is the sum over the pairings of
products of its values for two points (`wickMassShellW_piTensor`). With the pairing formula of
`FreeField.WickTheorem` this gives, for fields `φ(x) = B(x) + A(x)` with the relations
`WickRelations` for the sign `η = ±1`: if the mean of `φ(x) φ(y)` in the vacuum is the two-point
function of the family, then the mean of every product of fields is the family
(`WickRelations.mean_prod_eq_wickMassShellW`).

For the free scalar field `φ[F]` of `FreeField.SpacetimeField` this is the case with `η = 1`, by
the comparison of the two-point functions in `FreeField.Locality`. So, with `x⁰ = c t` and the
mass `μ = |m| c / ħ`,

`⟨Ω, φ[F₀] ⋯ φ[F_{n-1}] Ω⟩ = (ħ / (2π c)³)^{n/2} W_n(F₀ ⊗ ⋯ ⊗ F_{n-1})`,

where `W_n` is `QFT.freeKGW μ` for `n` points.

## Main definitions

* `piTensor n f`: the function `x ↦ ∏ᵢ fᵢ(xᵢ)` of `n` points;
* `minkowskiFourierOne g q`: the Fourier transform of a function of one point;
* `inMinkowski hc F`: a function `F(t, x)` in the coordinates `(c t, x)`.

## Main results

* `minkowskiFourier_piTensor`: the Fourier transform of a product is the product of the Fourier
  transforms;
* `wickMassShellW_piTensor`: the family on a product of test functions;
* `WickRelations.mean_prod_eq_wickMassShellW`: **the vacuum expectation values of a free field are
  the family `QFT.wickMassShellW m η C`**, for both signs;
* `inner_vacuum_spacetimeField_mul`: `⟨Ω, φ[F] φ[G] Ω⟩ = (ħ/2) ⟨w_F̄, w_G⟩`;
* `inner_vacuum_spacetimeField_prod`: **the vacuum expectation values of the free scalar field**.
-/

open Complex MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity WithLp QFT
open scoped InnerProductSpace SchwartzMap ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-! ### Products of test functions -/

section PiTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function 1 of no point. -/
def piTensorZero : 𝓢(Fin 0 → E, ℂ) where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k l := ⟨‖iteratedFDeriv ℝ l (fun _ : Fin 0 → E => (1 : ℂ)) 0‖, fun x => by
    rw [Subsingleton.elim x 0, norm_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ le_rfl zero_le_one)⟩

/-- The product `f₀ ⊗ ⋯ ⊗ f_{n-1}`: the function `x ↦ ∏ᵢ fᵢ(xᵢ)` of `n` points. -/
def piTensor : (n : ℕ) → (Fin n → 𝓢(E, ℂ)) → 𝓢(Fin n → E, ℂ)
  | 0, _ => piTensorZero
  | n + 1, f => compCLMOfContinuousLinearEquiv ℂ (Fin.consEquivL ℝ fun _ : Fin (n + 1) => E).symm
      (tensor (f 0) (piTensor n fun i => f i.succ))

theorem piTensor_apply : ∀ (n : ℕ) (f : Fin n → 𝓢(E, ℂ)) (x : Fin n → E),
    piTensor n f x = ∏ i, f i (x i)
  | 0, f, x => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | n + 1, f, x => by
    rw [piTensor, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, tensor_apply,
      piTensor_apply n, Fin.prod_univ_succ]
    rfl

end PiTensor

/-! ### The Fourier transform of a product -/

/-- The Fourier transform of a function of one point of space-time, with the Minkowski product:
`∫ g(y) e^{-i q·y} d⁴y`. -/
def minkowskiFourierOne (g : 𝓢(Fin 4 → ℝ, ℂ)) (q : Fin 4 → ℝ) : ℂ :=
  ∫ y : Fin 4 → ℝ, g y * cexp (-(I * (Geometry.minkowskiInner q y : ℝ)))

/-- The Fourier transform of a product is the product of the Fourier transforms. -/
theorem minkowskiFourier_piTensor (n : ℕ) (f : Fin n → 𝓢(Fin 4 → ℝ, ℂ))
    (q : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (piTensor n f) q = ∏ k, minkowskiFourierOne (f k) (q k) := by
  have h1 : ∀ x : Fin n → Fin 4 → ℝ, piTensor n f x *
      cexp (-(I * ((∑ k, Geometry.minkowskiInner (q k) (x k) : ℝ) : ℂ))) =
        ∏ k, (fun y => f k y * cexp (-(I * (Geometry.minkowskiInner (q k) y : ℝ)))) (x k) :=
    fun x => by
      rw [piTensor_apply, ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum,
        ← Finset.prod_mul_distrib]
  unfold minkowskiFourier
  simp only [h1]
  exact integral_fintype_prod_volume_eq_prod fun (k : Fin n) (y : Fin 4 → ℝ) =>
    f k y * cexp (-(I * (Geometry.minkowskiInner (q k) y : ℝ)))

/-! ### The family on a product of test functions -/

section Family

variable {κ : Type*} {m : ℝ} {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ}

/-- The two-point function on a product `g₀ ⊗ g₁`: the integral over the mass shell of the
Fourier transforms at `q` and `-q`. -/
theorem massShellTwoPointW_two_piTensor (hC : MassShellCoeffData m C) (α : Fin 2 → κ)
    (g₀ g₁ : 𝓢(Fin 4 → ℝ, ℂ)) :
    massShellTwoPointW m C hC 2 α (piTensor 2 ![g₀, g₁]) =
      ∫ q : Fin 3 → ℝ, massShellWeight m C α q *
        (minkowskiFourierOne g₀ (massShellVec m q) *
          minkowskiFourierOne g₁ (-massShellVec m q)) := by
  rw [massShellTwoPointW_two_apply]
  simp only [minkowskiFourier_piTensor, Fin.prod_univ_two, twoPointMomentum_zero,
    twoPointMomentum_one, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The family on a product of test functions** is the sum over the pairings of the products of
its values for two points:
`W_n(f₀ ⊗ ⋯ ⊗ f_{n-1}) = ∑_P η^{cross P} ∏_{(a, b) ∈ P, a < b} W₂(f_a ⊗ f_b)`. -/
theorem wickMassShellW_piTensor (η : ℂ) (hC : MassShellCoeffData m C) (n : ℕ) (α : Fin n → κ)
    (f : Fin n → 𝓢(Fin 4 → ℝ, ℂ)) :
    wickMassShellW m η C hC n α (piTensor n f) =
      wickPairingSum η (fun x y : κ × 𝓢(Fin 4 → ℝ, ℂ) =>
        massShellTwoPointW m C hC 2 ![x.1, y.1] (piTensor 2 ![x.2, y.2])) n
          fun i => (α i, f i) := by
  rw [wickMassShellW_apply, wickPairingSum]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  have h1 : ∀ p : P.Chord → Fin 3 → ℝ,
      wickChordWeight m C P α p * minkowskiFourier (piTensor n f) (P.momentum m p) =
        ∏ c : P.Chord, (fun q : Fin 3 → ℝ => massShellWeight m C ![α c.1, α (P.mate c.1)] q *
          (minkowskiFourierOne (f c.1) (massShellVec m q) *
            minkowskiFourierOne (f (P.mate c.1)) (-massShellVec m q))) (p c) := fun p => by
    rw [wickChordWeight, minkowskiFourier_piTensor,
      P.prod_univ_eq_prod_chord fun k => minkowskiFourierOne (f k) (P.momentum m p k),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [P.momentum_apply_fst, P.momentum_apply_mate]
  simp only [h1]
  refine (integral_fintype_prod_volume_eq_prod fun (c : P.Chord) (q : Fin 3 → ℝ) =>
    massShellWeight m C ![α c.1, α (P.mate c.1)] q *
      (minkowskiFourierOne (f c.1) (massShellVec m q) *
        minkowskiFourierOne (f (P.mate c.1)) (-massShellVec m q))).trans ?_
  exact Finset.prod_congr rfl fun c _ => (massShellTwoPointW_two_piTensor hC _ _ _).symm

/-- **The vacuum expectation values of a free field are the family `QFT.wickMassShellW m η C`.**
Let the fields `φ(x) = B(x) + A(x)` satisfy the relations `WickRelations` for the sign `η = ±1`.
Let the field `φ(x)` have the component `α(x)`, the test function `f(x)` and a factor `a(x)`, so
that the mean `K(x, y)` of `φ(x) φ(y)` in the vacuum is `a(x) a(y)` times the two-point function
on `f(x) ⊗ f(y)`. Then the mean of `φ(z₀) ⋯ φ(z_{n-1})` is `∏ᵢ a(zᵢ)` times the family on
`f(z₀) ⊗ ⋯ ⊗ f(z_{n-1})`. -/
theorem WickRelations.mean_prod_eq_wickMassShellW {M X : Type*} [AddCommGroup M] [Module ℂ M]
    {η : ℂ} {Ω : M} {ω : M →ₗ[ℂ] ℂ} {A B : X → Module.End ℂ M} {K : X → X → ℂ}
    (hη : η = 1 ∨ η = -1) (h : WickRelations η Ω ω A B K) (hC : MassShellCoeffData m C)
    (a : X → ℂ) (α : X → κ) (f : X → 𝓢(Fin 4 → ℝ, ℂ))
    (hK : ∀ x y, K x y = a x * a y *
      massShellTwoPointW m C hC 2 ![α x, α y] (piTensor 2 ![f x, f y]))
    (n : ℕ) (z : Fin n → X) :
    ω ((List.ofFn fun i => B (z i) + A (z i)).prod Ω) =
      (∏ i, a (z i)) *
        wickMassShellW m η C hC n (fun i => α (z i)) (piTensor n fun i => f (z i)) := by
  have h1 : K = fun x y => a x * a y *
      massShellTwoPointW m C hC 2 ![α x, α y] (piTensor 2 ![f x, f y]) :=
    funext fun x => funext fun y => hK x y
  rw [h.mean_prod hη, h1, wickPairingSum_mul, wickMassShellW_piTensor]
  rfl

end Family

/-! ### The free scalar field -/

section Scalar

variable {c m ħ : ℝ} (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

/-- The Schwartz space `𝓢(ℝ⁴)` of complex functions `F(t, x)` of the time and the position. -/
local notation "𝓢₄" => 𝓢(ℝ × EuclideanSpace ℝ (Fin 3), ℂ)

/-- The function `F(t, x)` in the coordinates `(c t, x)`. -/
def inMinkowski (F : 𝓢₄) : 𝓢(Fin 4 → ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (fromMinkowski hc) F

lemma inMinkowski_apply (F : 𝓢₄) (y : Fin 4 → ℝ) :
    inMinkowski hc F y = F (fromMinkowski hc y) := rfl

lemma pairFn_eq_piTensor (F G : 𝓢₄) :
    pairFn hc F G = piTensor 2 ![inMinkowski hc F, inMinkowski hc G] := by
  ext x
  rw [pairFn_apply, piTensor_apply, Fin.prod_univ_two]
  rfl

/-- **The relations for the free scalar field** `φ[F] = √(ħ/2) (a†(w_F) + a(w_F̄))`, with
`K(F, G) = (ħ/2) ⟨w_F̄, w_G⟩`. -/
theorem wickRelations_spacetimeField :
    WickRelations 1 (occ modeValue 0) (vacuumMean modeValue)
      (fun F : 𝓢₄ => ((√(ħ / 2) : ℝ) : ℂ) • annihilation (spacetimeState hc hm hħ (conjCLM F)))
      (fun F => ((√(ħ / 2) : ℝ) : ℂ) • creation (spacetimeState hc hm hħ F))
      fun F G => ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) *
        ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
          diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ :=
  ((wickRelations (h := modeValue)).comap fun F : 𝓢₄ =>
    (spacetimeState hc hm hħ F, spacetimeState hc hm hħ (conjCLM F))).smul
      fun _ => ((√(ħ / 2) : ℝ) : ℂ)

/-- **The mean of `φ[F] φ[G]` in the vacuum** is `(ħ/2) ⟨w_F̄, w_G⟩`. -/
theorem inner_vacuum_spacetimeField_mul (F G : 𝓢₄) :
    ⟪incl modeValue (occ modeValue 0), incl modeValue
        (spacetimeField hc hm hħ F (spacetimeField hc hm hħ G (occ modeValue 0)))⟫_ℂ =
      ((ħ / 2 : ℝ) : ℂ) * ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
        diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ := by
  have h1 := (wickRelations_spacetimeField hc hm hħ).mean_two F G
  rw [← smul_add, ← smul_add, ← ofReal_mul, Real.mul_self_sqrt (by positivity)] at h1
  exact h1

/-- **The vacuum expectation values of the free scalar field** are those of the library on
axiomatic quantum field theory: with `x⁰ = c t` and the mass `μ = |m| c / ħ`,
`⟨Ω, φ[F₀] ⋯ φ[F_{n-1}] Ω⟩ = (ħ / (2π c)³)^{n/2} W_n(F₀ ⊗ ⋯ ⊗ F_{n-1})`. -/
theorem inner_vacuum_spacetimeField_prod (n : ℕ) (F : Fin n → 𝓢₄) :
    ⟪incl modeValue (occ modeValue 0), incl modeValue
        ((List.ofFn fun i => spacetimeField hc hm hħ (F i)).prod (occ modeValue 0))⟫_ℂ =
      ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ) ^ n *
        freeKGW (inverseLength c m ħ) (inverseLength_pos hc hm hħ) n (fun _ => ())
          (piTensor n fun i => inMinkowski hc (F i)) := by
  have hμ := inverseLength_pos hc hm hħ
  have hs : ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) = ((ħ / 2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hk : ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ) *
      ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ) =
        ((ħ / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hsk : ((ħ / 2 : ℝ) : ℂ) * ((2 / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) =
      ((ħ / (c ^ 3 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    field_simp
  have hα : (fun _ : Fin 2 => ()) = ![(), ()] := Subsingleton.elim _ _
  have hK : ∀ F G : 𝓢₄, ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) *
      ⟪diagonalInclusion modeValue (spacetimeState hc hm hħ (conjCLM F)),
        diagonalInclusion modeValue (spacetimeState hc hm hħ G)⟫_ℂ =
      ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ) *
        ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ) *
          massShellTwoPointW (inverseLength c m ħ) massiveKGCoeff (massiveKGCoeff_data hμ) 2
            ![(), ()] (piTensor 2 ![inMinkowski hc F, inMinkowski hc G]) := fun F G => by
    rw [inner_spacetimeState_eq_freeKGW hc hm hħ F G, freeKGW, wickMassShellW_two hμ,
      pairFn_eq_piTensor, hα, hs, hk, ← hsk, mul_assoc]
  have h1 := (wickRelations_spacetimeField hc hm hħ).mean_prod_eq_wickMassShellW (.inl rfl)
    (massiveKGCoeff_data hμ) (fun _ => ((√(ħ / (c ^ 3 * (2 * Real.pi) ^ 3)) : ℝ) : ℂ))
    (fun _ => ()) (inMinkowski hc) hK n F
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (fun i => spacetimeField hc hm hħ (F i)) = fun i =>
      ((√(ħ / 2) : ℝ) : ℂ) • creation (spacetimeState hc hm hħ (F i)) +
        ((√(ħ / 2) : ℝ) : ℂ) • annihilation (spacetimeState hc hm hħ (conjCLM (F i))) :=
    funext fun i => by rw [spacetimeField, smul_add]
  rw [h2]
  exact h1

end Scalar

end QuantumEnsembles.FreeField
