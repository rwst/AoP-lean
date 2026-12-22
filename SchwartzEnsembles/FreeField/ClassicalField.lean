/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldDynamics
public import SchwartzEnsembles.FreeField.FieldTranslationBounds

/-!
# The free scalar field: the addition of a classical field

What the field translations `W(f)` of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`, section 5) do to the field at a fixed time. Let `φ_c` and `π_c` be
real functions in `𝓢(ℝ³)`, the values of a classical field and of its rate of change, and

`f = (2ħ)^{-1/2} (ω^{1/2} φ_c + i ω^{-1/2} π_c)` (Eq. (16)).

Then `W(f)` adds the classical field to the quantum field:

`W(f)† φ(g) W(f) = φ(g) + ∫ g φ_c d³x`, `W(f)† π(g) W(f) = π(g) + ∫ g π_c d³x`.

Every one-particle state `f ∈ 𝒮` is of this form, so by Theorem 10 the classical fields that can be
added without leaving `V` are those with initial values in `𝓢(ℝ³)`.

By `U(t) W(f) = W(e^{-iωt} f) U(t)` the classical field moves by itself, and the state on top of it
as if the classical field were not there. The same holds for the changes of the inertial frame.

## Main definitions

* `classicalState c m ħ φ_c π_c`: the one-particle state `f` of Eq. (16).

## Main results

* `field_weylV`, `momentum_weylV`: `Φ(g)` and `Π(g)` are shifted by `√(2ħ) Re ⟨g, f⟩` and
  `√(2ħ) Im ⟨g, f⟩`;
* `fieldAt_weylV`, `momentumAt_weylV`: **`W(f)` adds the classical field**;
* `exists_classicalState_eq`: every `f ∈ 𝒮` is of the form (16);
* `fieldEvolution_weyl`, `fieldPoincare_weyl`: the classical field moves by itself.
-/

open Complex SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ComplexConjugate lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-! ### The shift of the fields in the mode model -/

section Mode

universe u

variable {ι : Type u} [Countable ι] {ħ : ℝ} {h : ι → ℝ} [IsBoundedBelow h]

lemma sqrt_half_mul_two (ħ : ℝ) : √(ħ / 2) * 2 = √(2 * ħ) := by
  rw [show 2 * ħ = ħ / 2 * 2 ^ 2 by ring, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_sq zero_le_two]

/-- **`W(f)† Φ(g) W(f) = Φ(g) + √(2ħ) Re ⟨g, f⟩`** on `V`. -/
theorem field_weylV (f g : OneParticle h) (ψ : FockSpace h) :
    field ħ g (weylV f ψ) = weylV f (field ħ g ψ +
      ((√(2 * ħ) * (⟪diagonalInclusion h g, diagonalInclusion h f⟫_ℂ).re : ℝ) : ℂ) • ψ) := by
  set z := ⟪diagonalInclusion h g, diagonalInclusion h f⟫_ℂ with hz
  have h1 : ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ = conj z := (inner_conj_symm _ _).symm
  have h2 : ((√(2 * ħ) * z.re : ℝ) : ℂ) = ((√(ħ / 2) : ℝ) : ℂ) * (z + conj z) := by
    rw [add_conj, ← sqrt_half_mul_two]
    push_cast
    ring
  rw [field, LinearMap.smul_apply, LinearMap.add_apply, annihilation_weylV, creation_weylV, h1,
    ← hz, ← map_add, ← map_smul, h2, LinearMap.smul_apply, LinearMap.add_apply]
  congr 1
  module

/-- **`W(f)† Π(g) W(f) = Π(g) + √(2ħ) Im ⟨g, f⟩`** on `V`. -/
theorem momentum_weylV (f g : OneParticle h) (ψ : FockSpace h) :
    momentum ħ g (weylV f ψ) = weylV f (momentum ħ g ψ +
      ((√(2 * ħ) * (⟪diagonalInclusion h g, diagonalInclusion h f⟫_ℂ).im : ℝ) : ℂ) • ψ) := by
  rw [momentum_eq_field, field_weylV, map_smul, inner_smul_left]
  congr 5
  simp

end Mode

/-! ### The classical field at a fixed time -/

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- **The one-particle state `f = (2ħ)^{-1/2} (ω^{1/2} φ_c + i ω^{-1/2} π_c)`** of the classical
field with the initial values `φ_c`, `π_c`: Eq. (16) of the note. -/
def classicalState (c m ħ : ℝ) (φc πc : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : OneParticle modeValue :=
  toOneParticle ((((√(2 * ħ))⁻¹ : ℝ) : ℂ) •
    (omegaPos c m ħ (1 / 2) φc + I • omegaPos c m ħ (-(1 / 2)) πc))

/-- The amplitude of a real mode `ωʳ g` in the classical field. -/
lemma inner_classicalState (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) {g φc πc : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hφ : ∀ x, conj (φc x) = φc x) (hπ : ∀ x, conj (πc x) = πc x) :
    ⟪diagonalInclusion modeValue (toOneParticle (omegaPos c m ħ r g)),
      diagonalInclusion modeValue (classicalState c m ħ φc πc)⟫_ℂ =
      (((√(2 * ħ))⁻¹ : ℝ) : ℂ) *
        (((∫ x, (g x).re * (omegaPos c m ħ (r + 1 / 2) φc x).re : ℝ) : ℂ) +
          I * ((∫ x, (g x).re * (omegaPos c m ħ (r + -(1 / 2)) πc x).re : ℝ) : ℂ)) := by
  rw [classicalState, inner_toOneParticle, map_smul, inner_smul_right, map_add, map_smul,
    inner_add_right, inner_smul_right, inner_omegaPos hc hm hħ, inner_omegaPos hc hm hħ,
    omegaPos_omegaPos hc hm hħ, omegaPos_omegaPos hc hm hħ,
    inner_of_real hg (conj_omegaPos hc hm hħ _ hφ), inner_of_real hg (conj_omegaPos hc hm hħ _ hπ)]

/-- **`W(f)` adds `φ_c` to the field**: `W(f)† φ(g) W(f) = φ(g) + ∫ g φ_c d³x` for real `g`. -/
theorem fieldAt_weylV (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {g φc πc : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hφ : ∀ x, conj (φc x) = φc x) (hπ : ∀ x, conj (πc x) = πc x)
    (ψ : FockSpace modeValue) :
    fieldAt c m ħ g (weylV (classicalState c m ħ φc πc) ψ) =
      weylV (classicalState c m ħ φc πc) (fieldAt c m ħ g ψ +
        ((∫ x, (g x).re * (φc x).re : ℝ) : ℂ) • ψ) := by
  have h1 : √(2 * ħ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [fieldAt, field_weylV, inner_classicalState hc hm hħ _ hg hφ hπ, neg_add_cancel,
    omegaPos_zero, re_ofReal_mul, add_re, ofReal_re, re_mul_ofReal, I_re, zero_mul, add_zero,
    mul_inv_cancel_left₀ h1]

/-- **`W(f)` adds `π_c` to the rate of change**: `W(f)† π(g) W(f) = π(g) + ∫ g π_c d³x` for real
`g`. -/
theorem momentumAt_weylV (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {g φc πc : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hφ : ∀ x, conj (φc x) = φc x) (hπ : ∀ x, conj (πc x) = πc x)
    (ψ : FockSpace modeValue) :
    momentumAt c m ħ g (weylV (classicalState c m ħ φc πc) ψ) =
      weylV (classicalState c m ħ φc πc) (momentumAt c m ħ g ψ +
        ((∫ x, (g x).re * (πc x).re : ℝ) : ℂ) • ψ) := by
  have h1 : √(2 * ħ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [momentumAt, momentum_weylV, inner_classicalState hc hm hħ _ hg hφ hπ, add_neg_cancel,
    omegaPos_zero, im_ofReal_mul, add_im, ofReal_im, im_mul_ofReal, I_im, one_mul, zero_add,
    mul_inv_cancel_left₀ h1]

/-- **Every one-particle state `f ∈ 𝒮` is that of a classical field** with real initial values in
`𝓢(ℝ³)`. -/
theorem exists_classicalState_eq (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)
    (f : OneParticle modeValue) :
    ∃ φc πc : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), (∀ x, conj (φc x) = φc x) ∧
      (∀ x, conj (πc x) = πc x) ∧ classicalState c m ħ φc πc = f := by
  obtain ⟨F, rfl⟩ := bijective_toOneParticle.surjective f
  have h1 : ((√(2 * ħ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  -- the real and the imaginary part of `√(2ħ) F`
  set s : ℂ := ((√(2 * ħ) : ℝ) : ℂ)
  have hs : conj s = s := conj_ofReal _
  set a : 𝓢₃ := (s * (1 / 2)) • (F + conjCLM F) with ha
  set b : 𝓢₃ := (s * (-I / 2)) • (F - conjCLM F) with hb
  have ha' : ∀ x, conj (a x) = a x := fun x => by
    change conj (s * (1 / 2) * (F x + conjCLM F x)) = s * (1 / 2) * (F x + conjCLM F x)
    rw [conjCLM_apply]
    simp only [map_mul, map_add, map_div₀, hs, map_one, map_ofNat, conj_conj]
    ring
  have hb' : ∀ x, conj (b x) = b x := fun x => by
    change conj (s * (-I / 2) * (F x - conjCLM F x)) = s * (-I / 2) * (F x - conjCLM F x)
    rw [conjCLM_apply]
    simp only [map_mul, map_sub, map_neg, map_div₀, hs, conj_I, map_ofNat, conj_conj]
    ring
  refine ⟨omegaPos c m ħ (-(1 / 2)) a, omegaPos c m ħ (1 / 2) b, conj_omegaPos hc hm hħ _ ha',
    conj_omegaPos hc hm hħ _ hb', congrArg toOneParticle ?_⟩
  rw [omegaPos_omegaPos hc hm hħ, omegaPos_omegaPos hc hm hħ, add_neg_cancel, neg_add_cancel,
    omegaPos_zero, omegaPos_zero, ha, hb, ofReal_inv, smul_smul]
  have h2 : I * (s * (-I / 2)) = s * (1 / 2) := by
    linear_combination (-s / 2) * I_mul_I
  rw [h2, ← smul_add, add_add_sub_cancel, smul_smul, ← two_smul ℂ F, smul_smul]
  have h3 : s⁻¹ * (s * (1 / 2)) * 2 = 1 := by field_simp
  rw [h3, one_smul]

/-! ### The motion of the classical field -/

/-- **`U(t) W(f) = W(e^{-iωt} f) U(t)`**: the classical field moves by itself, and the state on top
of it as if the classical field were not there. -/
theorem fieldEvolution_weyl (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (f : ℓ²(Fin 3 → ℕ, ℂ)) (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    fieldEvolution hc hm hħ t (weyl f x) =
      weyl (oneEvolution hc hm hħ t f) (fieldEvolution hc hm hħ t x) :=
  gamma_weylIso _ f x

/-- **`Γ(U(a, Λ)) W(f) = W(U(a, Λ) f) Γ(U(a, Λ))`**: for every inertial observer the classical field
is transformed by itself. -/
theorem fieldPoincare_weyl {μ : ℝ} (hμ : μ ≠ 0) (hħ : 0 < ħ)
    (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (f : ℓ²(Fin 3 → ℕ, ℂ)) (x : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    fieldPoincare hμ hħ g (weyl f x) =
      weyl (onePoincare hμ hħ g f) (fieldPoincare hμ hħ g x) :=
  gamma_weylIso _ f x

end QuantumEnsembles.FreeField
