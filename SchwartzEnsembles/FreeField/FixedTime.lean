/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteEquiv
public import SchwartzEnsembles.FreeField.OneParticle
public import SchwartzEnsembles.FreeField.Oscillator
public import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation

/-!
# The free scalar field at a fixed time

Proposition 14 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), without the energy of the field. For a mass `m > 0` and a real
function `g ∈ 𝓢(ℝ³)` of the position, the field and its rate of change at a fixed time are

`φ(g) = Φ(ω^{-1/2} g)`, `π(g) = Π(ω^{1/2} g)` (Eq. (15)),

with `ω = √(c² p² + m² c⁴)/ħ` and `p = -iħ ∇`.

`Φ(f)` and `Π(f)` are the fields of the mode model (`SchwartzEnsembles.FreeField.Fields`). Its modes
are the Hermite functions of the position, and `f` enters by its amplitudes in these modes. So this
file also gives the map from `𝓢(ℝ³)` to the one-particle states of the mode model, and shows that it
is bijective. Lengths are in units of the length `ℓ` in `h = ℓ² p²/ħ² + x²/ℓ²`.

`φ(g)` and `π(g)` are observables on `V`: symmetric, continuous, and with self-adjoint closure. The
frequencies cancel in the commutator, `[φ(g), π(g')] = iħ ∫ g g' d³x`. This is the first equation
of (16) of the note. The two others contain the energy `H = dΓ(ħω)` of the field, which is not
diagonal in the modes and is not in the mode model. Their content for one particle is
`ω² g = -c² ∇² g + (m c²/ħ)² g` (`omegaPos_two`).

## Main definitions

* `omegaPos c m ħ r`: the operator `ωʳ` on the functions of the position;
* `toOneParticle`: the amplitudes of a function in the modes;
* `fieldAt c m ħ g = φ(g)`, `momentumAt c m ħ g = π(g)`.

## Main results

* `omegaPos_omegaPos`, `inner_omegaPos`, `conjCLM_omegaPos`: `ωʳ` maps `𝓢(ℝ³)` to itself, is
  symmetric, and maps real functions to real ones;
* `omegaPos_two`: `ω² = -c² ∇² + (m c²/ħ)²`;
* `bijective_toOneParticle`, `inner_toOneParticle`: `𝓢(ℝ³)` is the space of the one-particle states;
* `fieldAt_mul_momentumAt`, `fieldAt_mul_fieldAt`, `momentumAt_mul_momentumAt`: **the commutators at
  a fixed time**;
* `isSelfAdjoint_fieldAt`, `isSelfAdjoint_momentumAt`, `continuous_fieldAt`,
  `continuous_momentumAt`: **Proposition 14 (1)** for the fields.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity FourierTransform
open scoped InnerProductSpace SchwartzMap ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The powers of the energy, for functions of the position -/

/-- The symbol of `ωʳ`: the plane wave `e^{2πi ξ·x}` has the momentum `p = 2πħ ξ`. -/
def omegaSymbol (c m ħ r : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((frequency c m ħ ((2 * Real.pi * ħ) • ξ) ^ r : ℝ) : ℂ)

lemma hasTemperateGrowth_omegaSymbol (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) :
    (omegaSymbol c m ħ r).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp ((hasTemperateGrowth_frequency_rpow hc hm hħ r).comp
    ((2 * Real.pi * ħ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth)

/-- The operator `ωʳ` on the functions of the position. -/
def omegaPos (c m ħ r : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  fourierMultiplierCLM ℂ (omegaSymbol c m ħ r)

/-- `ωʳ ωˢ = ω^{r+s}`. -/
theorem omegaPos_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r s : ℝ) (g : 𝓢₃) :
    omegaPos c m ħ r (omegaPos c m ħ s g) = omegaPos c m ħ (r + s) g := by
  rw [omegaPos, omegaPos, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hasTemperateGrowth_omegaSymbol hc hm hħ r) (hasTemperateGrowth_omegaSymbol hc hm hħ s),
    omegaPos]
  congr 2
  funext ξ
  rw [Pi.mul_apply, omegaSymbol, omegaSymbol, omegaSymbol, ← ofReal_mul,
    ← Real.rpow_add (frequency_pos hc hm hħ _)]

lemma omegaPos_zero (g : 𝓢₃) : omegaPos c m ħ 0 g = g := by
  have h1 : omegaSymbol c m ħ 0 = fun _ => 1 := funext fun ξ => by
    rw [omegaSymbol, Real.rpow_zero, ofReal_one]
  rw [omegaPos, h1, fourierMultiplierCLM_const, one_smul]
  rfl

/-- The Fourier transform of `ωʳ g`. -/
lemma fourier_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (g : 𝓢₃)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (omegaPos c m ħ r g) ξ = omegaSymbol c m ħ r ξ * 𝓕 g ξ := by
  rw [omegaPos, fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  exact smulLeftCLM_apply_apply (hasTemperateGrowth_omegaSymbol hc hm hħ r) _ ξ

/-- `ωʳ` is symmetric. -/
theorem inner_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (f g : 𝓢₃) :
    ⟪schwartzInclusion 3 (omegaPos c m ħ r f), schwartzInclusion 3 g⟫_ℂ =
      ⟪schwartzInclusion 3 f, schwartzInclusion 3 (omegaPos c m ħ r g)⟫_ℂ := by
  have hF : ∀ f g : 𝓢₃, ⟪schwartzInclusion 3 f, schwartzInclusion 3 g⟫_ℂ =
      ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ := fun f g =>
    (inner_toL2_toL2_eq f g volume).trans (integral_inner_fourier_fourier f g).symm
  rw [hF, hF]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [fourier_omegaPos hc hm hħ, RCLike.inner_apply, map_mul, omegaSymbol, conj_ofReal]
  ring

/-- **`ωʳ` maps real functions of the position to real ones**: it commutes with the complex
conjugation. -/
theorem conjCLM_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) (g : 𝓢₃) :
    conjCLM (omegaPos c m ħ r g) = omegaPos c m ħ r (conjCLM g) := by
  have h1 : (fun ξ => conj (omegaSymbol c m ħ r (-ξ))) = omegaSymbol c m ħ r := funext fun ξ => by
    rw [omegaSymbol, smul_neg, frequency_neg, conj_ofReal, omegaSymbol]
  rw [omegaPos, fourierMultiplierCLM_conjCLM (hasTemperateGrowth_omegaSymbol hc hm hħ r), h1]

open Laplacian in
/-- **`ω² = -c² ∇² + (m c²/ħ)²`.** -/
theorem omegaPos_two (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (g : 𝓢₃) :
    omegaPos c m ħ 2 g = -((c ^ 2 : ℝ) : ℂ) • Δ g + (((m * c ^ 2 / ħ) ^ 2 : ℝ) : ℂ) • g := by
  have h1 : Δ g = -((2 * Real.pi) ^ 2 : ℝ) • fourierMultiplierCLM ℂ (‖·‖ ^ 2) g :=
    laplacian_eq_fourierMultiplierCLM g
  have h2 : ∀ ξ, 𝓕 (Δ g) ξ = (-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) * 𝓕 g ξ := fun ξ => by
    have h3 : (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2).HasTemperateGrowth :=
      Function.hasTemperateGrowth_norm_sq _
    rw [h1, FourierTransform.fourier_smul, fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, _root_.smul_apply, smulLeftCLM_apply_apply h3,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hinj : ∀ {a b : 𝓢₃}, (𝓕 a : 𝓢₃) = 𝓕 b → a = b := fun {a b} h => by
    have h3 := congrArg (fun f : 𝓢₃ => (𝓕⁻ f : 𝓢₃)) h
    simpa only [FourierTransform.fourierInv_fourier_eq] using h3
  refine hinj ?_
  ext ξ
  rw [fourier_omegaPos hc hm hħ, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, h2,
    omegaSymbol, frequency, Real.rpow_ofNat, div_pow, energy_sq, norm_smul, smul_eq_mul,
    smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have h4 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  push_cast
  field_simp

/-! ### The amplitudes in the modes -/

lemma tsum_modeValue_pow_ne_top (g : 𝓢₃) (k : ℕ) :
    ∑' α, ENNReal.ofReal (modeValue α ^ (2 * k)) * ‖hermiteCoeff α g‖ₑ ^ 2 ≠ ⊤ := by
  have h1 : ∀ α, ENNReal.ofReal (modeValue α ^ (2 * k)) * ‖hermiteCoeff α g‖ₑ ^ 2 =
      ENNReal.ofReal (2 ^ (2 * k)) *
        (ENNReal.ofReal (oscillatorEigenvalue (Fin 3) α ^ (2 * k)) * ‖hermiteCoeff α g‖ₑ ^ 2) :=
    fun α => by
      rw [modeValue_eq, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp only [h1]
  rw [ENNReal.tsum_mul_left, tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma modeValue_nonneg (k : Fin 3 → ℕ) : 0 ≤ modeValue k :=
  zero_le_three.trans (three_le_modeValue k)

/-- **The amplitudes of a function `g ∈ 𝓢(ℝ³)` in the modes**, as a one-particle state of the mode
model. -/
def toOneParticle : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →ₗ[ℂ] OneParticle modeValue where
  toFun g := diagonalSpace.mk modeValue_nonneg (fun α => hermiteCoeff α g)
    ((exists_coeff_eq_iff modeValue_nonneg _).1
      ((exists_coeff_eq_iff_pow modeValue_nonneg _).2 (tsum_modeValue_pow_ne_top g)))
  map_add' f g := by
    ext α
    rw [coeff_mk, coeff_add, coeff_mk, coeff_mk, map_add]
  map_smul' z g := by
    ext α
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_mk, map_smul, smul_eq_mul]

@[simp] lemma coeff_toOneParticle (g : 𝓢₃) (α : Fin 3 → ℕ) :
    coeff (toOneParticle g) α = hermiteCoeff α g := by
  exact coeff_mk modeValue_nonneg _ ((exists_coeff_eq_iff modeValue_nonneg _).1
    ((exists_coeff_eq_iff_pow modeValue_nonneg _).2 (tsum_modeValue_pow_ne_top g))) α

/-- The inner product of the one-particle states is that of the functions. -/
theorem inner_toOneParticle (f g : 𝓢₃) :
    ⟪diagonalInclusion modeValue (toOneParticle f), diagonalInclusion modeValue (toOneParticle g)⟫_ℂ
      = ⟪schwartzInclusion 3 f, schwartzInclusion 3 g⟫_ℂ := by
  rw [inner_eq_tsum, ← hermitePiBasis.tsum_inner_mul_inner]
  refine tsum_congr fun α => ?_
  rw [coeff_toOneParticle, coeff_toOneParticle, hermiteCoeff_apply, hermiteCoeff_apply,
    inner_conj_symm]
  rfl

/-- **`𝓢(ℝ³)` is the space of the one-particle states of the mode model.** -/
theorem bijective_toOneParticle : Function.Bijective toOneParticle := by
  refine ⟨fun f g h => eq_of_hermiteCoeff_eq fun α => ?_, fun x => ?_⟩
  · rw [← coeff_toOneParticle, h, coeff_toOneParticle]
  have hc : ∀ K, coeffNorm K (coeff x) ≠ ⊤ := fun K => by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, powerSum_ne_top modeValue_nonneg x K⟩) (iSup_le fun α => ?_)
    set y := (hermiteWeight α : ℝ≥0∞) ^ K * ‖coeff x α‖ₑ
    have h1 : y ≤ 1 + y ^ 2 := by
      rcases le_total y 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    refine h1.trans (add_le_add_right (le_trans ?_ (le_tsum _ α)) 1)
    rw [mul_pow, ← pow_mul, mul_comm K 2, ENNReal.ofReal_pow (by linarith [modeValue_nonneg α])]
    gcongr
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    rw [hermiteWeight, modeValue]
    push_cast
    linarith
  refine ⟨hermiteSeries (coeff x) hc, diagonalSpace.ext fun α => ?_⟩
  rw [coeff_toOneParticle, hermiteCoeff_hermiteSeries]

/-- The amplitudes of a real function are real, since the modes are real functions of the
position. -/
lemma conj_coeff_toOneParticle {g : 𝓢₃} (hg : ∀ x, conj (g x) = g x) (α : Fin 3 → ℕ) :
    conj (coeff (toOneParticle g) α) = coeff (toOneParticle g) α := by
  rw [coeff_toOneParticle, hermiteCoeff_eq_integral, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, hg, hermitePiFun, map_prod, conj_ofReal]

/-! ### The field at a fixed time -/

/-- **The field `φ(g) = Φ(ω^{-1/2} g)`** at a fixed time. -/
def fieldAt (c m ħ : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (FockSpace modeValue) :=
  field ħ (toOneParticle (omegaPos c m ħ (-(1 / 2)) g))

/-- **The rate of change `π(g) = Π(ω^{1/2} g)`** of the field at a fixed time. -/
def momentumAt (c m ħ : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Module.End ℂ (FockSpace modeValue) :=
  momentum ħ (toOneParticle (omegaPos c m ħ (1 / 2) g))

/-- The inner product of two real functions is `∫ g g' d³x`. -/
lemma inner_of_real {g g' : 𝓢₃} (hg : ∀ x, conj (g x) = g x) (hg' : ∀ x, conj (g' x) = g' x) :
    ⟪schwartzInclusion 3 g, schwartzInclusion 3 g'⟫_ℂ = ((∫ x, (g x).re * (g' x).re : ℝ) : ℂ) := by
  refine (inner_toL2_toL2_eq g g' volume).trans ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, hg]
  rw [ofReal_mul, conj_eq_iff_re.1 (hg x), conj_eq_iff_re.1 (hg' x), mul_comm]

/-- **The commutator of the field and its rate of change**: `[φ(g), π(g')] = iħ ∫ g g' d³x`, for
real functions `g`, `g'`. -/
theorem fieldAt_mul_momentumAt (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {g g' : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hg' : ∀ x, conj (g' x) = g' x) :
    fieldAt c m ħ g * momentumAt c m ħ g' - momentumAt c m ħ g' * fieldAt c m ħ g =
      (I * ħ) • (((∫ x, (g x).re * (g' x).re : ℝ) : ℂ) • 1) := by
  rw [fieldAt, momentumAt, field_mul_momentum hħ.le, inner_toOneParticle,
    inner_omegaPos hc hm hħ, omegaPos_omegaPos hc hm hħ, neg_add_cancel, omegaPos_zero,
    inner_of_real hg hg', ofReal_re]

/-- `ωʳ g` is real if `g` is real. -/
lemma conj_omegaPos (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (r : ℝ) {g : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (x : EuclideanSpace ℝ (Fin 3)) :
    conj (omegaPos c m ħ r g x) = omegaPos c m ħ r g x := by
  have h1 : conjCLM g = g := by
    ext x
    rw [conjCLM_apply]
    exact hg x
  have h2 := conjCLM_omegaPos hc hm hħ r g
  rw [h1] at h2
  have h3 := DFunLike.congr_fun h2 x
  rwa [conjCLM_apply] at h3

/-- The fields at a fixed time commute with each other: `[φ(g), φ(g')] = 0`. -/
theorem fieldAt_mul_fieldAt (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {g g' : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hg' : ∀ x, conj (g' x) = g' x) :
    fieldAt c m ħ g * fieldAt c m ħ g' - fieldAt c m ħ g' * fieldAt c m ħ g = 0 := by
  rw [fieldAt, fieldAt, field_mul_field hħ.le, inner_toOneParticle,
    inner_of_real (conj_omegaPos hc hm hħ _ hg) (conj_omegaPos hc hm hħ _ hg'), ofReal_im,
    ofReal_zero, zero_smul, smul_zero]

/-- The rates of change commute with each other: `[π(g), π(g')] = 0`. -/
theorem momentumAt_mul_momentumAt (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) {g g' : 𝓢₃}
    (hg : ∀ x, conj (g x) = g x) (hg' : ∀ x, conj (g' x) = g' x) :
    momentumAt c m ħ g * momentumAt c m ħ g' - momentumAt c m ħ g' * momentumAt c m ħ g = 0 := by
  rw [momentumAt, momentumAt, momentum_eq_field, momentum_eq_field, field_mul_field hħ.le,
    map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toOneParticle,
    inner_of_real (conj_omegaPos hc hm hħ _ hg) (conj_omegaPos hc hm hħ _ hg')]
  have h1 : (conj I * (I * ((∫ x, (omegaPos c m ħ (1 / 2) g x).re *
      (omegaPos c m ħ (1 / 2) g' x).re : ℝ) : ℂ))).im = 0 := by simp
  rw [h1, ofReal_zero, zero_smul, smul_zero]

/-- `φ(g)` is symmetric. -/
theorem inner_fieldAt (g : 𝓢₃) (ψ χ : FockSpace modeValue) :
    ⟪incl modeValue (fieldAt c m ħ g ψ), incl modeValue χ⟫_ℂ =
      ⟪incl modeValue ψ, incl modeValue (fieldAt c m ħ g χ)⟫_ℂ := inner_field _ ψ χ

/-- `π(g)` is symmetric. -/
theorem inner_momentumAt (g : 𝓢₃) (ψ χ : FockSpace modeValue) :
    ⟪incl modeValue (momentumAt c m ħ g ψ), incl modeValue χ⟫_ℂ =
      ⟪incl modeValue ψ, incl modeValue (momentumAt c m ħ g χ)⟫_ℂ := inner_momentum _ ψ χ

/-- **Proposition 14 (1): `φ(g)` is continuous on `V`.** -/
theorem continuous_fieldAt (g : 𝓢₃) :
    letI := fockTopology modeValue; Continuous (fieldAt c m ħ g) := continuous_field _

/-- **Proposition 14 (1): `π(g)` is continuous on `V`.** -/
theorem continuous_momentumAt (g : 𝓢₃) :
    letI := fockTopology modeValue; Continuous (momentumAt c m ħ g) := continuous_momentum _

/-- `φ(g)` is a generator on `V`. -/
theorem isSelfAdjoint_fieldAt (g : 𝓢₃) :
    IsSelfAdjoint (closureOp (incl modeValue) (incl modeValue ∘ₗ fieldAt c m ħ g)) :=
  isSelfAdjoint_field _

/-- `π(g)` is a generator on `V`. -/
theorem isSelfAdjoint_momentumAt (g : 𝓢₃) :
    IsSelfAdjoint (closureOp (incl modeValue) (incl modeValue ∘ₗ momentumAt c m ħ g)) :=
  isSelfAdjoint_momentum _

end QuantumEnsembles.FreeField
