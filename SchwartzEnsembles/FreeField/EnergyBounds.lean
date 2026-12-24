/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import SchwartzEnsembles.FreeField.FieldDynamics
public import SchwartzEnsembles.FreeField.OneBodyOrder
public import SchwartzEnsembles.QuantumVectorSpace.PowerSpaceExtension

/-!
# The free scalar field: bounds by the energy

This file has the inequalities on `V` that are needed for the space `V_H` of the energy, in
Proposition 12 of the note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`):

* every particle has at least the energy `|m| c²`, so `(|m| c²)ᵏ ‖Nᵏ ψ‖ ≤ ‖Hᵏ ψ‖`;
* the fields are bounded by powers of the energy, `‖Hᵏ a†(f) ψ‖ ≤ C ∑_{i ≤ k+1} ‖Hⁱ ψ‖`;
* a change of the inertial frame with the rapidity `η` changes the energy of a particle at most by
  the factor `e^η`, so `‖Hᵏ Γ(u) ψ‖ ≤ e^{kη} ‖Hᵏ ψ‖`.

## Main definitions

* `momentumMul hħ g`: the multiplication by the function `g` of the momentum, on the one-particle
  states of the mode model;
* `rapidity Λ`: the number `η ≥ 0` with `cosh η = Λ₀₀`.

## Main results

* `norm_numberOp_pow_le`, `isPowerBoundedBy_creation`, `isPowerBoundedBy_annihilation`,
  `norm_fieldEnergy_pow_poincare_le`: the inequalities above.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {c m μ ħ : ℝ}

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin 3)

/-- The Schwartz space `𝓢(ℝ³)` of complex functions. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### Functions of the momentum of one particle -/

/-- **The multiplication by a function `g` of the momentum**, on the one-particle states. -/
def momentumMul (hħ : 0 < ħ) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Module.End ℂ (OneParticle modeValue) :=
  (fromModes hħ).symm.toLinearMap ∘ₗ
    (smulLeftCLM ℂ fun p => ((g p : ℝ) : ℂ)).toLinearMap ∘ₗ (fromModes hħ).toLinearMap

section MomentumMul

variable (hħ : 0 < ħ) {g g' : 𝓔 → ℝ}

lemma fromModes_momentumMul (hg : g.HasTemperateGrowth) (f : OneParticle modeValue) (p : 𝓔) :
    fromModes hħ (momentumMul hħ g f) p = g p * fromModes hħ f p := by
  change fromModes hħ ((fromModes hħ).symm (smulLeftCLM ℂ (fun p => ((g p : ℝ) : ℂ))
    (fromModes hħ f))) p = _
  rw [LinearEquiv.apply_symm_apply]
  exact smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp hg) _ p

/-- Two one-particle states are equal if they are the same functions of the momentum. -/
lemma ext_fromModes {f f' : OneParticle modeValue} (h : ∀ p, fromModes hħ f p = fromModes hħ f' p) :
    f = f' := (fromModes hħ).injective (DFunLike.ext _ _ h)

lemma inner_eq_integral (f f' : OneParticle modeValue) :
    ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue f'⟫_ℂ =
      ∫ p, ⟪fromModes hħ f p, fromModes hħ f' p⟫_ℂ := by
  rw [← inner_fromModes hħ]
  exact inner_toL2_toL2_eq (fromModes hħ f) (fromModes hħ f') volume

lemma isSymmetricOneBody_momentumMul (hg : g.HasTemperateGrowth) :
    IsSymmetricOneBody (momentumMul hħ g) := fun f f' => by
  rw [inner_eq_integral hħ, inner_eq_integral hħ]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [fromModes_momentumMul hħ hg, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

lemma inner_momentumMul_nonneg (hg : g.HasTemperateGrowth) (h0 : ∀ p, 0 ≤ g p)
    (f : OneParticle modeValue) :
    0 ≤ (⟪diagonalInclusion modeValue f,
      diagonalInclusion modeValue (momentumMul hħ g f)⟫_ℂ).re := by
  have h1 : ⟪diagonalInclusion modeValue f, diagonalInclusion modeValue (momentumMul hħ g f)⟫_ℂ =
      ((∫ p, g p * ‖fromModes hħ f p‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_eq_integral hħ, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [fromModes_momentumMul hħ hg, RCLike.inner_apply]
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq]
    push_cast
    rfl
  rw [h1, ofReal_re]
  exact integral_nonneg fun p => mul_nonneg (h0 p) (sq_nonneg _)

lemma momentumMul_mul (hg : g.HasTemperateGrowth) (hg' : g'.HasTemperateGrowth) :
    momentumMul hħ g * momentumMul hħ g' = momentumMul hħ (g * g') := by
  refine LinearMap.ext fun f => ext_fromModes hħ fun p => ?_
  rw [mul_apply_eq_comp, fromModes_momentumMul hħ hg, fromModes_momentumMul hħ hg',
    fromModes_momentumMul hħ (hg.mul hg'), Pi.mul_apply, ofReal_mul, mul_assoc]

lemma commute_momentumMul (hg : g.HasTemperateGrowth) (hg' : g'.HasTemperateGrowth) :
    Commute (momentumMul hħ g) (momentumMul hħ g') := by
  rw [commute_iff_eq, momentumMul_mul hħ hg hg', momentumMul_mul hħ hg' hg, mul_comm]

lemma momentumMul_add (hg : g.HasTemperateGrowth) (hg' : g'.HasTemperateGrowth) :
    momentumMul hħ (g + g') = momentumMul hħ g + momentumMul hħ g' := by
  refine LinearMap.ext fun f => ext_fromModes hħ fun p => ?_
  rw [LinearMap.add_apply, map_add, _root_.add_apply, fromModes_momentumMul hħ (hg.add hg'),
    fromModes_momentumMul hħ hg, fromModes_momentumMul hħ hg', Pi.add_apply, ofReal_add, add_mul]

lemma momentumMul_const (r : ℝ) : momentumMul hħ (fun _ => r) = (r : ℂ) • 1 := by
  refine LinearMap.ext fun f => ext_fromModes hħ fun p => ?_
  rw [fromModes_momentumMul hħ (.const r), LinearMap.smul_apply, one_apply_eq_self, map_smul,
    _root_.smul_apply, smul_eq_mul]

lemma energyOne_eq_momentumMul (hc : 0 < c) (hm : m ≠ 0) :
    energyOne c m ħ = momentumMul hħ (energy c m) := by
  refine LinearMap.ext fun f => ext_fromModes hħ fun p => ?_
  rw [fromModes_momentumMul hħ (hasTemperateGrowth_energy hc hm), ← fromModes_energyOne hc hm hħ]
  change fromModes hħ ((fromModes hħ).symm (particleEnergy 3 c m (fromModes hħ f))) p = _
  rw [LinearEquiv.apply_symm_apply, particleEnergy_apply hc hm]

/-- **`‖dΓ(g)ᵏ ψ‖ ≤ ‖dΓ(g')ᵏ ψ‖` for functions `0 ≤ g ≤ g'` of the momentum**, if `√g` has temperate
growth. -/
theorem norm_dGamma_momentumMul_le {s : 𝓔 → ℝ} (hs : s.HasTemperateGrowth)
    (hgs : ∀ p, g p = s p * s p) (hg' : g'.HasTemperateGrowth) (hle : ∀ p, g p ≤ g' p)
    (hb : IsBoundedOneBody (momentumMul hħ g)) (hb' : IsBoundedOneBody (momentumMul hħ g'))
    (k : ℕ) (ψ : FockSpace modeValue) :
    ‖incl modeValue ((dGamma (momentumMul hħ g) hb ^ k) ψ)‖ ≤
      ‖incl modeValue ((dGamma (momentumMul hħ g') hb' ^ k) ψ)‖ := by
  obtain rfl : g = s * s := funext hgs
  have hd : (g' - s * s).HasTemperateGrowth := hg'.sub (hs.mul hs)
  have h1 := momentumMul_mul hħ hs hs
  revert hb
  rw [← h1]
  intro hb
  refine norm_dGamma_pow_le (isSymmetricOneBody_momentumMul hħ hs)
    (isSymmetricOneBody_momentumMul hħ hd) (commute_momentumMul hħ hs hd)
    (inner_momentumMul_nonneg hħ hd fun p => sub_nonneg.2 (hle p)) hb hb' ?_ k ψ
  rw [h1, ← momentumMul_add hħ (hs.mul hs) hd, add_sub_cancel]

end MomentumMul

/-! ### The number of particles -/

lemma le_energy (p : 𝓔) : |m| * c ^ 2 ≤ energy c m p := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, ← pow_mul]
  exact le_add_of_nonneg_left (by positivity)

variable (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ)

include hc hm hħ in
/-- **Every particle has at least the energy `|m| c²`**: `(|m| c²)ᵏ ‖Nᵏ ψ‖ ≤ ‖Hᵏ ψ‖`. -/
theorem norm_numberOp_pow_le (k : ℕ) (ψ : FockSpace modeValue) :
    (|m| * c ^ 2) ^ k * ‖incl modeValue ((numberOp modeValue ^ k) ψ)‖ ≤
      ‖incl modeValue ((fieldEnergy hc hm hħ ^ k) ψ)‖ := by
  set r := |m| * c ^ 2
  have hr : 0 ≤ r := by positivity
  have hb : IsBoundedOneBody (momentumMul hħ fun _ : 𝓔 => r) :=
    isBoundedOneBody_of_inner (isSymmetricOneBody_momentumMul hħ (.const r))
  have hb' : IsBoundedOneBody (momentumMul hħ (energy c m)) :=
    isBoundedOneBody_of_inner (isSymmetricOneBody_momentumMul hħ (hasTemperateGrowth_energy hc hm))
  have h1 := norm_dGamma_momentumMul_le hħ (s := fun _ : 𝓔 => √r) (.const _)
    (fun _ => (Real.mul_self_sqrt hr).symm) (hasTemperateGrowth_energy hc hm)
    (fun p => le_energy p) hb hb' k ψ
  have h2 : dGamma (momentumMul hħ fun _ : 𝓔 => r) hb = (r : ℂ) • numberOp modeValue := by
    have h3 := dGamma_smul_add_smul (b := 1) (b' := 1) isBoundedOneBody_one isBoundedOneBody_one hb
      (s := (r : ℂ)) (t := 0) (by rw [momentumMul_const, zero_smul, add_zero])
    rwa [zero_smul, add_zero] at h3
  have h4 : dGamma (momentumMul hħ (energy c m)) hb' = fieldEnergy hc hm hħ := by
    have h5 := energyOne_eq_momentumMul hħ hc hm
    rw [fieldEnergy]
    congr 1
    exact h5.symm
  rw [h2, h4, smul_pow, LinearMap.smul_apply, map_smul, norm_smul, norm_pow, norm_real,
    Real.norm_of_nonneg hr] at h1
  exact h1

/-! ### The fields -/

section Fields

universe u

variable {ι : Type u} [Countable ι] {h : ι → ℝ} [IsBoundedBelow h] [IsPowerSummable h]

/-- `‖a(f) ψ‖² ≤ ‖f‖² ⟨ψ, N ψ⟩ ≤ ‖f‖² ‖ψ‖ ‖N ψ‖`. -/
theorem norm_annihilation_sq_le_number (f : OneParticle h) (ψ : FockSpace h) :
    ‖incl h (annihilation f ψ)‖ ^ 2 ≤
      ‖diagonalInclusion h f‖ ^ 2 * (‖incl h ψ‖ * ‖incl h (numberOp h ψ)‖) := by
  set P := pairVec 1 (isBoundedOneBody_one (h := h)) ψ
  have hP : ‖P‖ ^ 2 ≤ ‖incl h ψ‖ * ‖incl h (numberOp h ψ)‖ := by
    have h1 := inner_pairVec_one (isBoundedOneBody_one (h := h)) ψ ψ
    have h2 : ‖⟪P, P⟫_ℂ‖ = ‖P‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← h2, h1]
    exact norm_inner_le_norm _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (sq_nonneg _))
  have h1 : ‖incl h (annihilation f ψ)‖ₑ ^ 2 ≤ ‖diagonalInclusion h f‖ₑ ^ 2 * ‖P‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum, enorm_sq_eq_tsum P,
      tsum_prod (f := fun n j => ‖P (n, j)‖ₑ ^ 2), ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    change ‖coeff (annihilation f ψ) n‖ₑ ^ 2 ≤ _
    rw [coeff_annihilation_eq_inner]
    have h2 : ∑' j, ‖P (n, j)‖ₑ ^ 2 = ‖diagonalInclusion h (removeOne n ψ)‖ₑ ^ 2 :=
      (enorm_sq_eq_tsum (diagonalInclusion h (removeOne n ψ))).symm
    rw [h2, ← mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1

/-- `‖a(f) ψ‖ ≤ ‖f‖ (‖ψ‖ + ‖N ψ‖)`. -/
lemma norm_annihilation_le_number (f : OneParticle h) (ψ : FockSpace h) :
    ‖incl h (annihilation f ψ)‖ ≤
      ‖diagonalInclusion h f‖ * (‖incl h ψ‖ + ‖incl h (numberOp h ψ)‖) := by
  refine le_of_sq_le_sq ((norm_annihilation_sq_le_number f ψ).trans ?_) (by positivity)
  rw [mul_pow]
  gcongr
  nlinarith [norm_nonneg (incl h ψ), norm_nonneg (incl h (numberOp h ψ))]

/-- `‖a†(f) ψ‖ ≤ ‖f‖ (‖ψ‖ + ‖N ψ‖)`. -/
lemma norm_creation_le_number (f : OneParticle h) (ψ : FockSpace h) :
    ‖incl h (creation f ψ)‖ ≤
      ‖diagonalInclusion h f‖ * (‖incl h ψ‖ + ‖incl h (numberOp h ψ)‖) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_annihilation_sq_le_number f ψ
  rw [norm_creation_sq, mul_pow]
  have h2 : ‖incl h ψ‖ * ‖incl h (numberOp h ψ)‖ + ‖incl h ψ‖ ^ 2 ≤
      (‖incl h ψ‖ + ‖incl h (numberOp h ψ)‖) ^ 2 := by
    nlinarith [norm_nonneg (incl h ψ), norm_nonneg (incl h (numberOp h ψ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖diagonalInclusion h f‖)]

omit [Countable ι] [IsBoundedBelow h] [IsPowerSummable h] in
/-- **Operators with `[A, B(f)] = ± B(b f)` that are bounded by `A` are bounded by the powers of
`A`.** -/
lemma isPowerBoundedBy_of_commutator {A : Module.End ℂ (FockSpace h)}
    {B : OneParticle h → Module.End ℂ (FockSpace h)} {b : OneParticle h → OneParticle h} {s : ℂ}
    (hs : ‖s‖ = 1) (hAB : ∀ f, A * B f = B f * A + s • B (b f))
    (hB : ∀ f, ∃ C : ℝ, ∀ ψ, ‖incl h (B f ψ)‖ ≤ C * (‖incl h ψ‖ + ‖incl h (A ψ)‖))
    (f : OneParticle h) : IsPowerBoundedBy (incl h) A (B f) := fun k => by
  suffices h1 : ∃ C : ℝ, ∀ ψ, ‖incl h ((A ^ k) (B f ψ))‖ ≤
      C * ∑ i ∈ Finset.range (k + 1 + 1), ‖incl h ((A ^ i) ψ)‖ from ⟨k + 1, h1⟩
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := hB f
    refine ⟨C, fun ψ => (hC ψ).trans_eq ?_⟩
    simp [Finset.sum_range_succ]
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih f
    obtain ⟨C', hC'⟩ := ih (b f)
    refine ⟨|C| + |C'|, fun ψ => ?_⟩
    have h2 : (A ^ (k + 1)) (B f ψ) = (A ^ k) (B f (A ψ)) + s • (A ^ k) (B (b f) ψ) := by
      have h3 := LinearMap.congr_fun (hAB f) ψ
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h3
      rw [pow_succ, mul_apply_eq_comp, h3, map_add, map_smul]
    have h4 : ∑ i ∈ Finset.range (k + 1 + 1), ‖incl h ((A ^ i) (A ψ))‖ ≤
        ∑ i ∈ Finset.range (k + 1 + 1 + 1), ‖incl h ((A ^ i) ψ)‖ := by
      rw [Finset.sum_range_succ' _ (k + 1 + 1)]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
      rw [pow_succ, mul_apply_eq_comp]
    have h5 : ∑ i ∈ Finset.range (k + 1 + 1), ‖incl h ((A ^ i) ψ)‖ ≤
        ∑ i ∈ Finset.range (k + 1 + 1 + 1), ‖incl h ((A ^ i) ψ)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        fun _ _ _ => norm_nonneg _
    have hn : ∀ (n : ℕ) φ, 0 ≤ ∑ i ∈ Finset.range n, ‖incl h ((A ^ i) φ)‖ := fun n φ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [h2, map_add, map_smul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hC _).trans (mul_le_mul (le_abs_self C) h4 (hn _ _) (abs_nonneg _))
    · rw [norm_smul, hs, one_mul]
      exact (hC' _).trans (mul_le_mul (le_abs_self C') h5 (hn _ _) (abs_nonneg _))

end Fields

include hc hm hħ in
/-- `‖ψ‖ + ‖N ψ‖ ≤ C (‖ψ‖ + ‖H ψ‖)`. -/
lemma exists_number_le (f : OneParticle modeValue) : ∃ C : ℝ, ∀ ψ : FockSpace modeValue,
    ‖diagonalInclusion modeValue f‖ *
      (‖incl modeValue ψ‖ + ‖incl modeValue (numberOp modeValue ψ)‖) ≤
        C * (‖incl modeValue ψ‖ + ‖incl modeValue (fieldEnergy hc hm hħ ψ)‖) := by
  have hr : 0 < |m| * c ^ 2 := by have := abs_pos.2 hm; positivity
  refine ⟨‖diagonalInclusion modeValue f‖ * (1 + (|m| * c ^ 2)⁻¹), fun ψ => ?_⟩
  have h1 := norm_numberOp_pow_le hc hm hħ 1 ψ
  rw [pow_one, pow_one, pow_one, ← le_inv_mul_iff₀ hr] at h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h2 := mul_nonneg (inv_pos.2 hr).le (norm_nonneg (incl modeValue ψ))
  nlinarith [norm_nonneg (incl modeValue (fieldEnergy hc hm hħ ψ))]

/-- **`a†(f)` is bounded by the powers of the energy**, for `f ∈ 𝒮`. -/
theorem isPowerBoundedBy_creation (f : OneParticle modeValue) :
    IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) (creation f) := by
  refine isPowerBoundedBy_of_commutator (s := 1) (b := energyOne c m ħ) norm_one
    (fun f => ?_) (fun f => ?_) f
  · refine LinearMap.ext fun ψ => ?_
    have h2 := LinearMap.congr_fun (dGamma_mul_creation (isBoundedOneBody_energyOne hc hm hħ) f) ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, ← h2, fieldEnergy]
    module
  · obtain ⟨C, hC⟩ := exists_number_le hc hm hħ f
    exact ⟨C, fun ψ => (norm_creation_le_number f ψ).trans (hC ψ)⟩

/-- **`a(f)` is bounded by the powers of the energy**, for `f ∈ 𝒮`. -/
theorem isPowerBoundedBy_annihilation (f : OneParticle modeValue) :
    IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) (annihilation f) := by
  refine isPowerBoundedBy_of_commutator (s := -1) (b := energyOne c m ħ) (by simp)
    (fun f => ?_) (fun f => ?_) f
  · have h1 := annihilation_mul_dGamma (isBoundedOneBody_energyOne hc hm hħ)
      (inner_energyOne hc hm hħ) f
    refine LinearMap.ext fun ψ => ?_
    have h2 := LinearMap.congr_fun h1 ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, ← h2, fieldEnergy]
    module
  · obtain ⟨C, hC⟩ := exists_number_le hc hm hħ f
    exact ⟨C, fun ψ => (norm_annihilation_le_number f ψ).trans (hC ψ)⟩

/-- **`Φ(f)` is bounded by the powers of the energy**, for `f ∈ 𝒮`. -/
theorem isPowerBoundedBy_field (f : OneParticle modeValue) :
    IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) (field ħ f) := by
  rw [field, smul_add]
  exact (isPowerBoundedBy_annihilation hc hm hħ f).smul_add_smul
    (isPowerBoundedBy_creation hc hm hħ f) _ _

/-- **`Π(f)` is bounded by the powers of the energy**, for `f ∈ 𝒮`. -/
theorem isPowerBoundedBy_momentum (f : OneParticle modeValue) :
    IsPowerBoundedBy (incl modeValue) (fieldEnergy hc hm hħ) (momentum ħ f) := by
  rw [momentum_eq_field]
  exact isPowerBoundedBy_field hc hm hħ _

/-! ### Changes of the inertial frame -/

/-- **The rapidity** `η ≥ 0` of a Lorentz transformation, `cosh η = Λ₀₀`. -/
def rapidity (Λ : orthochronous 3) : ℝ := Real.arcosh (Λ.1.1 (.inl 0) (.inl 0))

/-- The first row `(γ, u)` of `Λ` satisfies `γ² = 1 + u²`. -/
lemma row_sq (Λ : orthochronous 3) :
    Λ.1.1 (.inl 0) (.inl 0) ^ 2 = 1 + ∑ k, Λ.1.1 (.inl 0) (.inr k) ^ 2 := by
  have h2 := mulVec_sq_sub (LorentzGroup.transpose Λ.1) (Pi.single (.inl 0) 1)
  simp only [LorentzGroup.transpose_val, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.transpose_apply] at h2
  simp at h2
  linarith

lemma exp_rapidity (Λ : orthochronous 3) : Real.exp (rapidity Λ) =
    Λ.1.1 (.inl 0) (.inl 0) + √(∑ k, Λ.1.1 (.inl 0) (.inr k) ^ 2) := by
  have h1 := row_sq Λ
  have h2 : 0 ≤ Λ.1.1 (.inl 0) (.inl 0) := Λ.2
  have h3 : 0 ≤ ∑ k, Λ.1.1 (.inl 0) (.inr k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [rapidity, Real.exp_arcosh (by nlinarith), h1, add_sub_cancel_left]

/-- **The energy in another frame** is at most `e^η E`. -/
lemma energy_boostMomentum_le (hc : 0 < c) (Λ : orthochronous 3) (p : 𝓔) :
    energy c m (boostMomentum (m * c) Λ.1.1 p) ≤ Real.exp (rapidity Λ) * energy c m p := by
  rw [energy_eq hc.le, energy_eq hc.le, energyMomentum_boostMomentum Λ.2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : (Λ.1.1.mulVec (fourMomentum (m * c) p)) (.inl 0) =
      Λ.1.1 (.inl 0) (.inl 0) * energyMomentum (m * c) p +
        ∑ k, Λ.1.1 (.inl 0) (.inr k) * p k := by
    simp [Matrix.mulVec, dotProduct]
  have h2 : ∑ k, Λ.1.1 (.inl 0) (.inr k) * p k ≤
      √(∑ k, Λ.1.1 (.inl 0) (.inr k) ^ 2) * ‖p‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [h1, exp_rapidity, add_mul]
  gcongr
  exact h2.trans (mul_le_mul_of_nonneg_left (norm_le_energyMomentum p) (Real.sqrt_nonneg _))

/-- The inverse of a Poincaré transformation of one particle. -/
lemma onePoincare_symm (hμ : μ ≠ 0) (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3)
    (x : ℓ²(Fin 3 → ℕ, ℂ)) : (onePoincare hμ hħ g).symm x =
      onePoincare hμ hħ (-(g.2⁻¹).1.1.mulVec g.1, g.2⁻¹) x := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  change x = (modesIsometry hħ).symm (poincare hμ ħ g (modesIsometry hħ
    ((modesIsometry hħ).symm (poincare hμ ħ _ (modesIsometry hħ x)))))
  have h1 : g.2.1.1.mulVec ((g.2⁻¹).1.1.mulVec g.1) = g.1 := by
    rw [Matrix.mulVec_mulVec]
    have h2 : g.2.1.1 * (g.2⁻¹).1.1 = 1 := congrArg (fun Λ : orthochronous 3 => Λ.1.1)
      (mul_inv_cancel g.2)
    rw [h2, Matrix.one_mulVec]
  rw [LinearIsometryEquiv.apply_symm_apply, poincare_mul, Matrix.mulVec_neg, h1, add_neg_cancel,
    mul_inv_cancel, poincare_one, LinearIsometryEquiv.symm_apply_apply]

/-- **A change of the frame changes the powers of the energy at most by the factor `e^{kη}`**:
`‖Hᵏ Γ(u) ψ‖ ≤ e^{kη} ‖Hᵏ ψ‖` for `ψ ∈ V`. -/
theorem norm_fieldEnergy_pow_poincare_le (g : (Fin 1 ⊕ Fin 3 → ℝ) × orthochronous 3) (k : ℕ)
    {ψ φ : FockSpace modeValue}
    (hφ : incl modeValue φ = fieldPoincare (mul_ne_zero hm hc.ne') hħ g (incl modeValue ψ)) :
    ‖incl modeValue ((fieldEnergy hc hm hħ ^ k) φ)‖ ≤
      Real.exp (rapidity g.2) ^ k * ‖incl modeValue ((fieldEnergy hc hm hħ ^ k) ψ)‖ := by
  have hμ := mul_ne_zero hm hc.ne'
  -- the energy in the other frame, as a function of the momentum
  let E' : 𝓔 → ℝ := fun p => energy c m (boostMomentum (m * c) g.2.1.1 p)
  have hbt := hasTemperateGrowth_boostMomentum_left hμ g.2.1.1
  have hE' : E'.HasTemperateGrowth := (hasTemperateGrowth_energy hc hm).comp hbt
  have hs : (fun p => energy c m (boostMomentum (m * c) g.2.1.1 p) ^ (1 / 2 : ℝ) : 𝓔 → ℝ
      ).HasTemperateGrowth := (hasTemperateGrowth_energy_rpow hc hm (1 / 2)).comp hbt
  have hbE' : IsBoundedOneBody (momentumMul hħ E') :=
    isBoundedOneBody_of_inner (isSymmetricOneBody_momentumMul hħ hE')
  -- the transformation of one particle
  obtain ⟨A, hA, -, -⟩ := (isStateSpace_diagonal (a := modeValue)).exists_equiv_of_intertwine
    isStateSpace_diagonal diagonalInclusion_injective diagonalInclusion_injective
    (onePoincare hμ hħ g) ((isControlledAction_onePoincare hμ hħ).exists_eq g) fun w => by
      rw [onePoincare_symm]
      exact (isControlledAction_onePoincare hμ hħ).exists_eq _ w
  have hAF : ∀ f, fromModes hħ (A f) = poincareCLM hμ ħ g (fromModes hħ f) := fun f => by
    refine injective_toLp 2 volume ?_
    change schwartzInclusion 3 _ = schwartzInclusion 3 _
    rw [← poincare_schwartz, schwartzInclusion_fromModes, schwartzInclusion_fromModes, hA]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hEA : ∀ f, energyOne c m ħ (A f) = A (momentumMul hħ E' f) := fun f =>
    ext_fromModes hħ fun p => by
      have h1 : boostMomentum (m * c) g.2.1.1 (boostMomentum (m * c) (g.2⁻¹).1.1 p) = p :=
        (lorentzEquiv (m * c) g.2).left_inv p
      rw [energyOne_eq_momentumMul hħ hc hm,
        fromModes_momentumMul hħ (hasTemperateGrowth_energy hc hm), hAF, hAF, poincareCLM_apply,
        poincareCLM_apply, fromModes_momentumMul hħ hE']
      simp only [E', h1]
      ring
  have h1 : incl modeValue ((fieldEnergy hc hm hħ ^ k) φ) = fieldPoincare hμ hħ g
      (incl modeValue ((dGamma (momentumMul hħ E') hbE' ^ k) ψ)) := by
    induction k with
    | zero => exact hφ
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      exact dGamma_gammaEquiv _ hbE' hA hEA ih
  rw [h1, LinearIsometryEquiv.norm_map]
  -- the comparison with `e^η E`
  set r := Real.exp (rapidity g.2)
  have hg' : (fun p : 𝓔 => r * energy c m p).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const r).mul (hasTemperateGrowth_energy hc hm)
  have hb' : IsBoundedOneBody (momentumMul hħ fun p : 𝓔 => r * energy c m p) :=
    isBoundedOneBody_of_inner (isSymmetricOneBody_momentumMul hħ hg')
  refine (norm_dGamma_momentumMul_le hħ hs (fun p => ?_) hg'
    (fun p => energy_boostMomentum_le hc g.2 p) hbE' hb' k ψ).trans_eq ?_
  · rw [← Real.rpow_add (energy_pos hc hm _)]
    norm_num
  · have h3 := dGamma_smul_add_smul (isBoundedOneBody_energyOne hc hm hħ)
      (isBoundedOneBody_energyOne hc hm hħ) hb' (s := (r : ℂ)) (t := 0) (by
        rw [zero_smul, add_zero, energyOne_eq_momentumMul hħ hc hm]
        refine LinearMap.ext fun f => ext_fromModes hħ fun p => ?_
        rw [fromModes_momentumMul hħ hg', LinearMap.smul_apply, map_smul, _root_.smul_apply,
          fromModes_momentumMul hħ (hasTemperateGrowth_energy hc hm), smul_eq_mul, ofReal_mul,
          mul_assoc])
    rw [zero_smul, add_zero] at h3
    rw [h3, smul_pow, LinearMap.smul_apply, map_smul, norm_smul, norm_pow, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rfl

end QuantumEnsembles.FreeField
