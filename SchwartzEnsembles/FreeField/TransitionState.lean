/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.DistributionField
public import SchwartzEnsembles.FreeField.EnergyBounds
public import SchwartzEnsembles.FreeField.FieldEigenstatesWhiteNoise
public import SchwartzEnsembles.FreeField.FieldTranslationBounds

/-!
# The one-particle state of a transition, and `Γ(u)` on `V`

For two states `χ, ψ ∈ V` of the field the matrix elements `⟨χ, a†(f) ψ⟩` of all creation operators
are given by one smooth one-particle state `v`: `⟨χ, a†(f) ψ⟩ = ⟨v, f⟩`. Its amplitude in the mode
`j` is `⟨ψ, aⱼ χ⟩`. It falls off faster than every power of `hⱼ`, because
`∑ⱼ hⱼ²ᵏ ‖aⱼ χ‖² = ⟨χ, dΓ(h²ᵏ) χ⟩`.

This is used in `SchwartzEnsembles.FreeField.SpacetimeField` to average the field over space and
time. The second part of the file writes `Γ(u)` as a map of `V` to itself, with
`Γ(u) a†(f) = a†(u f) Γ(u)`.

## Main definitions

* `transitionState χ ψ`: the state `v`;
* `gammaV u hu`: the operator `Γ(u)` as a map from `V` to `V`.

## Main results

* `inner_creation_eq_transitionState`: `⟨χ, a†(f) ψ⟩ = ⟨v, f⟩`;
* `gammaV_creation`: `Γ(u) a†(f) = a†(u f) Γ(u)` on `V`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u v

variable {ι : Type u} [Countable ι] {h : ι → ℝ} [IsBoundedBelow h]

/-! ### The one-particle state of a transition -/

section Transition

variable [IsPowerSummable h]

omit [Countable ι] [IsBoundedBelow h] [IsPowerSummable h] in
lemma diagonalOp_pow_mode (k : ℕ) (j : ι) :
    (diagonalOp h ^ k) (mode h j) = ((h j : ℂ) ^ k) • mode h j := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, diagonalOp_mode, smul_smul, pow_succ]

omit [IsBoundedBelow h] [IsPowerSummable h] in
lemma isSymmetricOneBody_diagonalOp_pow (k : ℕ) : IsSymmetricOneBody (diagonalOp h ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro f g
    rw [pow_succ, mul_apply_eq_comp, ih, inner_diagonalOp, ← mul_apply_eq_comp,
      ← pow_succ', pow_succ]

/-- `∑ⱼ hⱼ²ᵏ ‖aⱼ χ‖²` is finite. -/
lemma summable_norm_annihilation_mode (k : ℕ) (χ : FockSpace h) :
    Summable fun j => h j ^ (2 * k) * ‖incl h (annihilation (mode h j) χ)‖ ^ 2 := by
  have hs := isSymmetricOneBody_diagonalOp_pow (h := h) k
  have hst : IsSymmetricOneBody (diagonalOp h ^ k * diagonalOp h ^ k) := by
    rw [← pow_add]
    exact isSymmetricOneBody_diagonalOp_pow _
  have h1 := (hasSum_inner_annihilation hs hs (isBoundedOneBody_of_inner hst) χ χ).summable.norm
  refine h1.congr fun j => ?_
  rw [diagonalOp_pow_mode, annihilation_smul, LinearMap.smul_apply, map_smul,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, norm_smul, mul_pow,
    RCLike.norm_conj, norm_pow, Complex.norm_real, ← pow_mul, mul_comm k 2, pow_mul, pow_mul,
    Real.norm_eq_abs, sq_abs]

lemma tsum_transition_ne_top (χ ψ : FockSpace h) (k : ℕ) :
    ∑' j, ENNReal.ofReal (h j ^ (2 * k)) *
      ‖⟪incl h ψ, incl h (annihilation (mode h j) χ)⟫_ℂ‖ₑ ^ 2 ≠ ⊤ := by
  have h1 := ((summable_norm_annihilation_mode k χ).mul_left (‖incl h ψ‖ ^ 2)).tsum_ofReal_ne_top
  refine ne_top_of_le_ne_top h1 (tsum_le_tsum fun j => ?_)
  have hj : 0 ≤ h j ^ (2 * k) := (pow_pos (pos h j) _).le
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hj]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm, ← mul_pow]
  gcongr
  exact norm_inner_le_norm _ _

/-- **The one-particle state of the transition from `ψ` to `χ`**, with the amplitudes
`⟨ψ, aⱼ χ⟩`. -/
def transitionState (χ ψ : FockSpace h) : OneParticle h :=
  ((exists_coeff_eq_iff_pow (fun j => (pos h j).le) _).2 (tsum_transition_ne_top χ ψ)).choose

lemma coeff_transitionState (χ ψ : FockSpace h) (j : ι) : coeff (transitionState χ ψ) j =
    ⟪incl h ψ, incl h (annihilation (mode h j) χ)⟫_ℂ :=
  congrFun ((exists_coeff_eq_iff_pow (fun j => (pos h j).le) _).2
    (tsum_transition_ne_top χ ψ)).choose_spec j

/-- The matrix element `f ↦ ⟨χ, a†(f) ψ⟩` as a functional. -/
def creationFunctional (χ ψ : FockSpace h) : OneParticle h →ₗ[ℂ] ℂ where
  toFun f := ⟪incl h χ, incl h (creation f ψ)⟫_ℂ
  map_add' f g := by rw [creation_add, LinearMap.add_apply, map_add, inner_add_right]
  map_smul' c f := by
    rw [creation_smul, LinearMap.smul_apply, map_smul, inner_smul_right, RingHom.id_apply,
      smul_eq_mul]

lemma continuous_creationFunctional (χ ψ : FockSpace h) :
    letI := diagonalTopology h; Continuous (creationFunctional χ ψ) := by
  set K : ℝ := ‖incl h χ‖ * (‖incl h ψ‖ + ‖incl h (numberOp h ψ)‖) with hK
  refine continuous_functional_of_le (fun j => (pos h j).le)
    (C := ENNReal.ofReal K ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) 0 fun f => ?_
  have h1 : powerSum h 0 (coeff f) = ‖diagonalInclusion h f‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum]
    simp only [powerSum, mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  rw [h1, ← mul_pow]
  refine pow_le_pow_left' ?_ 2
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change ‖⟪incl h χ, incl h (creation f ψ)⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hK, mul_assoc, mul_comm (_ + _)]
  gcongr
  exact norm_creation_le_number f ψ

/-- **`⟨χ, a†(f) ψ⟩ = ⟨v, f⟩`** with the one-particle state `v` of the transition. -/
theorem inner_creation_eq_transitionState (χ ψ : FockSpace h) (f : OneParticle h) :
    ⟪incl h χ, incl h (creation f ψ)⟫_ℂ =
      ⟪diagonalInclusion h (transitionState χ ψ), diagonalInclusion h f⟫_ℂ := by
  have h1 := hasSum_apply_basisState (fun j => (pos h j).le) (continuous_creationFunctional χ ψ) f
  change creationFunctional χ ψ f = _
  rw [inner_eq_tsum, ← h1.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [coeff_transitionState, inner_conj_symm, inner_annihilation]
  rfl

/-- `⟨χ, a(f) ψ⟩ = ⟨f, v⟩` with the one-particle state `v` of the transition from `χ` to `ψ`. -/
theorem inner_annihilation_eq_transitionState (χ ψ : FockSpace h) (f : OneParticle h) :
    ⟪incl h χ, incl h (annihilation f ψ)⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h (transitionState ψ χ)⟫_ℂ := by
  rw [← inner_creation, ← inner_conj_symm, inner_creation_eq_transitionState, inner_conj_symm]

end Transition

/-! ### `Γ(u)` on `V` -/

section Gamma

variable {κ : Type v} [Countable κ] {h' : κ → ℝ} [IsBoundedBelow h']
  {u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)}

/-- **`Γ(u)` as a map from `V` to `V`**, for a `u` that maps `𝒮` to `𝒮`. -/
def gammaV (hu : MapsOneParticle h h' u) : FockSpace h →ₗ[ℂ] FockSpace h' :=
  restrictMap (gamma u) hu.exists_fock

@[simp] lemma incl_gammaV (hu : MapsOneParticle h h' u) (ψ : FockSpace h) :
    incl h' (gammaV hu ψ) = gamma u (incl h ψ) := diagonalInclusion_restrictMap _ _ ψ

lemma inner_gammaV (hu : MapsOneParticle h h' u) (χ ψ : FockSpace h) :
    ⟪incl h' (gammaV hu χ), incl h' (gammaV hu ψ)⟫_ℂ = ⟪incl h χ, incl h ψ⟫_ℂ := by
  rw [incl_gammaV, incl_gammaV, LinearIsometry.inner_map_map]

lemma toNumber_gammaV (hu : MapsOneParticle h h' u) (ψ : FockSpace h) :
    toNumber h' (gammaV hu ψ) = gammaN u (toNumber h ψ) :=
  injective_diagonalInclusion _ (by
    rw [diagonalInclusion_diagonalMap, inclN_gammaN, diagonalInclusion_diagonalMap]
    exact incl_gammaV hu ψ)

/-- **`Γ(u) a†(f) = a†(u f) Γ(u)`** on `V`. -/
theorem gammaV_creation (hu : MapsOneParticle h h' u) {f : OneParticle h} {f' : OneParticle h'}
    (hf : diagonalInclusion h' f' = u (diagonalInclusion h f)) (ψ : FockSpace h) :
    gammaV hu (creation f ψ) = creation f' (gammaV hu ψ) := by
  refine (?_ : Function.Injective (toNumber h')) ?_
  · exact fun x y hxy => injective_diagonalInclusion _ (by
      have := congrArg (inclN κ) hxy
      rwa [diagonalInclusion_diagonalMap, diagonalInclusion_diagonalMap] at this)
  · have h1 : toOne (diagonalInclusion h' f') = liftOne u (toOne (diagonalInclusion h f)) := by
      rw [liftOne, diagonalInclusion_toOne, hf]
    rw [toNumber_gammaV, toNumber_creation, gammaN_creation, toNumber_creation, toNumber_gammaV,
      h1]

end Gamma

end QuantumEnsembles.FreeField
