/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteExpansion
public import SchwartzEnsembles.FreeField.ParticleFunctions
public import SchwartzEnsembles.FreeField.PhaseSpaceEntropy
public import SchwartzEnsembles.FreeField.SumOfSquaresMean
import SchwartzEnsembles.FreeField.FieldConfigurations

/-!
# The mean square distances of the particles from a point, in any mixture of states

The sum `X` over the particles of the mean square distance from a point `x₀` is the average of the
observable `dΓ((x - x₀)²)` in an ensemble over `V`. The time evolution of the massless field leads
out of `V` (`book-problems/QF1/QF1-op1.tex`, Proposition 11). There `X` is given by the functions
`ψ_N(x₁, …, x_N)` of the positions, for a state `ψ` of the field

`X = ∑_N ∑_{k ≤ N} ∫ |x_k - x₀|² |ψ_N(x₁, …, x_N)|² d³x₁ ⋯ d³x_N ∈ [0, ∞]`,

and for a mixture by the sum over its states. Here `X` is defined by the matrix elements of the
density operator with the vectors `a†((xᵢ - x₀ᵢ) eⱼ) |n⟩`, see `SumOfSquaresMean`, and it is proved
that this is the formula above, for all states and not only those in `V`.

**The proof.** In the products of the modes the amplitudes of `(x_{k,i} - x₀ᵢ) ψ_N` are linear
combinations of those of `ψ_N`, with one of the `N` modes changed. The sum of their squares is the
integral, also if it is infinite (`SchwartzMap.tsum_enorm_inner_coord_sub_mul`). By the symmetry of
`ψ_N` the sum over `k` is `N` times the term for the first particle, and `√N` times an amplitude of
`N` particles is an amplitude of `N - 1` particles after the removal of one.

## Main definitions

* `positionMean x₀ ρ`: the sum of the mean square distances from `x₀`, in `[0, ∞]`.

## Main results

* `positionMean_eq_expectation`: for the ensembles over `V` it is the average of `dΓ((x - x₀)²)`;
* `positionMean_eq_tsum_lintegral`: **for every mixture of states it is given by the functions of
  the positions**.
-/

open Complex MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces SchwartzEnsembles
open Occupation Finsupp
open scoped InnerProductSpace SchwartzMap ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The space `ℝ³`. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin 3)

variable {ħ : ℝ} {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}

/-! ### The definition -/

/-- The coordinate `xᵢ - x₀ᵢ` of the position of a particle, on the amplitudes in the modes. -/
def onePosition (x₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Module.End ℂ (OneParticle modeValue) :=
  onModes (posOpN 3 i - (x₀ i : ℂ) • 1)

lemma isSymmetricOneBody_onePosition (x₀ : 𝓔) (i : Fin 3) :
    IsSymmetricOneBody (onePosition x₀ i) := by
  have h1 : IsSymmetricOnS (posOpN 3 i - (x₀ i : ℂ) • 1) := fun f g => by
    have h2 := (isStateSpace_schwartz 3 (one_ne_zero (α := ℝ))).inner_obs (.pos i) f g
    change ⟪schwartzInclusion 3 (posOpN 3 i f), schwartzInclusion 3 g⟫_ℂ =
      ⟪schwartzInclusion 3 f, schwartzInclusion 3 (posOpN 3 i g)⟫_ℂ at h2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h2, conj_ofReal]
  exact h1.inner_onModes

/-- `(x - x₀)² = ∑ᵢ (xᵢ - x₀ᵢ)²`. -/
lemma onModes_positionSq (x₀ : 𝓔) :
    onModes (positionSq x₀) = ∑ i, onePosition x₀ i * onePosition x₀ i := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, rfl⟩ := oneParticleEquiv.surjective f
  simp only [onePosition, positionSq, onModes_apply, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp]

/-- **The sum of the mean square distances of the particles from `x₀`**, the mean of
`dΓ((x - x₀)²)`, in any density operator. It can be infinite. -/
def positionMean (x₀ : EuclideanSpace ℝ (Fin 3))
    (ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) : ℝ≥0∞ :=
  sumSqMean (onePosition x₀) ρ

/-- **For the ensembles over `V` it is the average of the observable `dΓ((x - x₀)²)`.** -/
theorem positionMean_eq_expectation (x₀ : 𝓔)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    positionMean x₀ ρ = ENNReal.ofReal
      (expectation (incl modeValue) (incl modeValue ∘ₗ sumPositionSq x₀) ρ).re := by
  have h1 : ∀ (b : Module.End ℂ (OneParticle modeValue)) (hb : IsBoundedOneBody b),
      b = ∑ i, onePosition x₀ i * onePosition x₀ i → positionMean x₀ ρ =
        ENNReal.ofReal (expectation (incl modeValue) (incl modeValue ∘ₗ dGamma b hb) ρ).re := by
    rintro b hb rfl
    exact sumSqMean_eq_expectation (isSymmetricOneBody_onePosition x₀) hb hρ
  exact h1 _ _ (onModes_positionSq x₀)

/-! ### The amplitudes -/

/-- The linear combination of the amplitudes `F` with the coefficients of `(xᵢ - x₀ᵢ) eⱼ`. -/
def coordComb (x₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (F : (Fin 3 → ℕ) → ℂ) (j : Fin 3 → ℕ) :
    ℂ :=
  (√(((j i : ℝ) + 1) / 2) : ℂ) * F (Function.update j i (j i + 1)) +
    (√((j i : ℝ) / 2) : ℂ) * F (Function.update j i (j i - 1)) - (x₀ i : ℂ) * F j

/-- `(xᵢ - x₀ᵢ) eⱼ` in terms of the modes. -/
lemma onePosition_mode (x₀ : 𝓔) (i : Fin 3) (j : Fin 3 → ℕ) :
    onePosition x₀ i (mode modeValue j) =
      (√(((j i : ℝ) + 1) / 2) : ℂ) • mode modeValue (Function.update j i (j i + 1)) +
        (√((j i : ℝ) / 2) : ℂ) • mode modeValue (Function.update j i (j i - 1)) +
          (-(x₀ i : ℂ)) • mode modeValue j := by
  have h1 : posOpN 3 i (hermitePi j) = coordMulCLM i (hermitePi j) := by
    ext x
    rw [coordMulCLM_apply, posOpN_apply]
  simp only [← toOneParticle_hermitePi, ← oneParticleEquiv_apply]
  rw [onePosition, onModes_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, h1,
    coordMulCLM_hermitePi, sub_eq_add_neg, ← neg_smul, map_add, map_add, map_smul, map_smul,
    map_smul]

/-- `⟨a†ⱼ n, ψ⟩ = (aⱼ ψ)(n)`, for all states `ψ`. -/
lemma inner_creation_mode_occ (j : Fin 3 → ℕ) (n : (Fin 3 → ℕ) →₀ ℕ)
    (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    ⟪incl modeValue (creation (mode modeValue j) (occ modeValue n)), ψ⟫_ℂ = lower j ψ n := by
  rw [creation_mode_occ, map_smul, inner_smul_left, diagonalInclusion_basisState,
    inner_diagonalBasis, conj_ofReal, lower]

/-- The amplitudes of the mean, `⟨a†((xᵢ - x₀ᵢ) eⱼ) n, ψ⟩`. -/
lemma inner_sumSqVec_onePosition (x₀ : 𝓔) (i : Fin 3) (j : Fin 3 → ℕ) (n : (Fin 3 → ℕ) →₀ ℕ)
    (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    ⟪sumSqVec (onePosition x₀) (i, j, n), ψ⟫_ℂ = coordComb x₀ i (fun l => lower l ψ n) j := by
  have h1 : ∀ (f g : OneParticle modeValue) (χ : FockSpace modeValue),
      creation (f + g) χ = creation f χ + creation g χ := fun f g χ => by
    ext m
    simp only [coeff_creation_eq, coeff_add, add_mul, Finset.sum_add_distrib]
  have h2 : ∀ (z : ℂ) (f : OneParticle modeValue) (χ : FockSpace modeValue),
      creation (z • f) χ = z • creation f χ := fun z f χ => by
    ext m
    simp only [coeff_creation_eq, coeff_smul, Finset.mul_sum, mul_assoc]
  change ⟪incl modeValue (creation (onePosition x₀ i (mode modeValue j)) (occ modeValue n)),
    ψ⟫_ℂ = _
  rw [onePosition_mode, h1, h1, h2, h2, h2, map_add, map_add,
    map_smul, map_smul, map_smul, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_creation_mode_occ, inner_creation_mode_occ, inner_creation_mode_occ,
    conj_ofReal, conj_ofReal, map_neg, conj_ofReal, coordComb]
  ring

variable {N : ℕ}

/-- The amplitudes of `(x_{k,i} - x₀ᵢ) ψ_N` in the products of the modes. -/
lemma inner_coordSubLp_particleFn (x₀ : 𝓔) (k : Fin N) (i : Fin 3) (α : Fin N × Fin 3 → ℕ)
    (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    ⟪coordSubLp (k, i) (x₀ i) (hermitePi α), particleFn N ψ⟫_ℂ =
      coordComb x₀ i (fun l => tupleAmp ψ (Function.update (Function.curry α) k l))
        (Function.curry α k) := by
  have h1 : ∀ v, Function.curry (Function.update α (k, i) v) =
      Function.update (Function.curry α) k (Function.update (Function.curry α k) i v) := fun v => by
    funext k' i'
    by_cases hk : k' = k
    · subst hk
      by_cases hi : i' = i
      · subst hi
        simp [Function.curry]
      · simp [Function.curry, hi]
    · simp [Function.curry, hk]
  have h2 : ∀ β : Fin N × Fin 3 → ℕ, ⟪toLpCLM ℂ ℂ 2 volume (hermitePi β), particleFn N ψ⟫_ℂ =
      tupleAmp ψ (Function.curry β) := fun β => by
    rw [toLpCLM_apply, toLp_hermitePi, inner_particleFn]
  have h3 : coordSubLp (k, i) (x₀ i) (hermitePi α) = toLpCLM ℂ ℂ 2 volume
      (coordMulCLM (k, i) (hermitePi α) - (x₀ i : ℂ) • hermitePi α) := rfl
  rw [h3, coordMulCLM_hermitePi, map_sub, map_add, map_smul, map_smul, map_smul, inner_sub_left,
    inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, h2, h2, h2, h1, h1,
    conj_ofReal, conj_ofReal, conj_ofReal, coordComb, Function.update_eq_self]
  rfl

/-- **The removal of one particle**: the sum over the amplitudes with the `k`-th of `M + 1` modes
changed, in terms of the amplitudes for `M` particles. -/
lemma tsum_coordComb_tupleAmp {M : ℕ} (x₀ : 𝓔) (k : Fin (M + 1)) (i : Fin 3)
    (ψ : ((Fin 3 → ℕ) →₀ ℕ) → ℂ) :
    ((M : ℝ≥0∞) + 1) * ∑' J : Fin (M + 1) → Fin 3 → ℕ,
        ‖coordComb x₀ i (fun l => tupleAmp ψ (Function.update J k l)) (J k)‖ₑ ^ 2 =
      ∑' j, ∑' n : (Fin 3 → ℕ) →₀ ℕ,
        (if n.degree = M then 1 else 0) * ‖coordComb x₀ i (fun l => lower l ψ n) j‖ₑ ^ 2 := by
  -- by the symmetry it is enough to have `k = 0`
  have hk : ∑' J : Fin (M + 1) → Fin 3 → ℕ,
      ‖coordComb x₀ i (fun l => tupleAmp ψ (Function.update J k l)) (J k)‖ₑ ^ 2 =
        ∑' J : Fin (M + 1) → Fin 3 → ℕ,
          ‖coordComb x₀ i (fun l => tupleAmp ψ (Function.update J 0 l)) (J 0)‖ₑ ^ 2 := by
    rw [← (Equiv.arrowCongr (Equiv.swap 0 k) (Equiv.refl (Fin 3 → ℕ))).tsum_eq]
    refine tsum_congr fun J => ?_
    have h1 : ∀ l, Function.update (J ∘ Equiv.swap 0 k) k l =
        Function.update J 0 l ∘ Equiv.swap 0 k := fun l => by
      rw [← Equiv.swap_apply_left 0 k, Function.update_comp_equiv]
      simp
    change ‖coordComb x₀ i (fun l => tupleAmp ψ (Function.update (J ∘ Equiv.swap 0 k) k l))
      ((J ∘ Equiv.swap 0 k) k)‖ₑ ^ 2 = _
    simp only [h1, tupleAmp_comp_perm, Function.comp_apply, Equiv.swap_apply_right]
  rw [hk, ← (Fin.consEquiv fun _ => Fin 3 → ℕ).tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← tsum_tupleAmp, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun J => ?_
  have h1 : ((√((M : ℝ) + 1) : ℝ) : ℂ) *
      coordComb x₀ i (fun l => tupleAmp ψ (Fin.cons l J : Fin (M + 1) → Fin 3 → ℕ)) j =
        tupleAmp (fun n => coordComb x₀ i (fun l => lower l ψ n) j) J := by
    have h2 := fun l => sqrt_mul_tupleAmp ψ l J
    simp only [coordComb, mul_sub, mul_add, mul_left_comm ((√((M : ℝ) + 1) : ℝ) : ℂ), h2]
    simp only [tupleAmp]
    ring
  have h2 : ((M : ℝ≥0∞) + 1) = ‖((√((M : ℝ) + 1) : ℝ) : ℂ)‖ₑ ^ 2 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [one_mul, ← h1, eNorm_mul, mul_pow, ← h2]
  simp only [Fin.consEquiv_apply, Fin.update_cons_zero, Fin.cons_zero]

/-! ### The mean in terms of the functions of the positions -/

/-- `∑ᵢ ∫ |x_{k,i} - x₀ᵢ|² |ψ_N|² = ∫ |x_k - x₀|² |ψ_N|²`. -/
lemma sum_lintegral_coord (x₀ : 𝓔) (k : Fin N) (f : ParticleL2 N) :
    ∑ i, ∫⁻ x, ‖((x (k, i) - x₀ i : ℝ) : ℂ) * f x‖ₑ ^ 2 =
      ∫⁻ x, ENNReal.ofReal (∑ i, (x (k, i) - x₀ i) ^ 2) * ‖f x‖ₑ ^ 2 := by
  have hf : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable f).eNorm.pow_const 2
  have h1 : ∀ i (x : EuclideanSpace ℝ (Fin N × Fin 3)), ‖((x (k, i) - x₀ i : ℝ) : ℂ) * f x‖ₑ ^ 2 =
      ENNReal.ofReal ((x (k, i) - x₀ i) ^ 2) * ‖f x‖ₑ ^ 2 := fun i x => by
    rw [eNorm_mul, mul_pow, ← ofReal_norm ((x (k, i) - x₀ i : ℝ) : ℂ), Complex.norm_real,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp only [h1]
  rw [← lintegral_finsetSum' _ fun i _ => ?_]
  · refine lintegral_congr fun x => ?_
    rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  · have h2 : Continuous fun x : EuclideanSpace ℝ (Fin N × Fin 3) => (x (k, i) - x₀ i) ^ 2 := by
      fun_prop
    exact h2.measurable.ennreal_ofReal.aemeasurable.mul hf

/-- **The mean in a state `ψ` of the field**, also if `ψ` is not in `V`. -/
theorem tsum_enorm_inner_onePosition (x₀ : 𝓔) (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    ∑' q, ‖⟪sumSqVec (onePosition x₀) q, ψ⟫_ℂ‖ₑ ^ 2 =
      ∑' N : ℕ, ∑ k : Fin N, ∫⁻ x, ENNReal.ofReal (∑ i, (x (k, i) - x₀ i) ^ 2) *
        ‖particleFn N ψ x‖ₑ ^ 2 := by
  let T : Fin 3 → ℕ → ℝ≥0∞ := fun i M => ∑' j, ∑' n : (Fin 3 → ℕ) →₀ ℕ,
    (if n.degree = M then 1 else 0) * ‖coordComb x₀ i (fun l => lower l ψ n) j‖ₑ ^ 2
  -- the part with `M + 1` particles
  have h1 : ∀ M, ∑ k : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (∑ i, (x (k, i) - x₀ i) ^ 2) *
      ‖particleFn (M + 1) ψ x‖ₑ ^ 2 = ∑ i, T i M := fun M => by
    have h2 : ∀ (k : Fin (M + 1)) (i : Fin 3), ((M : ℝ≥0∞) + 1) *
        ∫⁻ x, ‖((x (k, i) - x₀ i : ℝ) : ℂ) * particleFn (M + 1) ψ x‖ₑ ^ 2 = T i M := fun k i => by
      rw [← tsum_enorm_inner_coord_sub_mul]
      simp only [inner_coordSubLp_particleFn, T]
      rw [← tsum_coordComb_tupleAmp x₀ k i ψ]
      congr 1
      exact (Equiv.curry (Fin (M + 1)) (Fin 3) ℕ).tsum_eq fun J : Fin (M + 1) → Fin 3 → ℕ =>
        ‖coordComb x₀ i (fun l => tupleAmp ψ (Function.update J k l)) (J k)‖ₑ ^ 2
    have h3 : ((M : ℝ≥0∞) + 1) ≠ 0 := by simp
    have h4 : ((M : ℝ≥0∞) + 1) ≠ ⊤ := by simp
    have h5 : ∀ k : Fin (M + 1), ∫⁻ x, ENNReal.ofReal (∑ i, (x (k, i) - x₀ i) ^ 2) *
        ‖particleFn (M + 1) ψ x‖ₑ ^ 2 = ((M : ℝ≥0∞) + 1)⁻¹ * ∑ i, T i M := fun k => by
      rw [← sum_lintegral_coord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h2 k i, ← mul_assoc, ENNReal.inv_mul_cancel h3 h4, one_mul]
    simp only [h5]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [ENNReal.mul_inv_cancel h3 h4, one_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [h1, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rw [Summable.tsum_finsetSum fun i _ => CompleteLattice.summable, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_prod']
  refine Eq.trans (tsum_congr fun j => ?_) (tsum_comm (f := fun j M =>
    ∑' n : (Fin 3 → ℕ) →₀ ℕ, (if n.degree = M then (1 : ℝ≥0∞) else 0) *
      ‖coordComb x₀ i (fun l => lower l ψ n) j‖ₑ ^ 2))
  simp only [inner_sumSqVec_onePosition]
  exact ((tsum_tsum_degree (fun _ => 1) fun n => coordComb x₀ i (fun l => lower l ψ n) j).trans
    (tsum_congr fun n => one_mul _)).symm

/-- **The mean in terms of the functions of the positions**: for a mixture `ρ = ∑ₐ pₐ |φₐ⟩⟨φₐ|` of
any states of the field, `positionMean x₀ ρ` is
`∑ₐ pₐ ∑_N ∑_k ∫ |x_k - x₀|² |φ_{a,N}(x₁, …, x_N)|²`. -/
theorem positionMean_eq_tsum_lintegral (x₀ : 𝓔) {ν : Type*} {p : ν → ℝ} (hp : ∀ a, 0 ≤ p a)
    {φ : ν → ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
    (hdec : ∀ x, HasSum (fun a => (p a : ℂ) • Wigner.proj (φ a) x) (ρ x)) :
    positionMean x₀ ρ = ∑' a, ENNReal.ofReal (p a) * ∑' N : ℕ, ∑ k : Fin N,
      ∫⁻ x, ENNReal.ofReal (∑ i, (x (k, i) - x₀ i) ^ 2) * ‖particleFn N (φ a) x‖ₑ ^ 2 := by
  rw [positionMean, sumSqMean_eq_tsum _ hp hdec]
  simp only [tsum_enorm_inner_onePosition]

end QuantumEnsembles.FreeField
