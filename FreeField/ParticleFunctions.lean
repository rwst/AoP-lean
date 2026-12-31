/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm
public import ForMathlib.Analysis.InnerProductSpace.l2OccupationTuples
public import FreeField.OscillatorWhiteNoise
public import FreeField.SecondQuantization

/-!
# The free scalar field: the states with `N` particles are the symmetric functions

Proposition 8 (2) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and the corresponding part of Proposition 18 (2). The mode model
describes a state `ψ` of the field by its amplitudes `ψ(n)` for the occupation numbers `n`. The part
of `ψ` with `N` particles is also given by a symmetric function `ψ_N(x₁, …, x_N)` of `N` positions.
Its amplitudes in the products of the modes are

`⟨e_{j₁} ⊗ ⋯ ⊗ e_{j_N}, ψ_N⟩ = ⟨a†_{j₁} ⋯ a†_{j_N} Ω, ψ⟩ / √N! = √(∏ⱼ nⱼ! / N!) ψ(n)`,

where `n` are the occupation numbers of `j₁, …, j_N`. The modes are the Hermite functions `e_j` of
the position, in units of the length `ℓ`. The functions of `N` momenta in the note are the Fourier
transforms, which are symmetric, or in `𝒮`, for the same states.

On `N` particles `D = ∑ᵢ hᵢ` is the oscillator `h` for functions on `ℝ³ᴺ`. So all powers of `D` are
finite on the part with `N` particles if and only if `ψ_N ∈ 𝒮(ℝ³ᴺ)`.

## Main definitions

* `particleFn N ψ`: the function `ψ_N`, in `L²(ℝ³ᴺ)`;
* `permute σ`: the permutation of the `N` positions;
* `IsSymmetricFn f`: `f` is a symmetric function of `N` positions.

## Main results

* `inner_particleFn_eq_prodState`: the amplitudes of `ψ_N` in the products of the modes;
* `enorm_particleFn_sq`: `‖ψ_N‖²` is the probability of `N` particles;
* `isSymmetricFn_particleFn`, `exists_particleFn_eq`: the functions `ψ_N` are all symmetric
  functions in `L²(ℝ³ᴺ)`;
* `exists_fock_iff_schwartz`: **Proposition 8 (2)**, the `N`-particle states in `V` are the
  symmetric functions in `𝒮(ℝ³ᴺ)`;
* `exists_fock_iff_forall_schwartz`: **Proposition 8 (2)**, the states of `V`;
* `exists_whiteNoise_iff_schwartz`: **Proposition 18 (2)**, the `N`-particle states in `V_G`.
-/

open Finsupp MeasureTheory SchwartzMap Occupation
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {N : ℕ}

/-- The space `L²(ℝ³ᴺ)` of the functions of `N` positions. The coordinate `(i, k)` is the `k`-th
coordinate of the `i`-th particle. -/
abbrev ParticleL2 (N : ℕ) : Type :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N × Fin 3)))

/-- The space `ℝ³ᴺ`. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin N × Fin 3)

/-! ### The function of `N` positions -/

/-- The value of `D` for `N` particles in the modes `α i` is `2 λ_α`, where `λ_α` is the eigenvalue
of the oscillator on `ℝ³ᴺ`. -/
lemma fockValue_occOf (α : Fin N × Fin 3 → ℕ) :
    fockValue modeValue (occOf (Function.curry α)) =
      2 * oscillatorEigenvalue (Fin N × Fin 3) α := by
  rw [fockValue, weight_occOf, oscillatorEigenvalue, Fintype.sum_prod_type]
  simp only [modeValue, Function.curry_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

/-- The sums of the squares of the amplitudes, with weights that depend on the occupation numbers.
-/
lemma tsum_tupleAmp_curry (F : ((Fin 3 → ℕ) →₀ ℕ) → ℝ≥0∞) (ψ : ((Fin 3 → ℕ) →₀ ℕ) → ℂ) :
    ∑' α : Fin N × Fin 3 → ℕ,
      F (occOf (Function.curry α)) * ‖tupleAmp ψ (Function.curry α)‖ₑ ^ 2 =
        ∑' n, (if n.degree = N then F n else 0) * ‖ψ n‖ₑ ^ 2 := by
  rw [← tsum_tupleAmp]
  exact (Equiv.curry (Fin N) (Fin 3) ℕ).tsum_eq fun J : Fin N → Fin 3 → ℕ =>
    F (occOf J) * ‖tupleAmp ψ J‖ₑ ^ 2

lemma tsum_degree_le (F : ((Fin 3 → ℕ) →₀ ℕ) → ℝ≥0∞) (ψ : ((Fin 3 → ℕ) →₀ ℕ) → ℂ) :
    ∑' n, (if n.degree = N then F n else 0) * ‖ψ n‖ₑ ^ 2 ≤ ∑' n, F n * ‖ψ n‖ₑ ^ 2 :=
  tsum_le_tsum fun n => mul_le_mul_left (by split_ifs <;> simp) _

lemma memℓp_tupleAmp (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    Memℓp (fun α : Fin N × Fin 3 → ℕ => tupleAmp ψ (Function.curry α)) 2 := by
  have h1 := tsum_tupleAmp_curry (N := N) (fun _ => 1) ψ
  have h2 := tsum_degree_le (N := N) (fun _ => 1) ψ
  simp only [one_mul] at h1 h2
  exact memℓp_two_iff.2 (ne_top_of_le_ne_top (memℓp_two_iff.1 (lp.memℓp ψ)) (h1.trans_le h2))

/-- **The function `ψ_N` of `N` positions** which describes the part of `ψ` with `N` particles. -/
def particleFn (N : ℕ) : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →ₗ[ℂ] ParticleL2 N where
  toFun ψ := hermitePiBasis.repr.symm ⟨_, memℓp_tupleAmp ψ⟩
  map_add' ψ φ := by
    rw [← map_add]
    refine congrArg _ (lp.ext (funext fun α => ?_))
    change tupleAmp (ψ + φ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) _ = tupleAmp ψ _ + tupleAmp φ _
    rw [tupleAmp, tupleAmp, tupleAmp, FunLike.coe_add, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (lp.ext (funext fun α => ?_))
    change tupleAmp (c • ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) _ = c * tupleAmp ψ _
    rw [tupleAmp, tupleAmp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The amplitude of `ψ_N` in the product of the modes `α 1, …, α N`. -/
lemma inner_particleFn (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) (α : Fin N × Fin 3 → ℕ) :
    ⟪hermitePiBasis α, particleFn N ψ⟫_ℂ = tupleAmp ψ (Function.curry α) := by
  rw [← HilbertBasis.repr_apply_apply]
  change hermitePiBasis.repr (hermitePiBasis.repr.symm _) α = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **The amplitudes of `ψ_N`**: `⟨e_{j₁} ⊗ ⋯ ⊗ e_{j_N}, ψ_N⟩ = ⟨a†_{j₁} ⋯ a†_{j_N} Ω, ψ⟩ / √N!`,
for `ψ ∈ V`. -/
theorem inner_particleFn_eq_prodState (ψ : FockSpace modeValue) (α : Fin N × Fin 3 → ℕ) :
    ⟪hermitePiBasis α, particleFn N (incl modeValue ψ)⟫_ℂ =
      ((√(N.factorial : ℝ) : ℝ) : ℂ)⁻¹ * ⟪incl modeValue (prodState modeValue
        (List.ofFn fun i => mode modeValue (Function.curry α i))), incl modeValue ψ⟫_ℂ := by
  rw [inner_particleFn]
  change tupleAmp (coeff ψ) _ = _
  generalize Function.curry α = J
  clear α
  induction N generalizing ψ with
  | zero =>
    rw [tupleAmp_zero, List.ofFn_zero, prodState, diagonalInclusion_basisState, inner_diagonalBasis]
    simp
    rfl
  | succ N ih =>
    have h1 := sqrt_mul_tupleAmp (coeff ψ) (J 0) (Fin.tail J)
    have h3 : lower (J 0) (coeff ψ) = coeff (annihilation (mode modeValue (J 0)) ψ) :=
      funext fun m => (coeff_annihilation_mode (J 0) ψ m).symm
    rw [Fin.cons_self_tail, h3, ih] at h1
    have h2 : ((√((N : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    rw [List.ofFn_succ, prodState, inner_creation, ← mul_right_inj' h2, h1, ← mul_assoc]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    rw [mul_inv, mul_inv_cancel_left₀ (by exact_mod_cast h2)]

/-- **`‖ψ_N‖²` is the probability of `N` particles.** -/
theorem enorm_particleFn_sq (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    ‖particleFn N ψ‖ₑ ^ 2 = ∑' n, (if n.degree = N then 1 else 0) * ‖ψ n‖ₑ ^ 2 := by
  rw [← tsum_enorm_inner_sq hermitePiBasis, ← tsum_tupleAmp_curry]
  simp only [inner_particleFn, one_mul]

/-! ### The symmetry -/

/-- The permutation of the `N` positions. -/
def permute (σ : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N × Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.prodCongr (Equiv.refl (Fin 3)))

/-- The `i`-th particle is moved to the place `σ i`. -/
lemma permute_apply (σ : Equiv.Perm (Fin N)) (x : 𝓔) (i : Fin N) (k : Fin 3) :
    permute σ x (σ i, k) = x (i, k) := by
  simp [permute, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- **`f` is a symmetric function of `N` positions.** -/
def IsSymmetricFn (f : ParticleL2 N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (fun x => f (permute σ x)) =ᵐ[volume] f

/-- `f ↦ f(x_{σ 1}, …, x_{σ N})` on `L²(ℝ³ᴺ)`. -/
def permuteL2 (σ : Equiv.Perm (Fin N)) : ParticleL2 N →ₗᵢ[ℂ] ParticleL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (permute σ).measurePreserving

lemma coeFn_permuteL2 (σ : Equiv.Perm (Fin N)) (f : ParticleL2 N) :
    permuteL2 σ f =ᵐ[volume] fun x => f (permute σ x) :=
  Lp.coeFn_compMeasurePreserving f (permute σ).measurePreserving

lemma isSymmetricFn_iff {f : ParticleL2 N} : IsSymmetricFn f ↔ ∀ σ, permuteL2 σ f = f :=
  ⟨fun h σ => Lp.ext ((coeFn_permuteL2 σ f).trans (h σ)), fun h σ =>
    (coeFn_permuteL2 σ f).symm.trans (by rw [h σ])⟩

/-- A permutation of the positions permutes the modes. -/
lemma permuteL2_hermitePiBasis (σ : Equiv.Perm (Fin N)) (α : Fin N × Fin 3 → ℕ) :
    permuteL2 σ (hermitePiBasis α) = hermitePiBasis fun p => α (σ p.1, p.2) := by
  rw [← toLp_hermitePi, ← toLp_hermitePi]
  refine Lp.ext ((coeFn_permuteL2 σ _).trans ?_)
  filter_upwards [(permute σ).measurePreserving.quasiMeasurePreserving.ae
    ((hermitePi α).coeFn_toLp two_ne_zero volume), (hermitePi fun p => α (σ p.1,
        p.2)).coeFn_toLp two_ne_zero volume]
    with x h1 h2
  rw [h1, h2, hermitePi_apply, hermitePi_apply, hermitePiFun, hermitePiFun]
  refine ((σ.prodCongr (Equiv.refl (Fin 3))).prod_comp fun p =>
    (TauCeti.hermiteFunction (α p) (permute σ x p) : ℂ)).symm.trans
      (Finset.prod_congr rfl fun p _ => ?_)
  change (TauCeti.hermiteFunction (α (σ p.1, p.2)) (permute σ x (σ p.1, p.2)) : ℂ) = _
  rw [permute_apply]

lemma inner_permuteL2 (σ : Equiv.Perm (Fin N)) (α : Fin N × Fin 3 → ℕ) (f : ParticleL2 N) :
    ⟪hermitePiBasis fun p => α (σ p.1, p.2), permuteL2 σ f⟫_ℂ = ⟪hermitePiBasis α, f⟫_ℂ := by
  rw [← permuteL2_hermitePiBasis, LinearIsometry.inner_map_map]

/-- A function is symmetric if and only if its amplitudes are. -/
lemma isSymmetricFn_iff_inner {f : ParticleL2 N} : IsSymmetricFn f ↔
    ∀ (σ : Equiv.Perm (Fin N)) (α : Fin N × Fin 3 → ℕ),
      ⟪hermitePiBasis fun p => α (σ p.1, p.2), f⟫_ℂ = ⟪hermitePiBasis α, f⟫_ℂ := by
  rw [isSymmetricFn_iff]
  refine forall_congr' fun σ => ⟨fun h α => ?_, fun h => eq_of_inner_hermitePiBasis_eq fun α => ?_⟩
  · conv_lhs => rw [← h]
    exact inner_permuteL2 σ α f
  · have h1 := inner_permuteL2 σ (fun p => α (σ.symm p.1, p.2)) f
    have h2 := h fun p => α (σ.symm p.1, p.2)
    simp only [Equiv.symm_apply_apply] at h1 h2
    exact h1.trans h2.symm

/-- **`ψ_N` is a symmetric function.** -/
theorem isSymmetricFn_particleFn (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    IsSymmetricFn (particleFn N ψ) :=
  isSymmetricFn_iff_inner.2 fun σ α => by
    rw [inner_particleFn, inner_particleFn]
    exact tupleAmp_comp_perm ψ (Function.curry α) σ

/-- **Every symmetric function in `L²(ℝ³ᴺ)` is `ψ_N`** for a state `ψ` with `N` particles. It is
unique, by `enorm_particleFn_sq`. -/
theorem exists_particleFn_eq {f : ParticleL2 N} (hf : IsSymmetricFn f) :
    ∃ ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ), (∀ n : (Fin 3 → ℕ) →₀ ℕ, n.degree ≠ N → ψ n = 0) ∧
      particleFn N ψ = f := by
  obtain ⟨ψ, hψ, hψf⟩ := exists_tupleAmp_eq
    (φ := fun J : Fin N → Fin 3 → ℕ => ⟪hermitePiBasis (Function.uncurry J), f⟫_ℂ)
    fun J σ => isSymmetricFn_iff_inner.1 hf σ (Function.uncurry J)
  have h1 : ∑' n, ‖ψ n‖ₑ ^ 2 ≠ ⊤ := by
    have h2 := tsum_tupleAmp_curry (N := N) (fun _ => 1) ψ
    simp only [one_mul, hψf, Function.uncurry_curry] at h2
    rw [tsum_enorm_inner_sq hermitePiBasis] at h2
    refine ne_top_of_le_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (le_trans ?_ h2.ge)
    refine tsum_le_tsum fun n => ?_
    by_cases hn : n.degree = N
    · rw [ite_eq_left hn, one_mul]
    · simp [hψ n hn]
  refine ⟨⟨ψ, memℓp_two_iff.2 h1⟩, hψ, eq_of_inner_hermitePiBasis_eq fun α => ?_⟩
  rw [inner_particleFn]
  exact (hψf _).trans (by rw [Function.uncurry_curry])

/-! ### Proposition 8 (2) -/

/-- `‖Dᵏ ψ_N‖² = ∑ₙ D(n)²ᵏ |ψ(n)|²`, over the `n` with `N` particles, if `ψ_N ∈ 𝒮`. Here
`D = 2 H` with the oscillator `H` on `ℝ³ᴺ`, and `oscillatorSeminorm k f = ‖Hᵏ f‖`. -/
lemma ofReal_oscillatorSeminorm_sq {ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
    {f : 𝓢(EuclideanSpace ℝ (Fin N × Fin 3), ℂ)} (hf : f.toLp 2 = particleFn N ψ) (k : ℕ) :
    ENNReal.ofReal ((2 ^ k * oscillatorSeminorm (Fin N × Fin 3) k f) ^ 2) =
      ∑' n, (if n.degree = N then ENNReal.ofReal (fockValue modeValue n ^ (2 * k)) else 0) *
        ‖ψ n‖ₑ ^ 2 := by
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq,
    ← tsum_tupleAmp_curry fun n => ENNReal.ofReal (fockValue modeValue n ^ (2 * k)),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun α => ?_
  rw [hermiteCoeff_apply, hf, inner_particleFn, fockValue_occOf, mul_pow, ← pow_mul, mul_comm k 2,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The part with `N ≥ 1` particles has finite powers of `D` if and only if `ψ_N ∈ 𝒮(ℝ³ᴺ)`. -/
theorem exists_schwartz_iff [NeZero N] (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    (∃ f : 𝓢(EuclideanSpace ℝ (Fin N × Fin 3), ℂ), f.toLp 2 = particleFn N ψ) ↔ ∀ k : ℕ,
      ∑' n, (if n.degree = N then ENNReal.ofReal (fockValue modeValue n ^ (2 * k)) else 0) *
        ‖ψ n‖ₑ ^ 2 ≠ ⊤ := by
  constructor
  · rintro ⟨f, hf⟩ k
    rw [← ofReal_oscillatorSeminorm_sq hf]
    exact ENNReal.ofReal_ne_top
  · intro h
    refine (exists_toLp_eq_iff_pow_mul_le _).2 fun k => ⟨√(∑' n, (if n.degree = N then
      ENNReal.ofReal (fockValue modeValue n ^ (2 * k)) else 0) * ‖ψ n‖ₑ ^ 2).toReal, fun α => ?_⟩
    have h0 := oscillatorEigenvalue_nonneg (ι := Fin N × Fin 3) α
    refine Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_iff_le_toReal (h k)).1 ?_)
    rw [← tsum_tupleAmp_curry fun n => ENNReal.ofReal (fockValue modeValue n ^ (2 * k))]
    refine le_trans ?_ (le_tsum _ α)
    rw [inner_particleFn, mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, fockValue_occOf, ← pow_mul, mul_comm k 2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact pow_le_pow_left₀ h0 (by linarith) _

lemma exists_incl_iff {ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)} :
    (∃ v : FockSpace modeValue, incl modeValue v = ψ) ↔
      ∃ v : FockSpace modeValue, coeff v = ψ :=
  ⟨fun ⟨v, hv⟩ => ⟨v, congrArg (fun z : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) => (z : _ → ℂ)) hv⟩,
    fun ⟨v, hv⟩ => ⟨v, lp.ext hv⟩⟩

/-- **Proposition 8 (2), the states with `N` particles**: a state `ψ` with `N ≥ 1` particles is in
`V` if and only if its function `ψ_N` is in `𝒮(ℝ³ᴺ)`. By `isSymmetricFn_particleFn` and
`exists_particleFn_eq` the functions `ψ_N` are all symmetric functions. -/
theorem exists_fock_iff_schwartz [NeZero N] {ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
    (hψ : ∀ n : (Fin 3 → ℕ) →₀ ℕ, n.degree ≠ N → ψ n = 0) :
    (∃ v : FockSpace modeValue, incl modeValue v = ψ) ↔
      ∃ f : 𝓢(EuclideanSpace ℝ (Fin N × Fin 3), ℂ), f.toLp 2 = particleFn N ψ := by
  rw [exists_incl_iff, exists_fockSpace_iff, exists_schwartz_iff]
  refine forall_congr' fun k => ?_
  rw [tsum_congr fun n => ?_]
  by_cases hn : n.degree = N
  · rw [ite_eq_left hn]
  · simp [hψ n hn]

/-- The sum over the numbers of particles. -/
lemma tsum_tsum_degree (F : ((Fin 3 → ℕ) →₀ ℕ) → ℝ≥0∞) (ψ : ((Fin 3 → ℕ) →₀ ℕ) → ℂ) :
    ∑' N : ℕ, ∑' n, (if n.degree = N then F n else 0) * ‖ψ n‖ₑ ^ 2 = ∑' n, F n * ‖ψ n‖ₑ ^ 2 := by
  rw [_root_.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_right, tsum_eq_single n.degree fun N hN => ite_eq_right hN.symm,
    ite_eq_left rfl]

/-- **Proposition 8 (2), the states of `V`**: `ψ` is in `V` if and only if every `ψ_N`, `N ≥ 1`, is
a Schwartz function `f_N`, and `∑_N ‖Dᵏ f_N‖² < ∞` for every `k`. Here `D = 2 H` with the oscillator
`H` on `ℝ³ᴺ`, and `oscillatorSeminorm k f = ‖Hᵏ f‖`. -/
theorem exists_fock_iff_forall_schwartz (ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)) :
    (∃ v : FockSpace modeValue, incl modeValue v = ψ) ↔
      ∃ f : ∀ N : ℕ, 𝓢(EuclideanSpace ℝ (Fin (N + 1) × Fin 3), ℂ),
        (∀ N, (f N).toLp 2 = particleFn (N + 1) ψ) ∧ ∀ k : ℕ, ∑' N,
          ENNReal.ofReal ((2 ^ k * oscillatorSeminorm (Fin (N + 1) × Fin 3) k (f N)) ^ 2) ≠ ⊤ := by
  rw [exists_incl_iff, exists_fockSpace_iff]
  constructor
  · intro h
    choose f hf using fun N : ℕ => (exists_schwartz_iff (N := N + 1) ψ).2 fun k =>
      ne_top_of_le_ne_top (h k) (tsum_degree_le _ _)
    refine ⟨f, hf, fun k => ?_⟩
    simp only [ofReal_oscillatorSeminorm_sq (hf _)]
    refine ne_top_of_le_ne_top (h k) (le_trans ?_ (tsum_tsum_degree _ _).le)
    exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun N => ∑' n,
      (if n.degree = N then ENNReal.ofReal (fockValue modeValue n ^ (2 * k)) else 0) * ‖ψ n‖ₑ ^ 2
  · rintro ⟨f, hf, h⟩ k
    rw [← tsum_tsum_degree, tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · -- no particles
      refine ne_top_of_le_ne_top (memℓp_two_iff.1 (lp.memℓp ψ)) (tsum_le_tsum fun n => ?_)
      refine mul_le_of_le_one_left' ?_
      split_ifs with hn
      · rw [(degree_eq_zero_iff n).1 hn, fockValue, map_zero]
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · simp [hk]
      · exact zero_le
    · have h1 := h k
      simp only [ofReal_oscillatorSeminorm_sq (hf _)] at h1
      exact h1

/-! ### Proposition 18 (2) -/

/-- **Proposition 18 (2), the states with `N` particles**: a state `ψ` with `N ≥ 1` particles is in
the white noise space `V_G` if and only if its function `ψ_N` is in `𝒮(ℝ³ᴺ)`. So `V` and `V_G` have
the same states with `N` particles, the symmetric functions in `𝒮(ℝ³ᴺ)`. -/
theorem exists_whiteNoise_iff_schwartz [NeZero N]
    {ψ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)} (hψ : ∀ n : (Fin 3 → ℕ) →₀ ℕ, n.degree ≠ N → ψ n = 0) :
    (∃ v : WhiteNoiseSpace modeValue, inclG modeValue v = ψ) ↔
      ∃ f : 𝓢(EuclideanSpace ℝ (Fin N × Fin 3), ℂ), f.toLp 2 = particleFn N ψ := by
  rw [← exists_fock_iff_schwartz hψ, exists_incl_iff,
    ← exists_whiteNoise_iff_exists_fock (h := modeValue) (N := N) fun n hn => hψ n hn.ne']
  exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg (fun z : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) => (z : _ → ℂ)) hv⟩,
    fun ⟨v, hv⟩ => ⟨v, lp.ext hv⟩⟩

end QuantumEnsembles.FreeField
