/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldDynamics
public import SchwartzEnsembles.FreeField.FieldEigenstates
public import SchwartzEnsembles.FreeField.WhiteNoisePower

/-!
# The free scalar field: eigenstates of all fields on the white noise space

Theorem 21 (4) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and (1), (3) and the statements on the `Πⱼ` for the white noise space
`V_G`.

For real values `yⱼ` there is a joint eigenstate of all `Φⱼ` on `V_G` if and only if
`∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p`, that is, if and only if `f ↦ ∑ⱼ fⱼ yⱼ` is a continuous
functional on the one-particle states. For the oscillator in `ℝ³` these are the real tempered
distributions. The eigenstate `ev_y` with `ev_y(Ω) = 1` satisfies

`|ev_y(ψ)| ≤ (tr G⁻⁴ᵖ)^{1/4} exp ((1/ħ) ∑ⱼ yⱼ² / (hⱼ²ᵖ + 1)) ‖Gᵖ ψ‖`   (Eq. (24)).

By Mehler's formula the constant is the smallest one: its square is
`∑ₙ |ev_y(|n⟩)|² ∏ⱼ hⱼ^{-2p nⱼ}` (`tsum_hermiteProd_sq`).

For a one-particle state `f` with real amplitudes, `ev_y(Φ(f) ψ) = y(f) ev_y(ψ)` with
`y(f) = ∑ⱼ fⱼ yⱼ`. This is the first step of (5); the field in space is in
`SchwartzEnsembles.FreeField.FieldConfigurations`.

## Main definitions

* `IsTempered h y`: `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p`;
* `fieldEigenstate ħ y`: the eigenstate `ev_y`.

## Main results

* `tsum_hermiteProd_sq`: the norm of `ev_y` for the seminorm `‖Gᵖ ψ‖`;
* `isTempered_iff_exists_functional`: the condition on `y`;
* `exists_isJointEigenstateG_iff`, `isJointEigenstate_fieldEigenstate`: **Theorem 21 (4)**;
* `norm_fieldEigenstate_le`: **Eq. (24)**;
* `eq_smul_fieldEigenstate`: every joint eigenstate is a multiple of `ev_y`;
* `fieldEigenstate_fieldG`: `ev_y(Φ(f) ψ) = y(f) ev_y(ψ)`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace
open Polynomial hiding mem_support_iff

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelowOne h] {ħ : ℝ}

/-! ### The fields of the modes on `V_G` -/

section Modes

variable [Countable ι]

theorem isModeField_fieldG : IsModeField ħ fun j => fieldG ħ (mode h j) where
  continuous j := continuous_fieldG _
  apply_basisState j n := by
    refine diagonalMap_injective isPowerBounded_fockValue ?_
    have h1 := (isModeField_field (ħ := ħ) (h := h)).apply_basisState j n
    simp only [map_smul, map_add, diagonalMap_basisState]
    rw [toFock_fieldG, diagonalMap_basisState]
    exact h1

omit [Countable ι] in
/-- `i^N Φⱼ = Πⱼ i^N` on `V_G`. -/
lemma momentumG_numberPhase (j : ι) (v : WhiteNoiseSpace h) :
    momentumG ħ (mode h j) (numberPhase prodValue_nonneg Complex.norm_I v) =
      numberPhase prodValue_nonneg Complex.norm_I (fieldG ħ (mode h j) v) := by
  have h1 : ∀ v : WhiteNoiseSpace h, toFock h (numberPhase prodValue_nonneg Complex.norm_I v) =
      numberPhase fockValue_nonneg Complex.norm_I (toFock h v) := fun v => by
    ext n
    rw [coeff_diagonalMap, coeff_numberPhase, coeff_numberPhase, coeff_diagonalMap]
  refine diagonalMap_injective isPowerBounded_fockValue ?_
  rw [toFock_momentumG, h1, h1, toFock_fieldG, momentum_numberPhase]

/-- **From the fields to the conjugate fields, on `V_G`.** -/
theorem isJointEigenstate_momentumG_iff {J : Type*} (f : J → ι) {y : J → ℂ}
    {e : WhiteNoiseSpace h →ₗ[ℂ] ℂ} :
    IsJointEigenstate (whiteNoiseTopology h) (fun i => momentumG ħ (mode h (f i))) y e ↔
      IsJointEigenstate (whiteNoiseTopology h) (fun i => fieldG ħ (mode h (f i))) y
        (e ∘ₗ numberPhase prodValue_nonneg Complex.norm_I) :=
  isJointEigenstate_conj_iff prodValue_nonneg Complex.norm_I
    (w := -Complex.I) (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    fun i => momentumG_numberPhase (f i)

variable (hħ : 0 < ħ) {y : ι → ℂ} {e : WhiteNoiseSpace h →ₗ[ℂ] ℂ}
include hħ

/-- **Theorem 21 (1) on `V_G`**: `e(|n⟩) = e(Ω) ∏ⱼ χ_{nⱼ}(uⱼ)`. -/
theorem apply_basisState_of_isJointEigenstateG
    (he : IsJointEigenstate (whiteNoiseTopology h) (fun j => fieldG ħ (mode h j)) y e)
    (n : ι →₀ ℕ) : e (basisState _ n) = e (basisState _ 0) * hermiteProd (unitless ħ y) n :=
  isModeField_fieldG.apply_basisState_eq prodValue_nonneg hħ he n

/-- **Theorem 21 (1) on `V_G`, for the `Πⱼ`**: `e(|n⟩) = e(Ω) (-i)^{∑ⱼ nⱼ} ∏ⱼ χ_{nⱼ}(uⱼ)`. -/
theorem apply_basisState_of_isJointEigenstate_momentumG
    (he : IsJointEigenstate (whiteNoiseTopology h) (fun j => momentumG ħ (mode h j)) y e)
    (n : ι →₀ ℕ) : e (basisState _ n) =
      e (basisState _ 0) * ((-Complex.I) ^ n.degree * hermiteProd (unitless ħ y) n) := by
  have h1 := apply_basisState_of_isJointEigenstateG hħ
    ((isJointEigenstate_momentumG_iff id).1 he) n
  rw [LinearMap.comp_apply, LinearMap.comp_apply, numberPhase_basisState, numberPhase_basisState,
    map_smul, map_smul, map_zero, pow_zero, one_smul, smul_eq_mul] at h1
  have h2 : (-Complex.I) ^ n.degree * Complex.I ^ n.degree = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  linear_combination (-Complex.I) ^ n.degree * h1 - e (basisState _ n) * h2

end Modes

/-! ### The condition on the values -/

/-- The numbers `yⱼ` grow at most like a power of `hⱼ`: `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p`. For the
oscillator in `ℝ³` this says that `f ↦ ∑ⱼ fⱼ yⱼ` is a tempered distribution. -/
def IsTempered (h : ι → ℝ) (y : ι → ℝ) : Prop :=
  ∃ p : ℕ, Summable fun j => y j ^ 2 * (h j ^ (2 * p))⁻¹

lemma summable_mul_inv_pow_mono {z : ι → ℝ} (hz : ∀ j, 0 ≤ z j) {p q : ℕ} (hpq : p ≤ q)
    (hs : Summable fun j => z j * (h j ^ p)⁻¹) : Summable fun j => z j * (h j ^ q)⁻¹ := by
  refine hs.of_nonneg_of_le (fun j => mul_nonneg (hz j) (inv_nonneg.2 (pow_nonneg (pos h j).le _)))
    fun j => ?_
  have h1 := one_lt h j
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (pos h j) _)
    (pow_le_pow_right₀ h1.le hpq)) (hz j)

/-- `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p` if and only if `∑ⱼ yⱼ² (1 + hⱼ)^{-2p} < ∞` for some `p`. -/
lemma isTempered_iff_dualSum {y : ι → ℝ} :
    IsTempered h y ↔ ∃ k, dualSum h k (fun j => (y j : ℂ)) ≠ ⊤ := by
  have h0 : ∀ k, dualSum h k (fun j => (y j : ℂ)) =
      ∑' j, ENNReal.ofReal (((1 + h j) ^ (2 * k))⁻¹ * y j ^ 2) := fun k => by
    refine tsum_congr fun j => ?_
    have h1 := pos h j
    rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Complex.norm_real,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  refine exists_congr fun k => ?_
  have h1 : ∀ j, 0 ≤ ((1 + h j) ^ (2 * k))⁻¹ * y j ^ 2 := fun j => by
    have := pos h j
    positivity
  rw [h0, ← summable_iff_tsum_ofReal_ne_top h1]
  constructor
  · refine fun hs => hs.of_nonneg_of_le h1 fun j => ?_
    have h2 := pos h j
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ h2.le (by linarith) _)) (sq_nonneg _)
  · refine fun hs => (hs.mul_left (2 ^ (2 * k))).of_nonneg_of_le (fun j => by
      have := pos h j
      positivity) fun j => ?_
    have h2 := one_lt h j
    have h3 := pos h j
    have h4 : (h j ^ (2 * k))⁻¹ ≤ 2 ^ (2 * k) * ((1 + h j) ^ (2 * k))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc y j ^ 2 * (h j ^ (2 * k))⁻¹ ≤ y j ^ 2 * (2 ^ (2 * k) * ((1 + h j) ^ (2 * k))⁻¹) := by
          gcongr
      _ = _ := by ring

/-- **The condition on `y`**: `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p` if and only if there is a
continuous functional on the one-particle states with the values `yⱼ` on the modes. -/
theorem isTempered_iff_exists_functional [Countable ι] {y : ι → ℝ} : IsTempered h y ↔
    ∃ T : OneParticle h →ₗ[ℂ] ℂ, (letI := diagonalTopology h; Continuous T) ∧
      ∀ j, T (mode h j) = y j :=
  isTempered_iff_dualSum.trans
    (exists_continuous_functional_iff (fun j => (pos h j).le) fun j => (y j : ℂ)).symm

/-! ### The norm of the eigenstates -/

/-- One mode: Mehler's formula in `[0, ∞]`. -/
lemma tsum_normHermite_mul_pow (u : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal (r ^ k) * ‖normHermite k (u : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((√(1 - r ^ 2))⁻¹ * Real.exp (r / (1 + r) * u ^ 2)) := by
  have hs := hasSum_normHermite_sq_mul_pow u (abs_lt.2 ⟨by linarith, h1⟩)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
  refine tsum_congr fun k => ?_
  have h2 := normHermite_ofReal (𝕜 := ℂ) k u
  rw [RCLike.ofReal_eq_complex_ofReal] at h2
  rw [h2, ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma inv_pow_lt_one {p : ℕ} (hp : 1 ≤ p) (j : ι) : (h j ^ (2 * p))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt h j) (by omega))

/-- **The norm of the eigenstates**: for real `uⱼ`,
`∑ₙ ∏ⱼ hⱼ^{-2p nⱼ} χ_{nⱼ}(uⱼ)² = (tr G⁻⁴ᵖ)^{1/2} exp (∑ⱼ uⱼ² / (hⱼ²ᵖ + 1))`. -/
theorem tsum_hermiteProd_sq (u : ι → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hs : Summable fun j => (h j ^ (4 * p))⁻¹)
    (hu : Summable fun j => u j ^ 2 * (h j ^ (2 * p))⁻¹) :
    ∑' n : ι →₀ ℕ, ENNReal.ofReal (prodValue h n ^ (2 * p))⁻¹ *
        ‖hermiteProd (fun j => (u j : ℂ)) n‖ₑ ^ 2 =
      ENNReal.ofReal (√(traceG h ((4 * p : ℕ) : ℝ)) *
        Real.exp (∑' j, u j ^ 2 / (h j ^ (2 * p) + 1))) := by
  set r : ι → ℝ := fun j => (h j ^ (2 * p))⁻¹ with hr
  have hr0 : ∀ j, 0 < r j := fun j => inv_pos.2 (pow_pos (pos h j) _)
  have hr1 : ∀ j, r j < 1 := inv_pow_lt_one hp
  set g : ι → ℕ → ℝ≥0∞ := fun j k =>
    ENNReal.ofReal (r j ^ k) * ‖normHermite k ((u j : ℝ) : ℂ)‖ₑ ^ 2 with hg
  have hg0 : ∀ j, g j 0 = 1 := fun j => by simp [hg]
  have h1 : ∀ n : ι →₀ ℕ, ENNReal.ofReal (prodValue h n ^ (2 * p))⁻¹ *
      ‖hermiteProd (fun j => (u j : ℂ)) n‖ₑ ^ 2 = n.prod g := fun n => by
    have h2 : (prodValue h n ^ (2 * p))⁻¹ = ∏ j ∈ n.support, r j ^ n j := by
      rw [prodValue, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [hr, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [h2, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (hr0 j).le _, hermiteProd,
      Finsupp.prod, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [hg, ofReal_norm]
  simp only [h1]
  rw [ENNReal.tsum_finsupp_prod hg0]
  -- the finite products
  have h2 : ∀ s : Finset ι, ∏ j ∈ s, ∑' k, g j k = ENNReal.ofReal
      (√(∏ j ∈ s, (1 - h j ^ (-((4 * p : ℕ) : ℝ)))⁻¹) *
        Real.exp (∑ j ∈ s, u j ^ 2 / (h j ^ (2 * p) + 1))) := fun s => by
    have h3 : ∀ j, ∑' k, g j k = ENNReal.ofReal (√((1 - h j ^ (-((4 * p : ℕ) : ℝ)))⁻¹) *
        Real.exp (u j ^ 2 / (h j ^ (2 * p) + 1))) := fun j => by
      rw [hg, tsum_normHermite_mul_pow _ (hr0 j).le (hr1 j)]
      have h4 : r j ^ 2 = h j ^ (-((4 * p : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (pos h j).le, Real.rpow_natCast, hr, inv_pow, ← pow_mul]
        congr 2
        ring
      have h5 : r j / (1 + r j) * u j ^ 2 = u j ^ 2 / (h j ^ (2 * p) + 1) := by
        have h6 : 0 < h j ^ (2 * p) := pow_pos (pos h j) _
        rw [hr]
        field_simp
      rw [h4, h5, Real.sqrt_inv]
    simp only [h3]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, Finset.prod_mul_distrib,
      ← Real.exp_sum]
    congr 2
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, Real.sqrt_mul]
      have h7 := rpow_neg_lt_one (h := h) (p := ((4 * p : ℕ) : ℝ)) (by
        exact_mod_cast (by omega : 0 < 4 * p)) j
      exact inv_nonneg.2 (by linarith)
  have hmono : Monotone fun s : Finset ι => ∏ j ∈ s, ∑' k, g j k := fun s t hst =>
    Finset.prod_le_prod_of_subset_of_one_le hst fun j _ _ => by
      rw [← hg0 j]
      exact le_tsum _ 0
  refine tendsto_nhds_unique (tendsto_atTop_iSup hmono) ?_
  simp only [h2]
  refine ENNReal.tendsto_ofReal (Tendsto.mul ?_ ?_)
  · refine (Real.continuous_sqrt.tendsto _).comp ?_
    refine hasProd_traceG (by exact_mod_cast (by omega : 0 < 4 * p)) (hs.congr fun j => ?_)
    rw [Real.rpow_neg (pos h j).le, Real.rpow_natCast]
  · refine (Real.continuous_exp.tendsto _).comp ?_
    refine Summable.hasSum (hu.of_nonneg_of_le (fun j => ?_) fun j => ?_)
    · have := pow_pos (pos h j) (2 * p)
      positivity
    · have h3 := pow_pos (pos h j) (2 * p)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ h3 (by linarith)) (sq_nonneg _)

/-! ### The eigenstates of all fields -/

omit [IsBoundedBelowOne h] in
/-- The amplitude of `|n⟩` in `Gᵏ ψ`. -/
lemma coeff_prodOp_pow (k : ℕ) (x : WhiteNoiseSpace h) (n : ι →₀ ℕ) :
    coeff ((prodOp h ^ k) x) n = (((prodValue h n) ^ k : ℝ) : ℂ) * coeff x n := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, coeff_diagonalOp]
    push_cast
    ring

lemma unitless_ofReal (y : ι → ℝ) :
    unitless ħ (fun j => (y j : ℂ)) = fun j => ((√(2 / ħ) * y j : ℝ) : ℂ) :=
  funext fun j => by rw [unitless, Complex.ofReal_mul]

/-- `uⱼ² = (2/ħ) yⱼ²`. -/
lemma unitless_sq (hħ : 0 < ħ) (y : ℝ) : (√(2 / ħ) * y) ^ 2 = 2 / ħ * y ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `G ≤ 1 + G`, for the sums of the amplitudes. -/
lemma dualSum_prodValue_le (k : ℕ) (c : (ι →₀ ℕ) → ℂ) : dualSum (prodValue h) k c ≤
    ∑' n : ι →₀ ℕ, ENNReal.ofReal (prodValue h n ^ (2 * k))⁻¹ * ‖c n‖ₑ ^ 2 :=
  tsum_le_tsum fun n => by
    have h1 := prodValue_pos (h := h) n
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)) _
    exact pow_le_pow_left₀ h1.le (by linarith) _

/-- The products of Hermite polynomials belong to a continuous functional on `V_G`, if the values
grow at most like a power of `h`. -/
lemma exists_dualSum_hermiteProd_ne_top [hh : IsPowerSummable h] {u : ι → ℝ}
    (hu : IsTempered h u) :
    ∃ k, dualSum (prodValue h) k (hermiteProd fun j => (u j : ℂ)) ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hh.out
  refine ⟨p + q + 1, ne_top_of_le_ne_top ?_ (dualSum_prodValue_le _ _)⟩
  rw [tsum_hermiteProd_sq u (by omega) ?_ (summable_mul_inv_pow_mono (fun j => sq_nonneg _)
    (by omega) hp)]
  · exact ENNReal.ofReal_ne_top
  · have h1 := summable_mul_inv_pow_mono (h := h) (z := fun _ => 1) (fun _ => zero_le_one)
      (by omega : q ≤ 4 * (p + q + 1)) (by simpa using hq)
    simpa using h1

open Classical in
/-- **The eigenstate `ev_y`** of all fields `Φⱼ` with the real values `yⱼ`, relative to the vacuum:
`ev_y(ψ) = ∑ₙ ψₙ ∏ⱼ χ_{nⱼ}(uⱼ)` with `uⱼ = √(2/ħ) yⱼ`. It is set to `0` if there is no such
continuous functional. -/
def fieldEigenstate (h : ι → ℝ) [IsBoundedBelowOne h] (ħ : ℝ) (y : ι → ℝ) :
    WhiteNoiseSpace h →ₗ[ℂ] ℂ :=
  if hy : ∃ k, dualSum (prodValue h) k (hermiteProd (unitless ħ fun j => (y j : ℂ))) ≠ ⊤ then
    coeffFunctional prodValue_nonneg _ hy else 0

section Eigenstate

variable [IsPowerSummable h] {y : ι → ℝ}

omit [IsBoundedBelowOne h] [IsPowerSummable h] in
lemma IsTempered.const_mul (hy : IsTempered h y) (c : ℝ) : IsTempered h fun j => c * y j := by
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, (hp.mul_left (c ^ 2)).congr fun j => by ring⟩

lemma exists_dualSum_unitless_ne_top (hy : IsTempered h y) (ħ : ℝ) :
    ∃ k, dualSum (prodValue h) k (hermiteProd (unitless ħ fun j => (y j : ℂ))) ≠ ⊤ := by
  rw [unitless_ofReal]
  exact exists_dualSum_hermiteProd_ne_top (hy.const_mul _)

lemma fieldEigenstate_eq (hy : IsTempered h y) (ħ : ℝ) : fieldEigenstate h ħ y =
    coeffFunctional prodValue_nonneg _ (exists_dualSum_unitless_ne_top hy ħ) :=
  dite_eq_left _

lemma fieldEigenstate_apply (hy : IsTempered h y) (ψ : WhiteNoiseSpace h) :
    fieldEigenstate h ħ y ψ =
      ∑' n, hermiteProd (unitless ħ fun j => (y j : ℂ)) n * coeff ψ n := by
  rw [fieldEigenstate_eq hy]
  rfl

lemma fieldEigenstate_basisState (hy : IsTempered h y) (n : ι →₀ ℕ) :
    fieldEigenstate h ħ y (basisState _ n) =
      hermiteProd (unitless ħ fun j => (y j : ℂ)) n := by
  rw [fieldEigenstate_eq hy, coeffFunctional_basisState]

/-- `ev_y(Ω) = 1`. -/
lemma fieldEigenstate_vacuum (hy : IsTempered h y) :
    fieldEigenstate h ħ y (basisState _ 0) = 1 := by
  rw [fieldEigenstate_basisState hy, hermiteProd_zero]

variable [Countable ι]

/-- **Theorem 21 (4)**: `ev_y` is a joint eigenstate of all `Φⱼ` with the values `yⱼ`. -/
theorem isJointEigenstate_fieldEigenstate (hħ : 0 < ħ) (hy : IsTempered h y) :
    IsJointEigenstate (whiteNoiseTopology h) (fun j => fieldG ħ (mode h j)) (fun j => (y j : ℂ))
      (fieldEigenstate h ħ y) := by
  rw [fieldEigenstate_eq hy]
  exact isModeField_fieldG.isJointEigenstate_coeffFunctional prodValue_nonneg hħ _
    hermiteProd_zero id fun j =>
      modeRecursion_hermiteProd (u := unitless ħ fun j => (y j : ℂ)) j

/-- **Theorem 21 (4)**: every joint eigenstate with the values `yⱼ` is a multiple of `ev_y`. -/
theorem eq_smul_fieldEigenstate (hħ : 0 < ħ) (hy : IsTempered h y)
    {e : WhiteNoiseSpace h →ₗ[ℂ] ℂ} (he : IsJointEigenstate (whiteNoiseTopology h)
      (fun j => fieldG ħ (mode h j)) (fun j => (y j : ℂ)) e) :
    e = e (basisState _ 0) • fieldEigenstate h ħ y := by
  refine eq_of_apply_basisState prodValue_nonneg he.continuous ?_ fun n => ?_
  · let := whiteNoiseTopology h
    exact (isJointEigenstate_fieldEigenstate hħ hy).continuous.const_smul _
  · rw [apply_basisState_of_isJointEigenstateG hħ he, LinearMap.smul_apply,
      fieldEigenstate_basisState hy, smul_eq_mul]

/-- **Theorem 21 (4)**: for real values `yⱼ` there is a joint eigenstate of all `Φⱼ` on `V_G` if and
only if `∑ⱼ yⱼ² hⱼ^{-2p} < ∞` for some `p`. -/
theorem exists_isJointEigenstateG_iff (hħ : 0 < ħ) :
    (∃ e, IsJointEigenstate (whiteNoiseTopology h) (fun j => fieldG ħ (mode h j))
      (fun j => (y j : ℂ)) e) ↔ IsTempered h y := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun hy => ⟨_, isJointEigenstate_fieldEigenstate hħ hy⟩⟩
  have h0 := isModeField_fieldG.apply_vacuum_ne_zero prodValue_nonneg hħ he
  obtain ⟨k, hk⟩ := exists_dualSum_ne_top prodValue_nonneg he.continuous
  -- the states with one particle
  have h1 : ∀ j, e (basisState _ (single j 1)) = e (basisState _ 0) * ((√(2 / ħ) * y j : ℝ) : ℂ) :=
    fun j => by
      rw [apply_basisState_of_isJointEigenstateG hħ he, hermiteProd_single, normHermite_one,
        unitless_ofReal]
  have h2 : ‖e (basisState _ 0) * ((√(2 / ħ) : ℝ) : ℂ)‖ₑ ^ 2 * dualSum h k (fun j => (y j : ℂ)) ≤
      dualSum (prodValue h) k (fun n => e (basisState _ n)) := by
    refine le_trans (le_of_eq ?_) (_root_.tsum_comp_le_tsum_of_injective
      (single_left_injective one_ne_zero) fun n : ι →₀ ℕ =>
        ENNReal.ofReal ((1 + prodValue h n) ^ (2 * k))⁻¹ * ‖e (basisState _ n)‖ₑ ^ 2)
    rw [dualSum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [h1, prodValue_single, pow_one, Complex.ofReal_mul,
      ← mul_assoc (e _), eNorm_mul (_ * _) (y j : ℂ), mul_pow]
    ring
  refine isTempered_iff_dualSum.2 ⟨k, fun htop => ?_⟩
  have h3 : ‖e (basisState _ 0) * ((√(2 / ħ) : ℝ) : ℂ)‖ₑ ^ 2 ≠ 0 := pow_ne_zero _
    (eNorm_ne_zero.2 (mul_ne_zero h0 (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2
      (by positivity)).ne')))
  rw [htop, ENNReal.mul_top h3] at h2
  exact hk (top_le_iff.1 h2)

/-- **Theorem 21 (4) for the `Πⱼ`.** -/
theorem exists_isJointEigenstate_momentumG_iff (hħ : 0 < ħ) :
    (∃ e, IsJointEigenstate (whiteNoiseTopology h) (fun j => momentumG ħ (mode h j))
      (fun j => (y j : ℂ)) e) ↔ IsTempered h y := by
  rw [← exists_isJointEigenstateG_iff hħ]
  refine ⟨fun ⟨e, he⟩ => ⟨_, (isJointEigenstate_momentumG_iff id).1 he⟩, fun ⟨e, he⟩ =>
    ⟨e ∘ₗ numberPhase prodValue_nonneg (z := -Complex.I) (by rw [norm_neg, Complex.norm_I]),
      (isJointEigenstate_momentumG_iff id).2 ?_⟩⟩
  have h1 : (e ∘ₗ numberPhase prodValue_nonneg (z := -Complex.I) (by
      rw [norm_neg, Complex.norm_I])) ∘ₗ numberPhase prodValue_nonneg Complex.norm_I = e :=
    LinearMap.ext fun v => congrArg e (numberPhase_numberPhase _ _ _
      (by rw [neg_mul, Complex.I_mul_I, neg_neg]) v)
  rw [h1]
  exact he

omit [Countable ι] in
/-- **Eq. (24)**: `|ev_y(ψ)| ≤ (tr G⁻⁴ᵖ)^{1/4} exp ((1/ħ) ∑ⱼ yⱼ² / (hⱼ²ᵖ + 1)) ‖Gᵖ ψ‖`. -/
theorem norm_fieldEigenstate_le (hħ : 0 < ħ) {p : ℕ} (hp : 1 ≤ p)
    (hs : Summable fun j => (h j ^ (4 * p))⁻¹) (hy : Summable fun j => y j ^ 2 * (h j ^ (2 * p))⁻¹)
    (ψ : WhiteNoiseSpace h) :
    ‖fieldEigenstate h ħ y ψ‖ ≤ traceG h ((4 * p : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      Real.exp (1 / ħ * ∑' j, y j ^ 2 / (h j ^ (2 * p) + 1)) * ‖inclG h ((prodOp h ^ p) ψ)‖ := by
  have hy' : IsTempered h y := ⟨p, hy⟩
  have hT : 0 ≤ traceG h ((4 * p : ℕ) : ℝ) :=
    tsum_nonneg fun n => Real.rpow_nonneg (prodValue_nonneg n) _
  have h1 := enorm_coeffFunctional_sq_le prodValue_nonneg (exists_dualSum_unitless_ne_top hy' ħ)
    (w := fun n => prodValue h n ^ (2 * p)) (fun n => pow_pos (prodValue_pos n) _) ψ
  rw [← fieldEigenstate_eq hy'] at h1
  have h2 : ∑' n, ENNReal.ofReal (prodValue h n ^ (2 * p)) * ‖coeff ψ n‖ₑ ^ 2 =
      ‖inclG h ((prodOp h ^ p) ψ)‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum]
    refine tsum_congr fun n => ?_
    change _ = ‖coeff _ n‖ₑ ^ 2
    have h3 := prodValue_nonneg (h := h) n
    rw [coeff_prodOp_pow, eNorm_mul, mul_pow, ← ofReal_norm (((prodValue h n) ^ p : ℝ) : ℂ),
      Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
      mul_comm p 2]
  have h4 : ∑' j, (√(2 / ħ) * y j) ^ 2 / (h j ^ (2 * p) + 1) =
      2 * (1 / ħ * ∑' j, y j ^ 2 / (h j ^ (2 * p) + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun j => by rw [unitless_sq hħ]; ring
  rw [h2, unitless_ofReal, tsum_hermiteProd_sq _ hp hs ((hy.mul_left (2 / ħ)).congr fun j => by
    rw [unitless_sq hħ]; ring), h4, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
  have h5 : (traceG h ((4 * p : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(traceG h ((4 * p : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul_natCast hT, Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, mul_pow, h5, ← Real.exp_natCast_mul]
  norm_num

end Eigenstate

/-! ### The smeared fields -/

section Smeared

omit [IsBoundedBelowOne h] in
lemma creation_add [IsBoundedBelow h] (f g : OneParticle h) :
    creation (f + g) = creation f + creation g := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.add_apply, coeff_add, coeff_creation_eq, coeff_creation_eq, coeff_creation_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_add]; ring

omit [IsBoundedBelowOne h] in
lemma annihilation_add [IsBoundedBelow h] (f g : OneParticle h) :
    annihilation (f + g) = annihilation f + annihilation g := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.add_apply, coeff_add, coeff_annihilation_eq, coeff_annihilation_eq,
    coeff_annihilation_eq, ← (summable_annihilate (tsum_sq_ne_top f) (tsum_degree_ne_top ψ)
      n).tsum_add (summable_annihilate (tsum_sq_ne_top g) (tsum_degree_ne_top ψ) n)]
  exact tsum_congr fun j => by rw [coeff_add, map_add]; ring

lemma creationG_add (f g : OneParticle h) (ψ : WhiteNoiseSpace h) :
    creationG (f + g) ψ = creationG f ψ + creationG g ψ := by
  refine diagonalMap_injective isPowerBounded_fockValue ?_
  rw [map_add, toFock_creationG, toFock_creationG, toFock_creationG, creation_add,
    LinearMap.add_apply]

lemma creationG_smul (c : ℂ) (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    creationG (c • f) ψ = c • creationG f ψ := by
  refine diagonalMap_injective isPowerBounded_fockValue ?_
  rw [map_smul, toFock_creationG, toFock_creationG, creation_smul, LinearMap.smul_apply]

lemma annihilationG_add (f g : OneParticle h) (ψ : WhiteNoiseSpace h) :
    annihilationG (f + g) ψ = annihilationG f ψ + annihilationG g ψ := by
  refine diagonalMap_injective isPowerBounded_fockValue ?_
  rw [map_add, toFock_annihilationG, toFock_annihilationG, toFock_annihilationG, annihilation_add,
    LinearMap.add_apply]

lemma annihilationG_smul (c : ℂ) (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    annihilationG (c • f) ψ = conj c • annihilationG f ψ := by
  refine diagonalMap_injective isPowerBounded_fockValue ?_
  rw [map_smul, toFock_annihilationG, toFock_annihilationG, annihilation_smul,
    LinearMap.smul_apply]

variable [Countable ι] {e : WhiteNoiseSpace h →ₗ[ℂ] ℂ}
  (he : letI := whiteNoiseTopology h; Continuous e) (f : OneParticle h) (ψ : WhiteNoiseSpace h)
include he

/-- `e(a†(f) ψ) = ∑ⱼ fⱼ e(a†ⱼ ψ)` for a continuous functional `e`. -/
lemma hasSum_apply_creationG :
    HasSum (fun j => coeff f j * e (creationG (mode h j) ψ)) (e (creationG f ψ)) := by
  let L : OneParticle h →ₗ[ℂ] ℂ :=
    { toFun f := e (creationG f ψ)
      map_add' f g := by rw [creationG_add, map_add]
      map_smul' c f := by rw [creationG_smul, map_smul, RingHom.id_apply] }
  obtain ⟨k, C, hC, hk⟩ := exists_enorm_sq_le prodValue_nonneg he
  obtain ⟨C', -, hC'⟩ := (isFieldBound_prodValue (h := h)).exists_powerSum_create_le
  have hL : letI := diagonalTopology h; Continuous L := by
    refine continuous_functional_of_le (fun j => (pos h j).le)
      (C := C * (ENNReal.ofReal C' * powerSum (prodValue h) (k + 1) (coeff ψ)))
      (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (powerSum_ne_top prodValue_nonneg ψ _))) k fun f => ?_
    refine (hk (creationG f ψ)).trans ?_
    have h1 : coeff (creationG f ψ) = create (coeff f) (coeff ψ) := funext fun n => by
      rw [← coeff_diagonalMap isPowerBounded_fockValue (creationG f ψ), toFock_creationG,
        coeff_creation, show coeff (toFock h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ)]
    rw [h1, mul_assoc]
    refine mul_le_mul_right ((hC' k (coeff f) (coeff ψ)).trans (le_of_eq ?_)) _
    ring
  exact (hasSum_apply_basisState (fun j => (pos h j).le) hL f).congr_fun fun j => mul_comm _ _

/-- `e(a(f) ψ) = ∑ⱼ conj (fⱼ) e(aⱼ ψ)` for a continuous functional `e`. -/
lemma hasSum_apply_annihilationG :
    HasSum (fun j => conj (coeff f j) * e (annihilationG (mode h j) ψ))
      (e (annihilationG f ψ)) := by
  let L : OneParticle h →ₗ[ℂ] ℂ :=
    { toFun f := conj (e (annihilationG f ψ))
      map_add' f g := by rw [annihilationG_add, map_add, map_add]
      map_smul' c f := by
        rw [annihilationG_smul, map_smul, RingHom.id_apply, smul_eq_mul, map_mul,
          Complex.conj_conj, smul_eq_mul] }
  obtain ⟨k, C, hC, hk⟩ := exists_enorm_sq_le prodValue_nonneg he
  obtain ⟨C', -, hC'⟩ := (isFieldBound_prodValue (h := h)).exists_powerSum_annihilate_le
  have hL : letI := diagonalTopology h; Continuous L := by
    refine continuous_functional_of_le (fun j => (pos h j).le)
      (C := C * (ENNReal.ofReal C' * powerSum (prodValue h) (k + 1) (coeff ψ)))
      (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (powerSum_ne_top prodValue_nonneg ψ _))) 0 fun f => ?_
    change ‖conj (e (annihilationG f ψ))‖ₑ ^ 2 ≤ _
    rw [RCLike.eNorm_conj]
    refine (hk (annihilationG f ψ)).trans ?_
    have h1 : coeff (annihilationG f ψ) = annihilate (coeff f) (coeff ψ) := funext fun n => by
      rw [← coeff_diagonalMap isPowerBounded_fockValue (annihilationG f ψ), toFock_annihilationG,
        coeff_annihilation, show coeff (toFock h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ)]
    have h2 : powerSum h 0 (coeff f) = ∑' j, ‖coeff f j‖ₑ ^ 2 := by simp [powerSum]
    rw [h1, mul_assoc, h2]
    refine mul_le_mul_right ((hC' k (coeff f) (coeff ψ)).trans (le_of_eq ?_)) _
    ring
  have h3 := (hasSum_apply_basisState (fun j => (pos h j).le) hL f).map (starRingEnd ℂ)
    Complex.continuous_conj
  have h4 : conj (L f) = e (annihilationG f ψ) := Complex.conj_conj _
  rw [h4] at h3
  refine h3.congr_fun fun j => ?_
  change _ = conj (conj (e (annihilationG (mode h j) ψ)) * coeff f j)
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- **The smeared fields on a joint eigenstate**: `e(Φ(f) ψ) = (∑ⱼ fⱼ yⱼ) e(ψ)`, for a one-particle
state `f` with real amplitudes `fⱼ`. -/
theorem hasSum_apply_fieldG {y : ι → ℂ}
    (hy : ∀ j v, e (fieldG ħ (mode h j) v) = y j * e v) (hf : ∀ j, conj (coeff f j) = coeff f j) :
    HasSum (fun j => coeff f j * y j * e ψ) (e (fieldG ħ f ψ)) := by
  have h1 := ((hasSum_apply_annihilationG he f ψ).add (hasSum_apply_creationG he f ψ)).mul_left
    (((√(ħ / 2) : ℝ) : ℂ))
  have h2 : ∀ f, e (fieldG ħ f ψ) = ((√(ħ / 2) : ℝ) : ℂ) *
      (e (annihilationG f ψ) + e (creationG f ψ)) := fun f => by
    rw [fieldG, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul]
  rw [h2]
  refine h1.congr_fun fun j => ?_
  rw [mul_assoc, ← hy, h2, hf]
  ring

omit he in
/-- **The smeared fields on `ev_y`**: `ev_y(Φ(f) ψ) = y(f) ev_y(ψ)` with `y(f) = ∑ⱼ fⱼ yⱼ`, for a
one-particle state `f` with real amplitudes. -/
theorem fieldEigenstate_fieldG [IsPowerSummable h] (hħ : 0 < ħ) {y : ι → ℝ}
    (hy : IsTempered h y) (hf : ∀ j, conj (coeff f j) = coeff f j) :
    fieldEigenstate h ħ y (fieldG ħ f ψ) =
      (∑' j, coeff f j * y j) * fieldEigenstate h ħ y ψ := by
  have he := isJointEigenstate_fieldEigenstate hħ hy
  rw [← (hasSum_apply_fieldG he.continuous f ψ he.apply_eq hf).tsum_eq, tsum_mul_right]

end Smeared

end QuantumEnsembles.FreeField
