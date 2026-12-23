/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import SchwartzEnsembles.FreeField.Fields

/-!
# The free scalar field: `V` in terms of the number and the moments of the particles

Proposition 8 (1) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), in the mode model. On the states with definite occupation numbers `n`
the observable `Nʲ dΓ(hᵐ)` has the value `(∑ᵢ nᵢ)ʲ ∑ᵢ nᵢ hᵢᵐ`. For `h ≥ c > 0`

`Dᵏ ≤ Nᵏ⁻¹ dΓ(hᵏ)` for `k ≥ 1`, `Nʲ dΓ(hᵐ) ≤ c⁻ʲ Dʲ⁺ᵐ` for `m ≥ 1`. (Eq. (10))

So a state is in `V` if and only if the means of all `Nʲ dΓ(hᵐ)` are finite in it, and the square
roots of these means, together with the norm, generate the topology of `V`.

## Main definitions

* `particleValue h j m n`: the value `(∑ᵢ nᵢ)ʲ ∑ᵢ nᵢ hᵢᵐ` of `Nʲ dΓ(hᵐ)`;
* `particleMean h j m`: the semi-norm `ψ ↦ ⟨ψ, Nʲ dΓ(hᵐ) ψ⟩^{1/2}` on `V`.

## Main results

* `fockValue_pow_le`, `particleValue_le`: **Eq. (10)**;
* `exists_fock_iff_particleValue`: **Proposition 8 (1)**, the states;
* `withSeminorms_particleMean`: **Proposition 8 (1)**, the topology.
-/

open QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ}

/-! ### The values of the observables -/

/-- The value `(∑ᵢ nᵢ)ʲ ∑ᵢ nᵢ hᵢᵐ` of `Nʲ dΓ(hᵐ)` for the occupation numbers `n`. -/
def particleValue (h : ι → ℝ) (j m : ℕ) (n : ι →₀ ℕ) : ℝ :=
  (n.degree : ℝ) ^ j * fockValue (fun i => h i ^ m) n

lemma fockValue_eq_sum (h : ι → ℝ) (n : ι →₀ ℕ) : fockValue h n = ∑ i ∈ n.support, n i * h i := by
  rw [fockValue, weight_eq_sum_support]

lemma degree_eq_sum (n : ι →₀ ℕ) : (n.degree : ℝ) = ∑ i ∈ n.support, (n i : ℝ) := by
  rw [degree_apply, Nat.cast_sum]

/-- **Eq. (10), the first bound**: `Dᵏ ≤ Nᵏ⁻¹ dΓ(hᵏ)` for `k ≥ 1`. The note has it for even
powers. -/
theorem fockValue_pow_le (hh : ∀ i, 0 ≤ h i) {k : ℕ} (hk : k ≠ 0) (n : ι →₀ ℕ) :
    fockValue h n ^ k ≤ particleValue h (k - 1) k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [particleValue, hk]
  have hN : 0 < (n.degree : ℝ) := by
    rw [Nat.cast_pos, Nat.pos_iff_ne_zero, Ne, degree_eq_zero_iff]
    exact hn
  have h1 := Real.pow_arith_mean_le_arith_mean_pow n.support (fun i => (n i : ℝ) / n.degree) h
    (fun i _ => by positivity) (by rw [← Finset.sum_div, ← degree_eq_sum, div_self hN.ne'])
    (fun i _ => hh i) k
  have h2 : ∀ g : ι → ℝ, ∑ i ∈ n.support, (n i : ℝ) / n.degree * g i =
      fockValue g n / n.degree := fun g => by
    rw [fockValue_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h2 fun i => h i ^ k, div_pow, div_le_div_iff₀ (by positivity) hN] at h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [particleValue, Nat.succ_sub_one]
  refine le_of_mul_le_mul_right (h1.trans_eq ?_) hN
  rw [pow_succ (n.degree : ℝ)]
  ring

lemma mul_degree_le_fockValue {c : ℝ} (hc : ∀ i, c ≤ h i) (n : ι →₀ ℕ) :
    c * n.degree ≤ fockValue h n := by
  rw [fockValue_eq_sum, degree_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)

/-- `dΓ(hᵐ) ≤ Dᵐ` for `m ≥ 1`. -/
lemma fockValue_pow_le_pow (hh : ∀ i, 0 ≤ h i) (m : ℕ) (n : ι →₀ ℕ) :
    fockValue (fun i => h i ^ (m + 1)) n ≤ fockValue h n ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : ∀ i, 0 ≤ n i * h i := fun i => mul_nonneg (Nat.cast_nonneg _) (hh i)
    have h1 : 0 ≤ fockValue h n := by
      rw [fockValue_eq_sum]
      exact Finset.sum_nonneg fun i _ => h0 i
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih h1).trans_eq (pow_succ _ _).symm)
    rw [fockValue_eq_sum, fockValue_eq_sum (fun i => h i ^ (m + 1)), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 : h i ≤ fockValue h n := by
      have h3 : (1 : ℝ) ≤ n i := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      refine (le_mul_of_one_le_left (hh i) h3).trans ?_
      rw [fockValue_eq_sum]
      exact Finset.single_le_sum (f := fun i => (n i : ℝ) * h i) (fun i _ => h0 i) hi
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hh i) _))

/-- **Eq. (10), the second bound**: `Nʲ dΓ(hᵐ) ≤ c⁻ʲ Dʲ⁺ᵐ` for `m ≥ 1`, if `h ≥ c > 0`. In the
note `c = 3`. -/
theorem particleValue_le {c : ℝ} (hc : 0 < c) (hh : ∀ i, c ≤ h i) (j : ℕ) {m : ℕ} (hm : m ≠ 0)
    (n : ι →₀ ℕ) : particleValue h j m n ≤ c⁻¹ ^ j * fockValue h n ^ (j + m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h0 : ∀ i, 0 ≤ h i := fun i => hc.le.trans (hh i)
  have h1 : (n.degree : ℝ) ≤ c⁻¹ * fockValue h n := by
    rw [le_inv_mul_iff₀ hc]
    exact mul_degree_le_fockValue hh n
  have h2 : 0 ≤ fockValue (fun i => h i ^ (m + 1)) n := by
    rw [fockValue_eq_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 i) _)
  rw [particleValue, pow_add, ← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 j) (fockValue_pow_le_pow h0 m n) h2
    (pow_nonneg ((Nat.cast_nonneg _).trans h1) _)

lemma particleValue_nonneg (hh : ∀ i, 0 ≤ h i) (j m : ℕ) (n : ι →₀ ℕ) :
    0 ≤ particleValue h j m n := by
  rw [particleValue, fockValue_eq_sum]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hh i) _))

/-! ### The states of `V` -/

variable [IsBoundedBelow h]

/-- **Proposition 8 (1), the states**: a state `φ` of the field is in `V` if and only if the mean of
`Nʲ dΓ(hᵐ)` in `φ` is finite for all `j` and `m ≥ 1`. -/
theorem exists_fock_iff_particleValue (φ : ℓ²(ι →₀ ℕ, ℂ)) :
    (∃ ψ : FockSpace h, incl h ψ = φ) ↔ ∀ j m : ℕ, m ≠ 0 →
      ∑' n, ENNReal.ofReal (particleValue h j m n) * ‖φ n‖ₑ ^ 2 ≠ ⊤ := by
  have h0 : ∀ i, 0 ≤ h i := fun i => (pos h i).le
  have h1 : (∃ ψ : FockSpace h, incl h ψ = φ) ↔ ∃ ψ : FockSpace h, coeff ψ = φ :=
    ⟨fun ⟨ψ, hψ⟩ => ⟨ψ, congrArg (fun z : ℓ²(ι →₀ ℕ, ℂ) => (z : (ι →₀ ℕ) → ℂ)) hψ⟩,
      fun ⟨ψ, hψ⟩ => ⟨ψ, lp.ext hψ⟩⟩
  rw [h1, exists_coeff_eq_iff fockValue_nonneg]
  constructor
  · intro hφ j m hm
    obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c⁻¹ ^ j))
      (hφ (j + m))) ?_
    rw [powerSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((particleValue_le hc hj j hm n).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))) _
    have h2 := fockValue_nonneg (h := h) n
    exact (pow_le_pow_left₀ h2 (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  · intro hφ
    refine (exists_coeff_eq_iff fockValue_nonneg _).1
      ((exists_coeff_eq_iff_pow fockValue_nonneg _).2 fun k => ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using memℓp_two_iff.1 (lp.memℓp φ)
    · refine ne_top_of_le_ne_top (hφ (2 * k - 1) (2 * k) (by omega)) (tsum_le_tsum fun n => ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (fockValue_pow_le h0 (by omega) n)) _

/-! ### The topology of `V` -/

/-- The multiplication of the amplitudes with `√(a n)`, for `0 ≤ a ≤ C (1 + D)²ᵏ`. Its norm is the
square root of the mean of `a`. -/
def sqrtOp (a : (ι →₀ ℕ) → ℝ) (ha : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ n, a n ≤ C * (1 + fockValue h n) ^ (2 * k)) : FockSpace h →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) where
  toFun ψ := ⟨fun n => (√(a n) : ℂ) * coeff ψ n, memℓp_two_iff.2 (by
    obtain ⟨C, k, hC, hk⟩ := ha
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
      (powerSum_ne_top fockValue_nonneg ψ k)) ?_
    rw [powerSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    rw [eNorm_mul, mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul hC]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    have h1 : 0 ≤ C * (1 + fockValue h n) ^ (2 * k) :=
      mul_nonneg hC (pow_nonneg (by linarith [fockValue_nonneg (h := h) n]) _)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.le_sqrt (Real.sqrt_nonneg _) h1]
    exact Real.sqrt_le_sqrt (hk n))⟩
  map_add' ψ φ := lp.ext (funext fun n => by
    change _ * coeff (ψ + φ) n = _ * coeff ψ n + _ * coeff φ n
    rw [coeff_add, mul_add])
  map_smul' c ψ := lp.ext (funext fun n => by
    change _ * coeff (c • ψ) n = c * (_ * coeff ψ n)
    rw [coeff_smul]
    ring)

lemma enorm_sqrtOp_sq {a : (ι →₀ ℕ) → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ n, a n ≤ C * (1 + fockValue h n) ^ (2 * k)) (ψ : FockSpace h) :
    ‖sqrtOp a ha ψ‖ₑ ^ 2 = ∑' n, ENNReal.ofReal (a n) * ‖coeff ψ n‖ₑ ^ 2 := by
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun n => ?_
  change ‖(√(a n) : ℂ) * coeff ψ n‖ₑ ^ 2 = _
  rw [eNorm_mul, mul_pow, ← ofReal_norm (√(a n) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (ha0 n)]

lemma exists_particleValue_le (h : ι → ℝ) [IsBoundedBelow h] (j m : ℕ) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ n, particleValue h j (m + 1) n ≤ C * (1 + fockValue h n) ^ (2 * k) := by
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
  refine ⟨c⁻¹ ^ j, j + (m + 1), by positivity, fun n =>
    (particleValue_le hc hj j m.succ_ne_zero n).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have h2 := fockValue_nonneg (h := h) n
  exact (pow_le_pow_left₀ h2 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))

/-- The norm, and the semi-norms `ψ ↦ ⟨ψ, Nʲ dΓ(hᵐ⁺¹) ψ⟩^{1/2}` on `V`. -/
def particleMean (h : ι → ℝ) [IsBoundedBelow h] : Option (ℕ × ℕ) → Seminorm ℂ (FockSpace h)
  | none => (normSeminorm ℂ _).comp (incl h)
  | .some p => (normSeminorm ℂ _).comp
      (sqrtOp (particleValue h p.1 (p.2 + 1)) (exists_particleValue_le h p.1 p.2))

/-- The square of the semi-norm is the mean `⟨ψ, Nʲ dΓ(hᵐ⁺¹) ψ⟩ = ∑ₙ (∑ᵢ nᵢ)ʲ ∑ᵢ nᵢ hᵢᵐ⁺¹ |ψₙ|²`. -/
lemma ofReal_particleMean_sq (j m : ℕ) (ψ : FockSpace h) :
    ENNReal.ofReal (particleMean h (.some (j, m)) ψ ^ 2) =
      ∑' n, ENNReal.ofReal (particleValue h j (m + 1) n) * ‖coeff ψ n‖ₑ ^ 2 := by
  rw [← enorm_sqrtOp_sq (particleValue_nonneg (fun i => (pos h i).le) _ _)
    (exists_particleValue_le h j m), ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
  rfl

variable [Countable ι]

/-- **Proposition 8 (1), the topology**: the norm, and the square roots of the means of
`Nʲ dΓ(hᵐ)`, `m ≥ 1`, generate the topology of `V`. -/
theorem withSeminorms_particleMean :
    letI := fockTopology h
    WithSeminorms (particleMean h) := by
  let := fockTopology h
  have h0 : ∀ i, 0 ≤ h i := fun i => (pos h i).le
  have hp : WithSeminorms (seminormFamily (core (incl h)) fun _ : Unit => fockOp h) :=
    QuantumVectorSpaces.withSeminorms _ _
  have hK := isFullGenerator_diagonal (a := fockValue h) fockValue_nonneg
  have hS := isStateSpace_diagonal (a := fockValue h)
  -- `‖ψ‖` and `‖(1 + D)ᵏ ψ‖`
  have h1 : ∀ (k : ℕ) (ψ : FockSpace h), ‖incl h (((1 + fockOp h) ^ k) ψ)‖ ≤
      2 ^ k * (particleMean h none ψ + particleMean h (.some (2 * k - 1, 2 * k - 1)) ψ) :=
    fun k ψ => by
      have hsum : 0 ≤ particleMean h none ψ + particleMean h (.some (2 * k - 1, 2 * k - 1)) ψ :=
        add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
      refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_one_add_pow fockValue_nonneg]
      calc powerSum (fockValue h) k (coeff ψ)
          ≤ ENNReal.ofReal (2 ^ (2 * k)) * (ENNReal.ofReal (particleMean h none ψ ^ 2) +
            ENNReal.ofReal (particleMean h (.some (2 * k - 1, 2 * k - 1)) ψ ^ 2)) := by
            have h2 : ENNReal.ofReal (particleMean h none ψ ^ 2) = ∑' n, ‖coeff ψ n‖ₑ ^ 2 := by
              change ENNReal.ofReal (‖incl h ψ‖ ^ 2) = _
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_eq_tsum]
              rfl
            rw [h2, ofReal_particleMean_sq, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun n => ?_
            have h3 := fockValue_nonneg (h := h) n
            have h4 := particleValue_nonneg h0 (2 * k - 1) (2 * k - 1 + 1) n
            rw [← one_add_mul, ← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
              h4, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            rcases eq_or_ne k 0 with rfl | hk
            · simpa using h4
            refine (one_add_pow_le h3 (2 * k)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [Nat.sub_add_cancel (by omega)]
            exact add_le_add_right (fockValue_pow_le h0 (by omega) n) 1
        _ ≤ _ := by
            rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul
              (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_pow, ← pow_mul, mul_comm k 2]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h5 := apply_nonneg (particleMean h none) ψ
            have h6 := apply_nonneg (particleMean h (.some (2 * k - 1, 2 * k - 1))) ψ
            nlinarith [mul_nonneg h5 h6]
  refine hp.congr ?_ ?_
  swap
  · -- the semi-norms of the algebra are bounded by the means
    intro A
    obtain ⟨k, D, hD, hk⟩ := hK.exists_norm_le_pow hS A.2
    refine ⟨{none, .some (2 * k - 1, 2 * k - 1)}, (D * 2 ^ k * 2).toNNReal, fun ψ => ?_⟩
    rw [Seminorm.comp_apply, seminormFamily_core_apply, LinearMap.id_apply,
      _root_.smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]
    set s : Finset (Option (ℕ × ℕ)) := {none, .some (2 * k - 1, 2 * k - 1)}
    have h2 : particleMean h none ψ ≤ (s.sup (particleMean h)) ψ :=
      Seminorm.le_def.1 (Finset.le_sup (f := particleMean h) (by simp [s])) ψ
    have h3 : particleMean h (.some (2 * k - 1, 2 * k - 1)) ψ ≤ (s.sup (particleMean h)) ψ :=
      Seminorm.le_def.1 (Finset.le_sup (f := particleMean h) (by simp [s])) ψ
    calc _ ≤ D * _ := hk ψ
      _ ≤ D * (2 ^ k * ((s.sup (particleMean h)) ψ + (s.sup (particleMean h)) ψ)) :=
          mul_le_mul_of_nonneg_left ((h1 k ψ).trans
            (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))) hD.le
      _ = _ := by ring
  · -- the means are bounded by the powers of `1 + D`
    rintro (_ | ⟨j, m⟩)
    · refine ⟨{⟨1, one_mem _⟩}, 1, fun ψ => ?_⟩
      rw [Finset.sup_singleton, one_smul, seminormFamily_core_apply]
      exact le_rfl
    · obtain ⟨C, k, hC, hk⟩ := exists_particleValue_le h j m
      refine ⟨{⟨(1 + fockOp h) ^ k, pow_mem one_add_mem_algebra k⟩}, (√C).toNNReal, fun ψ => ?_⟩
      rw [Finset.sup_singleton, _root_.smul_apply, seminormFamily_core_apply, NNReal.smul_def,
        smul_eq_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Seminorm.comp_apply,
        LinearMap.id_apply]
      refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
      rw [ofReal_particleMean_sq, mul_pow, Real.sq_sqrt hC, ENNReal.ofReal_mul hC,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_one_add_pow fockValue_nonneg,
        powerSum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk n)) _

end QuantumEnsembles.FreeField
