/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.WhiteNoisePower

/-!
# The free scalar field: states in the white noise space, and states that are not

Example 20 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and the statements on coherent and squeezed states in its Example 12.
The mode model is that of `SchwartzEnsembles.FreeField.Basic`, with values `h j ≥ c > 1` of the
one-particle observable.

## Main definitions

* `coherentAmp f`, `squeezedAmp j t`: the amplitudes of the coherent state of `f`, and of a squeezed
  state of the mode `j`;
* `modeThermal j q`: the thermal state of the mode `j` alone, with the weights `(1 - q) qᵐ`.

## Main results

* `pow_mul_tsum_degree_le`: in a state of `V_G` the probability of `N` particles falls off faster
  than every exponential of `N`;
* `not_isEnsemble_thermal`: the thermal states of `D` are not ensembles over `V_G`;
* `isEnsemble_modeThermal`, `not_isEnsemble_modeThermal`: the thermal states of a single mode are
  ensembles over `V` and not over `V_G`;
* `exists_fock_squeezed`, `not_exists_whiteNoise_squeezed`: squeezed states are in `V` and not in
  `V_G`;
* `exists_whiteNoise_coherent_iff`, `exists_fock_coherent_iff`: the coherent state of `f` is in
  `V_G` if and only if all powers of `h` are finite on `f`, and the same holds for `V`.

The spreads and the normalization of the squeezed states are not formalized.
-/

open QuantumMechanics QuantumVectorSpaces Finsupp ProbabilisticTheory
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} {ħ : ℝ}

/-! ### The number of particles -/

/-- **Example 20, the number of particles**: `c^{2kN} ‖ψ_N‖² ≤ ‖Gᵏ ψ‖²`, where `ψ_N` is the part of
`ψ ∈ V_G` with `N` particles, and `hⱼ ≥ c > 0`. In the note `c = 3`. -/
theorem pow_mul_tsum_degree_le {c : ℝ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j) (ψ : WhiteNoiseSpace h)
    (k N : ℕ) : ENNReal.ofReal (c ^ (2 * k * N)) *
      ∑' n : {n : ι →₀ ℕ // n.degree = N}, ‖coeff ψ n‖ₑ ^ 2 ≤
        ‖inclG h ((prodOp h ^ k) ψ)‖ₑ ^ 2 := by
  rw [enorm_sq_eq_tsum, ← ENNReal.tsum_mul_left]
  refine le_trans (tsum_le_tsum fun n => ?_) (_root_.tsum_comp_le_tsum_of_injective
    Subtype.val_injective fun n : ι →₀ ℕ => ‖inclG h ((prodOp h ^ k) ψ) n‖ₑ ^ 2)
  change _ ≤ ‖coeff ((prodOp h ^ k) ψ) n‖ₑ ^ 2
  have h1 := pow_degree_le_prodValue hc hj n.1
  have h2 : 0 ≤ prodValue h n.1 := (pow_nonneg hc _).trans h1
  rw [coeff_diagonalOp_pow, eNorm_mul, mul_pow, eNorm_pow, ← ofReal_norm (prodValue h n : ℂ),
    Complex.norm_of_nonneg h2, ← ENNReal.ofReal_pow h2, ← ENNReal.ofReal_pow (pow_nonneg h2 _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [n.2] at h1
  calc c ^ (2 * k * N) = (c ^ N) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    _ ≤ prodValue h n ^ (2 * k) := pow_le_pow_left₀ (pow_nonneg hc _) h1 _
    _ = _ := by rw [← pow_mul, mul_comm k 2]

/-- A sum in `[0, ∞]` over the occupation numbers is infinite, if it is bounded below on the states
with `m = 0, 1, 2, …` particles in one mode by a positive number. -/
lemma tsum_eq_top_of_single {F : (ι →₀ ℕ) → ℝ≥0∞} (j : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hF : ∀ m : ℕ, ε ≤ F (single j m)) : ∑' n, F n = ⊤ := by
  refine top_le_iff.1 ?_
  calc ⊤ = ∑' _ : ℕ, ε := (ENNReal.tsum_const_eq_top_of_ne_zero hε).symm
    _ ≤ ∑' m : ℕ, F (single j m) := tsum_le_tsum hF
    _ ≤ ∑' n, F n := _root_.tsum_comp_le_tsum_of_injective (single_injective j) F

lemma summable_mul_pow_mul_geometric {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (C : ℝ) (k : ℕ) :
    Summable fun m : ℕ => C * ((m : ℝ) ^ k * x ^ m) := by
  have h2 : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  exact (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k h2).mul_left C

/-! ### Thermal states -/

section Thermal

variable [IsBoundedBelowOne h]

/-- For every `x > 0` there is a power `hⱼᵏ ≥ 1 / x`. -/
lemma exists_one_le_pow_mul (j : ι) {x : ℝ} (hx : 0 < x) : ∃ k : ℕ, 1 ≤ h j ^ k * x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x⁻¹ (one_lt h j)
  exact ⟨k, by rw [inv_lt_iff_one_lt_mul₀ hx] at hk; exact hk.le⟩

variable [Countable ι]

/-- **Example 20: the thermal states of `D` are not ensembles over `V_G`.** -/
theorem not_isEnsemble_thermal [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (hs : Summable fun j => Real.exp (-(β * h j))) :
    ¬ IsEnsemble (inclG h) (prodObs h ħ) (thermal h β) := by
  have hZ := summable_exp_fockValue hβ hs
  rw [isEnsemble_whiteNoise_iff (isDensityOperator_thermalState hZ), not_forall]
  let j := Classical.arbitrary ι
  obtain ⟨k, hk⟩ := exists_one_le_pow_mul (h := h) j (Real.exp_pos (-(β * h j)))
  refine ⟨k, not_not.2 ?_⟩
  rw [energy_thermalState hZ]
  set Z := ∑' n : ι →₀ ℕ, Real.exp (-(β * fockValue h n))
  have hZ0 : 0 < Z := hZ.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine tsum_eq_top_of_single j (ε := ENNReal.ofReal Z⁻¹)
    (ENNReal.ofReal_pos.2 (inv_pos.2 hZ0)).ne' fun m => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (prodValue_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : fockValue h (single j m) = m * h j := by
    rw [fockValue, weight_single, nsmul_eq_mul]
  have h2 : prodValue h (single j m) ^ k * Real.exp (-(β * fockValue h (single j m))) =
      (h j ^ k * Real.exp (-(β * h j))) ^ m := by
    rw [prodValue_single, h1, mul_pow, ← Real.exp_natCast_mul, ← pow_mul, ← pow_mul, mul_comm m k]
    congr 2
    ring
  rw [← mul_div_assoc, h2, div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_pos.2 hZ0).le (one_le_pow₀ hk)

/-- The thermal state of the mode `j` alone: `m` particles in this mode have the probability
`(1 - q) qᵐ`, and the other modes are empty. In the thermal state of `D` it is `q = e^{-β hⱼ}`. -/
def modeThermal (j : ι) (q : ℝ) : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  ∑' m : ℕ, (((1 - q) * q ^ m : ℝ) : ℂ) • Wigner.proj (diagonalBasis (ι →₀ ℕ) (single j m))

variable {q : ℝ}

omit [Countable ι] in
lemma orthonormal_single (j : ι) :
    Orthonormal ℂ fun m : ℕ => diagonalBasis (ι →₀ ℕ) (single j m) :=
  (diagonalBasis _).orthonormal.comp _ (single_injective j)

lemma hasSum_geometric_weight (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => (1 - q) * q ^ m) 1 := by
  have h1 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
  rwa [mul_inv_cancel₀ (sub_ne_zero.2 hq1.ne')] at h1

omit [Countable ι] in
theorem isDensityOperator_modeThermal (j : ι) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsDensityOperator (modeThermal j q) :=
  isDensityOperator_tsum_smul_proj (orthonormal_single j)
    (fun m => mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0 m)) (hasSum_geometric_weight hq0 hq1)

omit [Countable ι] in
/-- The average of a function `g` of the occupation numbers in the thermal state of one mode. -/
lemma energy_modeThermal (j : ι) (hq0 : 0 ≤ q) (hq1 : q < 1) (g : (ι →₀ ℕ) → ℝ) :
    QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) g (modeThermal j q) =
      ∑' m : ℕ, ENNReal.ofReal ((1 - q) * q ^ m) * ENNReal.ofReal (g (single j m)) := by
  classical
  have hs := (hasSum_geometric_weight hq0 hq1).summable
  rw [energy_eq_tsum (κ' := ℕ) (p := fun m => (1 - q) * q ^ m)
    (φ := fun m => diagonalBasis (ι →₀ ℕ) (single j m))
    (fun m => mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0 m)) fun x => by
      have h1 := (ContinuousLinearMap.apply ℂ _ x).hasSum
        (summable_smul_proj (orthonormal_single j) hs).hasSum
      exact h1]
  refine tsum_congr fun m => ?_
  congr 1
  have h2 : ∀ n n' : ι →₀ ℕ, ‖⟪diagonalBasis (ι →₀ ℕ) n, diagonalBasis (ι →₀ ℕ) n'⟫_ℂ‖ₑ ^ 2 =
      if n = n' then 1 else 0 := fun n n' => by
    rw [inner_diagonalBasis, diagonalBasis_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  simp only [h2]
  rw [tsum_eq_single (single j m) fun n hn => by rw [ite_eq_right hn, mul_zero], ite_eq_left rfl,
    mul_one]

/-- **Example 20: the thermal states of a single mode are ensembles over `V`.** -/
theorem isEnsemble_modeThermal (j : ι) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsEnsemble (incl h) (fieldObs h ħ) (modeThermal j q) := by
  rw [isEnsemble_fock_iff (isDensityOperator_modeThermal j hq0 hq1)]
  intro k
  rw [energy_modeThermal j hq0 hq1]
  have h1 : Summable fun m : ℕ => (1 - q) * h j ^ k * ((m : ℝ) ^ k * q ^ m) :=
    summable_mul_pow_mul_geometric hq0 hq1 _ k
  refine ne_of_eq_of_ne (tsum_congr fun m => ?_) h1.tsum_ofReal_ne_top
  rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0 m)), fockValue,
    weight_single, nsmul_eq_mul, mul_pow]
  congr 1
  ring

/-- **Example 20: the thermal states of a single mode are not ensembles over `V_G`**, at any
temperature. -/
theorem not_isEnsemble_modeThermal (j : ι) (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsEnsemble (inclG h) (prodObs h ħ) (modeThermal j q) := by
  rw [isEnsemble_whiteNoise_iff (isDensityOperator_modeThermal j hq0.le hq1), not_forall]
  obtain ⟨k, hk⟩ := exists_one_le_pow_mul (h := h) j hq0
  refine ⟨k, not_not.2 ?_⟩
  rw [energy_modeThermal j hq0.le hq1]
  refine top_le_iff.1 ?_
  have hε : ENNReal.ofReal (1 - q) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hq1)).ne'
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hε]
  refine tsum_le_tsum fun m => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0.le m))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [prodValue_single, mul_assoc]
  refine le_mul_of_one_le_right (sub_nonneg.2 hq1.le) ?_
  calc 1 ≤ (h j ^ k * q) ^ m := one_le_pow₀ hk
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm]

end Thermal

/-! ### Squeezed states -/

open scoped Classical in
/-- The amplitudes of the squeezed state of the mode `j` with the parameter `t`: for `2m` particles
in this mode it is `(1 - t²)^{1/4} (t/2)ᵐ √((2m)!) / m!`, and all others vanish. -/
def squeezedAmp (j : ι) (t : ℝ) (n : ι →₀ ℕ) : ℂ :=
  if n = single j (n j) ∧ Even (n j) then
    (((1 - t ^ 2) ^ (1 / 4 : ℝ) * ((t / 2) ^ (n j / 2) * √((n j).factorial : ℝ) /
      (n j / 2).factorial) : ℝ) : ℂ) else 0

lemma squeezedAmp_single (j : ι) (t : ℝ) (m : ℕ) : squeezedAmp j t (single j (2 * m)) =
    (((1 - t ^ 2) ^ (1 / 4 : ℝ) * ((t / 2) ^ m * √((2 * m).factorial : ℝ) / m.factorial) : ℝ) :
      ℂ) := by
  have h1 : single j (2 * m) j = 2 * m := single_eq_same
  rw [squeezedAmp, h1, ite_eq_left ⟨rfl, even_two_mul m⟩, Nat.mul_div_cancel_left m two_pos]

/-- The squeezed state `ψ` is determined up to a factor by `a ψ = t a† ψ` in the mode `j`:
`√(2m + 2) ψ(2m + 2) = t √(2m + 1) ψ(2m)`. -/
lemma sqrt_mul_squeezedAmp (j : ι) (t : ℝ) (m : ℕ) :
    √(2 * m + 2 : ℝ) * squeezedAmp j t (single j (2 * (m + 1))) =
      t * (√(2 * m + 1 : ℝ) * squeezedAmp j t (single j (2 * m))) := by
  rw [squeezedAmp_single, squeezedAmp_single]
  have h1 : √((2 * (m + 1)).factorial : ℝ) =
      √(2 * m + 2 : ℝ) * (√(2 * m + 1 : ℝ) * √((2 * m).factorial : ℝ)) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    push_cast
    ring_nf
  have h2 : √(2 * m + 2 : ℝ) * √(2 * m + 2 : ℝ) = 2 * m + 2 := Real.mul_self_sqrt (by positivity)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [h1, Nat.factorial_succ, pow_succ]
  have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  set A := (1 - t ^ 2) ^ (1 / 4 : ℝ)
  set F := √((2 * m).factorial : ℝ)
  set r := √(2 * m + 1 : ℝ)
  calc √(2 * m + 2 : ℝ) * (A * ((t / 2) ^ m * (t / 2) * (√(2 * m + 2 : ℝ) * (r * F)) /
        ((m + 1) * m.factorial)))
      = √(2 * m + 2 : ℝ) * √(2 * m + 2 : ℝ) * (A * ((t / 2) ^ m * (t / 2) * (r * F) /
        ((m + 1) * m.factorial))) := by ring
    _ = _ := by
        rw [h2]
        simp only [A]
        field_simp

/-- The sum over the amplitudes of a squeezed state: the probability of `2m` particles is
`√(1 - t²) (2m choose m) 4⁻ᵐ t²ᵐ`. -/
lemma tsum_mul_squeezedAmp (j : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (F : (ι →₀ ℕ) → ℝ≥0∞) :
    ∑' n, F n * ‖squeezedAmp j t n‖ₑ ^ 2 = ∑' m : ℕ, F (single j (2 * m)) *
      ENNReal.ofReal (√(1 - t ^ 2) * (m.centralBinom / 4 ^ m * t ^ (2 * m))) := by
  have hinj : Function.Injective fun m : ℕ => single j (2 * m) := fun m m' hm => by
    have := single_injective j hm
    omega
  have h1 : Function.support (fun n => F n * ‖squeezedAmp j t n‖ₑ ^ 2) ⊆
      Set.range fun m : ℕ => single j (2 * m) := fun n hn => by
    by_contra h2
    refine hn ?_
    have h3 : ¬ (n = single j (n j) ∧ Even (n j)) := fun ⟨h4, m, hm⟩ =>
      h2 ⟨m, by change single j (2 * m) = n; rw [h4, hm, two_mul]⟩
    simp [squeezedAmp, ite_eq_right h3]
  rw [← hinj.tsum_eq h1]
  refine tsum_congr fun m => ?_
  congr 1
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [squeezedAmp_single, ← ofReal_norm, Complex.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  have h2 : ((1 - t ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = √(1 - t ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
    norm_num
  have h3 : (m.centralBinom : ℝ) * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h4 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h4
    rw [Nat.centralBinom_eq_two_mul_choose, ← h4]
    push_cast
    ring
  have h4 : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_pow, h2, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← h3]
  congr 1
  rw [← pow_mul, div_pow, mul_comm m 2, pow_mul 2 2 m]
  norm_num
  field_simp

section Squeezed

variable {t : ℝ} (j : ι)

/-- **Example 12: squeezed states are in `V`.** -/
theorem exists_fock_squeezed [IsBoundedBelow h] (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ ψ : FockSpace h, coeff ψ = squeezedAmp j t := by
  rw [exists_fockSpace_iff]
  intro k
  rw [tsum_mul_squeezedAmp j ht0 ht1.le]
  have ht2 : t ^ 2 < 1 := by nlinarith
  have h1 : Summable fun m : ℕ => (2 * h j) ^ (2 * k) * √(1 - t ^ 2) *
      ((m : ℝ) ^ (2 * k) * (t ^ 2) ^ m) :=
    summable_mul_pow_mul_geometric (sq_nonneg t) ht2 _ _
  refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (tsum_le_tsum fun m => ?_)
  have h2 : fockValue h (single j (2 * m)) = 2 * h j * m := by
    rw [fockValue, weight_single, nsmul_eq_mul]
    push_cast
    ring
  have hj := (pos h j).le
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (m.centralBinom : ℝ) / 4 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.centralBinom_le_four_pow m
  calc (2 * h j * m) ^ (2 * k) * (√(1 - t ^ 2) * (m.centralBinom / 4 ^ m * t ^ (2 * m)))
      ≤ (2 * h j * m) ^ (2 * k) * (√(1 - t ^ 2) * (1 * t ^ (2 * m))) := by gcongr
    _ = _ := by rw [mul_pow (2 * h j), pow_mul t]; ring

/-- **Example 20: squeezed states are not in `V_G`**, for any parameter `t ≠ 0`. -/
theorem not_exists_whiteNoise_squeezed [IsBoundedBelowOne h] (ht0 : 0 < t) (ht1 : t < 1) :
    ¬ ∃ ψ : WhiteNoiseSpace h, coeff ψ = squeezedAmp j t := by
  rw [exists_whiteNoise_iff, not_forall]
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  -- choose `k` with `hⱼ²ᵏ t ≥ 2`
  obtain ⟨k, hk⟩ := exists_one_le_pow_mul (h := h) j (half_pos ht0)
  refine ⟨k, not_not.2 ?_⟩
  rw [tsum_mul_squeezedAmp j ht0.le ht1.le]
  refine top_le_iff.1 ?_
  have hε : ENNReal.ofReal √(1 - t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 ht2)).ne'
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hε]
  refine tsum_le_tsum fun m => ?_
  have hj := (pos h j).le
  rw [prodValue_single, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ m.centralBinom := by exact_mod_cast m.centralBinom_pos
  have h2 : 2 ≤ h j ^ (2 * k) * t := by
    have h5 : h j ^ k ≤ h j ^ (2 * k) := pow_le_pow_right₀ (one_lt h j).le (by omega)
    nlinarith
  have h3 : (4 : ℝ) ^ m ≤ (h j ^ (2 * k) * t) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) m
  have h4 : 1 ≤ (h j ^ (2 * k) * t) ^ (2 * m) * (m.centralBinom / 4 ^ m) := by
    rw [mul_div_assoc', one_le_div (by positivity)]
    exact h3.trans (le_mul_of_one_le_right (by positivity) h1)
  calc √(1 - t ^ 2)
      ≤ √(1 - t ^ 2) * ((h j ^ (2 * k) * t) ^ (2 * m) * (m.centralBinom / 4 ^ m)) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) h4
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * k)]; ring

end Squeezed

/-! ### Coherent states -/

/-- The amplitudes `e^{-‖f‖²/2} ∏ⱼ fⱼ^{nⱼ} / √(nⱼ!)` of the coherent state of `f`. -/
def coherentAmp (f : ι → ℂ) (n : ι →₀ ℕ) : ℂ :=
  ((Real.exp (-(∑' j, ‖f j‖ ^ 2) / 2) : ℝ) : ℂ) *
    n.prod fun j k => f j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ)

/-- `√(nⱼ + 1) ψ(n + δⱼ) = fⱼ ψ(n)`: the coherent state of `f` is an eigenstate of every `aⱼ`, with
the value `fⱼ`. -/
theorem sqrt_mul_coherentAmp (f : ι → ℂ) (n : ι →₀ ℕ) (j : ι) :
    √((n j : ℝ) + 1) * coherentAmp f (n + single j 1) = f j * coherentAmp f n := by
  classical
  let F : ι → ℕ → ℂ := fun j k => f j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ)
  have hF : ∀ i, F i 0 = 1 := fun i => by simp [F]
  have h1 : ∀ m : ι →₀ ℕ, m.prod F = F j (m j) * (m.erase j).prod F := fun m =>
    (mul_prod_erase' m j F hF).symm
  have h2 : (n + single j 1).erase j = n.erase j := by
    rw [erase_add, erase_single, add_zero]
  have h3 : (n + single j 1 : ι →₀ ℕ) j = n j + 1 := by simp
  have h4 : ((√((n j : ℝ) + 1) : ℝ) : ℂ) * F j (n j + 1) = f j * F j (n j) := by
    simp only [F]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have h5 : ((√((n j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have h6 : ((√((n j).factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    push_cast at h5 ⊢
    field_simp
    ring
  change _ * (_ * (n + single j 1).prod F) = f j * (_ * n.prod F)
  rw [h1 (n + single j 1), h1 n, h2, h3]
  linear_combination ((Real.exp (-(∑' j, ‖f j‖ ^ 2) / 2) : ℝ) : ℂ) * (n.erase j).prod F * h4

/-- **Example 20, the coherent states**: `‖Gᵏ ψ_f‖² = e^{‖hᵏ f‖² - ‖f‖²}`, if `‖hᵏ f‖` is finite. -/
theorem tsum_prodValue_mul_coherentAmp [IsBoundedBelow h] (f : ι → ℂ) (k : ℕ)
    (hf : Summable fun j => h j ^ (2 * k) * ‖f j‖ ^ 2) :
    ∑' n, ENNReal.ofReal (prodValue h n ^ (2 * k)) * ‖coherentAmp f n‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (∑' j, h j ^ (2 * k) * ‖f j‖ ^ 2 - ∑' j, ‖f j‖ ^ 2)) := by
  have hh := fun j => (pos h j).le
  have h1 := Real.hasSum_finsupp_prod_pow_div_factorial
    (fun j => mul_nonneg (pow_nonneg (hh j) _) (sq_nonneg _)) hf
  have h2 : ∀ n : ι →₀ ℕ, ENNReal.ofReal (prodValue h n ^ (2 * k)) * ‖coherentAmp f n‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (-∑' j, ‖f j‖ ^ 2) *
        n.prod fun j m => (h j ^ (2 * k) * ‖f j‖ ^ 2) ^ m / m.factorial) := fun n => by
    have h0 : 0 ≤ prodValue h n := Finset.prod_nonneg fun j _ => pow_nonneg (hh j) _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [coherentAmp, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_natCast_mul, mul_left_comm]
    congr 2
    · push_cast
      ring
    · rw [prodValue, Finsupp.prod, Finsupp.prod, Finsupp.prod, norm_prod, ← Finset.prod_pow,
        ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_div, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_div_assoc']
      congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
  simp only [h2]
  have h3 := h1.mul_left (Real.exp (-∑' j, ‖f j‖ ^ 2))
  have h4 : ∀ n : ι →₀ ℕ, 0 ≤ Real.exp (-∑' j, ‖f j‖ ^ 2) *
      n.prod fun j m => (h j ^ (2 * k) * ‖f j‖ ^ 2) ^ m / (m.factorial : ℝ) := fun n =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => div_nonneg
      (pow_nonneg (mul_nonneg (pow_nonneg (hh j) _) (sq_nonneg _)) _) (Nat.cast_nonneg _))
  rw [← ENNReal.ofReal_tsum_of_nonneg h4 h3.summable, h3.tsum_eq, ← Real.exp_add]
  congr 2
  ring

/-- If the coherent state of `f` is in `V`, all powers of `h` are finite on `f`: this is the part of
the state with one particle. -/
theorem exists_oneParticle_of_coherent [IsBoundedBelow h] {f : ι → ℂ}
    (hV : ∃ ψ : FockSpace h, coeff ψ = coherentAmp f) : ∃ g : OneParticle h, coeff g = f := by
  rw [exists_fockSpace_iff] at hV
  rw [exists_coeff_eq_iff_pow fun j => (pos h j).le]
  intro k
  set c := Real.exp (-(∑' j, ‖f j‖ ^ 2) / 2)
  have hc : 0 < c := Real.exp_pos _
  have h1 : ∀ j, coherentAmp f (single j 1) = (c : ℂ) * f j := fun j => by
    rw [coherentAmp, prod_single_index (by simp)]
    simp [c]
  have h2 : ∑' j, ENNReal.ofReal (h j ^ (2 * k)) * ‖(c : ℂ) * f j‖ₑ ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hV k) (le_trans (le_of_eq (tsum_congr fun j => ?_))
      (_root_.tsum_comp_le_tsum_of_injective (single_left_injective (α := ι) one_ne_zero)
        fun n : ι →₀ ℕ => ENNReal.ofReal (fockValue h n ^ (2 * k)) * ‖coherentAmp f n‖ₑ ^ 2))
    simp only [h1, fockValue, weight_single_one]
  have h3 : ‖(c : ℂ)‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hc.ne')
  have h4 : ∑' j, ENNReal.ofReal (h j ^ (2 * k)) * ‖(c : ℂ) * f j‖ₑ ^ 2 =
      ‖(c : ℂ)‖ₑ ^ 2 * ∑' j, ENNReal.ofReal (h j ^ (2 * k)) * ‖f j‖ₑ ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by rw [eNorm_mul]; ring
  rw [h4] at h2
  exact fun htop => h2 (by rw [htop, ENNReal.mul_top h3])

variable [IsBoundedBelowOne h]

/-- **Example 20: the coherent state of `f` is in `V_G` if and only if `f` is a one-particle state
on which all powers of `h` are finite.** For the oscillator in `ℝ³` these are the Schwartz
functions. -/
theorem exists_whiteNoise_coherent_iff (f : ι → ℂ) :
    (∃ ψ : WhiteNoiseSpace h, coeff ψ = coherentAmp f) ↔ ∃ g : OneParticle h, coeff g = f := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact exists_oneParticle_of_coherent (h := h)
      ⟨toFock h ψ, by rw [← hψ]; exact funext (coeff_diagonalMap _ ψ)⟩
  · intro hg
    rw [exists_coeff_eq_iff_pow fun j => (pos h j).le] at hg
    rw [exists_whiteNoise_iff]
    intro k
    have h1 : Summable fun j => h j ^ (2 * k) * ‖f j‖ ^ 2 := by
      refine (summable_iff_tsum_ofReal_ne_top fun j =>
        mul_nonneg (pow_nonneg (pos h j).le _) (sq_nonneg _)).2 ?_
      convert hg k using 3 with j
      rw [ENNReal.ofReal_mul (pow_nonneg (pos h j).le _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    rw [tsum_prodValue_mul_coherentAmp f k h1]
    exact ENNReal.ofReal_ne_top

/-- **Example 12: the coherent state of `f` is in `V`** under the same condition. -/
theorem exists_fock_coherent_iff (f : ι → ℂ) :
    (∃ ψ : FockSpace h, coeff ψ = coherentAmp f) ↔ ∃ g : OneParticle h, coeff g = f := by
  refine ⟨exists_oneParticle_of_coherent, fun hg => ?_⟩
  obtain ⟨ψ, hψ⟩ := (exists_whiteNoise_coherent_iff f).2 hg
  exact ⟨toFock h ψ, by rw [← hψ]; exact funext (coeff_diagonalMap _ ψ)⟩

end QuantumEnsembles.FreeField
