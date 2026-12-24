/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.OscillatorWhiteNoise
public import SchwartzEnsembles.FreeField.WhiteNoiseStates

/-!
# The free scalar field: the count condition does not exclude the thermal states of a mode

Parts of Proposition 22 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`).

The space `V` contains the thermal and the squeezed states of a single mode, and does not satisfy
the count condition. For the white noise space `V_G` it is the other way round. This file has a
space with both properties. So they are independent of each other. It consists of the states on
which all powers of the diagonal observable `R` with the values `∏ⱼ (1 + hⱼ nⱼ)` are finite. `R` is
a product over the modes, and linear in the number of particles in each mode.

## Main definitions

* `mixedValue h n = ∏ⱼ (1 + hⱼ nⱼ)`: the value of `R` on the occupation number `n`;
* `MixedSpace h`, `mixedOp h`: the space of the states on which all powers of `R` are finite, and
  `R`.

## Main results

* `one_add_fockValue_le_mixedValue`, `mixedValue_le_prodValue_sq`: `1 + D ≤ R ≤ G²`;
* `exists_annihilation_mixed`, `exists_creation_mixed`: `a(f)` and `a†(f)` act on the space, for
  every `f` on which all powers of `h` are finite;
* `summable_mixedValue`: `tr R⁻ᵖ` is finite if `∑ⱼ hⱼ⁻ᵖ` is, for `p ≥ 2`;
* `countCondition_mixed`, `isNuclearSpace_mixed`: the count condition and nuclearity, and
  `countCondition_mixed_modeValue`, `isNuclearSpace_mixed_modeValue` for the oscillator in `ℝ³`;
* `isEnsemble_modeThermal_mixed`, `exists_mixed_squeezed`: the thermal states of every mode are
  ensembles over the space, and the squeezed states of every mode are in it.

The count condition and the ensembles are stated for `R` as the only defining observable. That the
space depends on the choice of the modes, and which field configurations have an eigenstate on it, is
proved only in the note.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u}

/-! ### The weight -/

/-- The value `∏ⱼ (1 + hⱼ nⱼ)` of `R` on the occupation number `n`. -/
def mixedValue (h : ι → ℝ) (n : ι →₀ ℕ) : ℝ := n.prod fun j k => 1 + h j * k

variable {h : ι → ℝ}

@[simp] lemma mixedValue_zero : mixedValue h 0 = 1 := prod_zero_index

lemma mixedValue_single (j : ι) (k : ℕ) : mixedValue h (single j k) = 1 + h j * k :=
  prod_single_index (by simp)

/-- `R` in terms of the number of particles in the mode `j`. -/
lemma mixedValue_eq_mul (n : ι →₀ ℕ) (j : ι) :
    mixedValue h n = (1 + h j * n j) * mixedValue h (n.erase j) :=
  (mul_prod_erase' n j (fun j k => 1 + h j * (k : ℝ)) fun _ => by simp).symm

lemma mixedValue_add_single (n : ι →₀ ℕ) (j : ι) :
    mixedValue h (n + single j 1) = (1 + h j * (n j + 1)) * mixedValue h (n.erase j) := by
  rw [mixedValue_eq_mul _ j, erase_add, erase_single, add_zero, Finsupp.add_apply, single_eq_same]
  push_cast
  rfl

variable [IsBoundedBelow h]

lemma one_le_mixedValue (n : ι →₀ ℕ) : 1 ≤ mixedValue h n :=
  Finset.one_le_prod₀ fun j _ =>
    le_add_of_nonneg_right (mul_nonneg (pos h j).le (Nat.cast_nonneg _))

lemma mixedValue_nonneg (n : ι →₀ ℕ) : 0 ≤ mixedValue h n :=
  zero_le_one.trans (one_le_mixedValue n)

/-- **`1 + D ≤ R`.** -/
theorem one_add_fockValue_le_mixedValue (n : ι →₀ ℕ) : 1 + fockValue h n ≤ mixedValue h n := by
  refine induction_add_single_one (P := fun n => 1 + fockValue h n ≤ mixedValue h n) n
    (by simp [fockValue]) fun n j ih => ?_
  have h1 := pos h j
  have h2 := one_le_mixedValue (h := h) (n.erase j)
  rw [mixedValue_eq_mul n j] at ih
  rw [mixedValue_add_single, fockValue, map_add, weight_single_one]
  change 1 + weight h n ≤ _ at ih
  nlinarith

omit [IsBoundedBelow h] in
/-- **`R ≤ G²`**, for `h ≥ 2`. -/
theorem mixedValue_le_prodValue_sq (hj : ∀ j, 2 ≤ h j) (n : ι →₀ ℕ) :
    mixedValue h n ≤ prodValue h n ^ 2 := by
  rw [mixedValue, prodValue, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have := hj j
    positivity
  · -- Bernoulli's inequality, and `1 + h ≤ h²`
    have h1 := hj j
    calc 1 + h j * n j = 1 + n j * h j := by ring
      _ ≤ (1 + h j) ^ n j := one_add_mul_le_pow (by linarith) _
      _ ≤ (h j ^ 2) ^ n j := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ = (h j ^ n j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- `a(f)` and `a†(f)` are bounded by powers of `R`. -/
lemma isFieldBound_mixedValue : IsFieldBound h (mixedValue h) where
  nonneg := mixedValue_nonneg
  le_add_single n j := by
    have h1 := pos h j
    have h2 := mixedValue_nonneg (h := h) (n.erase j)
    rw [mixedValue_add_single, mixedValue_eq_mul n j]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h2
  add_single_le n j := by
    have h1 := pos h j
    have h2 := mixedValue_nonneg (h := h) (n.erase j)
    have h3 : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
    rw [mixedValue_add_single, mixedValue_eq_mul n j]
    nlinarith [mul_nonneg (mul_nonneg h1.le h2) (mul_nonneg h1.le h3)]
  exists_degree_le := by
    obtain ⟨C, hC, hn⟩ := (isFieldBound_fockValue (h := h)).exists_degree_le
    refine ⟨C, hC, fun n => (hn n).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    linarith [one_add_fockValue_le_mixedValue (h := h) n]

/-- `D` is bounded by `R`. -/
lemma isPowerBounded_fockValue_mixed : IsPowerBounded (fockValue h) (mixedValue h) where
  nonneg_left := fockValue_nonneg
  nonneg_right := mixedValue_nonneg
  exists_le := ⟨1, 1, zero_le_one, fun n => by
    linarith [one_add_fockValue_le_mixedValue (h := h) n]⟩

/-! ### The space, and the fields on it -/

omit [IsBoundedBelow h]

variable (h)

/-- The space `V_R` of the states of the field on which all powers of `R` are finite. -/
abbrev MixedSpace : Type u := diagonalSpace (mixedValue h)

/-- The inclusion of `V_R` in Fock space. -/
abbrev inclR : MixedSpace h →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) := diagonalInclusion (mixedValue h)

/-- The observable `R`. -/
abbrev mixedOp : Module.End ℂ (MixedSpace h) := diagonalOp (mixedValue h)

/-- The topology of `V_R`, defined by the powers of `R`. -/
@[instance_reducible]
def mixedTopology : TopologicalSpace (MixedSpace h) :=
  topology (core (inclR h)) fun _ : Unit => mixedOp h

variable {h} [IsBoundedBelow h]

/-- **The annihilation operators `a(f)` act on `V_R`**: `a(f)` on `V` maps the states of `V_R` to
such states, and this map is continuous. -/
theorem exists_annihilation_mixed [Countable ι] (f : OneParticle h) :
    ∃ T : Module.End ℂ (MixedSpace h), Continuous[mixedTopology h, mixedTopology h] T ∧
      ∀ ψ, diagonalMap isPowerBounded_fockValue_mixed (T ψ) =
        annihilation f (diagonalMap isPowerBounded_fockValue_mixed ψ) :=
  ⟨restrictDiagonal isPowerBounded_fockValue_mixed (annihilation f) fun k => by
      obtain ⟨C, hC, hk⟩ := (isFieldBound_mixedValue (h := h)).exists_powerSum_annihilate_le
      refine ⟨k + 1, (∑' j, ‖coeff f j‖ₑ ^ 2).toReal * C, fun ψ => ?_⟩
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (tsum_sq_ne_top f),
        mul_assoc, show coeff (annihilation f _) = _ from funext (coeff_annihilation f _),
        show coeff (diagonalMap isPowerBounded_fockValue_mixed ψ) = coeff ψ from
          funext (coeff_diagonalMap _ ψ)]
      exact hk k _ _,
    continuous_restrictDiagonal _ _, diagonalMap_restrictDiagonal _ _⟩

/-- **The creation operators `a†(f)` act on `V_R`.** -/
theorem exists_creation_mixed [Countable ι] (f : OneParticle h) :
    ∃ T : Module.End ℂ (MixedSpace h), Continuous[mixedTopology h, mixedTopology h] T ∧
      ∀ ψ, diagonalMap isPowerBounded_fockValue_mixed (T ψ) =
        creation f (diagonalMap isPowerBounded_fockValue_mixed ψ) :=
  ⟨restrictDiagonal isPowerBounded_fockValue_mixed (creation f) fun k => by
      obtain ⟨C, hC, hk⟩ := (isFieldBound_mixedValue (h := h)).exists_powerSum_create_le
      refine ⟨k + 1, (powerSum h k (coeff f)).toReal * C, fun ψ => ?_⟩
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
        (show powerSum h k (coeff f) ≠ ⊤ from tsum_mul_sq_ne_top f k), mul_assoc,
        show coeff (creation f _) = _ from funext (coeff_creation f _),
        show coeff (diagonalMap isPowerBounded_fockValue_mixed ψ) = coeff ψ from
          funext (coeff_diagonalMap _ ψ)]
      exact hk k _ _,
    continuous_restrictDiagonal _ _, diagonalMap_restrictDiagonal _ _⟩

/-! ### The count condition -/

/-- **Proposition 22 (2): `tr R⁻ᵖ` is finite**, if `∑ⱼ hⱼ⁻ᵖ` is and `p ≥ 2`. -/
theorem summable_mixedValue {p : ℕ} (hp : 2 ≤ p) (hs : Summable fun j => (h j ^ p)⁻¹) :
    Summable fun n : ι →₀ ℕ => (mixedValue h n ^ p)⁻¹ := by
  have hz : Summable fun k : ℕ => (((k : ℝ) + 1) ^ p)⁻¹ := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 hp)
  set C : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ p)⁻¹ with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
  have hh0 : ∀ j, 0 ≤ (h j ^ p)⁻¹ := fun j => inv_nonneg.2 (pow_nonneg (pos h j).le _)
  let g : ι → ℕ → ℝ≥0∞ := fun j k => ENNReal.ofReal ((1 + h j * k) ^ p)⁻¹
  have hg0 : ∀ j, g j 0 = 1 := fun j => by simp [g]
  have hprod : ∀ n : ι →₀ ℕ, ENNReal.ofReal (mixedValue h n ^ p)⁻¹ = n.prod g := fun n => by
    rw [mixedValue, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg fun j _ => ?_]
    have := pos h j
    positivity
  -- the factor of one mode
  have h1 : ∀ j, ∑' k, g j k ≤ ENNReal.ofReal (Real.exp (C * (h j ^ p)⁻¹)) := fun j => by
    have hj := pos h j
    rw [tsum_eq_zero_add' CompleteLattice.summable, hg0]
    have h2 : ∀ k : ℕ, g j (k + 1) ≤ ENNReal.ofReal ((((k : ℝ) + 1) ^ p)⁻¹ * (h j ^ p)⁻¹) :=
      fun k => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_inv, ← mul_pow]
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
        push_cast
        nlinarith
    calc 1 + ∑' k, g j (k + 1)
        ≤ 1 + ∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 1) ^ p)⁻¹ * (h j ^ p)⁻¹) := by
          gcongr with k
          exact h2 k
      _ = ENNReal.ofReal (1 + C * (h j ^ p)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hz.mul_right _),
            tsum_mul_right, ENNReal.ofReal_add zero_le_one (mul_nonneg hC0 (hh0 j)),
            ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (C * (h j ^ p)⁻¹)])
  have h3 : ∑' n : ι →₀ ℕ, ENNReal.ofReal (mixedValue h n ^ p)⁻¹ ≠ ⊤ := by
    simp only [hprod]
    rw [ENNReal.tsum_finsupp_prod hg0]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (C * ∑' j, (h j ^ p)⁻¹)))
      (iSup_le fun s => ?_)
    calc ∏ j ∈ s, ∑' k, g j k ≤ ∏ j ∈ s, ENNReal.ofReal (Real.exp (C * (h j ^ p)⁻¹)) :=
          Finset.prod_le_prod fun j _ => h1 j
      _ = ENNReal.ofReal (Real.exp (C * ∑ j ∈ s, (h j ^ p)⁻¹)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum,
            Finset.mul_sum]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun j _ => hh0 j) hC0))
  refine (ENNReal.summable_toReal h3).congr fun n => ENNReal.toReal_ofReal ?_
  exact inv_nonneg.2 (pow_nonneg (mixedValue_nonneg n) _)

lemma summable_one_add_mixedValue {p : ℕ} (hp : 2 ≤ p) (hs : Summable fun j => (h j ^ p)⁻¹) :
    Summable fun n : ι →₀ ℕ => ((1 + mixedValue h n) ^ p)⁻¹ :=
  (summable_mixedValue hp hs).of_nonneg_of_le
    (fun n => inv_nonneg.2 (pow_nonneg (by linarith [mixedValue_nonneg (h := h) n]) _)) fun n =>
      inv_anti₀ (pow_pos (by linarith [one_le_mixedValue (h := h) n]) _)
        (pow_le_pow_left₀ (mixedValue_nonneg n) (by linarith) _)

variable [Countable ι]

/-- **Proposition 22 (2): `V_R` satisfies the count condition**, if `∑ⱼ hⱼ⁻ᵖ` is finite for some
`p`. -/
theorem countCondition_mixed {p : ℕ} (hp : 2 ≤ p) (hs : Summable fun j => (h j ^ p)⁻¹) :
    CountCondition (inclR h) fun _ : Unit => mixedOp h :=
  (countCondition_diagonal_iff mixedValue_nonneg isStateSpace_diagonal
    (Algebra.subset_adjoin ⟨(), rfl⟩) rfl).2 ⟨p, summable_one_add_mixedValue hp hs⟩

/-- **Proposition 22 (2): `V_R` is a nuclear space.** -/
theorem isNuclearSpace_mixed {p : ℕ} (hp : 2 ≤ p) (hs : Summable fun j => (h j ^ p)⁻¹) :
    @IsNuclearSpace ℂ (MixedSpace h) _ _ _ (mixedTopology h) :=
  (isNuclearSpace_diagonal_iff mixedValue_nonneg).2 ⟨p, summable_one_add_mixedValue hp hs⟩

/-! ### The thermal and the squeezed states of a mode -/

/-- **Proposition 22 (3): the thermal states of every mode are ensembles over `V_R`**, at every
temperature. -/
theorem isEnsemble_modeThermal_mixed (j : ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsEnsemble (inclR h) (fun _ : Unit => mixedOp h) (modeThermal j q) := by
  rw [isEnsemble_iff_moments mixedValue_nonneg isStateSpace_diagonal
    (Algebra.subset_adjoin ⟨(), rfl⟩) rfl (isDensityOperator_modeThermal j hq0 hq1)]
  intro k
  rw [energy_modeThermal j hq0 hq1]
  have hj := pos h j
  have h1 : Summable fun m : ℕ => (1 - q) * 2 ^ k * (((m : ℝ) ^ 0 * q ^ m)) +
      (1 - q) * 2 ^ k * h j ^ k * ((m : ℝ) ^ k * q ^ m) :=
    (summable_mul_pow_mul_geometric hq0 hq1 _ 0).add (summable_mul_pow_mul_geometric hq0 hq1 _ k)
  refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (tsum_le_tsum fun m => ?_)
  have hq : 0 ≤ (1 - q) * q ^ m := mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0 m)
  rw [← ENNReal.ofReal_mul hq, mixedValue_single]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - q) * q ^ m * (1 + h j * m) ^ k
      ≤ (1 - q) * q ^ m * (2 ^ k * (1 + (h j * m) ^ k)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le (by positivity) k) hq
    _ = _ := by rw [mul_pow]; ring

omit [Countable ι] in
/-- **Proposition 22 (3): the squeezed states of every mode are in `V_R`.** -/
theorem exists_mixed_squeezed (j : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ ψ : MixedSpace h, coeff ψ = squeezedAmp j t := by
  rw [exists_coeff_eq_iff_pow mixedValue_nonneg]
  -- on the states of the mode `j`, `R = 1 + D`
  have hV := (exists_coeff_eq_iff fockValue_nonneg (squeezedAmp j t)).1
    (exists_fock_squeezed (h := h) j ht0 ht1)
  intro k
  have h1 := hV k
  rw [powerSum] at h1
  rw [tsum_mul_squeezedAmp j ht0 ht1.le] at h1 ⊢
  refine ne_of_eq_of_ne (tsum_congr fun m => ?_) h1
  rw [mixedValue_single, fockValue, weight_single, nsmul_eq_mul, mul_comm (h j)]

/-! ### The oscillator in `ℝ³` -/

lemma summable_modeValue_pow_four : Summable fun k => (modeValue k ^ 4)⁻¹ := by
  refine summable_modeValue_four.congr fun k => ?_
  rw [Real.rpow_neg (pos modeValue k).le, Real.rpow_natCast]

/-- **The count condition holds for the oscillator in `ℝ³`.** -/
theorem countCondition_mixed_modeValue :
    CountCondition (inclR modeValue) fun _ : Unit => mixedOp modeValue :=
  countCondition_mixed (by norm_num) summable_modeValue_pow_four

/-- **`V_R` is nuclear for the oscillator in `ℝ³`.** -/
theorem isNuclearSpace_mixed_modeValue :
    @IsNuclearSpace ℂ (MixedSpace modeValue) _ _ _ (mixedTopology modeValue) :=
  isNuclearSpace_mixed (by norm_num) summable_modeValue_pow_four

end QuantumEnsembles.FreeField
