/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The hydrogen atom: the conditions at the nucleus

Section 2.3 of the document "The hydrogen atom as an ensemble space" (`QFT/hydrogen.tex`),
Theorem 2.6, as statements about sequences of coefficients.

**The setting.** Let `Y` be a spherical harmonic of degree `ℓ` and `v = r^ℓ Y q(r)`, where `q` has
the Taylor series `c₀ + c₁ r + c₂ r² + …` at the nucleus `r = 0`. Let the nucleus have the charge
`Z` (in the document `Z = 1`), and let there be a radial field `W(r)`, with the Taylor series
`W₀ + W₁ r + …` of `W / E_h` (in the document mostly `W = 0`). With the Bohr radius `a` the
Hamiltonian divided by `E_h` is `-(a²/2) Δ - Z a / r + W / E_h`. It takes `v` to `Y` times the
series

`-a τ(c) r^(ℓ-1) + ∑ₖ (T c)ₖ r^(ℓ+k)`.

This is Eq. (2.4); `SchwartzEnsembles.Hydrogen.RadialSeries` derives it for functions. So all powers
of the Hamiltonian can act on `v` without leaving this form only if `τ(Tᵏ c) = 0` for all `k`: these
are the conditions at the nucleus. The first one is Kato's condition for the cusp.

The coefficients `c n` are elements of a real vector space `E`. For the wave functions `E = ℂ`.

**Numbering.** `condition a ℓ Z W k` is the left-hand side of condition `k + 1` of the document.

For the energies of the levels, `regularSeries` is the series of a bound state. That it belongs to a
normalizable state is textbook knowledge and is not proved here. That there is a smooth function
with a given Taylor series (Borel's lemma) is not proved either.

## Main definitions

* `energyMap a ℓ Z W`: the map `T`;
* `cuspForm a ℓ Z`: the functional `τ`;
* `condition a ℓ Z W k`: the functional `c ↦ τ(Tᵏ c)`;
* `admissible a ℓ Z W`: the sequences that satisfy all conditions;
* `regularSeries a ℓ Z ε`: the series of the solution with the energy `ε E_h` that is regular at the
  nucleus.

## Main results

* `condition_eq_sum`, `conditionCoeff_pos`: **Theorem 2.6 (1)**. The condition `k + 1` is
  `∑ βₖₙ Z^(2k+1-n) aⁿ cₙ = 0` with `n` from `k` to `2k + 1` and all `βₖₙ > 0`. The powers of `Z`
  are those in the proof of Theorem 2.17 (a);
* `existsUnique_admissible`: **Theorem 2.6 (2)**. The coefficients `c₀, c₂, c₄, …` are free, and
  they determine the others;
* `exists_sum_regularSeries`: **Theorem 2.6 (3)**. Any `c₀, c₂, …, c_{2J}` occur in a sum of `J + 1`
  regular solutions with any different energies, for example those of `J + 1` levels.
-/

open Finset

@[expose] public noncomputable section

namespace QuantumEnsembles.Hydrogen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The Hamiltonian on the coefficients -/

/-- Multiplication by the series `∑ Wᵢ rⁱ`, on the coefficients. -/
def fieldMap (W : ℕ → ℝ) : (ℕ → E) →ₗ[ℝ] (ℕ → E) where
  toFun c k := ∑ p ∈ antidiagonal k, W p.1 • c p.2
  map_add' c d := by ext k; simp [sum_add_distrib]
  map_smul' x c := by ext k; simp [smul_sum, smul_comm x]

lemma fieldMap_apply (W : ℕ → ℝ) (c : ℕ → E) (k : ℕ) :
    fieldMap W c k = ∑ p ∈ antidiagonal k, W p.1 • c p.2 := rfl

lemma fieldMap_eq_zero {W : ℕ → ℝ} {c : ℕ → E} {k : ℕ}
    (h : ∀ i j, i + j = k → W i = 0 ∨ c j = 0) : fieldMap W c k = 0 :=
  sum_eq_zero fun _ hp ↦ smul_eq_zero.2 (h _ _ (mem_antidiagonal.1 hp))

/-- The map `T` of Eq. (2.4): the Hamiltonian, divided by `E_h`, on the coefficients of a partial
wave of angular momentum `ℓ`, for a nucleus of charge `Z` and a radial field `W`. -/
def energyMap (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℕ → ℝ) : (ℕ → E) →ₗ[ℝ] (ℕ → E) where
  toFun c k := -(a ^ 2 / 2 * ((k + 2) * (2 * ℓ + k + 3))) • c (k + 2) - (Z * a) • c (k + 1)
    + fieldMap W c k
  map_add' c d := by ext k; simp only [map_add, Pi.add_apply]; module
  map_smul' x c := by ext k; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; module

lemma energyMap_apply (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℕ → ℝ) (c : ℕ → E) (k : ℕ) :
    energyMap a ℓ Z W c k = -(a ^ 2 / 2 * ((k + 2) * (2 * ℓ + k + 3))) • c (k + 2)
      - (Z * a) • c (k + 1) + fieldMap W c k := rfl

/-- The functional `τ` of Eq. (2.4). `τ(c) = 0` is Kato's condition for the cusp. -/
def cuspForm (a : ℝ) (ℓ : ℕ) (Z : ℝ) : (ℕ → E) →ₗ[ℝ] E where
  toFun c := Z • c 0 + ((ℓ + 1) * a) • c 1
  map_add' c d := by simp only [Pi.add_apply]; module
  map_smul' x c := by simp only [Pi.smul_apply, RingHom.id_apply]; module

lemma cuspForm_apply (a : ℝ) (ℓ : ℕ) (Z : ℝ) (c : ℕ → E) :
    cuspForm a ℓ Z c = Z • c 0 + ((ℓ + 1) * a) • c 1 := rfl

/-- The left-hand side `τ(Tᵏ c)` of condition `k + 1` at the nucleus (Definition 2.5). -/
def condition (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℕ → ℝ) (k : ℕ) : (ℕ → E) →ₗ[ℝ] E :=
  cuspForm a ℓ Z ∘ₗ energyMap a ℓ Z W ^ k

/-- The sequences of coefficients that satisfy all conditions at the nucleus. -/
def admissible (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℕ → ℝ) : Submodule ℝ (ℕ → E) :=
  ⨅ k, LinearMap.ker (condition a ℓ Z W k)

variable {a : ℝ} {ℓ : ℕ} {Z : ℝ} {W : ℕ → ℝ} {c : ℕ → E}

lemma mem_admissible : c ∈ admissible a ℓ Z W ↔ ∀ k, condition a ℓ Z W k c = 0 := by
  simp [admissible]

lemma condition_zero (c : ℕ → E) :
    condition a ℓ Z W 0 c = Z • c 0 + ((ℓ + 1) * a) • c 1 := rfl

lemma condition_succ (k : ℕ) (c : ℕ → E) :
    condition a ℓ Z W (k + 1) c = condition a ℓ Z W k (energyMap a ℓ Z W c) := by
  simp [condition, pow_succ]

/-- **Kato's condition**: the first coefficient is `c₁ = -Z c₀ / ((ℓ + 1) a)`. -/
theorem condition_zero_eq_zero_iff (ha : a ≠ 0) :
    condition a ℓ Z W 0 c = 0 ↔ c 1 = -(Z / ((ℓ + 1) * a)) • c 0 := by
  have h : ((ℓ + 1) * a : ℝ) ≠ 0 := mul_ne_zero (by positivity) ha
  rw [condition_zero, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul, ← eq_inv_smul_iff₀ h, smul_smul]
  congr! 2
  field_simp

/-- The Hamiltonian maps the sequences that satisfy all conditions to such sequences. -/
lemma energyMap_mem_admissible (hc : c ∈ admissible a ℓ Z W) :
    energyMap a ℓ Z W c ∈ admissible a ℓ Z W :=
  mem_admissible.2 fun k ↦ by rw [← condition_succ]; exact mem_admissible.1 hc _

/-- A set of sequences that satisfy Kato's condition, and that the Hamiltonian maps to itself,
satisfies all conditions. -/
lemma le_admissible {S : Submodule ℝ (ℕ → E)} (h₀ : ∀ c ∈ S, cuspForm a ℓ Z c = 0)
    (h₁ : ∀ c ∈ S, energyMap a ℓ Z W c ∈ S) : S ≤ admissible a ℓ Z W := by
  intro c hc
  refine mem_admissible.2 fun k ↦ ?_
  induction k generalizing c with
  | zero => exact h₀ c hc
  | succ k ih => rw [condition_succ]; exact ih (h₁ c hc)

/-! ### Theorem 2.6 (1): the form of the conditions -/

/-- The numbers `βₖₙ` of Theorem 2.6 (1), for condition `k + 1`. -/
def conditionCoeff (ℓ : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, 1 => ℓ + 1
  | 0, _ + 2 => 0
  | _ + 1, 0 => 0
  | k + 1, 1 => conditionCoeff ℓ k 0
  | k + 1, n + 2 =>
      conditionCoeff ℓ k n * ((n + 2) * (2 * ℓ + n + 3) / 2) + conditionCoeff ℓ k (n + 1)

lemma conditionCoeff_nonneg (ℓ k n : ℕ) : 0 ≤ conditionCoeff ℓ k n := by
  induction k generalizing n with
  | zero => rcases n with _ | _ | n <;> simp only [conditionCoeff] <;> positivity
  | succ k ih =>
    rcases n with _ | _ | n
    · simp [conditionCoeff]
    · simpa [conditionCoeff] using ih 0
    · have := ih n
      have := ih (n + 1)
      simp only [conditionCoeff]
      positivity

/-- **Theorem 2.6 (1)**: the numbers `βₖₙ` with `k ≤ n ≤ 2k + 1` are positive. -/
theorem conditionCoeff_pos (ℓ : ℕ) {k n : ℕ} (h₁ : k ≤ n) (h₂ : n ≤ 2 * k + 1) :
    0 < conditionCoeff ℓ k n := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | _ | n
    · simp [conditionCoeff]
    · simp only [conditionCoeff]; positivity
    · omega
  | succ k ih =>
    rcases n with _ | _ | n
    · omega
    · simpa [conditionCoeff] using ih (n := 0) (by omega) (by omega)
    · simp only [conditionCoeff]
      have h₃ := conditionCoeff_nonneg ℓ k n
      have h₄ := conditionCoeff_nonneg ℓ k (n + 1)
      rcases Nat.lt_or_ge n k with h | h
      · have := ih (n := n + 1) (by omega) (by omega)
        positivity
      · have := ih h (by omega)
        positivity

/-- The other `βₖₙ` are zero: condition `k + 1` starts with `cₖ`. -/
lemma conditionCoeff_eq_zero (ℓ : ℕ) {k n : ℕ} (h : n < k) : conditionCoeff ℓ k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rcases n with _ | _ | n
    · rfl
    · simpa [conditionCoeff] using ih (n := 0) (by omega)
    · simp [conditionCoeff, ih (n := n) (by omega), ih (n := n + 1) (by omega)]

lemma condition_eq_sum_range (a : ℝ) (ℓ : ℕ) (Z : ℝ) (k : ℕ) (c : ℕ → E) :
    condition a ℓ Z 0 k c = (-1 : ℝ) ^ k • ∑ n ∈ range (2 * k + 2),
      (conditionCoeff ℓ k n * Z ^ (2 * k + 1 - n) * a ^ n) • c n := by
  induction k generalizing c with
  | zero => simp [condition_zero, conditionCoeff, sum_range_succ]
  | succ k ih =>
    rw [condition_succ, ih, pow_succ, mul_smul]
    congr 1
    have h₁ : ∀ n ∈ range (2 * k + 2),
        (conditionCoeff ℓ k n * Z ^ (2 * k + 1 - n) * a ^ n) • energyMap a ℓ Z 0 c n
        = (-1 : ℝ) • ((conditionCoeff ℓ k n * ((n + 2) * (2 * ℓ + n + 3) / 2)
              * Z ^ (2 * k + 3 - (n + 2)) * a ^ (n + 2)) • c (n + 2))
          + (-1 : ℝ) • ((conditionCoeff ℓ k n * Z ^ (2 * k + 3 - (n + 1)) * a ^ (n + 1))
              • c (n + 1)) := by
      intro n hn
      have hn := mem_range.1 hn
      rw [energyMap_apply, show 2 * k + 3 - (n + 2) = 2 * k + 1 - n by omega,
        show 2 * k + 3 - (n + 1) = 2 * k + 1 - n + 1 by omega]
      simp only [fieldMap_apply, Pi.zero_apply, zero_smul, sum_const_zero, add_zero]
      module
    rw [sum_congr rfl h₁, sum_add_distrib, ← smul_sum, ← smul_sum, ← smul_add]
    congr 1
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, sum_range_succ' _ (2 * k + 2 + 1),
      sum_range_succ' _ (2 * k + 2)]
    rw [sum_range_succ' (fun n ↦ (conditionCoeff ℓ k n * Z ^ (2 * k + 3 - (n + 1)) * a ^ (n + 1))
              • c (n + 1)) (2 * k + 1)]
    have h₂ : ∑ n ∈ range (2 * k + 1), (conditionCoeff ℓ k (n + 1) * Z ^ (2 * k + 3 - (n + 1 + 1))
          * a ^ (n + 1 + 1)) • c (n + 1 + 1)
        = ∑ n ∈ range (2 * k + 2), (conditionCoeff ℓ k (n + 1) * Z ^ (2 * k + 3 - (n + 1 + 1))
          * a ^ (n + 1 + 1)) • c (n + 1 + 1) := by
      rw [sum_range_succ _ (2 * k + 1)]
      have : conditionCoeff ℓ k (2 * k + 1 + 1) = 0 := by
        clear * -
        have : ∀ k n, 2 * k + 1 < n → conditionCoeff ℓ k n = 0 := by
          intro k
          induction k with
          | zero => rintro (_ | _ | n) h <;> first | omega | rfl
          | succ k ih =>
            rintro (_ | _ | n) h
            · omega
            · omega
            · simp [conditionCoeff, ih n (by omega), ih (n + 1) (by omega)]
        exact this k _ (by omega)
      simp [this]
    rw [h₂, ← add_assoc, ← sum_add_distrib]
    simp only [conditionCoeff, zero_mul, zero_smul, add_zero]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← add_smul, show 2 * (k + 1) + 1 - (n + 1 + 1) = 2 * k + 3 - (n + 2) by omega]
    congr 1
    ring

/-- **Theorem 2.6 (1)**, for a nucleus of charge `Z`: condition `k + 1` is
`∑ βₖₙ Z^(2k+1-n) aⁿ cₙ = 0`, where `n` runs from `k` to `2k + 1`. The numbers `βₖₙ` are positive by
`conditionCoeff_pos`. -/
theorem condition_eq_sum (a : ℝ) (ℓ : ℕ) (Z : ℝ) (k : ℕ) (c : ℕ → E) :
    condition a ℓ Z 0 k c = (-1 : ℝ) ^ k • ∑ n ∈ Icc k (2 * k + 1),
      (conditionCoeff ℓ k n * Z ^ (2 * k + 1 - n) * a ^ n) • c n := by
  rw [condition_eq_sum_range]
  congr 1
  symm
  refine sum_subset (fun n hn ↦ ?_) fun n hn hn' ↦ ?_
  · simp only [mem_Icc, mem_range] at *; omega
  · simp only [mem_Icc, mem_range] at *
    simp [conditionCoeff_eq_zero ℓ (show n < k by omega)]

/-- Condition 2, written out for `Z = 1`: with Kato's condition for `c₁` it is the formula for `c₃`
after Theorem 2.6. -/
theorem condition_one_eq_zero_iff (ha : a ≠ 0) :
    condition a ℓ 1 0 1 c = 0 ↔ c 3 = -(3 * (ℓ + 1) * (ℓ + 2) * a ^ 2 : ℝ)⁻¹ •
      (((3 * ℓ + 4) * a) • c 2 + c 1) := by
  have h : (3 * (ℓ + 1) * (ℓ + 2) * a ^ 2 : ℝ) ≠ 0 := by positivity
  have h₁ : condition a ℓ 1 0 1 c = (-a) • ((3 * (ℓ + 1) * (ℓ + 2) * a ^ 2 : ℝ) • c 3
      + (((3 * ℓ + 4) * a) • c 2 + c 1)) := by
    rw [condition_eq_sum_range]
    simp only [sum_range_succ, range_zero, sum_empty, conditionCoeff, one_pow]
    push_cast
    module
  rw [h₁, smul_eq_zero_iff_right (neg_ne_zero.2 ha), add_eq_zero_iff_eq_neg, neg_smul, ← smul_neg,
    eq_inv_smul_iff₀ h]

/-! ### Theorem 2.6 (2): the even coefficients are free and determine the others -/

/-- Condition `k + 1`, solved for its last coefficient `c_{2k+1}`. -/
lemma condition_eq_zero_iff (ha : a ≠ 0) (k : ℕ) (c : ℕ → E) :
    condition a ℓ Z 0 k c = 0 ↔
      c (2 * k + 1) = -(conditionCoeff ℓ k (2 * k + 1) * a ^ (2 * k + 1))⁻¹ •
        ∑ n ∈ range (2 * k + 1), (conditionCoeff ℓ k n * Z ^ (2 * k + 1 - n) * a ^ n) • c n := by
  have h : conditionCoeff ℓ k (2 * k + 1) * a ^ (2 * k + 1) ≠ 0 :=
    mul_ne_zero (conditionCoeff_pos ℓ (by omega) le_rfl).ne' (pow_ne_zero _ ha)
  rw [condition_eq_sum_range, smul_eq_zero_iff_right (by simp), sum_range_succ, add_comm,
    add_eq_zero_iff_eq_neg, neg_smul, ← smul_neg, eq_inv_smul_iff₀ h]
  simp

/-- **Theorem 2.6 (2)**: for every choice `e₀, e₁, e₂, …` there is exactly one sequence with
`c₀ = e₀, c₂ = e₁, c₄ = e₂, …` that satisfies all conditions at the nucleus. -/
theorem existsUnique_admissible (ha : a ≠ 0) (ℓ : ℕ) (Z : ℝ) (e : ℕ → E) :
    ∃! c : ℕ → E, c ∈ admissible a ℓ Z 0 ∧ ∀ j, c (2 * j) = e j := by
  let F : ∀ n, (∀ m < n, E) → E := fun n f ↦ if n % 2 = 0 then e (n / 2) else
    -(conditionCoeff ℓ (n / 2) n * a ^ n)⁻¹ •
      ∑ m : Fin n, (conditionCoeff ℓ (n / 2) m * Z ^ (n - m) * a ^ (m : ℕ)) • f m m.2
  have key : ∀ c : ℕ → E, (c ∈ admissible a ℓ Z 0 ∧ ∀ j, c (2 * j) = e j) ↔
      ∀ n, c n = F n fun m _ ↦ c m := by
    intro c
    have h₁ : ∀ k, condition a ℓ Z 0 k c = 0 ↔ c (2 * k + 1) = F (2 * k + 1) fun m _ ↦ c m := by
      intro k
      rw [condition_eq_zero_iff ha, ← Fin.sum_univ_eq_sum_range
        (fun n ↦ (conditionCoeff ℓ k n * Z ^ (2 * k + 1 - n) * a ^ n) • c n)]
      simp [F, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    have h₂ : ∀ j, F (2 * j) (fun m _ ↦ c m) = e j := by simp [F]
    rw [mem_admissible]
    constructor
    · rintro ⟨h, h'⟩ n
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [h₂, h']
      · exact (h₁ j).1 (h j)
    · exact fun h ↦ ⟨fun k ↦ (h₁ k).2 (h _), fun j ↦ (h _).trans (h₂ j)⟩
  refine ⟨fun n ↦ Nat.strongRec F n, (key _).2 fun n ↦ ?_, fun c hc ↦ funext fun n ↦ ?_⟩
  · rw [Nat.strongRec_eq]
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [Nat.strongRec_eq, (key c).1 hc n]
      exact congrArg (F n) (funext fun m ↦ funext fun hm ↦ ih m hm)

/-- Two sequences that satisfy all conditions and have the same even coefficients are equal. -/
theorem admissible_ext (ha : a ≠ 0) {c d : ℕ → E} (hc : c ∈ admissible a ℓ Z 0)
    (hd : d ∈ admissible a ℓ Z 0) (h : ∀ j, c (2 * j) = d (2 * j)) : c = d :=
  (existsUnique_admissible ha ℓ Z fun j ↦ d (2 * j)).unique ⟨hc, h⟩ ⟨hd, fun _ ↦ rfl⟩

/-! ### Theorem 2.6 (3): sums of states with a definite energy -/

open Polynomial in
/-- The coefficients of the regular solution with energy `ε E_h`, as polynomials in `ε`. -/
def regularPoly (a : ℝ) (ℓ : ℕ) (Z : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (-(Z / ((ℓ + 1) * a)))
  | k + 2 => C (-(a ^ 2 / 2 * ((k + 2) * (2 * ℓ + k + 3)))⁻¹) *
      (X * regularPoly a ℓ Z k + C (Z * a) * regularPoly a ℓ Z (k + 1))

/-- The series `c₀ + c₁ r + …` with `c₀ = 1` of the solution of `H v = ε E_h v` with angular
momentum `ℓ` that is regular at the nucleus. For the energies `ε = -Z² / 2n²` of the levels `n > ℓ`
it is the series of a bound state. -/
def regularSeries (a : ℝ) (ℓ : ℕ) (Z ε : ℝ) (n : ℕ) : ℝ := (regularPoly a ℓ Z n).eval ε

/-- The regular solution is an eigenvector of the Hamiltonian. -/
theorem energyMap_regularSeries (ha : a ≠ 0) (ℓ : ℕ) (Z ε : ℝ) :
    energyMap a ℓ Z 0 (regularSeries a ℓ Z ε) = ε • regularSeries a ℓ Z ε := by
  ext k
  have h : ((k + 2) * (2 * ℓ + k + 3) : ℝ) ≠ 0 := by positivity
  have h₀ : fieldMap 0 (regularSeries a ℓ Z ε) k = 0 := by simp [fieldMap_apply]
  rw [energyMap_apply, h₀]
  simp only [regularSeries, regularPoly, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  field_simp
  ring

/-- The regular solution satisfies all conditions at the nucleus. -/
theorem regularSeries_mem_admissible (ha : a ≠ 0) (ℓ : ℕ) (Z ε : ℝ) :
    regularSeries a ℓ Z ε ∈ admissible a ℓ Z 0 := by
  refine le_admissible (S := ℝ ∙ regularSeries a ℓ Z ε) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    (Submodule.mem_span_singleton_self _)
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have h : (ℓ + 1 : ℝ) ≠ 0 := by positivity
    rw [map_smul, cuspForm_apply]
    simp only [regularSeries, regularPoly, Polynomial.eval_one, Polynomial.eval_C, smul_eq_mul]
    field_simp
    ring
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_smul, energyMap_regularSeries ha]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma natDegree_regularPoly_le (a : ℝ) (ℓ : ℕ) (Z : ℝ) (n : ℕ) :
    (regularPoly a ℓ Z n).natDegree ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · simp [regularPoly]
    · simp [regularPoly]
    · rw [regularPoly]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_add_le_of_degree_le
        ((Polynomial.natDegree_mul_le).trans ?_) ((Polynomial.natDegree_C_mul_le _ _).trans ?_))
      · have := ih k (by omega)
        rw [Polynomial.natDegree_X]
        omega
      · have := ih (k + 1) (by omega)
        omega

/-- `c_{2j}` is a polynomial in the energy of degree exactly `j`. -/
lemma coeff_regularPoly_ne_zero (ha : a ≠ 0) (ℓ : ℕ) (Z : ℝ) (j : ℕ) :
    (regularPoly a ℓ Z (2 * j)).coeff j ≠ 0 := by
  induction j with
  | zero => simp [regularPoly]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, regularPoly, Polynomial.coeff_C_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_regularPoly_le a ℓ Z (2 * j + 1)).trans_lt (by omega)), mul_zero, add_zero]
    refine mul_ne_zero (neg_ne_zero.2 (inv_ne_zero ?_)) ih
    have : (((2 * j : ℕ) + 2) * (2 * ℓ + (2 * j : ℕ) + 3) : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (by positivity) this

/-- **Theorem 2.6 (3)**: let `ε₀, …, ε_J` be different energies. Any values `e₀, …, e_J` of the
coefficients `c₀, c₂, …, c_{2J}` occur in a sum of the regular solutions with these energies. -/
theorem exists_sum_regularSeries (ha : a ≠ 0) (ℓ : ℕ) (Z : ℝ) {J : ℕ} {ε : Fin (J + 1) → ℝ}
    (hε : Function.Injective ε) (e : Fin (J + 1) → E) :
    ∃ w : Fin (J + 1) → E, ∀ j : Fin (J + 1),
      ∑ i, regularSeries a ℓ Z (ε i) (2 * j) • w i = e j := by
  let M : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
    Matrix.of fun j i ↦ regularSeries a ℓ Z (ε i) (2 * j)
  have hM : IsUnit M := by
    rw [← Matrix.vecMul_injective_iff_isUnit, ← Matrix.coe_vecMulLinear,
      injective_iff_map_eq_zero]
    intro x hx
    let P : Polynomial ℝ := ∑ j, Polynomial.C (x j) * regularPoly a ℓ Z (2 * j)
    have hP : P = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hε (fun i ↦ ?_) ?_
      · have := congrFun hx i
        simpa [Matrix.vecMul, dotProduct, M, P, regularSeries, Polynomial.eval_finsetSum]
          using this
      · rw [Fintype.card_fin, Nat.lt_succ_iff]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_regularPoly_le _ _ _ _).trans ?_)
        omega
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
    obtain ⟨j, hj, hmax⟩ := (univ.filter fun j ↦ x j ≠ 0).exists_max_image id
      ⟨j₀, by simpa using hj₀⟩
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff j) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
    rw [sum_eq_single j] at hc
    · exact mul_ne_zero (by simpa using hj) (coeff_regularPoly_ne_zero ha ℓ Z j) hc
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
        exact (natDegree_regularPoly_le _ _ _ _).trans_lt (by have := Fin.lt_def.1 h; omega)
      · have : x i = 0 := by
          by_contra hi
          exact absurd (hmax i (by simpa using hi)) (not_le.2 h)
        rw [this, zero_mul]
    · simp
  refine ⟨fun i ↦ ∑ j, M⁻¹ i j • e j, fun j ↦ ?_⟩
  have h₁ : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hM)
  calc ∑ i, regularSeries a ℓ Z (ε i) (2 * j) • ∑ k, M⁻¹ i k • e k
      = ∑ k, (M * M⁻¹) j k • e k := by
        simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
        rw [sum_comm]
        rfl
    _ = e j := by simp [h₁, Matrix.one_apply]

/-- **Theorem 2.6 (3)** for the levels: the energies `-Z² / 2n²` with `n = ℓ + 1, …, ℓ + J + 1` are
different, so sums of the states of these levels have any given `c₀, c₂, …, c_{2J}`. -/
theorem exists_sum_levels (ha : a ≠ 0) (ℓ : ℕ) {Z : ℝ} (hZ : Z ≠ 0) {J : ℕ} (e : Fin (J + 1) → E) :
    ∃ w : Fin (J + 1) → E, ∀ j : Fin (J + 1),
      ∑ i : Fin (J + 1), regularSeries a ℓ Z (-(Z ^ 2 / (2 * (ℓ + 1 + (i : ℕ) : ℝ) ^ 2))) (2 * j)
        • w i = e j := by
  refine exists_sum_regularSeries ha ℓ Z (fun i i' h ↦ ?_) e
  have h₁ : (0 : ℝ) < ℓ + 1 + (i : ℕ) := by positivity
  have h₂ : (0 : ℝ) < ℓ + 1 + (i' : ℕ) := by positivity
  have h₃ : (ℓ + 1 + (i : ℕ) : ℝ) ^ 2 = (ℓ + 1 + (i' : ℕ) : ℝ) ^ 2 := by
    have := neg_injective h
    field_simp at this
    linarith
  have := (pow_left_inj₀ h₁.le h₂.le two_ne_zero).1 h₃
  exact Fin.ext (by exact_mod_cast (add_left_cancel this))

end QuantumEnsembles.Hydrogen
