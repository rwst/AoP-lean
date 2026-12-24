/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.Hydrogen.Tower
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The hydrogen atom: which series satisfy the conditions at the nucleus

The algebraic parts of Corollary 2.10, Theorem 2.13, Proposition 2.14 and Theorem 2.17 of the
document "The hydrogen atom as an ensemble space" (`QFT/hydrogen.tex`). The setting is that of
`SchwartzEnsembles.Hydrogen.Tower`: a nucleus of charge `Z`, a radial field `W`, and the
coefficients `c₀, c₁, …` of one partial wave `r^ℓ Y (c₀ + c₁ r + …)`.

**The two lowest coefficients decide.** Let the series start at `c_{2p}`. Each step with the
Hamiltonian moves it down by two positions, and the two lowest coefficients depend only on the two
lowest ones before (`StartsWith.energyMap`). After `p` steps they are at the positions `0` and `1`,
where condition `p + 1` applies. It says (`StartsWith.condition_eq`)

`a c_{2p+1} = -Z θ_p c_{2p}`,

with positive numbers `θ_p = cuspRatio ℓ p` that do not depend on `Z`, `a` or the field. They start
with `θ₀ = 1 / (ℓ + 1)`, which is Kato's condition, and decrease strictly. All results of this file
follow from this.

* A smooth function on `ℝ³` has `c_{2p+1} = 0`, so it has no lowest coefficient `c_{2p} ≠ 0`.
* The product of a smooth function with the ground state `e^(-r/a)` has `a c_{2p+1} = -c_{2p}`. But
  `θ_p < 1` unless `ℓ = p = 0`.
* For two charges the ratios `Z θ_p` are different.
* If two fields differ first at the power `r^(2i)`, the difference of the states `Tⁿ c` for the two
  Hamiltonians starts at `2 (p + i)`, but with a ratio of `θ_p` or more, where `θ_{p+i} < θ_p` is
  needed.

## Main results

* `eq_zero_of_smooth`: **Corollary 2.10**. A smooth function that satisfies all conditions has only
  zero coefficients;
* `mul_groundState_mem_admissible_iff`: **Theorem 2.13**. If the product of a smooth function `g`
  with the ground state satisfies all conditions, `g` is constant up to a part with zero
  coefficients;
* `condition_mul_groundState`: the step in **Proposition 2.14**. The first condition that fails;
* `eq_zero_of_charge_ne`: **Theorem 2.17 (a)**. For different charges, in any radial fields, only
  the zero series satisfies both sets of conditions;
* `eq_zero_of_field_ne`: **Theorem 2.17 (b)**, for any two smooth radial fields whose difference is
  not constant at the nucleus.
-/

open Finset

@[expose] public noncomputable section

namespace QuantumEnsembles.Hydrogen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {a : ℝ} {ℓ : ℕ} {Z : ℝ} {W : ℕ → ℝ} {c d : ℕ → E}

/-! ### The two lowest coefficients -/

/-- The series starts at the position `p`, or later, with `c_p = A` and `c_{p+1} = B`. -/
structure StartsWith (p : ℕ) (c : ℕ → E) (A B : E) : Prop where
  lt : ∀ n < p, c n = 0
  fst : c p = A
  snd : c (p + 1) = B

namespace StartsWith

variable {p : ℕ} {A B A' B' : E}

omit [Module ℝ E] in
lemma add (h : StartsWith p c A B) (h' : StartsWith p d A' B') :
    StartsWith p (c + d) (A + A') (B + B') :=
  ⟨fun n hn ↦ by simp [h.lt n hn, h'.lt n hn], by simp [h.fst, h'.fst], by simp [h.snd, h'.snd]⟩

/-- The Hamiltonian moves the start of a series down by two positions. A radial field does not
change the two lowest coefficients. -/
lemma energyMap (h : StartsWith (p + 2) c A B) (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℕ → ℝ) :
    StartsWith p (energyMap a ℓ Z W c) (-(a ^ 2 / 2 * ((p + 2) * (2 * ℓ + p + 3))) • A)
      (-(a ^ 2 / 2 * ((p + 3) * (2 * ℓ + p + 4))) • B - (Z * a) • A) := by
  have hW : ∀ n ≤ p + 1, fieldMap W c n = 0 := fun n hn ↦
    fieldMap_eq_zero fun _ j _ ↦ .inr (h.lt j (by omega))
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [energyMap_apply, hW n (by omega), h.lt (n + 2) (by omega), h.lt (n + 1) (by omega)]
    simp
  · rw [energyMap_apply, hW p (by omega), h.fst, h.lt (p + 1) (by omega)]
    simp
  · rw [energyMap_apply, hW _ le_rfl, h.snd, show p + 1 + 1 = p + 2 by ring, h.fst]
    push_cast
    rw [add_zero]
    congr! 5 <;> ring

/-- While the start of the series is above position `1`, the conditions hold. -/
lemma condition_eq_zero (h : StartsWith (2 * p) c A B) {k : ℕ} (hk : k < p) :
    condition a ℓ Z W k c = 0 := by
  induction k generalizing p c A B with
  | zero => rw [condition_zero, h.lt 0 (by omega), h.lt 1 (by omega)]; simp
  | succ k ih =>
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [condition_succ]
    exact ih (h.energyMap a ℓ Z W) (by omega)

end StartsWith

/-- The numbers `θ_p`: a series that starts at the position `2p` satisfies condition `p + 1` if
`a c_{2p+1} = -Z θ_p c_{2p}`. -/
def cuspRatio (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1 / (ℓ + 1)
  | p + 1 => ((2 * p + 2) * (2 * ℓ + 2 * p + 3) * cuspRatio ℓ p + 2)
      / ((2 * p + 3) * (2 * ℓ + 2 * p + 4))

lemma cuspRatio_succ (ℓ p : ℕ) : (2 * p + 3) * (2 * ℓ + 2 * p + 4) * cuspRatio ℓ (p + 1)
    = (2 * p + 2) * (2 * ℓ + 2 * p + 3) * cuspRatio ℓ p + 2 := by
  have : ((2 * p + 3) * (2 * ℓ + 2 * p + 4) : ℝ) ≠ 0 := by positivity
  rw [cuspRatio]
  field_simp

lemma cuspRatio_pos (ℓ p : ℕ) : 0 < cuspRatio ℓ p := by
  induction p with
  | zero => rw [cuspRatio]; positivity
  | succ p ih => rw [cuspRatio]; positivity

/-- `θ_p` is above the fixed point `1 / (ℓ + 2p + 3)` of the step from `2p + 2` to `2p`. -/
lemma one_lt_mul_cuspRatio (ℓ p : ℕ) : 1 < (ℓ + 2 * p + 3) * cuspRatio ℓ p := by
  induction p with
  | zero =>
    rw [cuspRatio, mul_one_div, one_lt_div (by positivity)]
    push_cast
    linarith
  | succ p ih =>
    have h₁ := cuspRatio_succ ℓ p
    have h₂ := cuspRatio_pos ℓ (p + 1)
    have h₃ : (0 : ℝ) < (2 * p + 2) * (2 * ℓ + 2 * p + 3) := by positivity
    have h₄ : (0 : ℝ) < (2 * p + 3) * (2 * ℓ + 2 * p + 4) := by positivity
    have h₅ : 1 < (ℓ + 2 * p + 3) * cuspRatio ℓ (p + 1) := by
      refine lt_of_mul_lt_mul_left ?_ h₄.le
      have : (2 * p + 3) * (2 * ℓ + 2 * p + 4) * ((ℓ + 2 * p + 3) * cuspRatio ℓ (p + 1))
          = (2 * p + 2) * (2 * ℓ + 2 * p + 3) * ((ℓ + 2 * p + 3) * cuspRatio ℓ p)
            + 2 * (ℓ + 2 * p + 3) := by linear_combination (ℓ + 2 * p + 3 : ℝ) * h₁
      rw [this]
      nlinarith [mul_lt_mul_of_pos_left ih h₃]
    push_cast
    nlinarith

/-- The numbers `θ_p` decrease strictly. -/
lemma cuspRatio_strictAnti (ℓ : ℕ) : StrictAnti (cuspRatio ℓ) := by
  refine strictAnti_nat_of_succ_lt fun p ↦ ?_
  have h₁ := cuspRatio_succ ℓ p
  have h₂ := one_lt_mul_cuspRatio ℓ p
  have h₄ : (0 : ℝ) < (2 * p + 3) * (2 * ℓ + 2 * p + 4) := by positivity
  refine lt_of_mul_lt_mul_left ?_ h₄.le
  rw [h₁]
  nlinarith

/-- `θ_p < 1`, except for `θ₀ = 1` at `ℓ = 0`. -/
lemma cuspRatio_lt_one {ℓ p : ℕ} (h : ℓ + p ≠ 0) : cuspRatio ℓ p < 1 := by
  have h₀ : cuspRatio ℓ 0 ≤ 1 := by
    rw [cuspRatio, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  rcases p.eq_zero_or_pos with rfl | hp
  · rw [cuspRatio, div_lt_one (by positivity)]
    have : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    linarith
  · exact (cuspRatio_strictAnti ℓ hp).trans_le h₀

/-- **The two lowest coefficients decide**: for a series that starts at the position `2p`, the
left-hand side of condition `p + 1` is a non-zero multiple of `Z θ_p c_{2p} + a c_{2p+1}`. -/
theorem StartsWith.condition_eq (ha : a ≠ 0) (ℓ p : ℕ) : ∃ K : ℝ, K ≠ 0 ∧
    ∀ (Z : ℝ) (W : ℕ → ℝ) (c : ℕ → E) (A B : E), StartsWith (2 * p) c A B →
      condition a ℓ Z W p c = K • ((Z * cuspRatio ℓ p) • A + a • B) := by
  induction p with
  | zero =>
    refine ⟨ℓ + 1, by positivity, fun Z W c A B h ↦ ?_⟩
    have h₀ : (ℓ + 1 : ℝ) ≠ 0 := by positivity
    have h₁ : c 0 = A := h.fst
    have h₂ : c 1 = B := h.snd
    rw [condition_zero, h₁, h₂, cuspRatio, smul_add, smul_smul, smul_smul]
    congr 2
    field_simp
  | succ p ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨-(K * (a ^ 2 / 2 * ((2 * p + 3) * (2 * ℓ + 2 * p + 4)))), ?_, fun Z W c A B hc ↦ ?_⟩
    · have : ((2 * p + 3) * (2 * ℓ + 2 * p + 4) : ℝ) ≠ 0 := by positivity
      exact neg_ne_zero.2 (mul_ne_zero hK (mul_ne_zero (by positivity) this))
    · rw [condition_succ, h Z W _ _ _ (StartsWith.energyMap (p := 2 * p) hc a ℓ Z W)]
      have h₁ := cuspRatio_succ ℓ p
      have h₂ : (Z * cuspRatio ℓ p) • (-(a ^ 2 / 2 * (((2 * p : ℕ) + 2)
            * (2 * ℓ + (2 * p : ℕ) + 3)) : ℝ) • A)
          + a • (-(a ^ 2 / 2 * (((2 * p : ℕ) + 3) * (2 * ℓ + (2 * p : ℕ) + 4)) : ℝ) • B
            - (Z * a) • A)
          = -(a ^ 2 / 2 * Z * ((2 * p + 2) * (2 * ℓ + 2 * p + 3) * cuspRatio ℓ p + 2)) • A
            - (a ^ 2 / 2 * ((2 * p + 3) * (2 * ℓ + 2 * p + 4)) * a) • B := by
        push_cast
        module
      rw [h₂, ← h₁]
      module

/-- For a series that starts at the position `2p`, condition `p + 1` is
`a c_{2p+1} = -Z θ_p c_{2p}`. -/
theorem StartsWith.condition_eq_zero_iff (ha : a ≠ 0) {p : ℕ} {A B : E}
    (h : StartsWith (2 * p) c A B) :
    condition a ℓ Z W p c = 0 ↔ a • B = -(Z * cuspRatio ℓ p) • A := by
  obtain ⟨K, hK, h'⟩ := StartsWith.condition_eq (E := E) ha ℓ p
  rw [h' Z W c A B h, smul_eq_zero_iff_right hK, add_comm, add_eq_zero_iff_eq_neg, neg_smul]

/-- A series that satisfies all conditions and is not zero starts at an even position. -/
lemma exists_startsWith (ha : a ≠ 0) (hc : c ∈ admissible a ℓ Z W) (h : c ≠ 0) :
    ∃ p, c (2 * p) ≠ 0 ∧ StartsWith (2 * p) c (c (2 * p)) (c (2 * p + 1)) := by
  classical
  have hex : ∃ n, c n ≠ 0 := Function.ne_iff.1 h
  have hlt : ∀ n < Nat.find hex, c n = 0 := fun n hn ↦ not_not.1 (Nat.find_min hex hn)
  obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' (Nat.find hex)
  · exact ⟨p, hp ▸ Nat.find_spec hex, fun n hn ↦ hlt n (by omega), rfl, rfl⟩
  · have hs : StartsWith (2 * p) c 0 (c (2 * p + 1)) :=
      ⟨fun n hn ↦ hlt n (by omega), hlt _ (by omega), rfl⟩
    have := (hs.condition_eq_zero_iff ha).1 (mem_admissible.1 hc p)
    rw [smul_zero, smul_eq_zero_iff_right ha] at this
    exact absurd this (hp ▸ Nat.find_spec hex)

/-! ### Corollary 2.10: smooth states -/

/-- **Corollary 2.10**. In a function that is smooth on `ℝ³` near the nucleus, each partial wave has
only the coefficients `c₀, c₂, c₄, …` If it satisfies all conditions, these are zero too. This holds
for every charge `Z ≠ 0` and in every radial field. -/
theorem eq_zero_of_smooth (ha : a ≠ 0) (hZ : Z ≠ 0) (hc : c ∈ admissible a ℓ Z W)
    (hodd : ∀ j, c (2 * j + 1) = 0) : c = 0 := by
  by_contra h
  obtain ⟨p, hp, hs⟩ := exists_startsWith ha hc h
  have := (hs.condition_eq_zero_iff ha).1 (mem_admissible.1 hc p)
  rw [hodd, smul_zero, eq_comm,
    smul_eq_zero_iff_right (neg_ne_zero.2 (mul_ne_zero hZ (cuspRatio_pos ℓ p).ne'))] at this
  exact hp this

/-! ### Theorem 2.13: functions of the position next to the ground state -/

/-- The coefficients `(-Z/a)ⁿ / n!` of the ground state `e^(-Z r/a)`. -/
def groundState (a Z : ℝ) (n : ℕ) : ℝ := (-(Z / a)) ^ n / n.factorial

/-- The coefficients of the partial wave of `g ψ₀`, where `b` are the coefficients of the partial
wave of `g`, and `ψ₀ = e^(-Z r/a)` up to a factor. -/
def mulGroundState (a Z : ℝ) (b : ℕ → E) (n : ℕ) : E :=
  ∑ p ∈ antidiagonal n, groundState a Z p.2 • b p.1

lemma groundState_succ (a Z : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * groundState a Z (n + 1) = -(Z / a) * groundState a Z n := by
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [groundState, groundState, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- The ground state is an eigenvector with the energy `-Z² E_h / 2`. -/
lemma energyMap_groundState (ha : a ≠ 0) (Z : ℝ) (e : E) :
    energyMap a 0 Z 0 (fun n ↦ groundState a Z n • e)
      = (-(Z ^ 2 / 2)) • fun n ↦ groundState a Z n • e := by
  obtain ⟨z, rfl⟩ : ∃ z, Z = a * z := ⟨Z / a, by field_simp⟩
  ext k
  have h₁ := groundState_succ a (a * z) k
  have h₂ := groundState_succ a (a * z) (k + 1)
  rw [mul_div_cancel_left₀ _ ha] at h₁ h₂
  rw [energyMap_apply, fieldMap_eq_zero (W := 0) fun _ _ _ ↦ .inl rfl]
  simp only [Pi.smul_apply, smul_smul, ← sub_smul, add_zero]
  congr 1
  push_cast at h₂ ⊢
  linear_combination (-(a ^ 2 / 2 * (k + 3))) * h₂ + a ^ 2 * z / 2 * h₁

/-- The ground state satisfies all conditions. -/
lemma groundState_mem_admissible (ha : a ≠ 0) (Z : ℝ) (e : E) :
    (fun n ↦ groundState a Z n • e) ∈ admissible a 0 Z 0 := by
  refine le_admissible (S := ℝ ∙ fun n ↦ groundState a Z n • e) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    (Submodule.mem_span_singleton_self _)
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_smul, cuspForm_apply]
    simp only [groundState, smul_smul, ← add_smul]
    rw [show Z * ((-(Z / a)) ^ 0 / (Nat.factorial 0 : ℝ))
      + ((0 : ℕ) + 1) * a * ((-(Z / a)) ^ 1 / (Nat.factorial 1 : ℝ)) = 0 by simp; field_simp; ring]
    simp
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_smul, energyMap_groundState ha]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma mulGroundState_startsWith {b : ℕ → E} {k : ℕ} (hodd : ∀ j, b (2 * j + 1) = 0)
    (hlt : ∀ j < k, b (2 * j) = 0) :
    StartsWith (2 * k) (mulGroundState a Z b) (b (2 * k)) (-(Z / a) • b (2 * k)) := by
  have hb : ∀ n, n < 2 * k → b n = 0 := by
    intro n hn
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact hlt j (by omega)
    · exact hodd j
  refine ⟨fun n hn ↦ sum_eq_zero fun p hp ↦ ?_, ?_, ?_⟩
  · rw [hb p.1 (by have := mem_antidiagonal.1 hp; omega), smul_zero]
  · rw [mulGroundState, sum_eq_single (2 * k, 0)]
    · simp [groundState]
    · intro p hp hne
      have := mem_antidiagonal.1 hp
      rw [hb p.1 (by by_contra h; exact hne (Prod.ext (by simp; omega) (by simp; omega))),
        smul_zero]
    · simp
  · rw [mulGroundState, sum_eq_single (2 * k, 1)]
    · simp [groundState]
    · intro p hp hne
      have := mem_antidiagonal.1 hp
      rcases Nat.lt_trichotomy p.1 (2 * k) with h | h | h
      · rw [hb p.1 h, smul_zero]
      · exact absurd (Prod.ext h (by simp; omega)) hne
      · rw [show p.1 = 2 * k + 1 by omega, hodd, smul_zero]
    · simp

/-- **Proposition 2.14**, the first condition that fails. Let the partial wave of a smooth function
`g` start with `b_{2k} ≠ 0`, where `ℓ + k ≠ 0`. In `g ψ₀` the conditions `1, …, k` hold, and
condition `k + 1` fails. -/
theorem condition_mul_groundState (ha : a ≠ 0) (hZ : Z ≠ 0) {b : ℕ → E} {k : ℕ}
    (hodd : ∀ j, b (2 * j + 1) = 0) (hlt : ∀ j < k, b (2 * j) = 0) (hk : b (2 * k) ≠ 0)
    (hℓ : ℓ + k ≠ 0) :
    (∀ i < k, condition a ℓ Z W i (mulGroundState a Z b) = 0) ∧
      condition a ℓ Z W k (mulGroundState a Z b) ≠ 0 := by
  have hs := mulGroundState_startsWith (a := a) (Z := Z) hodd hlt
  refine ⟨fun i hi ↦ hs.condition_eq_zero hi, fun h ↦ ?_⟩
  have h₁ := (hs.condition_eq_zero_iff ha).1 h
  have h₂ : (Z * (1 - cuspRatio ℓ k)) • b (2 * k) = 0 := by
    rw [smul_smul, show a * -(Z / a) = -Z by field_simp] at h₁
    rw [show Z * (1 - cuspRatio ℓ k) = -(-Z) + -(Z * cuspRatio ℓ k) by ring, add_smul, ← h₁]
    module
  rcases smul_eq_zero.1 h₂ with h | h
  · exact mul_ne_zero hZ (sub_ne_zero.2 (cuspRatio_lt_one hℓ).ne') h
  · exact hk h

/-- **Theorem 2.13**. Let `b` be the coefficients of the partial wave of angular momentum `ℓ` of a
function `g` that is smooth on `ℝ³` near the nucleus. The partial wave of `g ψ₀` satisfies all
conditions exactly if `b = 0`, up to the constant `b₀ = g(0)` in the partial wave `ℓ = 0`. As this
holds for all partial waves, `g - g(0)` is flat at the nucleus, whether `g` is radial or not. -/
theorem mul_groundState_mem_admissible_iff (ha : a ≠ 0) (hZ : Z ≠ 0) {b : ℕ → E}
    (hodd : ∀ j, b (2 * j + 1) = 0) :
    mulGroundState a Z b ∈ admissible a ℓ Z 0 ↔ ∀ n, ℓ + n ≠ 0 → b n = 0 := by
  classical
  -- the case without a constant in the partial wave `ℓ = 0`
  have key : ∀ b : ℕ → E, (∀ j, b (2 * j + 1) = 0) → (ℓ = 0 → b 0 = 0) →
      mulGroundState a Z b ∈ admissible a ℓ Z 0 → b = 0 := by
    intro b hodd h₀ h
    by_contra hb
    have hex : ∃ j, b (2 * j) ≠ 0 := by
      obtain ⟨n, hn⟩ := Function.ne_iff.1 hb
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
      · exact ⟨j, hn⟩
      · exact absurd (hodd j) hn
    refine (condition_mul_groundState (ℓ := ℓ) (W := 0) ha hZ hodd
      (fun j hj ↦ not_not.1 (Nat.find_min hex hj)) (Nat.find_spec hex) fun h' ↦ ?_).2
      (mem_admissible.1 h _)
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at this
    exact this (h₀ (by omega))
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · let e : ℕ → E := fun n ↦ if n = 0 then b 0 else 0
    have he : mulGroundState a Z e = fun n ↦ groundState a Z n • b 0 := by
      ext n
      rw [mulGroundState, sum_eq_single (0, n)]
      · simp [e]
      · intro p hp hne
        have := mem_antidiagonal.1 hp
        have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simp; omega))
        simp [e, this]
      · simp
    have hsub : mulGroundState a Z (b - e) = mulGroundState a Z b - mulGroundState a Z e := by
      ext n
      simp [mulGroundState, smul_sub]
    have hmem : mulGroundState a Z e ∈ admissible a 0 Z 0 := he ▸ groundState_mem_admissible ha Z _
    constructor
    · intro h n hn
      have := key (b - e) (fun j ↦ by simp [e, hodd]) (fun _ ↦ by simp [e])
        (hsub ▸ Submodule.sub_mem _ h hmem)
      have := congrFun this n
      simpa [e, show n ≠ 0 by omega] using this
    · intro h
      have : b = e := by
        ext n
        by_cases hn : n = 0
        · simp [e, hn]
        · simp [e, hn, h n (by omega)]
      rw [this]
      exact hmem
  · constructor
    · intro h n _
      rw [key b hodd (by omega) h, Pi.zero_apply]
    · intro h
      have : mulGroundState a Z b = 0 := by
        ext n
        exact sum_eq_zero fun p _ ↦ by rw [h p.1 (by omega), smul_zero]
      rw [this]
      exact Submodule.zero_mem _

/-! ### Theorem 2.17: another charge, another field -/

/-- **Theorem 2.17 (a)**. For two nuclei with different charges, and in any two radial fields, the
zero series is the only one that satisfies both sets of conditions. -/
theorem eq_zero_of_charge_ne (ha : a ≠ 0) {Z' : ℝ} {W' : ℕ → ℝ} (hZ : Z ≠ Z')
    (hc : c ∈ admissible a ℓ Z W) (hc' : c ∈ admissible a ℓ Z' W') : c = 0 := by
  by_contra h
  obtain ⟨p, hp, hs⟩ := exists_startsWith ha hc h
  have h₁ := (hs.condition_eq_zero_iff ha).1 (mem_admissible.1 hc p)
  have h₂ := (hs.condition_eq_zero_iff ha).1 (mem_admissible.1 hc' p)
  rw [h₁, ← sub_eq_zero, ← sub_smul] at h₂
  rcases smul_eq_zero.1 h₂ with h | h
  · have : (Z' - Z) * cuspRatio ℓ p = 0 := by linear_combination h
    exact mul_ne_zero (sub_ne_zero.2 hZ.symm) (cuspRatio_pos ℓ p).ne' this
  · exact hp h

/-- A constant in the field does not change the conditions. -/
lemma admissible_eq_of_eq_add_const {W' : ℕ → ℝ} (h : ∀ n ≠ 0, W n = W' n) :
    (admissible a ℓ Z W : Submodule ℝ (ℕ → E)) = admissible a ℓ Z W' := by
  have key : ∀ W W' : ℕ → ℝ, (∀ n ≠ 0, W n = W' n) →
      (admissible a ℓ Z W : Submodule ℝ (ℕ → E)) ≤ admissible a ℓ Z W' := by
    intro W W' h
    refine le_admissible (fun c hc ↦ mem_admissible.1 hc 0) fun c hc ↦ ?_
    have : energyMap a ℓ Z W' c = energyMap a ℓ Z W c + (W' 0 - W 0) • c := by
      ext k
      have : fieldMap W' c k = fieldMap W c k + (W' 0 - W 0) • c k := by
        rw [fieldMap_apply, fieldMap_apply, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
          sum_eq_single (0, k)]
        · simp [sub_smul]
        · intro p hp hne
          have := mem_antidiagonal.1 hp
          have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simp; omega))
          simp [h _ this]
        · simp
      simp only [Pi.add_apply, Pi.smul_apply, energyMap_apply, this]
      abel
    rw [this]
    exact Submodule.add_mem _ (energyMap_mem_admissible hc) (Submodule.smul_mem _ _ hc)
  exact le_antisymm (key _ _ h) (key _ _ fun n hn ↦ (h n hn).symm)

/-- The series starts at `2p` with `c_{2p} = σ X u` and `a c_{2p+1} = -σ Z Y u`, where `X > 0` and
`Y > θ_p X`. So the ratio of the two is too large for condition `p + 1`. -/
def AboveRatio (a : ℝ) (ℓ : ℕ) (Z : ℝ) (u : E) (p : ℕ) (σ : ℝ) (c : ℕ → E) : Prop :=
  ∃ X Y : ℝ, 0 < X ∧ cuspRatio ℓ p * X < Y ∧
    StartsWith (2 * p) c ((σ * X) • u) (-(σ * Z * Y / a) • u)

/-- The series starts at `2p` with the ratio that condition `p + 1` asks for. -/
def AtRatio (a : ℝ) (ℓ : ℕ) (Z : ℝ) (u : E) (p : ℕ) (σ : ℝ) (c : ℕ → E) : Prop :=
  ∃ X : ℝ, 0 < X ∧ StartsWith (2 * p) c ((σ * X) • u) (-(σ * Z * (cuspRatio ℓ p * X) / a) • u)

section Ratio

variable {u : E} {p : ℕ} {σ : ℝ}

/-- One step with the Hamiltonian, for the two lowest coefficients. -/
lemma startsWith_step (ha : a ≠ 0) {X Y : ℝ}
    (h : StartsWith (2 * (p + 1)) c ((σ * X) • u) (-(σ * Z * Y / a) • u)) :
    StartsWith (2 * p) (energyMap a ℓ Z W c)
      ((-σ * (a ^ 2 / 2 * ((2 * p + 2) * (2 * ℓ + 2 * p + 3) * X))) • u)
      (-(-σ * Z * (a ^ 2 / 2 * ((2 * p + 3) * (2 * ℓ + 2 * p + 4) * Y - 2 * X)) / a) • u) := by
  convert StartsWith.energyMap (p := 2 * p) h a ℓ Z W using 1
  · push_cast
    module
  · rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    field_simp

lemma AboveRatio.energyMap (ha : a ≠ 0) (h : AboveRatio a ℓ Z u (p + 1) σ c) (W : ℕ → ℝ) :
    AboveRatio a ℓ Z u p (-σ) (energyMap a ℓ Z W c) := by
  obtain ⟨X, Y, hX, hY, hs⟩ := h
  refine ⟨_, _, by positivity, ?_, startsWith_step ha hs⟩
  have h₁ := cuspRatio_succ ℓ p
  have h₂ : (0 : ℝ) < a ^ 2 / 2 := by positivity
  have h₃ : (0 : ℝ) < (2 * p + 3) * (2 * ℓ + 2 * p + 4) := by positivity
  have h₄ := mul_lt_mul_of_pos_left hY h₃
  have h₅ : (2 * p + 2) * (2 * ℓ + 2 * p + 3) * cuspRatio ℓ p * X
      < (2 * p + 3) * (2 * ℓ + 2 * p + 4) * Y - 2 * X := by
    linear_combination h₄ - X * h₁
  linear_combination (a ^ 2 / 2) * h₅

lemma AtRatio.energyMap (ha : a ≠ 0) (h : AtRatio a ℓ Z u (p + 1) σ c) (W : ℕ → ℝ) :
    AtRatio a ℓ Z u p (-σ) (energyMap a ℓ Z W c) := by
  obtain ⟨X, hX, hs⟩ := h
  refine ⟨a ^ 2 / 2 * ((2 * p + 2) * (2 * ℓ + 2 * p + 3) * X), by positivity, ?_⟩
  convert startsWith_step (W := W) ha hs using 5
  linear_combination -(a ^ 2 / 2 * X) * cuspRatio_succ ℓ p

lemma AboveRatio.add (h : AboveRatio a ℓ Z u p σ c) (h' : AboveRatio a ℓ Z u p σ d) :
    AboveRatio a ℓ Z u p σ (c + d) := by
  obtain ⟨X, Y, hX, hY, hs⟩ := h
  obtain ⟨X', Y', hX', hY', hs'⟩ := h'
  refine ⟨X + X', Y + Y', by positivity, by linarith, ?_⟩
  convert hs.add hs' using 1 <;> module

/-- What starts later does not count. -/
lemma AboveRatio.add_of_lt (h : AboveRatio a ℓ Z u p σ c) (hd : ∀ n < 2 * p + 2, d n = 0) :
    AboveRatio a ℓ Z u p σ (c + d) := by
  obtain ⟨X, Y, hX, hY, hs⟩ := h
  refine ⟨X, Y, hX, hY, ?_⟩
  simpa using hs.add (A' := 0) (B' := 0)
    ⟨fun n hn ↦ hd n (by omega), hd _ (by omega), hd _ (by omega)⟩

/-- A field `w r^(2i) + …` moves the series up by `2i` and keeps the ratio. This is more than the
ratio that is needed there. -/
lemma AtRatio.fieldMap (h : AtRatio a ℓ Z u p σ c) {D : ℕ → ℝ} {i : ℕ} (hi : i ≠ 0)
    (hD : ∀ n < 2 * i, D n = 0) (hD' : D (2 * i + 1) = 0) :
    AboveRatio a ℓ Z u (p + i) (D (2 * i) * σ) (fieldMap D c) := by
  obtain ⟨X, hX, hs⟩ := h
  refine ⟨X, cuspRatio ℓ p * X, hX,
    mul_lt_mul_of_pos_right (cuspRatio_strictAnti ℓ (by omega)) hX, ?_, ?_, ?_⟩
  · intro n hn
    refine fieldMap_eq_zero fun j k hjk ↦ ?_
    rcases Nat.lt_or_ge j (2 * i) with h | h
    · exact .inl (hD _ h)
    · exact .inr (hs.lt _ (by omega))
  · rw [fieldMap_apply, sum_eq_single (2 * i, 2 * p)]
    · simp only [hs.fst]
      module
    · intro q hq hne
      have := mem_antidiagonal.1 hq
      rcases Nat.lt_trichotomy q.1 (2 * i) with h | h | h
      · rw [hD _ h, zero_smul]
      · exact absurd (Prod.ext h (by simp; omega)) hne
      · rw [hs.lt _ (by omega), smul_zero]
    · intro h
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by ring)) h
  · rw [fieldMap_apply, sum_eq_single (2 * i, 2 * p + 1)]
    · simp only [hs.snd]
      module
    · intro q hq hne
      have := mem_antidiagonal.1 hq
      rcases Nat.lt_trichotomy q.1 (2 * i) with h | h | h
      · rw [hD _ h, zero_smul]
      · exact absurd (Prod.ext h (by simp; omega)) hne
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h
        · rw [← h, Nat.succ_eq_add_one, hD', zero_smul]
        · rw [hs.lt _ (by omega), smul_zero]
    · intro h
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by ring)) h

end Ratio

/-- **Theorem 2.17 (b)**. Let `W` and `W'` be two radial fields that are smooth functions on `ℝ³`,
so that only the even powers of `r` occur, and let their difference not be constant at the nucleus.
For a charge `Z ≠ 0` the zero series is the only one that satisfies the conditions for both fields.
In the document `Z = 1` and `W' = 0`. -/
theorem eq_zero_of_field_ne (ha : a ≠ 0) (hZ : Z ≠ 0) {W' : ℕ → ℝ}
    (hodd : ∀ j, W (2 * j + 1) = W' (2 * j + 1)) (hne : ∃ n ≠ 0, W n ≠ W' n)
    (hc : c ∈ admissible a ℓ Z W) (hc' : c ∈ admissible a ℓ Z W') : c = 0 := by
  classical
  -- remove the constants
  wlog h₀ : W 0 = W' 0 generalizing W
  · refine this (W := fun n ↦ if n = 0 then W' 0 else W n) (fun j ↦ by simp [hodd]) ?_ ?_ (by simp)
    · obtain ⟨n, hn, h⟩ := hne
      exact ⟨n, hn, by simpa [hn] using h⟩
    · rwa [admissible_eq_of_eq_add_const (W' := W) fun n hn ↦ by simp [hn]]
  by_contra hc0
  -- the first power at which the fields differ
  have hex : ∃ n, W n ≠ W' n := hne.imp fun _ h ↦ h.2
  let D : ℕ → ℝ := W - W'
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = 2 * i := by
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' (Nat.find hex)
    · exact ⟨i, hi⟩
    · exact absurd (hodd i) (hi ▸ Nat.find_spec hex)
  have hw : D (2 * i) ≠ 0 := sub_ne_zero.2 (hi ▸ Nat.find_spec hex)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hw (sub_eq_zero.2 h₀)
  have hD : ∀ n < 2 * i, D n = 0 := fun n hn ↦
    sub_eq_zero.2 (not_not.1 (Nat.find_min hex (hi ▸ hn)))
  have hD' : D (2 * i + 1) = 0 := sub_eq_zero.2 (hodd i)
  -- the start of the series
  obtain ⟨p, hp, hs⟩ := exists_startsWith ha hc hc0
  have hAt : AtRatio a ℓ Z (c (2 * p)) p 1 c := by
    refine ⟨1, one_pos, hs.lt, by simp, ?_⟩
    have := (hs.condition_eq_zero_iff ha).1 (mem_admissible.1 hc p)
    rw [← inv_smul_smul₀ ha (c (2 * p + 1)), this, smul_smul]
    congr 1
    field_simp
  -- the states `s m = Tᵐ c` for `W'`, and the differences `d m` of the states for `W` and `W'`
  let T : (ℕ → E) →ₗ[ℝ] (ℕ → E) := energyMap a ℓ Z W
  let T' : (ℕ → E) →ₗ[ℝ] (ℕ → E) := energyMap a ℓ Z W'
  let s : ℕ → ℕ → E := fun m ↦ (T' ^ m) c
  let d : ℕ → ℕ → E := fun m ↦ (T ^ m) c - (T' ^ m) c
  have hs1 : ∀ m, s (m + 1) = T' (s m) := fun m ↦ by simp [s, pow_succ']
  have hTD : ∀ x : ℕ → E, T x = T' x + fieldMap D x := by
    intro x
    ext k
    have : fieldMap W x k = fieldMap W' x k + fieldMap D x k := by
      simp only [fieldMap_apply, ← sum_add_distrib, D, Pi.sub_apply]
      exact sum_congr rfl fun q _ ↦ by module
    simp only [T, T', Pi.add_apply, energyMap_apply, this]
    abel
  have hd1 : ∀ m, d (m + 1) = T (d m) + fieldMap D (s m) := by
    intro m
    have : T' (s m) = T (s m) - fieldMap D (s m) := by rw [hTD]; abel
    simp only [d, s, pow_succ', mul_apply_eq_comp, map_sub] at this ⊢
    rw [this]
    abel
  -- the ratio of the states for `W'` is the one needed
  have hsAt : ∀ m q, m + q = p → AtRatio a ℓ Z (c (2 * p)) q ((-1) ^ m) (s m) := by
    intro m
    induction m with
    | zero => rintro q rfl; simpa [s] using hAt
    | succ m ih =>
      intro q hq
      rw [hs1, pow_succ, mul_neg_one]
      exact (ih (q + 1) (by omega)).energyMap ha W'
  -- the ratio of the differences is above it: first while the states come down to the nucleus
  have hdAb : ∀ m q, m + q = p →
      AboveRatio a ℓ Z (c (2 * p)) (q + i) (D (2 * i) * (-1) ^ m) (d (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro q hq
      rw [hd1]
      have : T (d 0) = 0 := by simp [d]
      rw [this, zero_add]
      exact (hsAt 0 q hq).fieldMap hi0 hD hD'
    | succ m ih =>
      intro q hq
      rw [hd1]
      refine AboveRatio.add ?_ ((hsAt (m + 1) q hq).fieldMap hi0 hD hD')
      have := ih (q + 1) (by omega)
      rw [show q + 1 + i = q + i + 1 by ring] at this
      rw [pow_succ, mul_neg_one, mul_neg]
      exact this.energyMap ha W
  -- then until the differences are there
  have hdAb' : ∀ j q, j + q = i →
      AboveRatio a ℓ Z (c (2 * p)) q (D (2 * i) * (-1) ^ (p + j)) (d (p + j + 1)) := by
    intro j
    induction j with
    | zero => rintro q hq; simpa [← hq] using hdAb p 0 (by omega)
    | succ j ih =>
      intro q hq
      rw [show p + (j + 1) = p + j + 1 by ring, hd1]
      refine AboveRatio.add_of_lt ?_ fun n hn ↦
        fieldMap_eq_zero fun x _ _ ↦ .inl (hD x (by omega))
      rw [pow_succ, mul_neg_one, mul_neg]
      exact (ih (q + 1) (by omega)).energyMap ha W
  -- there Kato's condition fails for the difference
  obtain ⟨X, Y, hX, hY, hst⟩ := hdAb' i 0 (by omega)
  have h₁ : condition a ℓ Z W 0 (d (p + i + 1)) = 0 := by
    have h₂ : cuspForm a ℓ Z ((T ^ (p + i + 1)) c) = 0 := mem_admissible.1 hc _
    have h₃ : cuspForm a ℓ Z ((T' ^ (p + i + 1)) c) = 0 := mem_admissible.1 hc' _
    change cuspForm a ℓ Z (_ - _) = 0
    rw [map_sub, h₂, h₃, sub_zero]
  have h₂ := (hst.condition_eq_zero_iff ha).1 h₁
  rw [smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h₂
  refine (smul_eq_zero.1 h₂).elim (fun h ↦ ?_) hp
  have h₃ : D (2 * i) * (-1) ^ (p + i) * Z * (cuspRatio ℓ 0 * X - Y) = 0 := by
    rw [← h]
    field_simp
    ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp)) hZ) (sub_neg.2 hY).ne h₃

end QuantumEnsembles.Hydrogen
