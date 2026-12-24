/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.Hydrogen.TowerFlat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The hydrogen atom: the conditions at the nucleus for functions of `r`

`SchwartzEnsembles.Hydrogen.Tower` and `TowerFlat` are about sequences of coefficients. This file
connects them with functions, as in Eq. (2.4) and in Step 3 of the proof of Theorem 2.9 of the
document "The hydrogen atom as an ensemble space" (`QFT/hydrogen.tex`).

A partial wave of angular momentum `ℓ` is `f(r) = r^ℓ q(r)` with `r > 0`. On it the Hamiltonian,
divided by `E_h`, is

`-(a²/2) (f'' + 2 f'/r - ℓ(ℓ+1) f/r²) - (Z a/r) f + W f`.

Suppose that all powers of it act on `f`, and that every result is again `r^ℓ` times a function that
is smooth on `[0, ∞)`, up to and including the nucleus (`HasAllPowers`). Then the Taylor
coefficients of `q` satisfy all conditions at the nucleus. In the document Steps 1 and 2 of the
proof of Theorem 2.9 show that every partial wave of every state with finite means of all powers of
`H` is of this kind. These two steps, and the decomposition of a function on `ℝ³` into partial
waves, are not in Lean.

## Main definitions

* `radialHamiltonian a ℓ Z W`: the Hamiltonian on the functions of `r`;
* `taylorCoeff q n`: the Taylor coefficient of `q` at `r = 0`, from the side `r ≥ 0`;
* `HasAllPowers a ℓ Z W q`: all powers of the Hamiltonian act on `r^ℓ q`, without leaving the
  functions `r^ℓ p` with `p` smooth on `[0, ∞)`.

## Main results

* `radialHamiltonian_pow_smul`: the Hamiltonian on `r^ℓ q`;
* `taylorCoeff_radialHamiltonian`, `cuspForm_taylorCoeff`: **Eq. (2.4)**. If the Hamiltonian takes
  `r^ℓ q` to `r^ℓ p`, then Kato's condition holds for `q`, and `T` takes the coefficients of `q` to
  those of `p`;
* `HasAllPowers.mem_admissible`: **Theorem 2.9**, Step 3;
* `HasAllPowers.taylorCoeff_eq_zero_of_smooth`, `HasAllPowers.of_mul_groundState`,
  `HasAllPowers.taylorCoeff_eq_zero_of_charge_ne`, `HasAllPowers.taylorCoeff_eq_zero_of_field_ne`:
  Corollary 2.10 and Theorems 2.13, 2.17 (a) and 2.17 (b), for functions of `r`;
* `hasAllPowers_groundState`: the ground state is an example.
-/

open Finset Set
open scoped ContDiff

@[expose] public noncomputable section

namespace QuantumEnsembles.Hydrogen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Taylor coefficients at the nucleus -/

/-- The Taylor coefficient `q⁽ⁿ⁾(0) / n!`, with the derivatives from the side `r ≥ 0`. -/
def taylorCoeff (q : ℝ → E) (n : ℕ) : E :=
  (n.factorial : ℝ)⁻¹ • iteratedDerivWithin n q (Ici 0) 0

lemma taylorCoeff_zero (q : ℝ → E) : taylorCoeff q 0 = q 0 := by simp [taylorCoeff]

lemma taylorCoeff_congr {p q : ℝ → E} (h : EqOn p q (Ici 0)) : taylorCoeff p = taylorCoeff q := by
  ext n
  rw [taylorCoeff, taylorCoeff, iteratedDerivWithin_congr h self_mem_Ici]

lemma taylorCoeff_derivWithin (q : ℝ → E) (n : ℕ) :
    taylorCoeff (derivWithin q (Ici 0)) n = (n + 1 : ℝ) • taylorCoeff q (n + 1) := by
  rw [taylorCoeff, taylorCoeff, iteratedDerivWithin_succ', smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

lemma contDiffOn_derivWithin {q : ℝ → E} (hq : ContDiffOn ℝ ∞ q (Ici 0)) :
    ContDiffOn ℝ ∞ (derivWithin q (Ici 0)) (Ici 0) :=
  hq.derivWithin (uniqueDiffOn_Ici 0) (by simp)

lemma taylorCoeff_add {p q : ℝ → E} (hp : ContDiffOn ℝ ∞ p (Ici 0))
    (hq : ContDiffOn ℝ ∞ q (Ici 0)) (n : ℕ) :
    taylorCoeff (fun r ↦ p r + q r) n = taylorCoeff p n + taylorCoeff q n := by
  have h : ∀ {f : ℝ → E}, ContDiffOn ℝ ∞ f (Ici 0) → ContDiffWithinAt ℝ n f (Ici 0) 0 :=
    fun hf ↦ (hf 0 self_mem_Ici).of_le (by exact_mod_cast le_top)
  rw [taylorCoeff, iteratedDerivWithin_fun_add self_mem_Ici (uniqueDiffOn_Ici 0) (h hp) (h hq),
    smul_add]
  rfl

lemma taylorCoeff_const_smul (x : ℝ) (q : ℝ → E) (n : ℕ) :
    taylorCoeff (fun r ↦ x • q r) n = x • taylorCoeff q n := by
  rw [taylorCoeff, iteratedDerivWithin_fun_const_smul_field, smul_comm]
  rfl

/-- The Taylor series of a product is the product of the Taylor series. -/
lemma taylorCoeff_smul {g : ℝ → ℝ} {q : ℝ → E} (hg : ContDiffOn ℝ ∞ g (Ici 0))
    (hq : ContDiffOn ℝ ∞ q (Ici 0)) (n : ℕ) :
    taylorCoeff (fun r ↦ g r • q r) n = fieldMap (taylorCoeff g) (taylorCoeff q) n := by
  induction n generalizing g q with
  | zero => simp [fieldMap_apply, taylorCoeff_zero]
  | succ n ih =>
    have h₁ : EqOn (derivWithin (fun r ↦ g r • q r) (Ici 0))
        (fun r ↦ g r • derivWithin q (Ici 0) r + derivWithin g (Ici 0) r • q r) (Ici 0) :=
      fun r hr ↦ derivWithin_fun_smul (hg.differentiableOn (by simp) r hr)
        (hq.differentiableOn (by simp) r hr)
    have h₂ := taylorCoeff_derivWithin (fun r ↦ g r • q r) n
    have c₁ : ContDiffOn ℝ ∞ (fun r ↦ g r • derivWithin q (Ici 0) r) (Ici 0) :=
      hg.smul (contDiffOn_derivWithin hq)
    have c₂ : ContDiffOn ℝ ∞ (fun r ↦ derivWithin g (Ici 0) r • q r) (Ici 0) :=
      (contDiffOn_derivWithin hg).smul hq
    rw [taylorCoeff_congr h₁, taylorCoeff_add c₁ c₂, ih hg (contDiffOn_derivWithin hq),
      ih (contDiffOn_derivWithin hg) hq] at h₂
    have h₃ : (n + 1 : ℝ) ≠ 0 := by positivity
    refine smul_right_injective E h₃ (h₂.symm.trans ?_)
    simp only [fieldMap_apply, taylorCoeff_derivWithin]
    have h₄ : (n + 1 : ℝ) • ∑ p ∈ antidiagonal (n + 1), taylorCoeff g p.1 • taylorCoeff q p.2
        = ∑ p ∈ antidiagonal (n + 1), (p.2 : ℝ) • taylorCoeff g p.1 • taylorCoeff q p.2
          + ∑ p ∈ antidiagonal (n + 1), (p.1 : ℝ) • taylorCoeff g p.1 • taylorCoeff q p.2 := by
      rw [← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← add_smul]
      congr 1
      have := HasAntidiagonal.mem_antidiagonal.1 hp
      exact_mod_cast (by omega : n + 1 = p.2 + p.1)
    rw [h₄, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ
      (f := fun p ↦ (p.1 : ℝ) • taylorCoeff g p.1 • taylorCoeff q p.2)]
    simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1 <;> exact sum_congr rfl fun p _ ↦ by module

lemma taylorCoeff_id (n : ℕ) : taylorCoeff (fun r : ℝ ↦ r) n = if n = 1 then 1 else 0 := by
  have h₁ : EqOn (derivWithin (fun r : ℝ ↦ r) (Ici 0)) (fun _ ↦ 1) (Ici 0) :=
    fun r hr ↦ derivWithin_id' r _ (uniqueDiffOn_Ici 0 r hr)
  rcases n with _ | n
  · simp [taylorCoeff_zero]
  · have h₂ := taylorCoeff_derivWithin (fun r : ℝ ↦ r) n
    have h₃ : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [taylorCoeff_congr h₁, taylorCoeff, iteratedDerivWithin_const] at h₂
    rcases n with _ | n
    · simpa using h₂.symm
    · simpa [h₃, show (n + 1 + 1 : ℝ) ≠ 0 by positivity] using h₂.symm

/-- Multiplication by `r` moves the coefficients up by one position. -/
lemma taylorCoeff_id_smul {q : ℝ → E} (hq : ContDiffOn ℝ ∞ q (Ici 0)) (n : ℕ) :
    taylorCoeff (fun r ↦ r • q r) (n + 1) = taylorCoeff q n := by
  rw [taylorCoeff_smul (g := fun r ↦ r) contDiffOn_id hq, fieldMap_apply, sum_eq_single (1, n)]
  · simp [taylorCoeff_id]
  · intro p hp hne
    have := HasAntidiagonal.mem_antidiagonal.1 hp
    have : p.1 ≠ 1 := fun h ↦ hne (Prod.ext h (by simp; omega))
    simp [taylorCoeff_id, this]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by ring)) h

/-! ### The Hamiltonian on a partial wave -/

/-- The Hamiltonian, divided by `E_h`, on a partial wave `f(r)` of angular momentum `ℓ`, for a
nucleus of charge `Z` and a radial field `W E_h`. -/
def radialHamiltonian (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℝ → ℝ) (f : ℝ → E) (r : ℝ) : E :=
  -(a ^ 2 / 2) • (deriv (deriv f) r + (2 / r) • deriv f r - (ℓ * (ℓ + 1) / r ^ 2 : ℝ) • f r)
    - (Z * a / r) • f r + W r • f r

variable {a : ℝ} {ℓ : ℕ} {Z : ℝ} {W : ℝ → ℝ} {p q : ℝ → E}

/-- The Hamiltonian on `r^ℓ q`, for `r > 0`. -/
lemma radialHamiltonian_pow_smul (hq : ContDiffOn ℝ ∞ q (Ici 0)) {r : ℝ} (hr : 0 < r) :
    radialHamiltonian a ℓ Z W (fun s ↦ s ^ ℓ • q s) r = r ^ ℓ •
      (-(a ^ 2 / 2) • derivWithin (derivWithin q (Ici 0)) (Ici 0) r
        - r⁻¹ • ((a ^ 2 * (ℓ + 1)) • derivWithin q (Ici 0) r + (Z * a) • q r) + W r • q r) := by
  set q₁ := derivWithin q (Ici 0)
  set q₂ := derivWithin q₁ (Ici 0)
  have hd : ∀ {f : ℝ → E}, ContDiffOn ℝ ∞ f (Ici 0) → ∀ s, 0 < s →
      HasDerivAt f (derivWithin f (Ici 0) s) s := fun hf s hs ↦
    (hf.differentiableOn (by simp) s hs.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs)
  have h₁ : ∀ s, 0 < s → HasDerivAt (fun s ↦ s ^ ℓ • q s)
      (s ^ ℓ • q₁ s + (ℓ * s ^ (ℓ - 1)) • q s) s := fun s hs ↦
    (hasDerivAt_pow ℓ s).fun_smul (hd hq s hs)
  have h₂ : HasDerivAt (fun s ↦ s ^ ℓ • q₁ s + (ℓ * s ^ (ℓ - 1)) • q s)
      ((r ^ ℓ • q₂ r + (ℓ * r ^ (ℓ - 1)) • q₁ r)
        + ((ℓ * r ^ (ℓ - 1)) • q₁ r + (ℓ * ((ℓ - 1 : ℕ) * r ^ (ℓ - 1 - 1))) • q r)) r :=
    ((hasDerivAt_pow ℓ r).fun_smul (hd (contDiffOn_derivWithin hq) r hr)).fun_add
      (((hasDerivAt_pow (ℓ - 1) r).const_mul (ℓ : ℝ)).fun_smul (hd hq r hr))
  have h₃ : deriv (fun s ↦ s ^ ℓ • q s) =ᶠ[nhds r]
      fun s ↦ s ^ ℓ • q₁ s + (ℓ * s ^ (ℓ - 1)) • q s := by
    filter_upwards [lt_mem_nhds hr] with s hs using (h₁ s hs).deriv
  rw [radialHamiltonian, h₃.deriv_eq, h₂.deriv, (h₁ r hr).deriv]
  have h₄ : (ℓ * r ^ (ℓ - 1) : ℝ) = ℓ * r ^ ℓ / r := by
    rcases ℓ with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have h₅ : (ℓ * ((ℓ - 1 : ℕ) * r ^ (ℓ - 1 - 1)) : ℝ) = ℓ * (ℓ - 1) * r ^ ℓ / r ^ 2 := by
    rcases ℓ with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring
  rw [h₄, h₅]
  match_scalars <;> field_simp <;> ring

section Coefficients

variable (hW : ContDiffOn ℝ ∞ W (Ici 0)) (hq : ContDiffOn ℝ ∞ q (Ici 0))
  (hp : ContDiffOn ℝ ∞ p (Ici 0))
  (h : ∀ r > 0, radialHamiltonian a ℓ Z W (fun s ↦ s ^ ℓ • q s) r = r ^ ℓ • p r)
include hW hq hp h

/-- The equation `H (r^ℓ q) = E_h r^ℓ p`, multiplied by `r^(1-ℓ)`. It holds at `r = 0` too. -/
lemma radial_eqOn : EqOn (fun r ↦ (a ^ 2 * (ℓ + 1)) • derivWithin q (Ici 0) r + (Z * a) • q r)
    (fun r ↦ r • (-(a ^ 2 / 2) • derivWithin (derivWithin q (Ici 0)) (Ici 0) r
      + (W r • q r + (-1 : ℝ) • p r))) (Ici 0) := by
  have hq₁ := contDiffOn_derivWithin hq
  have hq₂ := contDiffOn_derivWithin hq₁
  have h₁ : EqOn (fun r ↦ (a ^ 2 * (ℓ + 1)) • derivWithin q (Ici 0) r + (Z * a) • q r)
      (fun r ↦ r • (-(a ^ 2 / 2) • derivWithin (derivWithin q (Ici 0)) (Ici 0) r
        + (W r • q r + (-1 : ℝ) • p r))) (Ioi 0) := by
    intro r hr
    have hr : 0 < r := hr
    have h₂ := smul_right_injective E (pow_ne_zero ℓ hr.ne')
      ((radialHamiltonian_pow_smul (a := a) (Z := Z) (W := W) hq hr).symm.trans (h r hr))
    beta_reduce
    rw [← h₂]
    match_scalars <;> field_simp <;> ring
  refine h₁.of_subset_closure ?_ ?_ Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).ge
  · exact ((hq₁.const_smul _).add (hq.const_smul _)).continuousOn
  · exact (contDiffOn_id.smul ((hq₂.const_smul _).add
      ((hW.smul hq).add (hp.const_smul _)))).continuousOn

/-- **Eq. (2.4)**, the first term: if the Hamiltonian takes `r^ℓ q` to `r^ℓ p` with functions `q`
and `p` that are smooth on `[0, ∞)`, then `q` satisfies Kato's condition. -/
theorem cuspForm_taylorCoeff (ha : a ≠ 0) : cuspForm a ℓ Z (taylorCoeff q) = 0 := by
  have h₁ := radial_eqOn hW hq hp h (self_mem_Ici (a := (0 : ℝ)))
  have h₂ := taylorCoeff_derivWithin q 0
  simp only [taylorCoeff_zero, Nat.cast_zero, zero_add, one_smul] at h₂
  simp only [zero_smul] at h₁
  rw [cuspForm_apply, taylorCoeff_zero, ← h₂]
  refine smul_right_injective E ha ?_
  beta_reduce
  rw [smul_zero, ← h₁]
  module

/-- **Eq. (2.4)**, the other terms: the coefficients of `p` are `T` of those of `q`. -/
theorem taylorCoeff_radialHamiltonian :
    taylorCoeff p = energyMap a ℓ Z (taylorCoeff W) (taylorCoeff q) := by
  have hq₁ := contDiffOn_derivWithin hq
  have hq₂ := contDiffOn_derivWithin hq₁
  have c₁ : ContDiffOn ℝ ∞ (fun r ↦ (a ^ 2 * (ℓ + 1)) • derivWithin q (Ici 0) r) (Ici 0) :=
    hq₁.const_smul _
  have c₂ : ContDiffOn ℝ ∞ (fun r ↦ (Z * a) • q r) (Ici 0) := hq.const_smul _
  have c₃ : ContDiffOn ℝ ∞
      (fun r ↦ -(a ^ 2 / 2) • derivWithin (derivWithin q (Ici 0)) (Ici 0) r) (Ici 0) :=
    hq₂.const_smul _
  have c₄ : ContDiffOn ℝ ∞ (fun r ↦ W r • q r) (Ici 0) := hW.smul hq
  have c₅ : ContDiffOn ℝ ∞ (fun r ↦ (-1 : ℝ) • p r) (Ici 0) := hp.const_smul _
  ext n
  have h₁ := congrFun (taylorCoeff_congr (radial_eqOn hW hq hp h)) (n + 1)
  rw [taylorCoeff_id_smul (c₃.add (c₄.add c₅)), taylorCoeff_add c₁ c₂,
    taylorCoeff_add c₃ (c₄.add c₅), taylorCoeff_add c₄ c₅, taylorCoeff_smul hW hq] at h₁
  simp only [taylorCoeff_const_smul, taylorCoeff_derivWithin] at h₁
  rw [energyMap_apply]
  linear_combination (norm := (push_cast; module)) h₁

end Coefficients

/-! ### All powers of the Hamiltonian -/

/-- All powers of the Hamiltonian act on the partial wave `r^ℓ q`, and each result is `r^ℓ` times a
function that is smooth on `[0, ∞)`. -/
def HasAllPowers (a : ℝ) (ℓ : ℕ) (Z : ℝ) (W : ℝ → ℝ) (q : ℝ → E) : Prop :=
  ∃ Q : ℕ → ℝ → E, Q 0 = q ∧ (∀ j, ContDiffOn ℝ ∞ (Q j) (Ici 0)) ∧
    ∀ j, ∀ r > 0, radialHamiltonian a ℓ Z W (fun s ↦ s ^ ℓ • Q j s) r = r ^ ℓ • Q (j + 1) r

namespace HasAllPowers

/-- **Theorem 2.9**, Step 3: the Taylor coefficients satisfy all conditions at the nucleus. -/
theorem mem_admissible (ha : a ≠ 0) (hW : ContDiffOn ℝ ∞ W (Ici 0))
    (h : HasAllPowers a ℓ Z W q) :
    taylorCoeff q ∈ admissible a ℓ Z (taylorCoeff W) := by
  obtain ⟨Q, rfl, hQ, h⟩ := h
  refine Hydrogen.mem_admissible.2 fun k ↦ ?_
  have : ∀ k j, condition a ℓ Z (taylorCoeff W) k (taylorCoeff (Q j)) = 0 := by
    intro k
    induction k with
    | zero => exact fun j ↦ cuspForm_taylorCoeff hW (hQ j) (hQ (j + 1)) (h j) ha
    | succ k ih =>
      intro j
      rw [condition_succ, ← taylorCoeff_radialHamiltonian hW (hQ j) (hQ (j + 1)) (h j)]
      exact ih (j + 1)
  exact this k 0

/-- **Corollary 2.10** for functions of `r`: if only the even powers of `r` occur in `q`, as in a
partial wave of a function that is smooth on `ℝ³`, then all Taylor coefficients of `q` are zero. -/
theorem taylorCoeff_eq_zero_of_smooth (ha : a ≠ 0) (hZ : Z ≠ 0) (hW : ContDiffOn ℝ ∞ W (Ici 0))
    (h : HasAllPowers a ℓ Z W q) (hodd : ∀ j, taylorCoeff q (2 * j + 1) = 0) (n : ℕ) :
    taylorCoeff q n = 0 :=
  congrFun (eq_zero_of_smooth ha hZ (h.mem_admissible ha hW) hodd) n

/-- **Theorem 2.17 (a)** for functions of `r`. -/
theorem taylorCoeff_eq_zero_of_charge_ne (ha : a ≠ 0) {Z' : ℝ} (hZ : Z ≠ Z') {W' : ℝ → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Ici 0)) (hW' : ContDiffOn ℝ ∞ W' (Ici 0))
    (h : HasAllPowers a ℓ Z W q) (h' : HasAllPowers a ℓ Z' W' q) (n : ℕ) : taylorCoeff q n = 0 :=
  congrFun (eq_zero_of_charge_ne ha hZ (h.mem_admissible ha hW) (h'.mem_admissible ha hW')) n

/-- **Theorem 2.17 (b)** for functions of `r`, and for any two fields. That only the even powers of
`r` occur in the fields is the condition that they are smooth functions on `ℝ³`. -/
theorem taylorCoeff_eq_zero_of_field_ne (ha : a ≠ 0) (hZ : Z ≠ 0) {W' : ℝ → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Ici 0)) (hW' : ContDiffOn ℝ ∞ W' (Ici 0))
    (hodd : ∀ j, taylorCoeff W (2 * j + 1) = 0) (hodd' : ∀ j, taylorCoeff W' (2 * j + 1) = 0)
    (hne : ∃ n ≠ 0, taylorCoeff W n ≠ taylorCoeff W' n)
    (h : HasAllPowers a ℓ Z W q) (h' : HasAllPowers a ℓ Z W' q) (n : ℕ) : taylorCoeff q n = 0 :=
  congrFun (eq_zero_of_field_ne ha hZ (fun j ↦ by rw [hodd, hodd']) hne
    (h.mem_admissible ha hW) (h'.mem_admissible ha hW')) n

end HasAllPowers

lemma derivWithin_exp_mul (x : ℝ) : EqOn (derivWithin (fun r ↦ Real.exp (x * r)) (Ici 0))
    (fun r ↦ x • Real.exp (x * r)) (Ici 0) := fun r hr ↦ by
  have : HasDerivAt (fun r ↦ Real.exp (x * r)) (x • Real.exp (x * r)) r := by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul x).exp
  exact this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

lemma taylorCoeff_exp (x : ℝ) (n : ℕ) :
    taylorCoeff (fun r ↦ Real.exp (x * r)) n = x ^ n / n.factorial := by
  induction n with
  | zero => simp [taylorCoeff_zero]
  | succ n ih =>
    have h₂ := taylorCoeff_derivWithin (fun r ↦ Real.exp (x * r)) n
    rw [taylorCoeff_congr (derivWithin_exp_mul x), taylorCoeff_const_smul, ih] at h₂
    have h₃ : (n + 1 : ℝ) ≠ 0 := by positivity
    have h₄ : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [smul_eq_mul] at h₂
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp at h₂ ⊢
    linarith

/-- All powers of the Hamiltonian act on the ground state. -/
theorem hasAllPowers_groundState (ha : a ≠ 0) (Z : ℝ) :
    HasAllPowers a 0 Z (fun _ ↦ 0) fun r ↦ Real.exp (-(Z / a) * r) := by
  have hc : ContDiffOn ℝ ∞ (fun r ↦ Real.exp (-(Z / a) * r)) (Ici 0) := by fun_prop
  refine ⟨fun j r ↦ (-(Z ^ 2 / 2)) ^ j • Real.exp (-(Z / a) * r), by simp,
    fun j ↦ hc.const_smul _, fun j r hr ↦ ?_⟩
  have h₁ : ∀ x : ℝ, EqOn (derivWithin (fun r ↦ x • Real.exp (-(Z / a) * r)) (Ici 0))
      (fun r ↦ (x * -(Z / a)) • Real.exp (-(Z / a) * r)) (Ici 0) := fun x s hs ↦ by
    rw [derivWithin_fun_const_smul_field, derivWithin_exp_mul _ hs, smul_smul]
  rw [radialHamiltonian_pow_smul (hc.const_smul _) hr, derivWithin_congr (h₁ _) (h₁ _ hr.le),
    h₁ _ hr.le, h₁ _ hr.le]
  simp only [smul_eq_mul]
  field_simp
  push_cast
  ring

/-- **Theorem 2.13** for functions of `r`. Let `r^ℓ b(r)` be a partial wave of a function `g` that
is smooth on `ℝ³`, so that only the even powers of `r` occur in `b`. If all powers of the
Hamiltonian act on the partial wave `r^ℓ b(r) e^(-Z r/a)` of `g ψ₀`, then all Taylor coefficients of
`b` are zero, except the constant `b(0) = g(0)` in the partial wave `ℓ = 0`. -/
theorem HasAllPowers.of_mul_groundState (ha : a ≠ 0) (hZ : Z ≠ 0) {b : ℝ → E}
    (hb : ContDiffOn ℝ ∞ b (Ici 0)) (hodd : ∀ j, taylorCoeff b (2 * j + 1) = 0)
    (h : HasAllPowers a ℓ Z (fun _ ↦ 0) fun r ↦ Real.exp (-(Z / a) * r) • b r) {n : ℕ}
    (hn : ℓ + n ≠ 0) : taylorCoeff b n = 0 := by
  have h₁ := h.mem_admissible ha contDiffOn_const
  have h₂ : taylorCoeff (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
    ext n
    simp [taylorCoeff]
  have h₃ : taylorCoeff (fun r ↦ Real.exp (-(Z / a) * r) • b r)
      = mulGroundState a Z (taylorCoeff b) := by
    ext n
    rw [taylorCoeff_smul (by fun_prop) hb, fieldMap_apply, mulGroundState,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact sum_congr rfl fun p _ ↦ by rw [taylorCoeff_exp]; rfl
  rw [h₂, h₃] at h₁
  exact (mul_groundState_mem_admissible_iff ha hZ hodd).1 h₁ n hn

end QuantumEnsembles.Hydrogen
