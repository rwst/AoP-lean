/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QuantumEnsembles.DiagonalSpace

/-!
# Fermi statistics: the operators of the modes

The counterpart of the mode model of `FreeField.Basic` for particles that obey the exclusion
principle. Let `ι` be the set of the modes of one particle. A mode holds no particle or one, so a
state of the field is given by its amplitudes `ψ(S)` for the finite sets `S` of occupied modes, and
Fock space is `ℓ²(Finset ι)`. The vacuum is the basis state of the empty set.

The operator `aⱼ` removes a particle from the mode `j`, and `a†ⱼ` adds one:

`(aⱼ ψ)(S) = ε(j, S) ψ(S ∪ {j})` if `j ∉ S`, and `0` otherwise;
`(a†ⱼ ψ)(S) = ε(j, S) ψ(S \ {j})` if `j ∈ S`, and `0` otherwise.

The sign `ε(j, S) = (-1)^k`, where `k` is the number of the modes of `S` before `j`, needs a linear
order of the modes. With it the operators of different modes anticommute. Both operators are bounded
by `1`, so they are defined on all of Fock space. This is the main difference to Bose statistics.

## Main definitions

* `sign j S`, `toggle j S`: the sign `ε(j, S)`, and the set `S` with the occupation of `j` changed;
* `lower j`, `raise j`: the bounded operators `aⱼ` and `a†ⱼ` on `ℓ²(Finset ι)`;
* `vacuum ι`: the state without particles.

## Main results

* `inner_lower`, `adjoint_raise`: `a†ⱼ` is the adjoint of `aⱼ`;
* `lower_mul_raise_self`, `lower_mul_raise_of_ne`, `lower_mul_lower`, `raise_mul_raise`: **the
  anticommutation relations** `{aᵢ, a†ⱼ} = δᵢⱼ`, `{aᵢ, aⱼ} = 0`, `{a†ᵢ, a†ⱼ} = 0`;
* `raise_basis`, `lower_basis`: the operators on the basis states;
* `lower_vacuum`: `aⱼ Ω = 0`.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal lp ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField.Fermi

universe u

variable {ι : Type u} [LinearOrder ι]

/-! ### The sign and the change of one occupation number -/

/-- The sign `ε(j, S) = (-1)^k`, where `k` is the number of the modes of `S` before `j`. -/
def sign (j : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter (· < j)).card

lemma sign_mul_self (j : ι) (S : Finset ι) : sign j S * sign j S = 1 := by
  rw [sign, ← pow_add, ← two_mul, pow_mul]
  simp

@[simp] lemma enorm_sign (j : ι) (S : Finset ι) : ‖sign j S‖ₑ = 1 := by
  simp [sign]

@[simp] lemma conj_sign (j : ι) (S : Finset ι) : conj (sign j S) = sign j S := by
  simp [sign]

/-- The set `S` with the occupation of the mode `j` changed. -/
def toggle (j : ι) (S : Finset ι) : Finset ι := S ∆ {j}

lemma mem_toggle {j k : ι} {S : Finset ι} :
    k ∈ toggle j S ↔ (k ∈ S ∧ k ≠ j) ∨ (k = j ∧ k ∉ S) := by
  simp [toggle, Finset.mem_symmDiff]

@[simp] lemma mem_toggle_self {j : ι} {S : Finset ι} : j ∈ toggle j S ↔ j ∉ S := by
  simp [mem_toggle]

lemma mem_toggle_of_ne {j k : ι} (h : k ≠ j) {S : Finset ι} : k ∈ toggle j S ↔ k ∈ S := by
  simp [mem_toggle, h]

@[simp] lemma toggle_toggle (j : ι) (S : Finset ι) : toggle j (toggle j S) = S :=
  symmDiff_symmDiff_cancel_right _ _

lemma toggle_comm (i j : ι) (S : Finset ι) : toggle i (toggle j S) = toggle j (toggle i S) :=
  symmDiff_right_comm _ _ _

lemma toggle_of_notMem {j : ι} {S : Finset ι} (h : j ∉ S) : toggle j S = insert j S := by
  ext k
  rw [mem_toggle, Finset.mem_insert]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    exacts [Or.inr h1, Or.inl h1]
  · rintro (rfl | h1)
    exacts [Or.inr ⟨rfl, h⟩, Or.inl ⟨h1, fun h2 => h (h2 ▸ h1)⟩]

lemma toggle_of_mem {j : ι} {S : Finset ι} (h : j ∈ S) : toggle j S = S.erase j := by
  ext k
  rw [mem_toggle, Finset.mem_erase]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨rfl, h1⟩)
    exacts [⟨h2, h1⟩, absurd h h1]
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩

lemma toggle_eq_iff {j : ι} {S T : Finset ι} : toggle j T = S ↔ T = toggle j S :=
  ⟨fun h => by rw [← h, toggle_toggle], fun h => by rw [h, toggle_toggle]⟩

/-- The change of the occupation of `j`, as a permutation of the sets of occupied modes. -/
def toggleEquiv (j : ι) : Equiv.Perm (Finset ι) :=
  Function.Involutive.toPerm (toggle j) (toggle_toggle j)

@[simp] lemma toggleEquiv_apply (j : ι) (S : Finset ι) : toggleEquiv j S = toggle j S := rfl

/-- A change of the occupation of `j` changes the sign `ε(i, S)` exactly if `j` is before `i`. -/
lemma sign_toggle (i j : ι) (S : Finset ι) :
    sign i (toggle j S) = if j < i then -sign i S else sign i S := by
  split_ifs with hji
  · by_cases hj : j ∈ S
    · have h1 : j ∈ S.filter (· < i) := Finset.mem_filter.2 ⟨hj, hji⟩
      have h2 : (S.filter (· < i)).card = ((S.erase j).filter (· < i)).card + 1 := by
        rw [Finset.filter_erase, Finset.card_erase_of_mem h1]
        exact (Nat.sub_add_cancel (Finset.card_pos.2 ⟨j, h1⟩)).symm
      rw [toggle_of_mem hj, sign, sign, h2, pow_succ]
      ring
    · have h1 : j ∉ S.filter (· < i) := fun h => hj (Finset.mem_filter.1 h).1
      rw [toggle_of_notMem hj, sign, sign, Finset.filter_insert, ite_eq_left hji,
        Finset.card_insert_of_notMem h1, pow_succ]
      ring
  · have h1 : (toggle j S).filter (· < i) = S.filter (· < i) := by
      ext k
      simp only [Finset.mem_filter, mem_toggle]
      constructor
      · rintro ⟨⟨h2, -⟩ | ⟨rfl, -⟩, h3⟩
        exacts [⟨h2, h3⟩, absurd h3 hji]
      · rintro ⟨h2, h3⟩
        exact ⟨Or.inl ⟨h2, fun h4 => hji (h4 ▸ h3)⟩, h3⟩
    rw [sign, sign, h1]

@[simp] lemma sign_toggle_self (j : ι) (S : Finset ι) : sign j (toggle j S) = sign j S := by
  rw [sign_toggle, ite_eq_right (lt_irrefl j)]

/-! ### The operators on amplitudes -/

/-- `(aⱼ ψ)(S) = ε(j, S) ψ(S ∪ {j})` if `j ∉ S`, on arbitrary amplitudes. -/
def lowerFun (j : ι) : Module.End ℂ (Finset ι → ℂ) where
  toFun ψ S := if j ∈ S then 0 else sign j S * ψ (toggle j S)
  map_add' ψ φ := funext fun S => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- `(a†ⱼ ψ)(S) = ε(j, S) ψ(S \ {j})` if `j ∈ S`, on arbitrary amplitudes. -/
def raiseFun (j : ι) : Module.End ℂ (Finset ι → ℂ) where
  toFun ψ S := if j ∈ S then sign j S * ψ (toggle j S) else 0
  map_add' ψ φ := funext fun S => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma lowerFun_apply (j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    lowerFun j ψ S = if j ∈ S then 0 else sign j S * ψ (toggle j S) := rfl

lemma raiseFun_apply (j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    raiseFun j ψ S = if j ∈ S then sign j S * ψ (toggle j S) else 0 := rfl

lemma lowerFun_raiseFun_self (j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    lowerFun j (raiseFun j ψ) S + raiseFun j (lowerFun j ψ) S = ψ S := by
  simp only [lowerFun_apply, raiseFun_apply, mem_toggle_self, sign_toggle_self, toggle_toggle]
  by_cases h : j ∈ S <;> simp [h, ← mul_assoc, sign_mul_self]

lemma lowerFun_raiseFun_of_ne {i j : ι} (hij : i ≠ j) (ψ : Finset ι → ℂ) (S : Finset ι) :
    lowerFun i (raiseFun j ψ) S + raiseFun j (lowerFun i ψ) S = 0 := by
  simp only [lowerFun_apply, raiseFun_apply, mem_toggle_of_ne hij, mem_toggle_of_ne hij.symm,
    sign_toggle, toggle_comm i j S]
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : ¬j < i := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring
  · have h' : ¬i < j := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring

lemma lowerFun_lowerFun (i j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    lowerFun i (lowerFun j ψ) S + lowerFun j (lowerFun i ψ) S = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [lowerFun_apply, mem_toggle_self]
    by_cases h : i ∈ S <;> simp [h]
  simp only [lowerFun_apply, mem_toggle_of_ne hij, mem_toggle_of_ne hij.symm, sign_toggle,
    toggle_comm i j S]
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : ¬j < i := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring
  · have h' : ¬i < j := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring

lemma raiseFun_raiseFun (i j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    raiseFun i (raiseFun j ψ) S + raiseFun j (raiseFun i ψ) S = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [raiseFun_apply, mem_toggle_self]
    by_cases h : i ∈ S <;> simp [h]
  simp only [raiseFun_apply, mem_toggle_of_ne hij, mem_toggle_of_ne hij.symm, sign_toggle,
    toggle_comm i j S]
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : ¬j < i := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring
  · have h' : ¬i < j := not_lt_of_gt h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, h, h']
    ring

lemma enorm_lowerFun_le (j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    ‖lowerFun j ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ := by
  rw [lowerFun_apply]
  split_ifs <;> simp

lemma enorm_raiseFun_le (j : ι) (ψ : Finset ι → ℂ) (S : Finset ι) :
    ‖raiseFun j ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ := by
  rw [raiseFun_apply]
  split_ifs <;> simp

/-! ### The bounded operators -/

lemma tsum_enorm_sq_le {j : ι} {φ ψ : Finset ι → ℂ} (h : ∀ S, ‖φ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ) :
    ∑' S, ‖φ S‖ₑ ^ 2 ≤ ∑' S, ‖ψ S‖ₑ ^ 2 := by
  rw [← (toggleEquiv j).tsum_eq fun S => ‖ψ S‖ₑ ^ 2]
  exact tsum_le_tsum fun S => pow_le_pow_left (h S) 2

/-- A map of amplitudes that is bounded by a change of the occupation of the mode `j`, as a linear
map of Fock space. -/
def ofFunₗ (j : ι) (T : Module.End ℂ (Finset ι → ℂ))
    (hT : ∀ ψ S, ‖T ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ) : ℓ²(Finset ι, ℂ) →ₗ[ℂ] ℓ²(Finset ι, ℂ) where
  toFun ψ := ⟨T ψ, memℓp_two_iff.2 (ne_top_of_le_ne_top
    (memℓp_two_iff.1 (lp.memℓp ψ)) (tsum_enorm_sq_le (hT ψ)))⟩
  map_add' ψ φ := lp.ext (by
    change T (⇑(ψ + φ)) = T ψ + T φ
    rw [FunLike.coe_add, map_add])
  map_smul' c ψ := lp.ext (by
    change T (⇑(c • ψ)) = c • T ψ
    rw [FunLike.coe_smul, map_smul])

lemma norm_ofFunₗ_le (j : ι) (T : Module.End ℂ (Finset ι → ℂ))
    (hT : ∀ ψ S, ‖T ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ) (ψ : ℓ²(Finset ι, ℂ)) :
    ‖ofFunₗ j T hT ψ‖ ≤ 1 * ‖ψ‖ := by
  have h1 := tsum_enorm_sq_le (hT ψ)
  rw [← enorm_sq_eq_tsum ψ] at h1
  rw [one_mul, ← eNorm_le_iff_norm_le, ← ENNReal.pow_le_pow_left_iff two_ne_zero]
  exact (enorm_sq_eq_tsum _).trans_le h1

/-- A map of amplitudes that is bounded by a change of the occupation of the mode `j`, as an
operator on Fock space with norm at most `1`. -/
def ofFun (j : ι) (T : Module.End ℂ (Finset ι → ℂ))
    (hT : ∀ ψ S, ‖T ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ) : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  (ofFunₗ j T hT).mkContinuous 1 (norm_ofFunₗ_le j T hT)

lemma norm_ofFun_le (j : ι) (T : Module.End ℂ (Finset ι → ℂ))
    (hT : ∀ ψ S, ‖T ψ S‖ₑ ≤ ‖ψ (toggle j S)‖ₑ) : ‖ofFun j T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **The operator `aⱼ`**: it removes a particle from the mode `j`. -/
def lower (j : ι) : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  ofFun j (lowerFun j) (enorm_lowerFun_le j)

/-- **The operator `a†ⱼ`**: it adds a particle to the mode `j`. -/
def raise (j : ι) : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  ofFun j (raiseFun j) (enorm_raiseFun_le j)

lemma lower_coe (j : ι) (ψ : ℓ²(Finset ι, ℂ)) : ⇑(lower j ψ) = lowerFun j ψ := rfl

lemma raise_coe (j : ι) (ψ : ℓ²(Finset ι, ℂ)) : ⇑(raise j ψ) = raiseFun j ψ := rfl

lemma lower_apply_toggle (j : ι) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    lower j ψ S = if j ∈ S then 0 else sign j S * ψ (toggle j S) := rfl

lemma raise_apply_toggle (j : ι) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    raise j ψ S = if j ∈ S then sign j S * ψ (toggle j S) else 0 := rfl

/-- `(aⱼ ψ)(S) = ε(j, S) ψ(S ∪ {j})` if `j ∉ S`, and `0` otherwise. -/
theorem lower_apply (j : ι) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    lower j ψ S = if j ∈ S then 0 else sign j S * ψ (insert j S) := by
  rw [lower_apply_toggle]
  split_ifs with h
  · rfl
  · rw [toggle_of_notMem h]

/-- `(a†ⱼ ψ)(S) = ε(j, S) ψ(S \ {j})` if `j ∈ S`, and `0` otherwise. -/
theorem raise_apply (j : ι) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    raise j ψ S = if j ∈ S then sign j S * ψ (S.erase j) else 0 := by
  rw [raise_apply_toggle]
  split_ifs with h
  · rw [toggle_of_mem h]
  · rfl

/-- The operators `aⱼ` and `a†ⱼ` are bounded by `1`. -/
theorem norm_lower_le (j : ι) : ‖lower j‖ ≤ 1 := norm_ofFun_le _ _ _

theorem norm_raise_le (j : ι) : ‖raise j‖ ≤ 1 := norm_ofFun_le _ _ _

/-- **`a†ⱼ` is the adjoint of `aⱼ`.** -/
theorem inner_lower (j : ι) (ψ φ : ℓ²(Finset ι, ℂ)) :
    ⟪lower j ψ, φ⟫_ℂ = ⟪ψ, raise j φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← (toggleEquiv j).tsum_eq fun S => ⟪ψ S, raise j φ S⟫_ℂ]
  refine tsum_congr fun S => ?_
  simp only [toggleEquiv_apply, RCLike.inner_apply', lower_coe, raise_coe, lowerFun_apply,
    raiseFun_apply, mem_toggle_self, sign_toggle_self, toggle_toggle]
  by_cases h : j ∈ S <;> simp [h]
  ring

theorem inner_raise (j : ι) (ψ φ : ℓ²(Finset ι, ℂ)) :
    ⟪raise j ψ, φ⟫_ℂ = ⟪ψ, lower j φ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_lower, inner_conj_symm]

theorem adjoint_raise (j : ι) : ContinuousLinearMap.adjoint (raise j) = lower j :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_lower j)).symm

theorem adjoint_lower (j : ι) : ContinuousLinearMap.adjoint (lower j) = raise j :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_raise j)).symm

/-! ### The anticommutation relations -/

/-- **`aⱼ a†ⱼ + a†ⱼ aⱼ = 1`.** -/
theorem lower_mul_raise_self (j : ι) : lower j * raise j + raise j * lower j = 1 :=
  ContinuousLinearMap.ext fun ψ => lp.ext (funext fun S => lowerFun_raiseFun_self j ψ S)

/-- **`aᵢ a†ⱼ + a†ⱼ aᵢ = 0`** for different modes. -/
theorem lower_mul_raise_of_ne {i j : ι} (hij : i ≠ j) : lower i * raise j + raise j * lower i = 0 :=
  ContinuousLinearMap.ext fun ψ => lp.ext (funext fun S => lowerFun_raiseFun_of_ne hij ψ S)

/-- **`aᵢ aⱼ + aⱼ aᵢ = 0`.** -/
theorem lower_mul_lower (i j : ι) : lower i * lower j + lower j * lower i = 0 :=
  ContinuousLinearMap.ext fun ψ => lp.ext (funext fun S => lowerFun_lowerFun i j ψ S)

/-- **`a†ᵢ a†ⱼ + a†ⱼ a†ᵢ = 0`.** -/
theorem raise_mul_raise (i j : ι) : raise i * raise j + raise j * raise i = 0 :=
  ContinuousLinearMap.ext fun ψ => lp.ext (funext fun S => raiseFun_raiseFun i j ψ S)

/-! ### The basis states and the vacuum -/

lemma basis_apply (R T : Finset ι) :
    diagonalBasis (Finset ι) R T = if T = R then 1 else 0 := by
  rw [diagonalBasis_apply, lp.single_apply, Pi.single_apply]

/-- `a†ⱼ |S⟩ = ε(j, S) |S ∪ {j}⟩` if `j ∉ S`, and `0` otherwise. -/
theorem raise_basis (j : ι) (S : Finset ι) : raise j (diagonalBasis (Finset ι) S) =
    if j ∈ S then 0 else sign j S • diagonalBasis (Finset ι) (insert j S) := by
  refine lp.ext (funext fun T => ?_)
  have h1 : raise j (diagonalBasis (Finset ι) S) T =
      if j ∈ S then 0 else sign j S * (if T = toggle j S then 1 else 0) := by
    rw [raise_apply_toggle, basis_apply]
    by_cases hT : T = toggle j S
    · subst hT
      simp
    · have h2 : toggle j T ≠ S := fun h => hT (toggle_eq_iff.1 h)
      simp [h2, hT]
  rw [h1]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, ite_eq_left hj]
    rfl
  · rw [ite_eq_right hj, ite_eq_right hj, FunLike.coe_smul, Pi.smul_apply, basis_apply,
      toggle_of_notMem hj, smul_eq_mul]

/-- `aⱼ |S⟩ = ε(j, S) |S \ {j}⟩` if `j ∈ S`, and `0` otherwise. -/
theorem lower_basis (j : ι) (S : Finset ι) : lower j (diagonalBasis (Finset ι) S) =
    if j ∈ S then sign j S • diagonalBasis (Finset ι) (S.erase j) else 0 := by
  refine lp.ext (funext fun T => ?_)
  have h1 : lower j (diagonalBasis (Finset ι) S) T =
      if j ∈ S then sign j S * (if T = toggle j S then 1 else 0) else 0 := by
    rw [lower_apply_toggle, basis_apply]
    by_cases hT : T = toggle j S
    · subst hT
      simp
    · have h2 : toggle j T ≠ S := fun h => hT (toggle_eq_iff.1 h)
      simp [h2, hT]
  rw [h1]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, ite_eq_left hj, FunLike.coe_smul, Pi.smul_apply, basis_apply,
      toggle_of_mem hj, smul_eq_mul]
  · rw [ite_eq_right hj, ite_eq_right hj]
    rfl

variable (ι) in
/-- **The vacuum**: the state without particles. -/
def vacuum : ℓ²(Finset ι, ℂ) := diagonalBasis (Finset ι) ∅

omit [LinearOrder ι] in
@[simp] lemma norm_vacuum : ‖vacuum ι‖ = 1 := (diagonalBasis (Finset ι)).orthonormal.1 ∅

/-- **`aⱼ Ω = 0`.** -/
theorem lower_vacuum (j : ι) : lower j (vacuum ι) = 0 := by
  rw [vacuum, lower_basis, ite_eq_right (Finset.notMem_empty j)]

/-- `(a†ⱼ ψ)(∅) = 0`: the vacuum is orthogonal to every state with a particle added. -/
lemma raise_apply_empty (j : ι) (ψ : ℓ²(Finset ι, ℂ)) : raise j ψ ∅ = 0 := by
  rw [raise_apply, ite_eq_right (Finset.notMem_empty j)]

end QuantumEnsembles.FreeField.Fermi
