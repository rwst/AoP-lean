/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Entropy
public import SchwartzEnsembles.QuantumVectorSpace.PowerLaw

/-!
# The free scalar field: no power law

Theorem 16 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for infinitely many modes with arbitrary values `h j ≥ c > 0`. The
number of independent states with `D ≤ E` grows faster than every power of `E`, because each further
mode contributes a factor proportional to `E`. So the space `V` of the field does not satisfy the
count condition, and no larger space does.

## Main results

* `prod_div_le_fockCount`, `not_exists_fockCount_le`: **Theorem 16 (1)**, with Eq. (17);
* `not_countCondition_fock`, `not_countCondition_of_inclusion`: **Theorem 16 (2)**;
* `not_isNuclearSpace_fock`: **Theorem 16 (3)**.
-/

open QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

/-- **Theorem 16 (1), the lower bound** `n_D(E) ≥ ∏ⱼ E / (m hⱼ)` for any `m` modes. -/
theorem prod_div_le_fockCount (s : Finset ι) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : {n : ι →₀ ℕ | fockValue h n ≤ E}.Finite) :
    ∏ j ∈ s, E / (s.card * h j) ≤ fockCount h E :=
  prod_div_le_ncard_setOf_weight_le (pos h) s hE0 hE

/-- **Theorem 16 (1)**: the number of independent states with `D ≤ E` is not bounded by any power of
`E`, if there are infinitely many modes. -/
theorem not_exists_fockCount_le [Infinite ι] : ¬ ∃ (C : ℝ) (p : ℕ), ∀ E : ℝ, 1 ≤ E →
    {n : ι →₀ ℕ | fockValue h n ≤ E}.Finite ∧ (fockCount h E : ℝ) ≤ C * E ^ p := by
  rintro ⟨C, p, hC⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (p + 1)
  set K := ∏ j ∈ s, ((s.card : ℝ) * h j)
  have hK : 0 < K := Finset.prod_pos fun j _ =>
    mul_pos (by rw [hs]; positivity) (pos h j)
  -- `Eᵖ⁺¹ / K ≤ C Eᵖ` for every `E ≥ 1`
  have h1 : ∀ E : ℝ, 1 ≤ E → E ≤ C * K := fun E hE => by
    have hE0 : 0 < E := one_pos.trans_le hE
    obtain ⟨hfin, h2⟩ := hC E hE
    have h3 := (prod_div_le_fockCount s hE0.le hfin).trans h2
    rw [Finset.prod_div_distrib, Finset.prod_const, div_le_iff₀ hK] at h3
    refine le_of_mul_le_mul_left ?_ (pow_pos hE0 p)
    calc E ^ p * E = E ^ (p + 1) := (pow_succ E p).symm
      _ ≤ C * E ^ p * K := by rw [← hs]; exact h3
      _ = E ^ p * (C * K) := by ring
  have h2 := h1 (|C * K| + 1) (by linarith [abs_nonneg (C * K)])
  linarith [le_abs_self (C * K)]

variable [Infinite ι]

/-- `tr (1 + D)⁻ᵖ` is infinite for every `p`. -/
theorem not_exists_summable_one_add_fockValue :
    ¬ ∃ p : ℕ, Summable fun n : ι →₀ ℕ => ((1 + fockValue h n) ^ p)⁻¹ := by
  rw [exists_summable_inv_pow_iff fun n => by linarith [fockValue_nonneg (h := h) n]]
  rintro ⟨C, p, hC⟩
  refine not_exists_fockCount_le (h := h) ⟨|C| * 2 ^ p, p, fun E hE => ?_⟩
  obtain ⟨h1, h2⟩ := hC (1 + E) (by linarith)
  simp only [add_le_add_iff_left] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  calc C * (1 + E) ^ p ≤ |C| * (2 * E) ^ p := by
        gcongr
        · exact le_abs_self C
        · linarith
    _ = |C| * 2 ^ p * E ^ p := by rw [mul_pow, mul_assoc]

variable [Countable ι]

/-- **Theorem 16 (2): no larger space satisfies the count condition.** Let `V'` be a quantum vector
space in Fock space, with its inner product, that contains `V`; the inclusion is `i`. Then `V'` does
not satisfy the count condition. -/
theorem not_countCondition_of_inclusion {V' ι' : Type*} [AddCommGroup V'] [Module ℂ V']
    {j' : V' →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ)} {X' : ι' → Module.End ℂ V'} (h' : IsStateSpace j' X')
    (i : FockSpace h →ₗ[ℂ] V') (hi : ∀ ψ, j' (i ψ) = incl h ψ) : ¬ CountCondition j' X' :=
  fun hc => not_exists_summable_one_add_fockValue
    ((isFullGenerator_diagonal fockValue_nonneg).exists_summable_of_countCondition
      isStateSpace_diagonal isEigenbasis_closureOp_one_add h' i hi hc)

/-- **Theorem 16 (2): `V` does not satisfy the count condition.** -/
theorem not_countCondition_fock : ¬ CountCondition (incl h) (fieldObs h ħ) :=
  not_countCondition_of_inclusion isStateSpace_fock LinearMap.id fun _ => rfl

/-- **Theorem 16 (3): `V` is not a nuclear space.** -/
theorem not_isNuclearSpace_fock :
    ¬ @IsNuclearSpace ℂ (FockSpace h) _ _ _ (topology (core (incl h)) (fieldObs h ħ)) := by
  rw [topology_field_eq, fockTopology, isNuclearSpace_diagonal_iff fockValue_nonneg]
  exact not_exists_summable_one_add_fockValue

end QuantumEnsembles.FreeField
