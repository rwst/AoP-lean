/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2OccupationRecursion

/-!
# Occupation numbers and symmetric functions of `N` indices

A function `ψ` of the occupation numbers `n : ι →₀ ℕ` with `∑ⱼ nⱼ = N` is the same as a symmetric
function of `N` indices `J : Fin N → ι`. The index `J` has the occupation numbers
`nⱼ = #{i | J i = j}`, and with the factor `√(∏ⱼ nⱼ! / N!)` the map preserves the sums of the
squares. This is the relation between the occupation numbers of bosons and their symmetric wave
functions.

## Main definitions

* `Occupation.occOf J`: the occupation numbers of `J : Fin N → ι`;
* `Occupation.tupleAmp ψ J = √(∏ⱼ nⱼ! / N!) ψ(n)`, `n = occOf J`: the amplitude for `J`.

## Main results

* `Occupation.occOf_eq_iff`: `J` and `J'` have the same occupation numbers if and only if they
  differ by a permutation;
* `Occupation.sqrt_mul_tupleAmp`: `√(N + 1) tupleAmp ψ (j, J) = tupleAmp (aⱼ ψ) J`;
* `Occupation.tsum_tupleAmp`: the sums of the squares, with weights;
* `Occupation.exists_tupleAmp_eq`: every symmetric function of `J` comes from some `ψ`.
-/

open Finsupp
open scoped ENNReal

@[expose] public noncomputable section

namespace Occupation

variable {ι : Type*} {N : ℕ}

/-! ### The occupation numbers of a tuple of indices -/

/-- The occupation numbers `nⱼ = #{i | J i = j}` of `J : Fin N → ι`. -/
def occOf (J : Fin N → ι) : ι →₀ ℕ := ∑ i, single (J i) 1

lemma degree_occOf (J : Fin N → ι) : (occOf J).degree = N := by
  simp [occOf]

lemma occOf_cons (j : ι) (J : Fin N → ι) :
    occOf (Fin.cons j J : Fin (N + 1) → ι) = occOf J + single j 1 := by
  rw [occOf, Fin.sum_univ_succ, add_comm]
  simp [occOf]

lemma occOf_comp_perm (J : Fin N → ι) (σ : Equiv.Perm (Fin N)) : occOf (J ∘ σ) = occOf J :=
  Equiv.sum_comp σ fun i => single (J i) 1

/-- A sum over the occupation numbers is a sum over the entries of `J`. -/
lemma weight_occOf (w : ι → ℝ) (J : Fin N → ι) : weight w (occOf J) = ∑ i, w (J i) := by
  simp [occOf, map_sum, weight_single_one]

/-- `J` and `J'` have the same occupation numbers if and only if they differ by a permutation. -/
theorem occOf_eq_iff {J J' : Fin N → ι} :
    occOf J = occOf J' ↔ ∃ σ : Equiv.Perm (Fin N), J = J' ∘ σ := by
  classical
  constructor
  · intro h
    have h1 : ∀ (J : Fin N → ι) (j : ι), occOf J j = Fintype.card {i // J i = j} := fun J j => by
      rw [occOf, Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => by rw [single_apply]; exact if_congr eq_comm rfl rfl
    have h2 : ∀ j, Nonempty ({i // J i = j} ≃ {i // J' i = j}) := fun j =>
      Fintype.card_eq.1 (by rw [← h1, ← h1, h])
    let e := fun j => (h2 j).some
    refine ⟨((Equiv.sigmaFiberEquiv J).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv J'), funext fun i => ?_⟩
    exact (e (J i) ⟨i, rfl⟩).2.symm
  · rintro ⟨σ, rfl⟩
    exact occOf_comp_perm J' σ

/-- Every family of occupation numbers with sum `N` is that of some `J`. -/
lemma exists_occOf_eq {n : ι →₀ ℕ} (hn : n.degree = N) : ∃ J : Fin N → ι, occOf J = n := by
  induction N generalizing n with
  | zero => exact ⟨Fin.elim0, by rw [(degree_eq_zero_iff n).1 hn]; simp [occOf]⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra h
      push Not at h
      rw [show n = 0 from Finsupp.ext h, map_zero] at hn
      omega
    have h1 := sub_single_add hj
    obtain ⟨J, hJ⟩ := ih (n := n - single j 1) (by
      have h2 := congrArg degree h1
      rw [map_add, degree_single, hn] at h2
      omega)
    exact ⟨Fin.cons j J, by rw [occOf_cons, hJ, h1]⟩

/-! ### The amplitudes -/

/-- `∏ⱼ nⱼ!`. -/
def occFact (n : ι →₀ ℕ) : ℝ := n.prod fun _ k => (k.factorial : ℝ)

lemma occFact_pos (n : ι →₀ ℕ) : 0 < occFact n :=
  Finset.prod_pos fun _ _ => by positivity

lemma occFact_add_single (n : ι →₀ ℕ) (j : ι) :
    occFact (n + single j 1) = ((n j : ℝ) + 1) * occFact n := by
  classical
  have h1 : ∀ i ≠ j, (n + single j 1 : ι →₀ ℕ) i = n i := fun i hi => by
    simp [Finsupp.single_eq_of_ne hi]
  have hj : j ∈ insert j n.support := Finset.mem_insert_self _ _
  have h2 : (n + single j 1).support ⊆ insert j n.support := fun i hi => by
    by_cases hij : i = j
    · exact hij ▸ hj
    · rw [mem_support_iff, h1 i hij] at hi
      exact Finset.mem_insert_of_mem (mem_support_iff.2 hi)
  rw [occFact, occFact, Finsupp.prod_of_support_subset _ h2 _ (by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_insert j n.support) _ (by simp),
    ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase (insert j n.support) _ hj, ← mul_assoc]
  congr 1
  · rw [Finsupp.add_apply, single_eq_same, Nat.factorial_succ]
    push_cast
    ring
  · exact Finset.prod_congr rfl fun i hi => by rw [h1 i (Finset.ne_of_mem_erase hi)]

/-- **The amplitude of `ψ` for the indices `J`**: `√(∏ⱼ nⱼ! / N!) ψ(n)`, where `n` are the
occupation numbers of `J`. -/
def tupleAmp (ψ : (ι →₀ ℕ) → ℂ) (J : Fin N → ι) : ℂ :=
  (√(occFact (occOf J) / (N.factorial : ℝ)) : ℝ) * ψ (occOf J)

/-- The amplitude is a symmetric function of the indices. -/
lemma tupleAmp_comp_perm (ψ : (ι →₀ ℕ) → ℂ) (J : Fin N → ι) (σ : Equiv.Perm (Fin N)) :
    tupleAmp ψ (J ∘ σ) = tupleAmp ψ J := by
  rw [tupleAmp, tupleAmp, occOf_comp_perm]

lemma tupleAmp_zero (ψ : (ι →₀ ℕ) → ℂ) (J : Fin 0 → ι) : tupleAmp ψ J = ψ 0 := by
  simp [tupleAmp, occOf, occFact]

/-- **The first index is removed by the annihilation operator**:
`√(N + 1) tupleAmp ψ (j, J) = tupleAmp (aⱼ ψ) J`. -/
theorem sqrt_mul_tupleAmp (ψ : (ι →₀ ℕ) → ℂ) (j : ι) (J : Fin N → ι) :
    ((√((N : ℝ) + 1) : ℝ) : ℂ) * tupleAmp ψ (Fin.cons j J : Fin (N + 1) → ι) =
      tupleAmp (lower j ψ) J := by
  rw [tupleAmp, tupleAmp, lower, occOf_cons, occFact_add_single, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (div_nonneg (occFact_pos _).le (by positivity))]
  congr 3
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **The sums of the squares**: for every weight `F ≥ 0`,
`∑_J F(n(J)) |tupleAmp ψ J|² = ∑ₙ F(n) |ψ(n)|²`, where the second sum is over the `n` with
`∑ⱼ nⱼ = N`. -/
theorem tsum_tupleAmp (F : (ι →₀ ℕ) → ℝ≥0∞) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' J : Fin N → ι, F (occOf J) * ‖tupleAmp ψ J‖ₑ ^ 2 =
      ∑' n : ι →₀ ℕ, (if n.degree = N then F n else 0) * ‖ψ n‖ₑ ^ 2 := by
  classical
  induction N generalizing F ψ with
  | zero =>
    rw [tsum_eq_single (0 : ι →₀ ℕ) fun n hn => by
      rw [ite_eq_right (mt (degree_eq_zero_iff n).1 hn), zero_mul], tsum_eq_single Fin.elim0
        fun J hJ => absurd (Subsingleton.elim _ _) hJ, tupleAmp_zero]
    simp [occOf]
  | succ N ih =>
    have h0 : ((N : ℝ≥0∞) + 1) ≠ 0 := by simp
    have h0' : ((N : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
    refine (ENNReal.mul_right_inj h0 h0').1 ?_
    have h1 : ∀ (j : ι) (J : Fin N → ι),
        ((N : ℝ≥0∞) + 1) * ‖tupleAmp ψ (Fin.cons j J : Fin (N + 1) → ι)‖ₑ ^ 2 =
          ‖tupleAmp (lower j ψ) J‖ₑ ^ 2 := fun j J => by
      rw [← sqrt_mul_tupleAmp, eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have h2 : ((N : ℝ≥0∞) + 1) * ∑' J : Fin (N + 1) → ι, F (occOf J) * ‖tupleAmp ψ J‖ₑ ^ 2 =
        ∑' (j : ι) (J : Fin N → ι), F (occOf J + single j 1) *
          ‖tupleAmp (lower j ψ) J‖ₑ ^ 2 := by
      rw [← (Fin.consEquiv fun _ => ι).tsum_eq, _root_.tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun J => ?_
      change _ * (F (occOf (Fin.cons j J : Fin (N + 1) → ι)) *
        ‖tupleAmp ψ (Fin.cons j J : Fin (N + 1) → ι)‖ₑ ^ 2) = _
      rw [mul_left_comm, h1, occOf_cons]
    have h3 := tsum_weight_mul (w := fun _ : ι => (1 : ℝ)) (fun _ => zero_le_one)
      (fun n => if n.degree = N + 1 then F n else 0) ψ
    have h4 : ∀ n : ι →₀ ℕ, weight (fun _ : ι => (1 : ℝ)) n = n.degree := fun n => by
      rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
      simp
    rw [h2]
    refine Eq.trans (tsum_congr fun j => ?_) (h3.symm.trans ?_)
    · rw [ENNReal.ofReal_one, one_mul, ih (fun n => F (n + single j 1))]
      refine tsum_congr fun n => ?_
      rw [map_add, degree_single]
      simp only [Nat.add_right_cancel_iff]
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [h4, ENNReal.ofReal_natCast]
      split_ifs with h
      · rw [h]
        push_cast
        ring
      · simp

/-- **Every symmetric function of the indices comes from a function of the occupation numbers.** -/
theorem exists_tupleAmp_eq {φ : (Fin N → ι) → ℂ}
    (hφ : ∀ (J : Fin N → ι) (σ : Equiv.Perm (Fin N)), φ (J ∘ σ) = φ J) :
    ∃ ψ : (ι →₀ ℕ) → ℂ, (∀ n : ι →₀ ℕ, n.degree ≠ N → ψ n = 0) ∧ ∀ J, tupleAmp ψ J = φ J := by
  classical
  choose J hJ using fun n : {n : ι →₀ ℕ // n.degree = N} => exists_occOf_eq n.2
  refine ⟨fun n => if h : n.degree = N then
    ((√(occFact n / (N.factorial : ℝ)) : ℝ) : ℂ)⁻¹ * φ (J ⟨n, h⟩) else 0,
    fun n hn => dite_eq_right hn, fun K => ?_⟩
  have h1 : 0 < √(occFact (occOf K) / (N.factorial : ℝ)) :=
    Real.sqrt_pos.2 (div_pos (occFact_pos _) (by positivity))
  obtain ⟨σ, hσ⟩ := occOf_eq_iff.1 (hJ ⟨occOf K, degree_occOf K⟩)
  rw [tupleAmp, dite_eq_left (degree_occOf K), hσ, hφ, mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.2 h1.ne')]

end Occupation
