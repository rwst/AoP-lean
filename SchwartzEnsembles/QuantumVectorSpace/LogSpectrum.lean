/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Diagonal
public import ForMathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.PSeries
public import SchwartzEnsembles.QuantumVectorSpace.CountCondition

/-!
# Finite entropy without the count condition

Example 12 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`). Let
`N` be the only defining observable, with the non-degenerate values `log 2, log 3, log 4, …`, and
let `V` consist of the states on which all powers of `N` are finite. The number of independent
states with `N ≤ E` grows like `e^E`. So all ensembles over `V` have finite entropy, by Corollary
11. But the count condition fails, for every element of the algebra of `N`: the number of states
would have to grow at most like a power of `E`.

The Hilbert space is `ℓ²(ℕ)`, and `N` multiplies the coefficient with index `i` by `log (i + 2)`.

## Main results

* `isStateSpace_log`: `V` is a quantum vector space;
* `entropy_ne_top_log`: every ensemble over `V` has finite entropy;
* `not_countCondition_log`: `V` does not satisfy the count condition.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles

/-- The values `log 2, log 3, log 4, …` of the observable. -/
def logSpectrum (i : ℕ) : ℝ := Real.log (i + 2)

lemma logSpectrum_nonneg (i : ℕ) : 0 ≤ logSpectrum i :=
  Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])

/-- The operator `N` on `ℓ²(ℕ)`, with the values `logSpectrum`. -/
abbrev logOp : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) := lp.diagonal logSpectrum

/-- The standard basis of `ℓ²(ℕ)`. -/
def stdBasis : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := .ofRepr (.refl ℂ _)

lemma stdBasis_apply (i : ℕ) : stdBasis i = lp.single 2 i (1 : ℂ) := by
  have h := stdBasis.repr_self i
  exact h

lemma isEigenbasis_logOp : logOp.IsEigenbasis stdBasis logSpectrum := fun i => by
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨_, lp.single_mem_diagonalDomain logSpectrum i 1⟩, (stdBasis_apply i).symm, ?_⟩
  rw [lp.diagonal_single, stdBasis_apply, ← lp.single_smul, smul_eq_mul]

/-- **Example 12, the space.** The states on which all powers of `N` are finite form a quantum
vector space. -/
theorem isStateSpace_log :
    IsStateSpace (powerInclusion logOp) fun _ : Unit => powerShift logOp := by
  have := UniformSpace.secondCountable_of_separable ℓ²(ℕ, ℂ)
  exact isStateSpace_powerSpace (lp.isSelfAdjoint_diagonal _).isClosed
    (lp.isFormalAdjoint_diagonal _) (denseRange_powerInclusion isEigenbasis_logOp)

/-- The number of the values `log (i + 2) ≤ E` is at most `e^E`. -/
lemma log_ncard_logSpectrum_le {E : ℝ} (hE : 1 ≤ E) : {i | logSpectrum i ≤ E}.Finite ∧
    Real.log ({i | logSpectrum i ≤ E}.ncard) ≤ 1 * E ^ 1 := by
  have hsub : {i | logSpectrum i ≤ E} ⊆ (Finset.range ⌊Real.exp E⌋₊ : Set ℕ) := fun i hi => by
    have h1 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h2 : (i : ℝ) + 2 ≤ Real.exp E := (Real.log_le_iff_le_exp (by linarith)).1 hi
    have h3 : i + 1 ≤ ⌊Real.exp E⌋₊ := Nat.le_floor (by push_cast; linarith)
    simpa using h3
  have hfin := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  rw [one_mul, pow_one]
  have hle : ({i | logSpectrum i ≤ E}.ncard : ℝ) ≤ Real.exp E := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at h1
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.exp_pos _).le)
  rcases Nat.eq_zero_or_pos {i | logSpectrum i ≤ E}.ncard with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast h0)).2 hle

lemma inner_powerShift_logOp (x y : powerSpace logOp) :
    ⟪powerInclusion logOp (powerShift logOp x), powerInclusion logOp y⟫_ℂ =
      ⟪powerInclusion logOp x, powerInclusion logOp (powerShift logOp y)⟫_ℂ :=
  isStateSpace_log.inner_obs () x y

/-- The closure of `N` on `V` has the standard basis as eigenbasis. -/
lemma isEigenbasis_closureOp_logOp :
    (closureOp (powerInclusion logOp) (powerInclusion logOp ∘ₗ powerShift logOp)).IsEigenbasis
      stdBasis logSpectrum := fun i => by
  obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector isEigenbasis_logOp i
  have h1 := mem_graph_closureOp isStateSpace_log (Algebra.subset_adjoin ⟨(), rfl⟩) x
  have h2 := hxk 1
  rw [pow_one, pow_one] at h2
  rwa [hx, h2] at h1

/-- **Example 12: every ensemble over `V` has finite entropy.** -/
theorem entropy_ne_top_log {ρ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hρ : IsEnsemble (powerInclusion logOp) (fun _ : Unit => powerShift logOp) ρ) :
    vonNeumannEntropy ρ ≠ ⊤ :=
  forall_entropy_ne_top_of_log_ncard_le isStateSpace_log (Algebra.subset_adjoin ⟨(), rfl⟩)
    inner_powerShift_logOp logSpectrum_nonneg isEigenbasis_closureOp_logOp
    (fun _ hE => log_ncard_logSpectrum_le hE) hρ

/-- `∑ᵢ (1 + log (i + 2))^{-q} = ∞` for every `q`. -/
lemma not_summable_logSpectrum (q : ℕ) :
    ¬ Summable fun i => ((1 + logSpectrum i) ^ q)⁻¹ := fun hs => by
  -- `1 + log (i + 2) = log (e (i + 2))`, and `(log y)^q ≤ y` for large `y`
  have h1 : Tendsto (fun i : ℕ => Real.exp 1 * ((i : ℝ) + 2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.exp_pos 1)
  have h2 := h1.eventually ((Real.isLittleO_pow_log_id_atTop (n := q)).bound one_pos)
  have h3 : Summable fun i : ℕ => ((i : ℝ) + 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (Real.exp 1)) ?_
    filter_upwards [h2] with i hi
    have hi0 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have h4 := logSpectrum_nonneg i
    have h5 : Real.log (Real.exp 1 * ((i : ℝ) + 2)) = 1 + logSpectrum i := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hi0.ne', Real.log_exp, logSpectrum]
    rw [h5, one_mul, id, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
      (by positivity)] at hi
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hi0,
      div_mul_eq_mul_div, one_le_div₀ (by positivity)]
    exact hi
  have h4 : Summable fun i : ℕ => ((i : ℝ))⁻¹ := by
    rw [← summable_nat_add_iff 2]
    simpa using h3
  exact Real.not_summable_natCast_inv h4

/-- **Example 12: the count condition fails.** -/
theorem not_countCondition_log :
    ¬ CountCondition (powerInclusion logOp) fun _ : Unit => powerShift logOp := fun hc => by
  choose x hx hxk using exists_powerInclusion_eq_eigenvector isEigenbasis_logOp
  obtain ⟨q, hq⟩ := exists_summable_of_countCondition isStateSpace_log logSpectrum_nonneg hx hxk hc
  exact not_summable_logSpectrum q hq

end QuantumEnsembles
