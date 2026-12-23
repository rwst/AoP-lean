/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.SpecificLimits.FinsuppGeometric
public import Mathlib.Analysis.PSeries
public import ForMathlib.RingTheory.Polynomial.Hermite.Normalized
public import SchwartzEnsembles.FreeField.Oscillator
public import SchwartzEnsembles.FreeField.WhiteNoise
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalDual

/-!
# The free scalar field: joint eigenstates of the fields

Theorem 21 (1)–(3) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Part (4), on the white noise space, is in
`SchwartzEnsembles.FreeField.FieldEigenstatesWhiteNoise`.

The fields `Φⱼ` of the modes commute. A *joint eigenstate* with the values `y j` is a continuous
linear functional `e ≠ 0` on the space of states with `e(Φⱼ ψ) = yⱼ e(ψ)` for all `j` and `ψ`. Let
`uⱼ = √(2/ħ) yⱼ`, and `χₙ` the normalized Hermite polynomials.

1. An eigenstate is determined by its values up to a factor: `e(|n⟩) = e(Ω) ∏ⱼ χ_{nⱼ}(uⱼ)`.
2. On `V` there is no joint eigenstate of all `Φⱼ`, for no choice of values, real or complex.
3. For finitely many of the `Φⱼ` and all real values there is one.

The same holds for the conjugate fields `Πⱼ`, with the additional factor `(-i)^{∑ⱼ nⱼ}` in (1),
because the unitary operator `i^N` turns `Φⱼ` into `Πⱼ`.

**The proofs.** Everything is stated for the space of an arbitrary diagonal observable with values
`a n` on the occupation numbers, so (1) and (3) hold for `V` and for the white noise space `V_G`. A
functional is continuous if and only if `∑ₙ (1 + aₙ)^{-2k} |e(|n⟩)|²` is finite for some `k`. For
(2) the sum over the `n` with at most two particles in each of `M` modes is at least `(3/2)ᴹ`, and
`1 + D` is bounded by a power of `M` on these `n`. The note uses `h ∼ M^{1/3}` for the lowest modes.
Here any `M` modes will do for which `h` is bounded by a power of `M`.

## Main definitions

* `IsJointEigenstate τ X y e`: `e` is a joint eigenstate of the operators `X j`;
* `hermiteProd u n = ∏ⱼ χ_{nⱼ}(uⱼ)`;
* `numberPhase a z`: the operator `z^N` on the space of an observable, for `|z| = 1`.

## Main results

* `apply_occ_of_isJointEigenstate`, `apply_basisState_of_isJointEigenstateG`: **Theorem 21 (1)** on
  `V` and `V_G`;
* `not_exists_isJointEigenstate_fock`, `not_exists_isJointEigenstate_modeValue`: **Theorem 21 (2)**;
* `exists_isJointEigenstate_finset`: **Theorem 21 (3)**;
* `isJointEigenstate_momentum_iff`, `isJointEigenstate_momentumG_iff`: from `Φⱼ` to `Πⱼ`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

/-- **A joint eigenstate** of the operators `X j` with the values `y j`: a linear functional
`e ≠ 0`, continuous for the topology `τ`, with `e (X j v) = y j e(v)`. -/
structure IsJointEigenstate {V J : Type*} [AddCommGroup V] [Module ℂ V] (τ : TopologicalSpace V)
    (X : J → Module.End ℂ V) (y : J → ℂ) (e : V →ₗ[ℂ] ℂ) : Prop where
  ne_zero : e ≠ 0
  continuous : Continuous e
  apply_eq : ∀ j v, e (X j v) = y j * e v

namespace FreeField

open Occupation diagonalSpace
open Polynomial hiding mem_support_iff

universe u

variable {ι : Type u}

/-! ### Products of Hermite polynomials -/

/-- The product `∏ⱼ χ_{nⱼ}(uⱼ)` of normalized Hermite polynomials. -/
def hermiteProd (u : ι → ℂ) (n : ι →₀ ℕ) : ℂ := n.prod fun j k => normHermite k (u j)

variable {u : ι → ℂ}

@[simp] lemma hermiteProd_zero : hermiteProd u 0 = 1 := prod_zero_index

lemma hermiteProd_add_single {n : ι →₀ ℕ} {j : ι} (hj : n j = 0) (k : ℕ) :
    hermiteProd u (n + single j k) = hermiteProd u n * normHermite k (u j) := by
  classical
  have hdisj : Disjoint n.support (single j k).support :=
    Finset.disjoint_left.2 fun i hi hi' => by
      rw [Finset.mem_singleton.1 (support_single_subset hi')] at hi
      exact mem_support_iff.1 hi hj
  rw [hermiteProd, prod_add_index_of_disjoint hdisj, prod_single_index (normHermite_zero _)]
  rfl

@[simp] lemma hermiteProd_single (j : ι) (k : ℕ) :
    hermiteProd u (single j k) = normHermite k (u j) := by
  simpa using hermiteProd_add_single (u := u) (n := 0) (j := j) rfl k

/-- `uⱼ c(n) = √(nⱼ+1) c(n + δⱼ) + √nⱼ c(n - δⱼ)`: the recursion of the Hermite polynomials in the
mode `j`. -/
def ModeRecursion (u : ℂ) (j : ι) (c : (ι →₀ ℕ) → ℂ) : Prop :=
  ∀ n : ι →₀ ℕ, u * c n = ((√((n j : ℝ) + 1) : ℝ) : ℂ) * c (n + single j 1) +
    ((√(n j : ℝ) : ℝ) : ℂ) * c (n - single j 1)

/-- A function of the occupation numbers in terms of the number `nⱼ`. -/
lemma exists_eq_add_single (n : ι →₀ ℕ) (j : ι) :
    ∃ m : ι →₀ ℕ, m j = 0 ∧ n = m + single j (n j) :=
  ⟨n.erase j, erase_same, (erase_add_single j n).symm⟩

lemma add_single_sub {m : ι →₀ ℕ} {j : ι} (hj : m j = 0) (k : ℕ) :
    m + single j k - single j 1 = m + single j (k - 1) := by
  classical
  ext i
  by_cases h : j = i
  · subst h; simp [hj]
  · simp [single_eq_of_ne' h]

/-- The recursion in the mode `j`, for each `m` with `mⱼ = 0`. -/
lemma modeRecursion_iff {u : ℂ} {j : ι} {c : (ι →₀ ℕ) → ℂ} : ModeRecursion u j c ↔
    ∀ m : ι →₀ ℕ, m j = 0 → ∀ k : ℕ, u * c (m + single j k) =
      ((√((k : ℝ) + 1) : ℝ) : ℂ) * c (m + single j (k + 1)) +
        ((√(k : ℝ) : ℝ) : ℂ) * c (m + single j (k - 1)) := by
  constructor
  · intro h m hm k
    have h1 := h (m + single j k)
    rw [add_single_sub hm, add_assoc, ← single_add] at h1
    simpa [hm] using h1
  · intro h n
    obtain ⟨m, hm, hn⟩ := exists_eq_add_single n j
    have h1 := h m hm (n j)
    rw [← hn, ← add_single_sub hm, ← hn, single_add, ← add_assoc, ← hn] at h1
    exact h1

/-- The products of Hermite polynomials satisfy the recursion in every mode. -/
lemma modeRecursion_hermiteProd (j : ι) : ModeRecursion (u j) j (hermiteProd u) := by
  refine modeRecursion_iff.2 fun m hm k => ?_
  rw [hermiteProd_add_single hm, hermiteProd_add_single hm, hermiteProd_add_single hm]
  linear_combination hermiteProd u m * mul_normHermite k (u j)

/-- **The recursions determine the function up to a factor.** -/
lemma eq_mul_hermiteProd {c : (ι →₀ ℕ) → ℂ} (hc : ∀ j, ModeRecursion (u j) j c) (n : ι →₀ ℕ) :
    c n = c 0 * hermiteProd u n := by
  classical
  refine Finsupp.induction₂ (motive := fun n => c n = c 0 * hermiteProd u n) n (by simp)
    fun j k m hj _ ih => ?_
  have hm : m j = 0 := notMem_support_iff.1 hj
  have h1 := eq_mul_normHermite (c := fun k => c (m + single j k)) (modeRecursion_iff.1 (hc j) m hm)
    k
  simp only [single_zero, add_zero] at h1
  rw [h1, ih, hermiteProd_add_single hm, mul_assoc]

/-! ### Operators that act on the basis states like the fields of the modes -/

variable {a : (ι →₀ ℕ) → ℝ} {ħ : ℝ}

/-- The operators `X j` are continuous and act on the basis states like the fields `Φⱼ`:
`Xⱼ |n⟩ = √(ħ/2) (√nⱼ |n - δⱼ⟩ + √(nⱼ + 1) |n + δⱼ⟩)`. -/
structure IsModeField (ħ : ℝ) (X : ι → Module.End ℂ (diagonalSpace a)) : Prop where
  continuous : ∀ j, Continuous[diagonalTopology a, diagonalTopology a] (X j)
  apply_basisState : ∀ j n, X j (basisState a n) = ((√(ħ / 2) : ℝ) : ℂ) •
    (((√(n j : ℝ) : ℝ) : ℂ) • basisState a (n - single j 1) +
      ((√((n j : ℝ) + 1) : ℝ) : ℂ) • basisState a (n + single j 1))

/-- The number `uⱼ = √(2/ħ) yⱼ`, without units. -/
def unitless (ħ : ℝ) (y : ι → ℂ) (j : ι) : ℂ := ((√(2 / ħ) : ℝ) : ℂ) * y j

lemma sqrt_mul_sqrt_two_div (hħ : 0 < ħ) : √(ħ / 2) * √(2 / ħ) = 1 := by
  rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm, div_self (by positivity),
    Real.sqrt_one]

section ModeField

variable [Countable ι] {X : ι → Module.End ℂ (diagonalSpace a)} {e : diagonalSpace a →ₗ[ℂ] ℂ}

/-- **The eigenvalue equation in terms of the amplitudes**: `e(Xⱼ ψ) = y e(ψ)` for all `ψ` if and
only if the numbers `e(|n⟩)` satisfy the recursion of the Hermite polynomials. -/
theorem IsModeField.eigen_iff (hX : IsModeField ħ X) (ha : ∀ n, 0 ≤ a n) (hħ : 0 < ħ)
    (he : letI := diagonalTopology a; Continuous e) (j : ι) (y : ℂ) :
    (∀ v, e (X j v) = y * e v) ↔
      ModeRecursion (((√(2 / ħ) : ℝ) : ℂ) * y) j fun n => e (basisState a n) := by
  have hq : ((√(ħ / 2) : ℝ) : ℂ) * ((√(2 / ħ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, sqrt_mul_sqrt_two_div hħ, Complex.ofReal_one]
  have h1 : ∀ n, e (X j (basisState a n)) = ((√(ħ / 2) : ℝ) : ℂ) *
      (((√((n j : ℝ) + 1) : ℝ) : ℂ) * e (basisState a (n + single j 1)) +
        ((√(n j : ℝ) : ℝ) : ℂ) * e (basisState a (n - single j 1))) := fun n => by
    rw [hX.apply_basisState]
    simp only [map_smul, map_add, smul_eq_mul]
    ring
  constructor
  · intro h n
    have h2 := h (basisState a n)
    rw [h1] at h2
    linear_combination (-((√(2 / ħ) : ℝ) : ℂ)) * h2 +
      (((√((n j : ℝ) + 1) : ℝ) : ℂ) * e (basisState a (n + single j 1)) +
        ((√(n j : ℝ) : ℝ) : ℂ) * e (basisState a (n - single j 1))) * hq
  · intro h
    let := diagonalTopology a
    have h2 : e ∘ₗ X j = y • e := by
      refine eq_of_apply_basisState ha (he.comp (hX.continuous j)) (he.const_smul y) fun n => ?_
      rw [LinearMap.comp_apply, h1, ← h n, LinearMap.smul_apply, smul_eq_mul]
      linear_combination y * e (basisState a n) * hq
    exact fun v => LinearMap.congr_fun h2 v

/-- **Theorem 21 (1)**: `e(|n⟩) = e(Ω) ∏ⱼ χ_{nⱼ}(uⱼ)`. -/
theorem IsModeField.apply_basisState_eq (hX : IsModeField ħ X) (ha : ∀ n, 0 ≤ a n) (hħ : 0 < ħ)
    {y : ι → ℂ} (he : IsJointEigenstate (diagonalTopology a) X y e) (n : ι →₀ ℕ) :
    e (basisState a n) = e (basisState a 0) * hermiteProd (unitless ħ y) n :=
  eq_mul_hermiteProd (c := fun n => e (basisState a n))
    (fun j => (hX.eigen_iff ha hħ he.continuous j (y j)).1 (he.apply_eq j)) n

/-- `e(Ω) ≠ 0` for a joint eigenstate `e`. -/
theorem IsModeField.apply_vacuum_ne_zero (hX : IsModeField ħ X) (ha : ∀ n, 0 ≤ a n) (hħ : 0 < ħ)
    {y : ι → ℂ} (he : IsJointEigenstate (diagonalTopology a) X y e) : e (basisState a 0) ≠ 0 :=
  fun h0 => he.ne_zero (eq_of_apply_basisState ha he.continuous
    (by let := diagonalTopology a; exact continuous_zero) fun n => by
      rw [hX.apply_basisState_eq ha hħ he, h0, zero_mul]; rfl)

/-- **An eigenstate from its amplitudes**: if `c` satisfies the recursion in the modes `J`,
`c(0) = 1`, and `∑ₙ (1 + aₙ)^{-2k} |cₙ|² < ∞`, then `c` belongs to a joint eigenstate of the `Xⱼ`
with `j ∈ J`. -/
theorem IsModeField.isJointEigenstate_coeffFunctional (hX : IsModeField ħ X) (ha : ∀ n, 0 ≤ a n)
    (hħ : 0 < ħ) {c : (ι →₀ ℕ) → ℂ} (hc : ∃ k, dualSum a k c ≠ ⊤) (h0 : c 0 = 1) {J : Type*}
    (f : J → ι) {y : J → ℂ} (hr : ∀ i, ModeRecursion (((√(2 / ħ) : ℝ) : ℂ) * y i) (f i) c) :
    IsJointEigenstate (diagonalTopology a) (fun i => X (f i)) y (coeffFunctional ha c hc) where
  ne_zero h := by
    have h1 := coeffFunctional_basisState ha hc 0
    rw [h, h0] at h1
    exact zero_ne_one h1
  continuous := continuous_coeffFunctional ha hc
  apply_eq i := (hX.eigen_iff ha hħ (continuous_coeffFunctional ha hc) (f i) (y i)).2 (by
    simpa only [coeffFunctional_basisState] using hr i)

end ModeField

/-! ### Finitely many fields -/

/-- The amplitudes `∏ⱼ χ_{nⱼ}(uⱼ)` for the states without particles in the modes outside `s`, and
`0` for the others. -/
def finsetProd (s : Finset ι) (u : ι → ℂ) (n : ι →₀ ℕ) : ℂ :=
  open Classical in if n.support ⊆ s then hermiteProd u n else 0

lemma support_add_single_subset {s : Finset ι} {j : ι} (hj : j ∈ s) {m : ι →₀ ℕ} (hm : m j = 0)
    (k : ℕ) : (m + single j k).support ⊆ s ↔ m.support ⊆ s := by
  classical
  refine ⟨fun h i hi => h ?_, fun h => support_add.trans (Finset.union_subset h
    (support_single_subset.trans (Finset.singleton_subset_iff.2 hj)))⟩
  have h1 : j ≠ i := fun h2 => mem_support_iff.1 hi (h2 ▸ hm)
  rw [mem_support_iff, Finsupp.add_apply, single_eq_of_ne' h1, add_zero]
  exact mem_support_iff.1 hi

lemma modeRecursion_finsetProd {s : Finset ι} {j : ι} (hj : j ∈ s) :
    ModeRecursion (u j) j (finsetProd s u) := by
  have h1 : ∀ m : ι →₀ ℕ, m j = 0 → ∀ k, finsetProd s u (m + single j k) =
      open Classical in if m.support ⊆ s then hermiteProd u (m + single j k) else 0 :=
    fun m hm k => by
      by_cases h : m.support ⊆ s
      · rw [finsetProd, ite_eq_left ((support_add_single_subset hj hm k).2 h), ite_eq_left h]
      · rw [finsetProd, ite_eq_right (mt (support_add_single_subset hj hm k).1 h), ite_eq_right h]
  refine modeRecursion_iff.2 fun m hm k => ?_
  rw [h1 m hm, h1 m hm, h1 m hm]
  by_cases h : m.support ⊆ s
  · simp only [ite_eq_left h]
    exact modeRecursion_iff.1 (modeRecursion_hermiteProd j) m hm k
  · simp only [ite_eq_right h, mul_zero, add_zero]

/-- `∑ₖ (k+1)⁻⁴ χₖ(u)² < ∞` for real `u`. -/
lemma tsum_normHermite_ne_top (u : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ 4)⁻¹ * ‖normHermite k (u : ℂ)‖ₑ ^ 2 ≠ ⊤ := by
  set K : ℝ := 4 * Real.exp (u ^ 2 / 2)
  have hK1 : 1 ≤ K := by
    have h1 := Real.one_le_exp (x := u ^ 2 / 2) (by positivity)
    linarith
  have hs : Summable fun k : ℕ => K * (1 / ((k : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact Summable.mul_left K (by simpa using h1)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k : ℕ, K * (1 / ((k : ℝ) + 1) ^ 2)))
    ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine tsum_le_tsum fun k => ?_
  have h1 : normHermite k u ^ 2 ≤ K * ((k : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hK1
    · have h2 : √(k : ℝ) ≤ (k : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc normHermite k u ^ 2 ≤ 4 * √(k : ℝ) * Real.exp (u ^ 2 / 2) := normHermite_sq_le u hk
        _ ≤ 4 * ((k : ℝ) + 1) * Real.exp (u ^ 2 / 2) := by gcongr
        _ = K * ((k : ℝ) + 1) := by ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ‖normHermite k (u : ℂ)‖ ^ 2 = normHermite k u ^ 2 := by
    have h4 := normHermite_ofReal (𝕜 := ℂ) k u
    rw [RCLike.ofReal_eq_complex_ofReal] at h4
    rw [h4, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h3]
  have h5 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc (((k : ℝ) + 1) ^ 4)⁻¹ * normHermite k u ^ 2
      ≤ (((k : ℝ) + 1) ^ 4)⁻¹ * (K * ((k : ℝ) + 1)) := by gcongr
    _ = K * (1 / ((k : ℝ) + 1) ^ 3) := by field_simp
    _ ≤ K * (1 / ((k : ℝ) + 1) ^ 2) := by
        have h6 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := pow_le_pow_right₀ h5 (by norm_num)
        gcongr

/-- The amplitudes of finitely many modes with real values belong to a continuous functional, if
the observable bounds the number of particles. -/
lemma exists_dualSum_finsetProd_ne_top {h : ι → ℝ} (ha : IsFieldBound h a) (s : Finset ι)
    (u : ι → ℝ) : ∃ k, dualSum a k (finsetProd s fun j => (u j : ℂ)) ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hn⟩ := ha.exists_degree_le
  set g : ι → ℕ → ℝ≥0∞ := fun j k =>
    ENNReal.ofReal (((k : ℝ) + 1) ^ 4)⁻¹ * ‖normHermite k ((u j : ℝ) : ℂ)‖ₑ ^ 2 with hg
  have hg0 : ∀ j, g j 0 = 1 := fun j => by simp [hg]
  refine ⟨2 * s.card, ne_top_of_le_ne_top (b := ENNReal.ofReal (C ^ (4 * s.card)) *
    ∏ j ∈ s, ∑' k, g j k) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun j _ => tsum_normHermite_ne_top (u j))) ?_⟩
  rw [← ENNReal.tsum_support_subset_prod hg0, ← ENNReal.tsum_mul_left, dualSum,
    ← (Subtype.val_injective (p := fun n : ι →₀ ℕ => n.support ⊆ s)).tsum_eq fun n hn => by
      refine ⟨⟨n, ?_⟩, rfl⟩
      by_contra h2
      exact hn (by simp only [finsetProd, ite_eq_right h2, eNorm_zero]; simp)]
  refine tsum_le_tsum fun ⟨n, hns⟩ => ?_
  have h0 : 0 ≤ a n := ha.nonneg n
  -- `(1 + a)^{4|s|}` bounds the product of the `(nⱼ + 1)⁴`
  have h1 : ∏ j ∈ s, ((n j : ℝ) + 1) ^ 4 ≤ C ^ (4 * s.card) * (1 + a n) ^ (2 * (2 * s.card)) := by
    have h2 : ∀ j ∈ s, ((n j : ℝ) + 1) ^ 4 ≤ (C * (1 + a n)) ^ 4 := fun j _ => by
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (hn n)) 4
      have h3 : n j ≤ n.degree := le_degree j n
      have h4 : (n j : ℝ) ≤ n.degree := by exact_mod_cast h3
      linarith
    refine (Finset.prod_le_prod₀ (fun j _ => by positivity) h2).trans (le_of_eq ?_)
    rw [Finset.prod_const, ← pow_mul, mul_pow]
    congr 2
    ring
  have h2 : n.prod g = ENNReal.ofReal (∏ j ∈ s, ((n j : ℝ) + 1) ^ 4)⁻¹ *
      ‖hermiteProd (fun j => ((u j : ℝ) : ℂ)) n‖ₑ ^ 2 := by
    rw [prod_of_support_subset _ hns _ fun j _ => hg0 j, hermiteProd,
      prod_of_support_subset _ hns _ fun j _ => normHermite_zero _, ← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [hg, ofReal_norm]
  change _ * ‖finsetProd s _ n‖ₑ ^ 2 ≤ _ * n.prod g
  rw [h2, finsetProd, ite_eq_left hns, ← mul_assoc (ENNReal.ofReal (C ^ _)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h3 : 0 < ∏ j ∈ s, ((n j : ℝ) + 1) ^ 4 := Finset.prod_pos fun j _ => by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h3, one_mul]
  exact h1

/-- **Theorem 21 (3)**: finitely many of the fields have a joint eigenstate for all real values, on
`V` and on `V_G`. -/
theorem IsModeField.exists_isJointEigenstate_finset [Countable ι] {h : ι → ℝ}
    {X : ι → Module.End ℂ (diagonalSpace a)} (hX : IsModeField ħ X) (ha : IsFieldBound h a)
    (hħ : 0 < ħ) (s : Finset ι) (y : ι → ℝ) :
    ∃ e, IsJointEigenstate (diagonalTopology a) (fun j : s => X j) (fun j => (y j : ℂ)) e := by
  refine ⟨_, hX.isJointEigenstate_coeffFunctional ha.nonneg hħ
    (c := finsetProd s fun j => ((√(2 / ħ) * y j : ℝ) : ℂ))
    (exists_dualSum_finsetProd_ne_top ha s _) (by simp [finsetProd]) (fun j : s => (j : ι))
    fun j => ?_⟩
  have h1 := modeRecursion_finsetProd (u := fun j => ((√(2 / ħ) * y j : ℝ) : ℂ)) j.2
  rwa [Complex.ofReal_mul] at h1

/-! ### The operator `z^N` -/

/-- The operator `z^N` on the space of an observable, for a number `z` with `|z| = 1`: it multiplies
the amplitude of `n` by `z^{∑ⱼ nⱼ}`. -/
def numberPhase (ha : ∀ n, 0 ≤ a n) {z : ℂ} (hz : ‖z‖ = 1) : Module.End ℂ (diagonalSpace a) where
  toFun x := mk ha (fun n => z ^ n.degree * coeff x n) fun k => by
    refine ne_top_of_le_ne_top (powerSum_ne_top ha x k) (le_of_eq (tsum_congr fun n => ?_))
    rw [← ofReal_norm, norm_mul, norm_pow, hz, one_pow, one_mul, ofReal_norm]
  map_add' x y := by ext n; simp only [coeff_mk, coeff_add]; ring
  map_smul' c x := by ext n; simp only [coeff_mk, coeff_smul, RingHom.id_apply]; ring

section Phase

variable (ha : ∀ n, 0 ≤ a n) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)

@[simp] lemma coeff_numberPhase (x : diagonalSpace a) (n : ι →₀ ℕ) :
    coeff (numberPhase ha hz x) n = z ^ n.degree * coeff x n := by
  simp only [numberPhase, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

@[simp] lemma numberPhase_basisState (n : ι →₀ ℕ) :
    numberPhase ha hz (basisState a n) = z ^ n.degree • basisState a n := by
  classical
  ext m
  rw [coeff_numberPhase, coeff_smul, coeff_basisState]
  split_ifs with h
  · rw [h]
  · simp

lemma numberPhase_numberPhase (hzw : z * w = 1) (x : diagonalSpace a) :
    numberPhase ha hz (numberPhase ha hw x) = x := by
  ext n
  rw [coeff_numberPhase, coeff_numberPhase, ← mul_assoc, ← mul_pow, hzw, one_pow, one_mul]

/-- `z^N` does not change the norm. -/
lemma norm_numberPhase (x : diagonalSpace a) :
    ‖diagonalInclusion a (numberPhase ha hz x)‖ = ‖diagonalInclusion a x‖ := by
  have h1 : ‖diagonalInclusion a (numberPhase ha hz x)‖ₑ ^ 2 = ‖diagonalInclusion a x‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum, enorm_sq_eq_tsum]
    refine tsum_congr fun n => ?_
    change ‖coeff _ n‖ₑ ^ 2 = ‖coeff _ n‖ₑ ^ 2
    rw [coeff_numberPhase, ← ofReal_norm, norm_mul, norm_pow, hz, one_pow, one_mul, ofReal_norm]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h1)

variable [Countable ι]

theorem continuous_numberPhase :
    Continuous[diagonalTopology a, diagonalTopology a] (numberPhase ha hz) := by
  refine continuous_of_powerSum_le ha fun k => ⟨k, 1, fun x => ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  refine le_of_eq (tsum_congr fun n => ?_)
  rw [coeff_numberPhase, ← ofReal_norm, norm_mul, norm_pow, hz, one_pow, one_mul, ofReal_norm]

/-- **From `Φⱼ` to `Πⱼ`.** If `Y j = z^N X j w^N` with `z w = 1`, then `e` is a joint eigenstate of
the `Y j` if and only if `ψ ↦ e(z^N ψ)` is one of the `X j`, with the same values. -/
theorem isJointEigenstate_conj_iff {J : Type*} {X Y : J → Module.End ℂ (diagonalSpace a)}
    (hzw : z * w = 1) (hXY : ∀ j v, Y j (numberPhase ha hz v) = numberPhase ha hz (X j v))
    {y : J → ℂ} {e : diagonalSpace a →ₗ[ℂ] ℂ} :
    IsJointEigenstate (diagonalTopology a) Y y e ↔
      IsJointEigenstate (diagonalTopology a) X y (e ∘ₗ numberPhase ha hz) := by
  let := diagonalTopology a
  have hw : ‖w‖ = 1 := by
    have h1 := congrArg norm hzw
    rwa [norm_mul, hz, one_mul, norm_one] at h1
  have hinv : ∀ v, numberPhase ha hz (numberPhase ha hw v) = v :=
    numberPhase_numberPhase ha hz hw hzw
  constructor
  · intro h
    refine ⟨fun h0 => h.ne_zero (LinearMap.ext fun v => ?_),
      h.continuous.comp (continuous_numberPhase ha hz), fun j v => ?_⟩
    · have h1 := LinearMap.congr_fun h0 (numberPhase ha hw v)
      rwa [LinearMap.comp_apply, hinv] at h1
    · rw [LinearMap.comp_apply, ← hXY, h.apply_eq, LinearMap.comp_apply]
  · intro h
    have hcomp : e = (e ∘ₗ numberPhase ha hz) ∘ₗ numberPhase ha hw :=
      LinearMap.ext fun v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hinv]
    refine ⟨fun h0 => h.ne_zero (by rw [h0, LinearMap.zero_comp]), ?_, fun j v => ?_⟩
    · rw [hcomp]
      exact h.continuous.comp (continuous_numberPhase ha hw)
    · have h1 := h.apply_eq j (numberPhase ha hw v)
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, ← hXY, hinv] at h1

end Phase

/-! ### The fields on `V` and on `V_G` -/

/-- `aⱼ |n⟩ = √nⱼ |n - δⱼ⟩`. -/
theorem annihilation_mode_occ {h : ι → ℝ} [IsBoundedBelow h] (j : ι) (n : ι →₀ ℕ) :
    annihilation (mode h j) (occ h n) = ((√(n j : ℝ) : ℝ) : ℂ) • occ h (n - single j 1) := by
  classical
  ext m
  rw [coeff_annihilation_mode, coeff_smul, coeff_basisState, coeff_basisState]
  by_cases hn : n j = 0
  · have h1 : m + single j 1 ≠ n := fun h => by simp [← h] at hn
    simp [hn, h1]
  · have h1 : m + single j 1 = n ↔ m = n - single j 1 :=
      ⟨fun h => by rw [← h, add_tsub_cancel_right], fun h => by rw [h, sub_single_add hn]⟩
    by_cases h2 : m = n - single j 1
    · rw [ite_eq_left (h1.2 h2), ite_eq_left h2, ← h1.2 h2]
      simp
    · rw [ite_eq_right (mt h1.1 h2), ite_eq_right h2, mul_zero, mul_zero]

section Fock

variable {h : ι → ℝ} [IsBoundedBelow h] [Countable ι]

theorem isModeField_field : IsModeField ħ fun j => field ħ (mode h j) where
  continuous j := continuous_field _
  apply_basisState j n := by
    rw [field, LinearMap.smul_apply, LinearMap.add_apply]
    exact congrArg _ (congrArg₂ _ (annihilation_mode_occ j n) (creation_mode_occ j n))

omit [Countable ι] in
/-- `i^N Φⱼ = Πⱼ i^N` on `V`. -/
lemma momentum_numberPhase (j : ι) (v : FockSpace h) :
    momentum ħ (mode h j) (numberPhase fockValue_nonneg Complex.norm_I v) =
      numberPhase fockValue_nonneg Complex.norm_I (field ħ (mode h j) v) := by
  ext n
  have h1 : coeff (momentum ħ (mode h j) (numberPhase fockValue_nonneg Complex.norm_I v)) n =
      (-Complex.I * ((√(ħ / 2) : ℝ) : ℂ)) * (coeff (annihilation (mode h j)
        (numberPhase fockValue_nonneg Complex.norm_I v)) n - coeff (creation (mode h j)
          (numberPhase fockValue_nonneg Complex.norm_I v)) n) := rfl
  have h2 : coeff (field ħ (mode h j) v) n = ((√(ħ / 2) : ℝ) : ℂ) *
      (coeff (annihilation (mode h j) v) n + coeff (creation (mode h j) v) n) := rfl
  rw [h1, coeff_numberPhase, h2, coeff_annihilation_mode, coeff_creation_mode,
    coeff_annihilation_mode, coeff_creation_mode, coeff_numberPhase, coeff_numberPhase, map_add,
    degree_single, pow_succ]
  by_cases hn : n j = 0
  · simp only [hn, CharP.cast_eq_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, sub_zero,
      add_zero]
    linear_combination (-((√(ħ / 2) : ℝ) : ℂ) * Complex.I ^ n.degree * (((√((0 : ℝ) + 1) : ℝ) : ℂ) *
      coeff v (n + single j 1))) * Complex.I_mul_I
  · have h3 : n.degree = (n - single j 1).degree + 1 := by
      conv_lhs => rw [← sub_single_add hn, map_add, degree_single]
    rw [h3, pow_succ]
    linear_combination (-((√(ħ / 2) : ℝ) : ℂ) * Complex.I ^ (n - single j 1).degree * Complex.I *
      (((√((n j : ℝ) + 1) : ℝ) : ℂ) * coeff v (n + single j 1))) * Complex.I_mul_I

/-- **From the fields to the conjugate fields, on `V`**: `e` is a joint eigenstate of the `Πⱼ` if
and only if `ψ ↦ e(i^N ψ)` is one of the `Φⱼ`, with the same values. -/
theorem isJointEigenstate_momentum_iff {J : Type*} (f : J → ι) {y : J → ℂ}
    {e : FockSpace h →ₗ[ℂ] ℂ} :
    IsJointEigenstate (fockTopology h) (fun i => momentum ħ (mode h (f i))) y e ↔
      IsJointEigenstate (fockTopology h) (fun i => field ħ (mode h (f i))) y
        (e ∘ₗ numberPhase fockValue_nonneg Complex.norm_I) :=
  isJointEigenstate_conj_iff fockValue_nonneg Complex.norm_I
    (w := -Complex.I) (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    fun i => momentum_numberPhase (f i)

variable (hħ : 0 < ħ) {y : ι → ℂ} {e : FockSpace h →ₗ[ℂ] ℂ}
include hħ

/-- **Theorem 21 (3) on `V`**: for a finite set `s` of modes and all real values there is a joint
eigenstate of the `Φⱼ` with `j ∈ s`. -/
theorem exists_isJointEigenstate_finset (s : Finset ι) (y : ι → ℝ) :
    ∃ e, IsJointEigenstate (fockTopology h) (fun j : s => field ħ (mode h j))
      (fun j => (y j : ℂ)) e :=
  isModeField_field.exists_isJointEigenstate_finset isFieldBound_fockValue hħ s y

/-- **Theorem 21 (3) on `V`, for the `Πⱼ`.** -/
theorem exists_isJointEigenstate_momentum_finset (s : Finset ι) (y : ι → ℝ) :
    ∃ e, IsJointEigenstate (fockTopology h) (fun j : s => momentum ħ (mode h j))
      (fun j => (y j : ℂ)) e := by
  obtain ⟨e, he⟩ := exists_isJointEigenstate_finset (h := h) hħ s y
  refine ⟨e ∘ₗ numberPhase fockValue_nonneg (z := -Complex.I) (by rw [norm_neg, Complex.norm_I]),
    (isJointEigenstate_momentum_iff fun j : s => (j : ι)).2 ?_⟩
  convert he using 1
  refine LinearMap.ext fun v => congrArg e ?_
  exact numberPhase_numberPhase _ _ _ (by rw [neg_mul, Complex.I_mul_I, neg_neg]) v

/-- **Theorem 21 (1) on `V`**: a joint eigenstate is determined by the values up to a factor,
`e(|n⟩) = e(Ω) ∏ⱼ χ_{nⱼ}(uⱼ)`. -/
theorem apply_occ_of_isJointEigenstate
    (he : IsJointEigenstate (fockTopology h) (fun j => field ħ (mode h j)) y e) (n : ι →₀ ℕ) :
    e (occ h n) = e (occ h 0) * hermiteProd (unitless ħ y) n :=
  isModeField_field.apply_basisState_eq fockValue_nonneg hħ he n

/-- **Theorem 21 (1) on `V`, for the `Πⱼ`**: `e(|n⟩) = e(Ω) (-i)^{∑ⱼ nⱼ} ∏ⱼ χ_{nⱼ}(uⱼ)`. -/
theorem apply_occ_of_isJointEigenstate_momentum
    (he : IsJointEigenstate (fockTopology h) (fun j => momentum ħ (mode h j)) y e) (n : ι →₀ ℕ) :
    e (occ h n) = e (occ h 0) * ((-Complex.I) ^ n.degree * hermiteProd (unitless ħ y) n) := by
  have h1 := apply_occ_of_isJointEigenstate hħ ((isJointEigenstate_momentum_iff id).1 he) n
  rw [LinearMap.comp_apply, LinearMap.comp_apply, numberPhase_basisState, numberPhase_basisState,
    map_smul, map_smul, map_zero, pow_zero, one_smul, smul_eq_mul] at h1
  have h2 : (-Complex.I) ^ n.degree * Complex.I ^ n.degree = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  linear_combination (-Complex.I) ^ n.degree * h1 - e (occ h n) * h2

omit [Countable ι] hħ in
/-- The number of states with at most two particles in each mode of `s`, weighted with the squares
of the amplitudes, is at least `(3/2)^{|s|}`. -/
lemma pow_card_le_tsum_hermiteProd (u : ι → ℂ) (s : Finset ι) :
    ENNReal.ofReal ((3 / 2) ^ s.card) ≤ ∑' n : {n : ι →₀ ℕ // n.support ⊆ s},
      n.1.prod fun j k => if k ≤ 2 then ‖normHermite k (u j)‖ₑ ^ 2 else 0 := by
  rw [ENNReal.tsum_support_subset_prod (g := fun j k =>
    if k ≤ 2 then ‖normHermite k (u j)‖ₑ ^ 2 else 0) fun j => by simp,
    ENNReal.ofReal_pow (by norm_num), ← Finset.prod_const]
  refine Finset.prod_le_prod fun j _ => ?_
  refine le_trans ?_ (sum_le_tsum (Finset.range 3))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_le, ite_true,
    Nat.one_le_ofNat, le_refl, normHermite_zero, eNorm_one, one_pow]
  have h1 := half_le_normHermite (u j)
  rw [← ofReal_norm (normHermite 1 (u j)), ← ofReal_norm (normHermite 2 (u j)),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), add_assoc,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 21 (2): `V` has no joint eigenstate of all `Φⱼ`**, for no values `y j`, real or
complex. The assumption says that for every `M` there are `M` modes on which `h` is bounded by a
fixed polynomial of `M`. -/
theorem not_exists_isJointEigenstate_fock {K : ℝ} {q : ℕ}
    (hh : ∀ M : ℕ, ∃ s : Finset ι, s.card = M ∧ ∀ j ∈ s, h j ≤ K * ((M : ℝ) + 1) ^ q)
    (y : ι → ℂ) :
    ¬ ∃ e, IsJointEigenstate (fockTopology h) (fun j => field ħ (mode h j)) y e := by
  rintro ⟨e, he⟩
  have h0 := isModeField_field.apply_vacuum_ne_zero fockValue_nonneg hħ he
  obtain ⟨k, hk⟩ := exists_dualSum_ne_top fockValue_nonneg he.continuous
  set u := unitless ħ y
  have hK : 0 < K := by
    obtain ⟨s, hs, hsK⟩ := hh 1
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (hs ▸ one_pos)
    exact pos_of_mul_pos_left ((pos h j).trans_le (hsK j hj)) (by positivity)
  -- the sum for the amplitudes `∏ⱼ χ_{nⱼ}(uⱼ)` is finite
  have hS : dualSum (fockValue h) k (hermiteProd u) ≠ ⊤ := by
    have h1 : dualSum (fockValue h) k (fun n => e (occ h n)) =
        ‖e (occ h 0)‖ₑ ^ 2 * dualSum (fockValue h) k (hermiteProd u) := by
      rw [dualSum, dualSum, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [apply_occ_of_isJointEigenstate hħ he, eNorm_mul, mul_pow]
      ring
    intro htop
    have h2 : ‖e (occ h 0)‖ₑ ^ 2 ≠ 0 := pow_ne_zero _ (eNorm_ne_zero.2 h0)
    exact hk (by rw [h1, htop, ENNReal.mul_top h2])
  set S := (dualSum (fockValue h) k (hermiteProd u)).toReal with hSdef
  -- the bound for `M` modes
  have key : ∀ M : ℕ, (3 / 2 : ℝ) ^ M ≤
      (S * (1 + 2 * K) ^ (2 * k)) * (((M : ℝ) + 1) ^ ((q + 1) * (2 * k))) := fun M => by
    obtain ⟨s, hs, hsK⟩ := hh M
    set B : ℝ := (1 + 2 * K) * ((M : ℝ) + 1) ^ (q + 1) with hB
    have hB0 : 0 < B := by positivity
    have h1 : ∀ n : {n : ι →₀ ℕ // n.support ⊆ s},
        (n.1.prod fun j k => if k ≤ 2 then ‖normHermite k (u j)‖ₑ ^ 2 else 0) ≤
          ENNReal.ofReal (B ^ (2 * k)) * (ENNReal.ofReal ((1 + fockValue h n.1) ^ (2 * k))⁻¹ *
            ‖hermiteProd u n.1‖ₑ ^ 2) := fun ⟨n, hn⟩ => by
      by_cases h2 : ∀ j ∈ n.support, n j ≤ 2
      · have h3 : (n.prod fun j k => if k ≤ 2 then ‖normHermite k (u j)‖ₑ ^ 2 else 0) =
            ‖hermiteProd u n‖ₑ ^ 2 := by
          rw [hermiteProd, Finsupp.prod, Finsupp.prod, ← ofReal_norm, norm_prod,
            ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_left (h2 j hj), ofReal_norm]
        have h4 : 1 + fockValue h n ≤ B := by
          have h5 : fockValue h n ≤ ∑ j ∈ s, 2 * (K * ((M : ℝ) + 1) ^ q) := by
            rw [fockValue, weight_eq_sum_support]
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity)
            exact mul_le_mul (by exact_mod_cast h2 j hj) (hsK j (hn hj)) (pos h j).le zero_le_two
          rw [Finset.sum_const, hs, nsmul_eq_mul] at h5
          have h6 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ (q + 1) := one_le_pow₀ (by
            linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
          have h7 : (M : ℝ) * (2 * (K * ((M : ℝ) + 1) ^ q)) ≤ 2 * K * ((M : ℝ) + 1) ^ (q + 1) := by
            rw [pow_succ]
            have : (0 : ℝ) ≤ K * ((M : ℝ) + 1) ^ q := by positivity
            nlinarith
          rw [hB]
          linarith
        have h8 := fockValue_nonneg (h := h) n
        have h9 : 1 ≤ B ^ (2 * k) * ((1 + fockValue h n) ^ (2 * k))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_left₀ (by positivity) h4 _
        rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left (by positivity) ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h9
      · push Not at h2
        obtain ⟨j, hj, h3⟩ := h2
        rw [Finsupp.prod, Finset.prod_eq_zero hj (ite_eq_right (not_le.2 h3))]
        exact zero_le
    have h2 := (pow_card_le_tsum_hermiteProd u s).trans (tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_left] at h2
    have h3 : (∑' n : {n : ι →₀ ℕ // n.support ⊆ s},
        ENNReal.ofReal ((1 + fockValue h n.1) ^ (2 * k))⁻¹ * ‖hermiteProd u n.1‖ₑ ^ 2) ≤
          ENNReal.ofReal S := by
      rw [hSdef, ENNReal.ofReal_toReal hS]
      exact _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective fun n : ι →₀ ℕ =>
        ENNReal.ofReal ((1 + fockValue h n) ^ (2 * k))⁻¹ * ‖hermiteProd u n‖ₑ ^ 2
    have h4 := h2.trans (mul_le_mul_right h3 _)
    rw [hs, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at h4
    refine h4.trans (le_of_eq ?_)
    rw [hB, mul_pow, ← pow_mul]
    ring
  -- a power of `M` against an exponential
  have hlim : Tendsto (fun M : ℕ => (S * (1 + 2 * K) ^ (2 * k)) *
      (((M : ℝ) + 1) ^ ((q + 1) * (2 * k)) / (3 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt ((q + 1) * (2 * k))
      (r := (3 / 2 : ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul ((S * (1 + 2 * K) ^ (2 * k)) * (3 / 2))
    rw [mul_zero] at h2
    refine h2.congr fun M => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [pow_succ (3 / 2 : ℝ) M]
    field_simp
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have h1 := key M
  have h2 : (0 : ℝ) < (3 / 2) ^ M := by positivity
  rw [← mul_div_assoc, div_lt_one h2] at hM
  linarith

/-- **Theorem 21 (2), for the `Πⱼ`.** -/
theorem not_exists_isJointEigenstate_momentum {K : ℝ} {q : ℕ}
    (hh : ∀ M : ℕ, ∃ s : Finset ι, s.card = M ∧ ∀ j ∈ s, h j ≤ K * ((M : ℝ) + 1) ^ q)
    (y : ι → ℂ) :
    ¬ ∃ e, IsJointEigenstate (fockTopology h) (fun j => momentum ħ (mode h j)) y e :=
  fun ⟨_, he⟩ => not_exists_isJointEigenstate_fock hħ hh y
    ⟨_, (isJointEigenstate_momentum_iff id).1 he⟩

end Fock

/-- On the modes of the oscillator in `ℝ³`, `h ≤ 3 (M + 1)` holds for `M` modes. -/
lemma exists_card_modeValue_le (M : ℕ) : ∃ s : Finset (Fin 3 → ℕ), s.card = M ∧
    ∀ j ∈ s, modeValue j ≤ 3 * ((M : ℝ) + 1) ^ 1 := by
  classical
  have hinj : Function.Injective fun i : ℕ => (Pi.single 0 i : Fin 3 → ℕ) :=
    Pi.single_injective (M := fun _ : Fin 3 => ℕ) 0
  refine ⟨(Finset.range M).map ⟨_, hinj⟩, by simp, fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
  have h1 : (i : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hi
  simp only [modeValue, Function.Embedding.coeFn_mk, Fin.sum_univ_three, Pi.single_eq_same]
  norm_num
  linarith

/-- **Theorem 21 (2)** for the oscillator in `ℝ³`: on `V` no choice of real or complex values `y j`
has a joint eigenstate of all `Φⱼ`. -/
theorem not_exists_isJointEigenstate_modeValue (hħ : 0 < ħ) (y : (Fin 3 → ℕ) → ℂ) :
    ¬ ∃ e, IsJointEigenstate (fockTopology modeValue) (fun j => field ħ (mode modeValue j)) y e :=
  not_exists_isJointEigenstate_fock hħ exists_card_modeValue_le y

/-- **Theorem 21 (2)** for the oscillator in `ℝ³` and the `Πⱼ`. -/
theorem not_exists_isJointEigenstate_momentum_modeValue (hħ : 0 < ħ) (y : (Fin 3 → ℕ) → ℂ) :
    ¬ ∃ e, IsJointEigenstate (fockTopology modeValue)
      (fun j => momentum ħ (mode modeValue j)) y e :=
  not_exists_isJointEigenstate_momentum hħ exists_card_modeValue_le y

end FreeField

end QuantumEnsembles
