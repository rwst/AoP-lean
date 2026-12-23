/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Fields
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalDual

/-!
# Annihilation operators for distributions

Proposition 25 (1) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`).

The annihilation operator `a(f) = ∑ⱼ conj (fⱼ) aⱼ` exists on `V` also if `f` is replaced by a
distribution `ζ`, that is, by numbers `ζⱼ` which grow at most like a power of `hⱼ`. Here `ζ` is given
by the continuous functional `T(f) = ∑ⱼ conj (ζⱼ) fⱼ` on the one-particle states, so
`T(eⱼ) = conj (ζⱼ)`, and the operator is written `a(T)`.

**The construction.** For `ψ ∈ V` and occupation numbers `n` the numbers `√(nⱼ + 1) ψ(n + δⱼ)` are the
amplitudes of a one-particle state, the *fibre* of `ψ` over `n`. Then `(a(T) ψ)(n)` is the value of `T`
on this fibre. A bound of `T` by a quadratic form gives the bound of `a(T)` by the sum of this form
over the particles.

## Main definitions

* `fibre n ψ`: the one-particle state with the amplitudes `√(nⱼ + 1) ψ(n + δⱼ)`;
* `annihilationDist T hT`: the operator `a(T)`.

## Main results

* `enorm_annihilationDist_sq_le`: **Proposition 25 (1)**,
  `‖a(ζ) ψ‖ ≤ ‖h⁻ᵏ ζ‖ ‖Dᵏ ψ‖` for `k ≥ 1`;
* `hasSum_annihilationDist`: **the series `∑ⱼ conj (ζⱼ) aⱼ ψ` converges in `V`**;
* `continuous_annihilationDist`: `a(T)` is continuous on `V`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

namespace diagonalSpace

variable {κ : Type u} {a : κ → ℝ}

lemma coeff_diagonalOp_pow (x : diagonalSpace a) (k : ℕ) (i : κ) :
    coeff ((diagonalOp a ^ k) x) i = ((a i ^ k : ℝ) : ℂ) * coeff x i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, coeff_diagonalOp]
    push_cast
    ring

lemma enorm_sq_diagonalOp_pow (ha : ∀ i, 0 ≤ a i) (x : diagonalSpace a) (k : ℕ) :
    ‖diagonalInclusion a ((diagonalOp a ^ k) x)‖ₑ ^ 2 =
      ∑' i, ENNReal.ofReal (a i ^ (2 * k)) * ‖coeff x i‖ₑ ^ 2 := by
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun i => ?_
  change ‖coeff _ i‖ₑ ^ 2 = _
  have h1 := ha i
  rw [coeff_diagonalOp_pow, eNorm_mul, mul_pow, ← ofReal_norm (((a i) ^ k : ℝ) : ℂ),
    Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
    mul_comm k 2]

/-- **A criterion for convergence in `V`**: all the sums `∑ᵢ (1 + aᵢ)²ᵏ |uᵢ - xᵢ|²` tend to `0`. -/
theorem tendsto_of_powerSum_sub [Countable κ] (ha : ∀ i, 0 ≤ a i) {β : Type*} {l : Filter β}
    {u : β → diagonalSpace a} {x : diagonalSpace a}
    (hu : ∀ k, Tendsto (fun b => powerSum a k (coeff (u b - x))) l (𝓝 0)) :
    Tendsto u l (@nhds _ (diagonalTopology a) x) := by
  rw [tendsto_topology_iff]
  intro A hA
  obtain ⟨k, D, hD, hk⟩ := (isFullGenerator_diagonal ha).exists_norm_le_pow isStateSpace_diagonal hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun b => ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) (u b - x))‖) l
      (𝓝 0) := by
    have h2 := hu k
    simp only [← enorm_sq_one_add_pow ha] at h2
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h4
    refine h4.congr fun b => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _)]
  have h2 := h1.const_mul D
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) h2
  rw [← map_sub, ← map_sub]
  exact hk _

end diagonalSpace

namespace FreeField

open Occupation diagonalSpace

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h]

/-! ### The fibres of a state -/

omit [IsBoundedBelow h] in
/-- `∑ₙ w(n) ∑ⱼ gⱼ (nⱼ + 1) |ψ(n + δⱼ)|² ≤ ∑ₘ w(m) (∑ⱼ gⱼ mⱼ) |ψ(m)|²`, if `w` grows with the
occupation numbers. -/
lemma tsum_fibre_le {g : ι → ℝ} (hg : ∀ j, 0 ≤ g j) {w : (ι →₀ ℕ) → ℝ≥0∞}
    (hw : ∀ n j, w n ≤ w (n + single j 1)) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' n, w n * ∑' j, ENNReal.ofReal (g j) *
        ‖((√((n j : ℝ) + 1) : ℝ) : ℂ) * ψ (n + single j 1)‖ₑ ^ 2 ≤
      ∑' m, w m * (ENNReal.ofReal (weight g m) * ‖ψ m‖ₑ ^ 2) := by
  let F : (ι →₀ ℕ) → ι → ℝ≥0∞ := fun m j => w m * (ENNReal.ofReal (m j * g j) * ‖ψ m‖ₑ ^ 2)
  calc _ ≤ ∑' n, ∑' j, F (n + single j 1) j := by
        refine tsum_le_tsum fun n => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun j => ?_
        have h1 : ((n + single j 1 : ι →₀ ℕ) j : ℝ) = (n j : ℝ) + 1 := by simp
        simp only [F, h1]
        rw [eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity), ← mul_assoc (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul (hg j), mul_comm (g j)]
        exact mul_le_mul_left (hw n j) _
    _ = ∑' m, ∑' j, F m j := tsum_add_single F fun m j h => by simp [F, h]
    _ = _ := by
        refine tsum_congr fun m => ?_
        simp only [F]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        congr 2
        rw [tsum_eq_sum (s := m.support) fun j hj => by
          rw [Finsupp.notMem_support_iff.1 hj]; simp]
        rw [weight_eq_sum_support, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (hg j)]

/-- `hⱼ ≤ D(m)` if there is a particle in the mode `j`. -/
lemma le_fockValue_of_ne_zero {m : ι →₀ ℕ} {j : ι} (hj : m j ≠ 0) : h j ≤ fockValue h m := by
  rw [← sub_single_add hj, fockValue, map_add, weight_single_one]
  exact le_add_of_nonneg_left (fockValue_nonneg _)

lemma weight_one_add_pow_le (k : ℕ) (m : ι →₀ ℕ) :
    weight (fun j => (1 + h j) ^ (2 * k)) m ≤ m.degree * (1 + fockValue h m) ^ (2 * k) := by
  rw [weight_eq_sum_support, degree_apply, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 := pos h j
  exact pow_le_pow_left₀ (by linarith)
    (add_le_add_right (le_fockValue_of_ne_zero (Finsupp.mem_support_iff.1 hj)) 1) _

/-- `∑ⱼ mⱼ hⱼᵏ ≤ (∑ⱼ mⱼ hⱼ)ᵏ` for `k ≥ 1`. -/
lemma weight_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ι →₀ ℕ) :
    weight (fun j => h j ^ k) m ≤ fockValue h m ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', fockValue, weight_eq_sum_support, weight_eq_sum_support, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := pos h j
  rw [pow_succ', ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← weight_eq_sum_support]
  exact pow_le_pow_left₀ h1.le (le_fockValue_of_ne_zero (Finsupp.mem_support_iff.1 hj)) _

lemma le_weight_fockValue (k : ℕ) (n : ι →₀ ℕ) (j : ι) :
    ENNReal.ofReal ((1 + fockValue h n) ^ (2 * k)) ≤
      ENNReal.ofReal ((1 + fockValue h (n + single j 1)) ^ (2 * k)) := by
  have h1 := (isFieldBound_fockValue (h := h)).le_add_single n j
  have h2 := fockValue_nonneg (h := h) n
  gcongr

variable (h) in
/-- One constant for all powers: the sums over the fibres are bounded by the powers of `1 + D`. -/
lemma exists_tsum_powerSum_fibre_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r k : ℕ) (ψ : (ι →₀ ℕ) → ℂ),
    ∑' n, ENNReal.ofReal ((1 + fockValue h n) ^ (2 * r)) *
        powerSum h k (fun j => ((√((n j : ℝ) + 1) : ℝ) : ℂ) * ψ (n + single j 1)) ≤
      ENNReal.ofReal C * powerSum (fockValue h) (r + k + 1) ψ := by
  obtain ⟨C, hC, hn⟩ := (isFieldBound_fockValue (h := h)).exists_tsum_degree_le
  refine ⟨C, hC, fun r k ψ => (tsum_fibre_le (fun j => ?_)
    (le_weight_fockValue r) ψ).trans (le_trans (tsum_le_tsum fun m => ?_) (hn (r + k) ψ))⟩
  · have := pos h j
    positivity
  · have h1 := fockValue_nonneg (h := h) m
    have h2 := weight_one_add_pow_le (h := h) k m
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [show (m.degree : ℝ≥0∞) + 1 = ENNReal.ofReal ((m.degree : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + fockValue h m) ^ (2 * r) * weight (fun j => (1 + h j) ^ (2 * k)) m
        ≤ (1 + fockValue h m) ^ (2 * r) * (m.degree * (1 + fockValue h m) ^ (2 * k)) := by gcongr
      _ = (1 + fockValue h m) ^ (2 * (r + k)) * m.degree := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The fibre** of the state `ψ` over the occupation numbers `n`: the one-particle state with the
amplitudes `√(nⱼ + 1) ψ(n + δⱼ)`. -/
def fibre (n : ι →₀ ℕ) : FockSpace h →ₗ[ℂ] OneParticle h where
  toFun ψ := mk (fun j => (pos h j).le)
    (fun j => ((√((n j : ℝ) + 1) : ℝ) : ℂ) * coeff ψ (n + single j 1)) fun k => by
      obtain ⟨C, -, hC⟩ := exists_tsum_powerSum_fibre_le h
      have h1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (powerSum_ne_top fockValue_nonneg ψ _)) (hC 0 k (coeff ψ))
      have h2 := _root_.ne_top_of_tsum_ne_top h1 n
      simpa using h2
  map_add' ψ φ := by
    ext j
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk, coeff_add, mul_add]
  map_smul' c ψ := by
    ext j
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_smul, coeff_mk]
    ring

@[simp] lemma coeff_fibre (n : ι →₀ ℕ) (ψ : FockSpace h) (j : ι) :
    coeff (fibre n ψ) j = ((√((n j : ℝ) + 1) : ℝ) : ℂ) * coeff ψ (n + single j 1) := by
  simp only [fibre, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-! ### The operator `a(T)` -/

variable [Countable ι]

/-- **The annihilation operator `a(T)`** for a continuous functional `T` on the one-particle states:
`(a(T) ψ)(n) = T(ψ_n)` with the fibre `ψ_n` of `ψ`. For `T(f) = ∑ⱼ conj (ζⱼ) fⱼ` it is
`a(ζ) = ∑ⱼ conj (ζⱼ) aⱼ`, see `hasSum_annihilationDist`. -/
def annihilationDist (T : OneParticle h →ₗ[ℂ] ℂ)
    (hT : letI := diagonalTopology h; Continuous T) : Module.End ℂ (FockSpace h) where
  toFun ψ := mk fockValue_nonneg (fun n => T (fibre n ψ)) fun r => by
    obtain ⟨k, C, hC, hk⟩ := exists_enorm_sq_le (fun j => (pos h j).le) hT
    obtain ⟨C', -, hC'⟩ := exists_tsum_powerSum_fibre_le h
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (powerSum_ne_top fockValue_nonneg ψ _))) (le_trans ?_ (mul_le_mul_right (hC' r k _) C))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => (mul_le_mul_right (hk _) _).trans (le_of_eq ?_)
    rw [mul_left_comm, show coeff (fibre n ψ) = _ from funext (coeff_fibre n ψ)]
  map_add' ψ φ := by
    ext n
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk, map_add, map_add]
  map_smul' c ψ := by
    ext n
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_mk, map_smul, map_smul, smul_eq_mul]

variable {T : OneParticle h →ₗ[ℂ] ℂ} (hT : letI := diagonalTopology h; Continuous T)

@[simp] lemma coeff_annihilationDist (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (annihilationDist T hT ψ) n = T (fibre n ψ) := by
  simp only [annihilationDist, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

variable (h) in
/-- The bound of `a(T)` in the powers of `D`, with a constant that does not depend on `T`. -/
lemma exists_powerSum_annihilationDist_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : OneParticle h →ₗ[ℂ] ℂ)
    (hT : letI := diagonalTopology h; Continuous T) (K : ℝ≥0∞) (k : ℕ),
      (∀ f, ‖T f‖ₑ ^ 2 ≤ K * powerSum h k (coeff f)) → ∀ (r : ℕ) (ψ : FockSpace h),
        powerSum (fockValue h) r (coeff (annihilationDist T hT ψ)) ≤
          K * (ENNReal.ofReal C * powerSum (fockValue h) (r + k + 1) (coeff ψ)) := by
  obtain ⟨C, hC, hC'⟩ := exists_tsum_powerSum_fibre_le h
  refine ⟨C, hC, fun T hT K k hK r ψ => le_trans ?_ (mul_le_mul_right (hC' r k _) K)⟩
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [coeff_annihilationDist, mul_left_comm]
  refine mul_le_mul_right ((hK _).trans (le_of_eq ?_)) _
  rw [show coeff (fibre n ψ) = _ from funext (coeff_fibre n ψ)]

/-- **`a(T)` is continuous on `V`.** -/
theorem continuous_annihilationDist :
    Continuous[fockTopology h, fockTopology h] (annihilationDist T hT) := by
  obtain ⟨k, K, hK, hk⟩ := exists_enorm_sq_le (fun j => (pos h j).le) hT
  obtain ⟨C, hC, hC'⟩ := exists_powerSum_annihilationDist_le h
  refine continuous_of_powerSum_le fockValue_nonneg fun r => ⟨r + k + 1, K.toReal * C, fun ψ => ?_⟩
  refine (hC' T hT K k hk r ψ).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK, mul_assoc]

/-- `a(T)` from a bound of `T` by a power of `h`. -/
lemma enorm_annihilationDist_sq_le_of_bound {K : ℝ≥0∞} {k : ℕ} (hk : 1 ≤ k)
    (hK : ∀ f, ‖T f‖ₑ ^ 2 ≤ K * ∑' j, ENNReal.ofReal (h j ^ (2 * k)) * ‖coeff f j‖ₑ ^ 2)
    (ψ : FockSpace h) : ‖incl h (annihilationDist T hT ψ)‖ₑ ^ 2 ≤
      K * ‖incl h ((fockOp h ^ k) ψ)‖ₑ ^ 2 := by
  have h1 := tsum_fibre_le (g := fun j => h j ^ (2 * k)) (fun j => (pow_pos (pos h j) _).le)
    (w := fun _ => 1) (fun _ _ => le_rfl) (coeff ψ)
  simp only [one_mul] at h1
  rw [enorm_sq_diagonalOp_pow fockValue_nonneg, enorm_sq_eq_tsum]
  refine le_trans ?_ (mul_le_mul_right (h1.trans (tsum_le_tsum fun m => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (weight_pow_le (h := h) (by omega : 1 ≤ 2 * k) m)) _)) K)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  change ‖coeff _ n‖ₑ ^ 2 ≤ _
  rw [coeff_annihilationDist]
  refine (hK _).trans (le_of_eq ?_)
  simp only [coeff_fibre]

/-- **Proposition 25 (1), Eq. (28)**: `‖a(ζ) ψ‖ ≤ ‖h⁻ᵏ ζ‖ ‖Dᵏ ψ‖` for `k ≥ 1`, where
`‖h⁻ᵏ ζ‖² = ∑ⱼ hⱼ⁻²ᵏ |ζⱼ|²` and `|ζⱼ| = |T(eⱼ)|`. -/
theorem enorm_annihilationDist_sq_le {k : ℕ} (hk : 1 ≤ k) (ψ : FockSpace h) :
    ‖incl h (annihilationDist T hT ψ)‖ₑ ^ 2 ≤
      (∑' j, ENNReal.ofReal (h j ^ (2 * k))⁻¹ * ‖T (mode h j)‖ₑ ^ 2) *
        ‖incl h ((fockOp h ^ k) ψ)‖ₑ ^ 2 :=
  enorm_annihilationDist_sq_le_of_bound hT hk (fun f => by
    rw [← (hasSum_apply_basisState (fun j => (pos h j).le) hT f).tsum_eq]
    exact (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans
      (sq_tsum_enorm_mul_le (fun j => pow_pos (pos h j) _) _ _)) ψ

/-! ### The series -/

/-- The part of `T` on the modes outside of the finite set `s`. -/
def tailFunctional (T : OneParticle h →ₗ[ℂ] ℂ) (s : Finset ι) : OneParticle h →ₗ[ℂ] ℂ where
  toFun f := T f - ∑ j ∈ s, T (mode h j) * coeff f j
  map_add' f g := by
    simp only [map_add, coeff_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [map_smul, coeff_smul, RingHom.id_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

omit [IsBoundedBelow h] [Countable ι] in
lemma tailFunctional_apply (s : Finset ι) (f : OneParticle h) :
    tailFunctional T s f = T f - ∑ j ∈ s, T (mode h j) * coeff f j := rfl

/-- The bound of the tail of `T`. -/
def tailSum (T : OneParticle h →ₗ[ℂ] ℂ) (k : ℕ) (s : Finset ι) : ℝ≥0∞ :=
  ∑' j : {j // j ∉ s}, ENNReal.ofReal ((1 + h j) ^ (2 * k))⁻¹ * ‖T (mode h j)‖ₑ ^ 2

include hT in
lemma enorm_tailFunctional_sq_le (k : ℕ) (s : Finset ι) (f : OneParticle h) :
    ‖tailFunctional T s f‖ₑ ^ 2 ≤ tailSum T k s * powerSum h k (coeff f) := by
  have h1 := hasSum_apply_basisState (fun j => (pos h j).le) hT f
  have h2 := (s.hasSum_compl_iff.2 (by rwa [sub_add_cancel] :
    HasSum _ (T f - ∑ j ∈ s, T (mode h j) * coeff f j + ∑ j ∈ s, T (mode h j) * coeff f j)))
  rw [tailFunctional_apply, ← h2.tsum_eq]
  refine (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans ((sq_tsum_enorm_mul_le
    (w := fun j : {j // j ∉ s} => (1 + h j) ^ (2 * k))
    (fun j => one_add_pow_pos (fun j => (pos h j).le) k (j : ι)) _ _).trans
      (mul_le_mul_right ?_ _))
  exact _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun j => ENNReal.ofReal ((1 + h j) ^ (2 * k)) * ‖coeff f j‖ₑ ^ 2

include hT in
lemma exists_tendsto_tailSum : ∃ k, Tendsto (tailSum T k) atTop (𝓝 0) ∧
    ∀ s, tailSum T k s ≠ ⊤ := by
  obtain ⟨k, hk⟩ := exists_dualSum_ne_top (fun j => (pos h j).le) hT
  refine ⟨k, ENNReal.tendsto_tsum_compl_atTop_zero hk, fun s => ne_top_of_le_ne_top hk ?_⟩
  exact _root_.tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun j => ENNReal.ofReal ((1 + h j) ^ (2 * k))⁻¹ * ‖T (mode h j)‖ₑ ^ 2

include hT in
lemma continuous_tailFunctional (s : Finset ι) :
    letI := diagonalTopology h; Continuous (tailFunctional T s) := by
  obtain ⟨k, -, hk⟩ := exists_tendsto_tailSum hT
  exact continuous_functional_of_le (fun j => (pos h j).le) (hk s) k
    (enorm_tailFunctional_sq_le hT k s)

/-- `a(T) = ∑_{j ∈ s} T(eⱼ) aⱼ + a(Tₛ)` with the tail `Tₛ` of `T`. -/
lemma annihilationDist_eq_sum_add (s : Finset ι) (ψ : FockSpace h) :
    annihilationDist T hT ψ = ∑ j ∈ s, T (mode h j) • annihilation (mode h j) ψ +
      annihilationDist _ (continuous_tailFunctional hT s) ψ := by
  ext n
  rw [coeff_add, coeff_sum, coeff_annihilationDist, coeff_annihilationDist, tailFunctional_apply]
  have h1 : ∀ j, coeff (T (mode h j) • annihilation (mode h j) ψ) n =
      T (mode h j) * coeff (fibre n ψ) j := fun j => by
    rw [coeff_smul, coeff_annihilation_mode, coeff_fibre]
  simp only [h1]
  ring

/-- **Proposition 25 (1): the series `a(ζ) ψ = ∑ⱼ conj (ζⱼ) aⱼ ψ` converges in `V`**, with
`conj (ζⱼ) = T(eⱼ)`. -/
theorem hasSum_annihilationDist (ψ : FockSpace h) :
    letI := fockTopology h
    HasSum (fun j => T (mode h j) • annihilation (mode h j) ψ) (annihilationDist T hT ψ) := by
  obtain ⟨k, hk0, hk⟩ := exists_tendsto_tailSum hT
  obtain ⟨C, hC, hC'⟩ := exists_powerSum_annihilationDist_le h
  refine tendsto_of_powerSum_sub fockValue_nonneg fun r => ?_
  have h1 : ∀ s : Finset ι, powerSum (fockValue h) r (coeff
      (∑ j ∈ s, T (mode h j) • annihilation (mode h j) ψ - annihilationDist T hT ψ)) ≤
        tailSum T k s * (ENNReal.ofReal C * powerSum (fockValue h) (r + k + 1) (coeff ψ)) :=
    fun s => by
      refine le_trans (le_of_eq ?_) (hC' _ (continuous_tailFunctional hT s) _ k
        (enorm_tailFunctional_sq_le hT k s) r ψ)
      refine tsum_congr fun n => ?_
      rw [annihilationDist_eq_sum_add hT s ψ, coeff_sub, coeff_add, sub_add_cancel_left, eNorm_neg]
  have h2 := ENNReal.Tendsto.mul_const hk0 (b := ENNReal.ofReal C *
    powerSum (fockValue h) (r + k + 1) (coeff ψ)) (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (powerSum_ne_top fockValue_nonneg ψ _)))
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1

end FreeField

end QuantumEnsembles
