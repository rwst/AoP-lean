/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Diagonal
public import ForMathlib.Analysis.InnerProductSpace.l2Space
public import SchwartzEnsembles.QuantumVectorSpace.AddObservables
public import SchwartzEnsembles.QuantumVectorSpace.FiniteEntropy
public import SchwartzEnsembles.QuantumVectorSpace.Subspace

/-!
# The quantum vector space of a diagonal observable

Let `K` be an observable with an orthonormal basis of eigenstates `|i⟩`, `i ∈ κ`, and with the
eigenvalues `a i ≥ 0`. States are given by their amplitudes `ψ i`, so the Hilbert space is `ℓ²(κ)`.
This file studies the quantum vector space `V` of the states on which all powers of `K` are finite
(`diagonalSpace a`), with the defining observable `K`:

`ψ ∈ V` iff `∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|² < ∞` for every `k`.

It is the space `powerSpace` of the diagonal operator. The general results take a simple form here:
an element is determined by its amplitudes, and maps can be defined and estimated by them.

## Main definitions

* `diagonalSpace a`, `diagonalInclusion a`, `diagonalOp a`: the space `V`, `V → ℓ²(κ)`, and `K`;
* `diagonalSpace.coeff`, `diagonalSpace.mk`: the amplitudes of a state, and the state with given
  amplitudes;
* `powerSum a k ψ = ∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²`.

## Main results

* `isStateSpace_diagonal`: `V` is a quantum vector space;
* `isFullGenerator_diagonal`: `1 + K` is a full generator: its powers generate the topology, and
  `V` contains every state on which all of them are finite;
* `continuous_of_powerSum_le`: a map is continuous if it is bounded in the sums `powerSum`;
* `tendsto_sum_basisState`: every `ψ ∈ V` is the limit in `V` of its partial sums;
* `forall_entropy_ne_top_diagonal_iff`: all ensembles over `V` have finite entropy iff the logarithm
  of the number of the `aᵢ ≤ E` is bounded by a power of `E`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {κ : Type u} (a : κ → ℝ)

/-- The states on which all powers of the diagonal observable with the values `a` are finite. -/
abbrev diagonalSpace : Submodule ℂ (ℕ → ℓ²(κ, ℂ)) := powerSpace (lp.diagonal a)

/-- The inclusion `V → ℓ²(κ)`. -/
abbrev diagonalInclusion : diagonalSpace a →ₗ[ℂ] ℓ²(κ, ℂ) := powerInclusion (lp.diagonal a)

/-- The diagonal observable on `V`. -/
abbrev diagonalOp : Module.End ℂ (diagonalSpace a) := powerShift (lp.diagonal a)

/-- The orthonormal basis of the states `|i⟩` of `ℓ²(κ)`. -/
def diagonalBasis (κ : Type u) : HilbertBasis κ ℂ ℓ²(κ, ℂ) := .ofRepr (.refl ℂ _)

lemma diagonalBasis_apply [DecidableEq κ] (i : κ) :
    diagonalBasis κ i = lp.single 2 i (1 : ℂ) := by
  have h := (diagonalBasis κ).repr_self i
  exact h

lemma inner_diagonalBasis (i : κ) (x : ℓ²(κ, ℂ)) : ⟪diagonalBasis κ i, x⟫_ℂ = x i :=
  ((diagonalBasis κ).repr_apply_apply x i).symm

/-- `∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²`, the mean of `(1 + K)²ᵏ`. -/
def powerSum (k : ℕ) (ψ : κ → ℂ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((1 + a i) ^ (2 * k)) * ‖ψ i‖ₑ ^ 2

variable {a}

lemma enorm_sq_eq_tsum (x : ℓ²(κ, ℂ)) : ‖x‖ₑ ^ 2 = ∑' i, ‖x i‖ₑ ^ 2 := by
  rw [← tsum_enorm_inner_sq (diagonalBasis κ) x]
  simp only [inner_diagonalBasis]

lemma memℓp_two_iff {ψ : κ → ℂ} : Memℓp ψ 2 ↔ ∑' i, ‖ψ i‖ₑ ^ 2 ≠ ⊤ := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [summable_iff_tsum_ofReal_ne_top fun i => sq_nonneg _]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace diagonalSpace

/-- The amplitude `ψ i` of a state `ψ ∈ V`. -/
def coeff (x : diagonalSpace a) (i : κ) : ℂ := diagonalInclusion a x i

@[simp] lemma coeff_add (x y : diagonalSpace a) (i : κ) : coeff (x + y) i = coeff x i + coeff y i :=
  rfl

@[simp] lemma coeff_smul (c : ℂ) (x : diagonalSpace a) (i : κ) : coeff (c • x) i = c * coeff x i :=
  rfl

@[simp] lemma coeff_zero (i : κ) : coeff (0 : diagonalSpace a) i = 0 := rfl

@[simp] lemma coeff_neg (x : diagonalSpace a) (i : κ) : coeff (-x) i = -coeff x i := rfl

@[simp] lemma coeff_sub (x y : diagonalSpace a) (i : κ) : coeff (x - y) i = coeff x i - coeff y i :=
  rfl

lemma coeff_sum {β : Type*} (s : Finset β) (x : β → diagonalSpace a) (i : κ) :
    coeff (∑ b ∈ s, x b) i = ∑ b ∈ s, coeff (x b) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, coeff_add, ih]

lemma val_succ (x : diagonalSpace a) (k : ℕ) (i : κ) : x.1 (k + 1) i = a i * x.1 k i := by
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (x.2 k)
  simp only at hy hy'
  rw [← hy, ← hy', lp.diagonal_apply]
  rfl

lemma val_eq (x : diagonalSpace a) (k : ℕ) (i : κ) : x.1 k i = (a i : ℂ) ^ k * coeff x i := by
  induction k with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ k ih => rw [val_succ, ih, pow_succ']; ring

@[simp] lemma coeff_diagonalOp (x : diagonalSpace a) (i : κ) :
    coeff (diagonalOp a x) i = a i * coeff x i := by
  have h := val_eq x 1 i
  rw [pow_one] at h
  exact h

lemma coeff_one_add_pow (x : diagonalSpace a) (k : ℕ) (i : κ) :
    coeff (((1 + diagonalOp a) ^ k) x) i = ((1 + a i : ℝ) : ℂ) ^ k * coeff x i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.add_apply, coeff_add, coeff_diagonalOp,
      one_apply_eq_self]
    push_cast
    ring

@[ext] lemma ext {x y : diagonalSpace a} (h : ∀ i, coeff x i = coeff y i) : x = y :=
  Subtype.ext <| funext fun k => lp.ext <| funext fun i => by rw [val_eq, val_eq, h]

lemma enorm_sq_one_add_pow (ha : ∀ i, 0 ≤ a i) (x : diagonalSpace a) (k : ℕ) :
    ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) x)‖ₑ ^ 2 = powerSum a k (coeff x) := by
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun i => ?_
  change ‖coeff _ i‖ₑ ^ 2 = _
  have h0 : 0 ≤ 1 + a i := by linarith [ha i]
  rw [coeff_one_add_pow, eNorm_mul, eNorm_pow, mul_pow, ← pow_mul, mul_comm k 2,
    ENNReal.ofReal_pow h0, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0]

/-- The sums `∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²` of a state of `V` are finite. -/
lemma powerSum_ne_top (ha : ∀ i, 0 ≤ a i) (x : diagonalSpace a) (k : ℕ) :
    powerSum a k (coeff x) ≠ ⊤ := by
  rw [← enorm_sq_one_add_pow ha]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- The state with the amplitudes `ψ`, if all sums `∑ᵢ (1 + aᵢ)²ᵏ |ψᵢ|²` are finite. -/
def mk (ha : ∀ i, 0 ≤ a i) (ψ : κ → ℂ) (hψ : ∀ k, powerSum a k ψ ≠ ⊤) : diagonalSpace a :=
  have key : ∀ k : ℕ, Memℓp (fun i => (a i : ℂ) ^ k * ψ i) 2 := fun k => by
    refine memℓp_two_iff.2 (ne_top_of_le_ne_top (hψ k) (tsum_le_tsum fun i => ?_))
    rw [eNorm_mul, eNorm_pow, mul_pow, ← pow_mul, mul_comm k 2, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (ha i), ← ENNReal.ofReal_pow (ha i)]
    gcongr
    exacts [ha i, by linarith]
  ⟨fun k => ⟨_, key k⟩, fun k => (LinearPMap.mem_graph_iff _).2
    ⟨⟨⟨_, key k⟩, by
        change Memℓp (fun i => (a i : ℂ) * ((a i : ℂ) ^ k * ψ i)) 2
        convert key (k + 1) using 2 with i
        rw [pow_succ']; ring⟩, rfl, lp.ext <| funext fun i => by
        change (a i : ℂ) * ((a i : ℂ) ^ k * ψ i) = (a i : ℂ) ^ (k + 1) * ψ i
        rw [pow_succ']; ring⟩⟩

@[simp] lemma coeff_mk (ha : ∀ i, 0 ≤ a i) (ψ : κ → ℂ) (hψ : ∀ k, powerSum a k ψ ≠ ⊤) (i : κ) :
    coeff (mk ha ψ hψ) i = ψ i := by
  change (a i : ℂ) ^ 0 * ψ i = ψ i
  rw [pow_zero, one_mul]

/-- **`V` in terms of the amplitudes.** -/
theorem exists_coeff_eq_iff (ha : ∀ i, 0 ≤ a i) (ψ : κ → ℂ) :
    (∃ x : diagonalSpace a, coeff x = ψ) ↔ ∀ k, powerSum a k ψ ≠ ⊤ :=
  ⟨fun ⟨x, hx⟩ k => hx ▸ powerSum_ne_top ha x k, fun h => ⟨mk ha ψ h, funext (coeff_mk ha ψ h)⟩⟩

/-- For `x ≥ 0`: `(1 + x)ᵏ ≤ 2ᵏ (1 + xᵏ)`. -/
lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  rcases le_total x 1 with h | h
  · have h1 : (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    nlinarith [pow_nonneg hx k, pow_pos (two_pos : (0 : ℝ) < 2) k]
  · have h1 : (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    rw [mul_pow] at h1
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

/-- **`V` in terms of the amplitudes**, with the powers of `K` itself: `ψ` is in `V` iff
`∑ᵢ aᵢ²ᵏ |ψᵢ|² < ∞` for every `k`. -/
theorem exists_coeff_eq_iff_pow (ha : ∀ i, 0 ≤ a i) (ψ : κ → ℂ) :
    (∃ x : diagonalSpace a, coeff x = ψ) ↔
      ∀ k : ℕ, ∑' i, ENNReal.ofReal (a i ^ (2 * k)) * ‖ψ i‖ₑ ^ 2 ≠ ⊤ := by
  rw [exists_coeff_eq_iff ha]
  refine ⟨fun h k => ne_top_of_le_ne_top (h k) (tsum_le_tsum fun i => ?_), fun h k => ?_⟩
  · gcongr
    exacts [ha i, by linarith]
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ (2 * k)))
      (ENNReal.add_ne_top.2 ⟨h 0, h k⟩)) ?_
    rw [← _root_.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (pow_nonneg (ha i) _) (pow_nonneg (ha i) _),
      ← ENNReal.ofReal_mul (pow_nonneg zero_le_two _), mul_zero, pow_zero]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_add_pow_le (ha i) _)) _

lemma inner_eq_tsum (x y : diagonalSpace a) :
    ⟪diagonalInclusion a x, diagonalInclusion a y⟫_ℂ =
      ∑' i, (starRingEnd ℂ) (coeff x i) * coeff y i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => RCLike.inner_apply' _ _

/-- The mean `⟨ψ, K ψ⟩ = ∑ᵢ aᵢ |ψᵢ|²`. -/
lemma hasSum_inner_diagonalOp (x : diagonalSpace a) : HasSum (fun i => a i * ‖coeff x i‖ ^ 2)
    (⟪diagonalInclusion a x, diagonalInclusion a (diagonalOp a x)⟫_ℂ).re := by
  refine ((lp.hasSum_inner (𝕜 := ℂ) (diagonalInclusion a x)
    (diagonalInclusion a (diagonalOp a x))).mapL Complex.reCLM).congr_fun fun i => ?_
  change _ = (⟪coeff x i, coeff (diagonalOp a x) i⟫_ℂ).re
  have h1 : ⟪coeff x i, coeff (diagonalOp a x) i⟫_ℂ = ((a i * ‖coeff x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [coeff_diagonalOp, RCLike.inner_apply', mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h1, Complex.ofReal_re]

end diagonalSpace

open diagonalSpace

lemma powerSum_mono_right (ha : ∀ i, 0 ≤ a i) {k l : ℕ} (hkl : k ≤ l) (ψ : κ → ℂ) :
    powerSum a k ψ ≤ powerSum a l ψ :=
  tsum_le_tsum fun i => by
    gcongr
    linarith [ha i]

lemma isEigenbasis_diagonal : (lp.diagonal a : ℓ²(κ, ℂ) →ₗ.[ℂ] ℓ²(κ, ℂ)).IsEigenbasis
    (diagonalBasis κ) a := fun i => by
  classical
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨_, lp.single_mem_diagonalDomain a i 1⟩, (diagonalBasis_apply i).symm, ?_⟩
  rw [lp.diagonal_single, diagonalBasis_apply, ← lp.single_smul, smul_eq_mul]

variable (a) in
/-- The basis state `|i⟩`, as an element of `V`. -/
def basisState (i : κ) : diagonalSpace a :=
  (exists_powerInclusion_eq_eigenvector (isEigenbasis_diagonal (a := a)) i).choose

lemma diagonalInclusion_basisState (i : κ) :
    diagonalInclusion a (basisState a i) = diagonalBasis κ i :=
  (exists_powerInclusion_eq_eigenvector (isEigenbasis_diagonal (a := a)) i).choose_spec.1

lemma coeff_basisState [DecidableEq κ] (i l : κ) :
    coeff (basisState a i) l = if l = i then 1 else 0 := by
  rw [coeff, diagonalInclusion_basisState, diagonalBasis_apply, lp.single_apply, Pi.single_apply]

lemma denseRange_diagonalInclusion : DenseRange (diagonalInclusion a) :=
  denseRange_powerInclusion isEigenbasis_diagonal

variable [Countable κ]

/-- **`V` is a quantum vector space** with the defining observable `K`. -/
theorem isStateSpace_diagonal :
    IsStateSpace (diagonalInclusion a) fun _ : Unit => diagonalOp a := by
  have := UniformSpace.secondCountable_of_separable ℓ²(κ, ℂ)
  exact isStateSpace_powerSpace (lp.isSelfAdjoint_diagonal _).isClosed
    (lp.isFormalAdjoint_diagonal _) denseRange_diagonalInclusion

omit [Countable κ] in
lemma one_add_mem_algebra : 1 + diagonalOp a ∈ algebra fun _ : Unit => diagonalOp a :=
  add_mem (one_mem _) (Algebra.subset_adjoin ⟨(), rfl⟩)

lemma inner_diagonalOp (x y : diagonalSpace a) :
    ⟪diagonalInclusion a (diagonalOp a x), diagonalInclusion a y⟫_ℂ =
      ⟪diagonalInclusion a x, diagonalInclusion a (diagonalOp a y)⟫_ℂ :=
  isStateSpace_diagonal.inner_obs () x y

lemma inner_one_add_diagonalOp (x y : diagonalSpace a) :
    ⟪diagonalInclusion a ((1 + diagonalOp a) x), diagonalInclusion a y⟫_ℂ =
      ⟪diagonalInclusion a x, diagonalInclusion a ((1 + diagonalOp a) y)⟫_ℂ := by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
    inner_diagonalOp, one_apply_eq_self, one_apply_eq_self]

lemma isEigenbasis_closureOp_diagonalOp :
    (closureOp (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a)).IsEigenbasis
      (diagonalBasis κ) a := fun i => by
  obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector (isEigenbasis_diagonal (a := a)) i
  have h1 := mem_graph_closureOp isStateSpace_diagonal (Algebra.subset_adjoin ⟨(), rfl⟩) x
  have h2 := hxk 1
  rw [pow_one, pow_one] at h2
  rwa [hx, h2] at h1

lemma isEigenbasis_closureOp_one_add :
    (closureOp (diagonalInclusion a) (diagonalInclusion a ∘ₗ (1 + diagonalOp a))).IsEigenbasis
      (diagonalBasis κ) (fun i => 1 + a i) := fun i => by
  obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector (isEigenbasis_diagonal (a := a)) i
  have h1 := mem_graph_closureOp isStateSpace_diagonal one_add_mem_algebra x
  have h2 := hxk 1
  rw [pow_one, pow_one] at h2
  rw [LinearMap.add_apply, map_add, h2, one_apply_eq_self, hx] at h1
  have h3 : ((1 + a i : ℝ) : ℂ) • diagonalBasis κ i =
      diagonalBasis κ i + (a i : ℂ) • diagonalBasis κ i := by
    push_cast
    rw [add_smul, one_smul]
  exact h3 ▸ h1

/-- **`K` is a generator**: its closure is self-adjoint. -/
theorem isSelfAdjoint_diagonalOp :
    IsSelfAdjoint (closureOp (diagonalInclusion a) (diagonalInclusion a ∘ₗ diagonalOp a)) :=
  isSelfAdjoint_closureOp_of_isEigenbasis denseRange_diagonalInclusion inner_diagonalOp
    isEigenbasis_closureOp_diagonalOp

omit [Countable κ] in
/-- `K` and `1 + K` generate the same topology. -/
lemma powersGenerate_one_add :
    PowersGenerate (diagonalInclusion a) (fun _ : Unit => diagonalOp a) (1 + diagonalOp a) := by
  have h1 : 1 + diagonalOp a ∈ algebra fun _ : Unit => 1 + diagonalOp a :=
    Algebra.subset_adjoin ⟨(), rfl⟩
  refine le_antisymm (topology_le_of_mem_algebra fun _ => one_add_mem_algebra)
    (topology_le_of_mem_algebra fun _ => ?_)
  have h2 := add_mem h1 (Subalgebra.neg_mem _ (one_mem (algebra fun _ : Unit => 1 + diagonalOp a)))
  have h3 : 1 + diagonalOp a + -1 = diagonalOp a := by abel
  rw [h3] at h2
  exact h2

/-- **`1 + K` is a full generator of `V`**: it is a generator with `1 + K ≥ 1`, its powers generate
the topology, and `V` contains every state on which all of them are finite. -/
theorem isFullGenerator_diagonal (ha : ∀ i, 0 ≤ a i) :
    IsFullGenerator (diagonalInclusion a) (fun _ : Unit => diagonalOp a) (1 + diagonalOp a) where
  mem_algebra := one_add_mem_algebra
  symm := inner_one_add_diagonalOp
  sq_norm_le x := by
    have h2 : 0 ≤ (⟪diagonalInclusion a x, diagonalInclusion a (diagonalOp a x)⟫_ℂ).re :=
      (hasSum_inner_diagonalOp x).nonneg fun i => mul_nonneg (ha i) (sq_nonneg _)
    rw [LinearMap.add_apply, map_add, inner_add_right, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, Complex.add_re]
    have h3 : (((‖diagonalInclusion a x‖ : ℝ) : ℂ) ^ 2).re = ‖diagonalInclusion a x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact h3.symm.le.trans (le_add_of_nonneg_right h2)
  isSelfAdjoint := isSelfAdjoint_closureOp_of_isEigenbasis denseRange_diagonalInclusion
    inner_one_add_diagonalOp isEigenbasis_closureOp_one_add
  powersGenerate := powersGenerate_one_add
  exists_eq := exists_eq_of_powerSpace isStateSpace_diagonal one_add_mem_algebra
    inner_one_add_diagonalOp powersGenerate_one_add isEigenbasis_closureOp_one_add
    fun i => ⟨_, diagonalInclusion_basisState i⟩

/-- **A criterion for continuity.** A linear map `T : V → V` is continuous, if for every `k` there
are `m` and `C` with `∑ᵢ (1 + aᵢ)²ᵏ |(T ψ)ᵢ|² ≤ C ∑ᵢ (1 + aᵢ)²ᵐ |ψᵢ|²`. -/
theorem continuous_of_powerSum_le (ha : ∀ i, 0 ≤ a i) {T : Module.End ℂ (diagonalSpace a)}
    (hT : ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ x,
      powerSum a k (coeff (T x)) ≤ ENNReal.ofReal C * powerSum a m (coeff x)) :
    letI := topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
    Continuous T := by
  refine continuous_of_forall_exists_norm_le fun A hA => ?_
  obtain ⟨k, D, hD, hk⟩ := (isFullGenerator_diagonal ha).exists_norm_le_pow isStateSpace_diagonal hA
  obtain ⟨m, C, hm⟩ := hT k
  refine ⟨((D * √C : ℝ) : ℂ) • (1 + diagonalOp a) ^ m,
    Subalgebra.smul_mem _ (pow_mem one_add_mem_algebra m) _, fun x => ?_⟩
  have h1 := hm x
  rw [← enorm_sq_one_add_pow ha, ← enorm_sq_one_add_pow ha, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul' (sq_nonneg _)] at h1
  have h2 : ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) (T x))‖ ≤
      √C * ‖diagonalInclusion a (((1 + diagonalOp a) ^ m) x)‖ := by
    rcases le_total 0 C with hC | hC
    · have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      refine le_of_sq_le_sq ?_ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hC]
    · have h3 : C * ‖diagonalInclusion a (((1 + diagonalOp a) ^ m) x)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)
      rw [ENNReal.ofReal_of_nonpos h3] at h1
      have h4 := ENNReal.ofReal_eq_zero.1 (le_antisymm h1 bot_le)
      have h5 : ‖diagonalInclusion a (((1 + diagonalOp a) ^ k) (T x))‖ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
      rw [h5]
      positivity
  rw [LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (by positivity), mul_assoc]
  exact (hk _).trans (mul_le_mul_of_nonneg_left h2 hD.le)

/-- **The finite combinations of the basis states are dense in `V`**: every `ψ ∈ V` is the limit, in
the topology of `V`, of its partial sums `∑_{i ∈ s} ψᵢ |i⟩`. -/
theorem tendsto_sum_basisState (ha : ∀ i, 0 ≤ a i) (x : diagonalSpace a) :
    Tendsto (fun s : Finset κ => ∑ i ∈ s, coeff x i • basisState a i) atTop
      (@nhds _ (topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a) x) := by
  classical
  rw [tendsto_topology_iff]
  intro A hA
  obtain ⟨k, D, hD, hk⟩ := (isFullGenerator_diagonal ha).exists_norm_le_pow isStateSpace_diagonal hA
  have h1 : ∀ s : Finset κ, diagonalInclusion a (((1 + diagonalOp a) ^ k)
      (∑ i ∈ s, coeff x i • basisState a i)) =
        ∑ i ∈ s, lp.single 2 i (diagonalInclusion a (((1 + diagonalOp a) ^ k) x) i) := fun s => by
    refine lp.ext (funext fun l => ?_)
    change coeff _ l = _
    rw [coeff_one_add_pow, coeff_sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_smul, coeff_basisState, lp.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      change _ = coeff _ l
      rw [coeff_one_add_pow, mul_one]
    · simp
  have h2 := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top
    (diagonalInclusion a (((1 + diagonalOp a) ^ k) x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 h2).const_mul D
  rw [mul_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h3
  rw [← map_sub, ← map_sub]
  refine (hk _).trans (le_of_eq ?_)
  rw [map_sub, map_sub, h1]

/-- **Finite entropy is a matter of counting.** All ensembles over `V` have finite entropy if and
only if there are `C` and `k` such that, for `E ≥ 1`, the number of the `i` with `aᵢ ≤ E` is finite
and its logarithm is at most `C Eᵏ`. -/
theorem forall_entropy_ne_top_diagonal_iff (ha : ∀ i, 0 ≤ a i) :
    (∀ ρ, IsEnsemble (diagonalInclusion a) (fun _ : Unit => diagonalOp a) ρ →
      vonNeumannEntropy ρ ≠ ⊤) ↔ ∃ (C : ℝ) (k : ℕ), ∀ E : ℝ, 1 ≤ E →
        {i | a i ≤ E}.Finite ∧ Real.log ({i | a i ≤ E}.ncard) ≤ C * E ^ k := by
  constructor
  · intro hS
    exact log_ncard_le_of_forall_entropy_ne_top isStateSpace_diagonal
      (Algebra.subset_adjoin ⟨(), rfl⟩) inner_diagonalOp
      (exists_eq_of_powerSpace isStateSpace_diagonal (Algebra.subset_adjoin ⟨(), rfl⟩)
        inner_diagonalOp rfl isEigenbasis_closureOp_diagonalOp
        fun i => ⟨_, diagonalInclusion_basisState i⟩) rfl hS ha isEigenbasis_closureOp_diagonalOp
  · rintro ⟨C, k, hC⟩ ρ hρ
    exact forall_entropy_ne_top_of_log_ncard_le isStateSpace_diagonal
      (Algebra.subset_adjoin ⟨(), rfl⟩) inner_diagonalOp ha isEigenbasis_closureOp_diagonalOp hC hρ

end QuantumEnsembles
