/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.UnitaryGroup

/-!
# Translations of a quantum vector space, by power series

Let `V` be a quantum vector space with the defining observables `Xᵢ`, and let `T ∈ 𝒜` be symmetric,
such that every commutator `[Xᵢ, T] = cᵢ` is a number. This is the case for the fields and for the
position and the momentum of a particle. This file shows that the unitary group
`U t = e^{t T / (i ħ)}` maps `V` to itself and shifts every `Xᵢ` by the number `t cᵢ / (i ħ)`.

The assumption is that there is a dense subspace `D` of `V` (dense in the topology of `V`) on which
the power series `∑ₙ zⁿ/n! Tⁿ v` converges in `H` for all `z`. Then it converges in `V`, because
`Xᵢ Tⁿ = Tⁿ Xᵢ + n cᵢ Tⁿ⁻¹`, and on its sum `E z v` we have `Xᵢ E z v = E z (Xᵢ + z cᵢ) v`. The
semi-norms of `E z v` are therefore semi-norms of `v`, and the map extends from `D` to `V`.

An assumption of this kind is needed: commutation relations on a common domain do not imply the
relations between the unitary groups, by an example of Nelson (Reed and Simon, Methods of Modern
Mathematical Physics I, Section VIII.5).

## Main definitions

* `IsEntireDomain j X T D`: the assumptions on `D`;
* `IsEntireDomain.expSum`: the sum `E z v` of the power series, as an element of `V`.

## Main results

* `IsEntireDomain.exists_isGeneratedOn`: `T` is a generator, its unitary group acts on `V`, and it
  shifts the `Xᵢ`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Complex
open scoped InnerProductSpace Nat

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {T : Module.End ℂ V}
  {D : Submodule ℂ V} {ħ : ℝ}

/-- **The assumptions on `D`**: it is a subspace of `V` that the observables and `T` map to itself,
it is dense in the topology of `V`, and the power series `∑ₙ rⁿ/n! ‖Tⁿ v‖` converges on it for all
`r`. -/
structure IsEntireDomain (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) (T : Module.End ℂ V)
    (D : Submodule ℂ V) : Prop where
  obs_mem : ∀ i, ∀ v ∈ D, X i v ∈ D
  gen_mem : ∀ v ∈ D, T v ∈ D
  exists_seq : ∀ v, ∃ u : ℕ → V, (∀ n, u n ∈ D) ∧
    ∀ A ∈ algebra X, Tendsto (fun n => j (A (u n))) atTop (𝓝 (j (A v)))
  summable : ∀ v ∈ D, ∀ r : ℝ, 0 ≤ r → Summable fun n : ℕ => r ^ n / n ! * ‖j ((T ^ n) v)‖

/-- `X Tⁿ = Tⁿ X + n c Tⁿ⁻¹` if `[X, T] = c`. -/
lemma apply_pow_succ {Y : Module.End ℂ V} {c : ℂ} (h : Y * T - T * Y = c • 1) (n : ℕ) (v : V) :
    Y ((T ^ (n + 1)) v) = (T ^ (n + 1)) (Y v) + ((n + 1 : ℕ) * c) • (T ^ n) v := by
  have h1 : ∀ v, Y (T v) = T (Y v) + c • v := fun v => by
    have h2 := LinearMap.congr_fun h v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h2
    rw [← h2]
    abel
  induction n generalizing v with
  | zero => simp [h1]
  | succ n ih =>
    have h2 : ∀ (k : ℕ) (v : V), (T ^ (k + 1)) v = (T ^ k) (T v) := fun k v => by
      rw [pow_succ, mul_apply_eq_comp]
    rw [h2 (n + 1) v, ih, h1, map_add, map_smul, ← h2 (n + 1) (Y v), ← h2 n v]
    push_cast
    module

lemma div_factorial_succ (z : ℂ) (n : ℕ) :
    z ^ (n + 1) / ((n + 1)! : ℂ) * ((n + 1 : ℕ) : ℂ) = z * (z ^ n / (n ! : ℂ)) := by
  have h1 : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  rw [Nat.factorial_succ]
  push_cast at h2 ⊢
  field_simp
  ring

lemma norm_div_factorial (z : ℂ) (n : ℕ) : ‖z ^ n / (n ! : ℂ)‖ = ‖z‖ ^ n / n ! := by
  rw [norm_div, norm_pow, norm_natCast]

/-- `∑ₙ Rⁿ/n! √((M + 1) ⋯ (M + n))` converges. -/
lemma summable_pow_div_factorial_mul_prod_sqrt {R : ℝ} (hR : 0 < R) (M : ℕ) :
    Summable fun n : ℕ => R ^ n / n ! * ∏ i ∈ Finset.range n, √((M : ℝ) + i + 1) := by
  have hpos : ∀ n : ℕ, 0 < R ^ n / n ! * ∏ i ∈ Finset.range n, √((M : ℝ) + i + 1) := fun n =>
    mul_pos (by positivity) (Finset.prod_pos fun i _ => Real.sqrt_pos.2 (by positivity))
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one (.of_forall fun n => (hpos n).ne') ?_
  have h1 : ∀ n : ℕ, ‖R ^ (n + 1) / (n + 1)! * ∏ i ∈ Finset.range (n + 1), √((M : ℝ) + i + 1)‖ /
      ‖R ^ n / n ! * ∏ i ∈ Finset.range n, √((M : ℝ) + i + 1)‖ =
        R * (√((M : ℝ) + n + 1) / (n + 1)) := fun n => by
    rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le,
      div_eq_iff (hpos n).ne', Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp only [h1]
  -- `√(M + n + 1) ≤ √(M + 1) √(n + 1)`
  have h2 : Tendsto (fun n : ℕ => R * (√((M : ℝ) + 1) * (√((n : ℝ) + 1))⁻¹)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    simpa using (h3.const_mul √((M : ℝ) + 1)).const_mul R
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  have h4 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h5 : √((M : ℝ) + n + 1) ≤ √((M : ℝ) + 1) * √((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ √((M : ℝ) + 1) * √((n : ℝ) + 1) := h5
    _ = √((M : ℝ) + 1) * (√((n : ℝ) + 1))⁻¹ * (√((n : ℝ) + 1) * √((n : ℝ) + 1)) := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

/-- **A criterion for the convergence of the power series.** Let `T` map the states `S M` "with at
most `M` particles" to `S (M + 1)`, with `‖T v‖ ≤ K √(M + 1) ‖v‖`. Then `∑ₙ rⁿ/n! ‖Tⁿ v‖` converges
for these states. -/
theorem summable_of_norm_apply_le {S : ℕ → Set V} {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ M, ∀ v ∈ S M, T v ∈ S (M + 1) ∧ ‖j (T v)‖ ≤ K * √((M : ℝ) + 1) * ‖j v‖) {M : ℕ} {v : V}
    (hv : v ∈ S M) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n : ℕ => r ^ n / n ! * ‖j ((T ^ n) v)‖ := by
  have h1 : ∀ n, (T ^ n) v ∈ S (M + n) ∧
      ‖j ((T ^ n) v)‖ ≤ K ^ n * (∏ i ∈ Finset.range n, √((M : ℝ) + i + 1)) * ‖j v‖ := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      obtain ⟨h2, h3⟩ := hS _ _ ih.1
      rw [pow_succ', mul_apply_eq_comp]
      refine ⟨h2, h3.trans ?_⟩
      rw [Finset.prod_range_succ, Nat.cast_add]
      calc _ ≤ K * √((M : ℝ) + n + 1) *
            (K ^ n * (∏ i ∈ Finset.range n, √((M : ℝ) + i + 1)) * ‖j v‖) :=
            mul_le_mul_of_nonneg_left ih.2 (by positivity)
        _ = _ := by ring
  have hR : 0 < r * K + 1 := by positivity
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_pow_div_factorial_mul_prod_sqrt hR M).mul_right ‖j v‖)
  have hP : 0 ≤ ∏ i ∈ Finset.range n, √((M : ℝ) + i + 1) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  calc _ ≤ r ^ n / n ! * (K ^ n * (∏ i ∈ Finset.range n, √((M : ℝ) + i + 1)) * ‖j v‖) :=
        mul_le_mul_of_nonneg_left (h1 n).2 (by positivity)
    _ = (r * K) ^ n / n ! * (∏ i ∈ Finset.range n, √((M : ℝ) + i + 1)) * ‖j v‖ := by
        rw [mul_pow]; ring
    _ ≤ _ := by
        gcongr
        linarith

namespace IsEntireDomain

variable (hD : IsEntireDomain j X T D) {c : ι → ℂ}
  (hc : ∀ i, X i * T - T * X i = c i • 1)

include hD hc

/-- The power series converges in every semi-norm of `V`. -/
lemma summable_apply {A : Module.End ℂ V} (hA : A ∈ algebra X) {v : V} (hv : v ∈ D) {r : ℝ}
    (hr : 0 ≤ r) : Summable fun n : ℕ => r ^ n / n ! * ‖j (A ((T ^ n) v))‖ := by
  let Q : Module.End ℂ V → Prop := fun B => ∀ v ∈ D, ∀ r : ℝ, 0 ≤ r →
    Summable fun n : ℕ => r ^ n / n ! * ‖j (B ((T ^ n) v))‖
  have key : ∀ B, Q B → Q (B * A) := by
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨i, rfl⟩ := hA
      intro B hB v hv r hr
      rw [← summable_nat_add_iff 1]
      have h1 := (summable_nat_add_iff 1).2 (hB (X i v) (hD.obs_mem i v hv) r hr)
      have h2 := (hB v hv r hr).mul_left (r * ‖c i‖)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
      rw [mul_apply_eq_comp, apply_pow_succ (hc i), map_add, map_add, map_smul, map_smul]
      have h3 : r ^ (n + 1) / ((n + 1)! : ℝ) * (n + 1 : ℕ) = r * (r ^ n / (n ! : ℝ)) := by
        have h4 := div_factorial_succ (r : ℂ) n
        exact_mod_cast h4
      calc _ ≤ r ^ (n + 1) / ((n + 1)! : ℝ) * (‖j (B ((T ^ (n + 1)) (X i v)))‖ +
            (n + 1 : ℕ) * ‖c i‖ * ‖j (B ((T ^ n) v))‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
            rw [norm_smul, norm_mul, norm_natCast]
        _ = _ := by linear_combination ‖c i‖ * ‖j (B ((T ^ n) v))‖ * h3
    | algebraMap z =>
      intro B hB v hv r hr
      refine ((hB v hv r hr).mul_left ‖z‖).congr fun n => ?_
      rw [mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, map_smul, norm_smul]
      ring
    | add A A' _ _ hA hA' =>
      intro B hB v hv r hr
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((hA B hB v hv r hr).add (hA' B hB v hv r hr))
      rw [mul_add, LinearMap.add_apply, map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    | mul A A' _ _ hA hA' =>
      intro B hB
      rw [← mul_assoc]
      exact hA' _ (hA B hB)
  have h1 := key 1 (fun v hv r hr => hD.summable v hv r hr) v hv r hr
  rwa [one_mul] at h1

variable (h : IsStateSpace j X)

variable [CompleteSpace H]

include h in
/-- The power series converges in `V`. -/
lemma exists_hasSum (z : ℂ) {v : V} (hv : v ∈ D) : ∃ w, ∀ A ∈ algebra X,
    HasSum (fun n : ℕ => (z ^ n / (n ! : ℂ)) • j (A ((T ^ n) v))) (j (A w)) := by
  have hs : ∀ A ∈ algebra X, Summable fun n : ℕ => (z ^ n / (n ! : ℂ)) • j (A ((T ^ n) v)) :=
    fun A hA => .of_norm ((hD.summable_apply hc hA hv (norm_nonneg z)).congr fun n => by
      rw [norm_smul, norm_div_factorial])
  have h1 : ∀ (A : Module.End ℂ V) (s : Finset ℕ),
      j (A (∑ n ∈ s, (z ^ n / (n ! : ℂ)) • (T ^ n) v)) =
        ∑ n ∈ s, (z ^ n / (n ! : ℂ)) • j (A ((T ^ n) v)) := fun A s => by
    simp only [map_sum, map_smul]
  obtain ⟨w, hw⟩ := h.exists_tendsto (l := atTop)
    (w := fun s : Finset ℕ => ∑ n ∈ s, (z ^ n / (n ! : ℂ)) • (T ^ n) v) fun A hA => by
      simp only [h1]
      exact (hs A hA).hasSum.cauchy_map
  refine ⟨w, fun A hA => ?_⟩
  have h2 := hw A hA
  simp only [h1] at h2
  exact h2

/-- **The sum `E z v = ∑ₙ zⁿ/n! Tⁿ v` in `V`**, for `v ∈ D`. -/
def expSum (hD : IsEntireDomain j X T D) (hc : ∀ i, X i * T - T * X i = c i • 1)
    (h : IsStateSpace j X) (z : ℂ) (v : D) : V :=
  (hD.exists_hasSum hc h z v.2).choose

lemma hasSum_expSum (z : ℂ) (v : D) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    HasSum (fun n : ℕ => (z ^ n / (n ! : ℂ)) • j (A ((T ^ n) v))) (j (A (hD.expSum hc h z v))) :=
  (hD.exists_hasSum hc h z v.2).choose_spec A hA

lemma expSum_zero (v : D) : j (hD.expSum hc h 0 v) = j v := by
  have h1 := hD.hasSum_expSum hc h 0 v (one_mem _)
  refine h1.unique ?_
  have h2 : j v = (0 ^ 0 / ((0 ! : ℕ) : ℂ)) • j ((1 : Module.End ℂ V) ((T ^ 0) (v : V))) := by simp
  rw [h2]
  exact hasSum_single 0 fun n hn => by rw [zero_pow hn, zero_div, zero_smul]

/-- `T` commutes with `E z`. -/
lemma gen_expSum (hT : T ∈ algebra X) (z : ℂ) (v : D) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    j (A (T (hD.expSum hc h z v))) = j (A (hD.expSum hc h z ⟨T v, hD.gen_mem v v.2⟩)) := by
  refine (hD.hasSum_expSum hc h z v (mul_mem hA hT)).unique ?_
  refine (hD.hasSum_expSum hc h z ⟨T v, hD.gen_mem v v.2⟩ hA).congr_fun fun n => ?_
  rw [mul_apply_eq_comp, ← mul_apply_eq_comp T, ← pow_succ', pow_succ, mul_apply_eq_comp]

/-- **`E z` shifts the observables**: `Xᵢ E z v = E z Xᵢ v + z cᵢ E z v`. -/
lemma obs_expSum (z : ℂ) (i : ι) (v : D) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    j (A (X i (hD.expSum hc h z v))) =
      j (A (hD.expSum hc h z ⟨X i v, hD.obs_mem i v v.2⟩)) +
        (z * c i) • j (A (hD.expSum hc h z v)) := by
  have h1 := hD.hasSum_expSum hc h z v (mul_mem hA (Algebra.subset_adjoin ⟨i, rfl⟩))
  refine h1.unique ?_
  have h2 := hD.hasSum_expSum hc h z ⟨X i v, hD.obs_mem i v v.2⟩ hA
  have h3 := (hD.hasSum_expSum hc h z v hA).const_smul (z * c i)
  rw [← hasSum_nat_add_iff' 1] at h2 ⊢
  have h4 : j (A (hD.expSum hc h z ⟨X i v, hD.obs_mem i v v.2⟩)) +
        (z * c i) • j (A (hD.expSum hc h z v)) - ∑ n ∈ Finset.range 1,
          (z ^ n / (n ! : ℂ)) • j ((A * X i) ((T ^ n) (v : V))) =
      j (A (hD.expSum hc h z ⟨X i v, hD.obs_mem i v v.2⟩)) - ∑ n ∈ Finset.range 1,
          (z ^ n / (n ! : ℂ)) • j (A ((T ^ n) (X i v))) +
        (z * c i) • j (A (hD.expSum hc h z v)) := by
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_apply_eq_comp,
      one_apply_eq_self]
    abel
  rw [h4]
  refine (h2.add h3).congr_fun fun n => ?_
  rw [mul_apply_eq_comp, apply_pow_succ (hc i), map_add, map_add, map_smul, map_smul, smul_add,
    smul_smul, smul_smul]
  congr 2
  linear_combination c i * div_factorial_succ z n

lemma expSum_add (z : ℂ) (v w : D) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    j (A (hD.expSum hc h z (v + w))) =
      j (A (hD.expSum hc h z v)) + j (A (hD.expSum hc h z w)) := by
  refine (hD.hasSum_expSum hc h z (v + w) hA).unique ?_
  refine ((hD.hasSum_expSum hc h z v hA).add (hD.hasSum_expSum hc h z w hA)).congr_fun fun n => ?_
  rw [← smul_add, ← map_add, ← map_add, ← map_add]
  rfl

lemma expSum_smul (z a : ℂ) (v : D) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    j (A (hD.expSum hc h z (a • v))) = a • j (A (hD.expSum hc h z v)) := by
  refine (hD.hasSum_expSum hc h z (a • v) hA).unique ?_
  refine ((hD.hasSum_expSum hc h z v hA).const_smul a).congr_fun fun n => ?_
  rw [smul_comm, ← map_smul j a, ← map_smul A a, ← map_smul (T ^ n) a]
  rfl

/-- **The semi-norms of `E z v` are semi-norms of `v`**: for every `A ∈ 𝒜` there is an `A' ∈ 𝒜` with
`A E z v = E z A' v`. -/
lemma exists_apply_expSum (z : ℂ) {A : Module.End ℂ V} (hA : A ∈ algebra X) :
    ∃ A' ∈ algebra X, ∃ hA' : ∀ v ∈ D, A' v ∈ D, ∀ (v : D), ∀ B ∈ algebra X,
      j (B (A (hD.expSum hc h z v))) = j (B (hD.expSum hc h z ⟨A' v, hA' v v.2⟩)) := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    refine ⟨X i + (z * c i) • 1, add_mem (Algebra.subset_adjoin ⟨i, rfl⟩)
      (Subalgebra.smul_mem _ (one_mem _) _), fun v hv => ?_, fun v B hB => ?_⟩
    · exact add_mem (hD.obs_mem i v hv) (D.smul_mem _ hv)
    · rw [hD.obs_expSum hc h z i v hB, ← hD.expSum_smul hc h z _ v hB,
        ← hD.expSum_add hc h z _ _ hB]
      rfl
  | algebraMap a =>
    refine ⟨algebraMap ℂ _ a, Subalgebra.algebraMap_mem _ _, fun v hv => ?_, fun v B hB => ?_⟩
    · rw [Module.algebraMap_end_apply]
      exact D.smul_mem _ hv
    · rw [Module.algebraMap_end_apply, map_smul, map_smul, ← hD.expSum_smul hc h z _ v hB]
      congr 3
  | add A₁ A₂ _ _ h₁ h₂ =>
    obtain ⟨B₁, hB₁, hD₁, h₁⟩ := h₁
    obtain ⟨B₂, hB₂, hD₂, h₂⟩ := h₂
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, fun v hv => add_mem (hD₁ v hv) (hD₂ v hv), fun v B hB => ?_⟩
    rw [LinearMap.add_apply, map_add, map_add, h₁ v B hB, h₂ v B hB, ← hD.expSum_add hc h z _ _ hB]
    rfl
  | mul A₁ A₂ hm₁ _ h₁ h₂ =>
    obtain ⟨B₁, hB₁, hD₁, h₁⟩ := h₁
    obtain ⟨B₂, hB₂, hD₂, h₂⟩ := h₂
    refine ⟨B₁ * B₂, mul_mem hB₁ hB₂, fun v hv => hD₁ _ (hD₂ v hv), fun v B hB => ?_⟩
    have h3 := h₂ v (B * A₁) (mul_mem hB hm₁)
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
    rw [mul_apply_eq_comp, h3, h₁ _ B hB]
    rfl

/-- `d/dt E (t z) v = z E (t z) T v`. -/
lemma hasDerivAt_expSum (z : ℂ) (v : D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => j (hD.expSum hc h (s * z) v))
      (z • j (hD.expSum hc h (t * z) ⟨T v, hD.gen_mem v v.2⟩)) t := by
  set R : ℝ := |t| + 1
  have hR : 0 ≤ R := by positivity
  set g : ℕ → ℝ → H := fun n s => ((s * z) ^ n / (n ! : ℂ)) • j ((T ^ n) (v : V)) with hg
  set g' : ℕ → ℝ → H := fun n s =>
    (n * (s * z) ^ (n - 1) * z / (n ! : ℂ)) • j ((T ^ n) (v : V)) with hg'
  set u : ℕ → ℝ := fun n => n * (R * ‖z‖) ^ (n - 1) * ‖z‖ / n ! * ‖j ((T ^ n) (v : V))‖ with hu
  have hcoef : ∀ (n : ℕ) (w : ℂ), ((n + 1 : ℕ) : ℂ) * w ^ n * z / ((n + 1)! : ℂ) =
      z * (w ^ n / (n ! : ℂ)) := fun n w => by
    have h1 : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    rw [Nat.factorial_succ]
    push_cast at h2 ⊢
    field_simp
  have hpow : ∀ n, (T ^ (n + 1)) (v : V) = (T ^ n) (T v) := fun n => by
    rw [pow_succ, mul_apply_eq_comp]
  have hus : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine ((hD.summable _ (hD.gen_mem v v.2) (R * ‖z‖) (by positivity)).mul_left ‖z‖).congr
      fun n => ?_
    have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    simp only [hu, add_tsub_cancel_right, hpow, Nat.factorial_succ]
    push_cast at h2 ⊢
    field_simp
  have hts : ∀ s : ℝ, j (hD.expSum hc h (s * z) v) = ∑' n, g n s := fun s =>
    ((hD.hasSum_expSum hc h (s * z) v (one_mem _)).tsum_eq).symm
  have hder : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := fun n y _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).mul_const z
    exact ((h1.pow n).div_const _).smul_const _
  have hbound : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := fun n y hy => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    simp only [hg', hu]
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_pow, norm_mul, norm_natCast, norm_natCast,
      norm_real, Real.norm_eq_abs]
    gcongr
  have ht : t ∈ Metric.ball (0 : ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have h1 := hasDerivAt_tsum_of_isPreconnected hus Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hder hbound ht
    (hD.hasSum_expSum hc h (t * z) v (one_mem _)).summable ht
  have h2 : HasSum (fun n => g' n t) (z • j (hD.expSum hc h (t * z) ⟨T v, hD.gen_mem v v.2⟩)) := by
    rw [← hasSum_nat_add_iff' 1]
    have h3 : ∑ n ∈ Finset.range 1, g' n t = 0 := by simp [hg']
    rw [h3, sub_zero]
    refine ((hD.hasSum_expSum hc h (t * z) ⟨T v, hD.gen_mem v v.2⟩ (one_mem _)).const_smul
      z).congr_fun fun n => ?_
    simp only [hg', add_tsub_cancel_right, hcoef, hpow, smul_smul]
    rfl
  rw [h2.tsum_eq] at h1
  exact h1.congr_of_eventuallyEq (.of_forall hts)

include h in
/-- **The unitary group of `T` acts on `V` and shifts the observables**: for `U t = e^{t T / (i ħ)}`
and `[Xᵢ, T] = cᵢ`, `Xᵢ U t v = U t Xᵢ v + t cᵢ / (i ħ) U t v`. In particular `T` is a generator
(`IsGeneratedOn.isSelfAdjoint`). -/
theorem exists_isGeneratedOn (hħ : ħ ≠ 0) (hT : T ∈ algebra X)
    (hTs : ∀ v w, ⟪j (T v), j w⟫_ℂ = ⟪j v, j (T w)⟫_ℂ) :
    ∃ U : StronglyContinuousUnitaryGroup H, IsGeneratedOn ħ j T U ∧
      ∀ i t v w, j w = U t (j v) →
        j (X i w) = U t (j (X i v)) + (t * (I * ħ)⁻¹ * c i) • U t (j v) := by
  have hTs' : ∀ v w, ⟪(j ∘ₗ T) v, j w⟫_ℂ = ⟪j v, (j ∘ₗ T) w⟫_ℂ := hTs
  set E : ℝ → D → V := fun t v => hD.expSum hc h (t * (I * ħ)⁻¹) v with hE
  have hE0 : ∀ v : D, j (E 0 v) = j v := fun v => by
    simp only [hE, ofReal_zero, zero_mul]
    exact hD.expSum_zero hc h v
  have hE' : ∀ (v : D) t, HasDerivAt (fun s => j (E s v)) ((I * ħ)⁻¹ • j (T (E t v))) t :=
    fun v t => by
      have h1 := hD.hasDerivAt_expSum hc h (I * ħ)⁻¹ v t
      have h2 := hD.gen_expSum hc h hT (t * (I * ħ)⁻¹) v (one_mem _)
      simp only [one_apply_eq_self] at h2
      rwa [← h2] at h1
  -- the closure of `T` is self-adjoint
  have hdense : Dense (j '' (D : Set V)) := by
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
    rw [← h.denseRange.closure_range]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, hlim⟩ := hD.exists_seq v
    exact mem_closure_of_tendsto (hlim 1 (one_mem _)) (.of_forall fun n => ⟨u n, hu n, rfl⟩)
  have hS := isSelfAdjoint_closureOp_of_hasDerivAt hħ h.denseRange hTs hdense
    fun v hv => ⟨fun t => E t ⟨v, hv⟩, hE0 ⟨v, hv⟩, hE' ⟨v, hv⟩⟩
  obtain ⟨U, hU⟩ := exists_stronglyContinuousUnitaryGroup_of_solvesSchrodinger hħ hS
    (schrodingerPropagator_zero hħ hS) (solvesSchrodinger_schrodingerPropagator hħ hS)
  have hsol : SolvesSchrodinger ħ (closureOp j (j ∘ₗ T)) U.toFun :=
    hU ▸ solvesSchrodinger_schrodingerPropagator hħ hS
  have hcl : ∀ v, ∃ hv : j v ∈ (closureOp j (j ∘ₗ T)).domain,
      closureOp j (j ∘ₗ T) ⟨j v, hv⟩ = j (T v) := fun v => exists_mem_closureOp h.denseRange hTs' v
  -- on `D` it is the power series
  have hUE : ∀ (v : D) t, U t (j v) = j (E t v) := fun v t => by
    have h1 := norm_eq_of_hasDerivAt (ħ := ħ) (isFormalAdjoint_closureOp h.denseRange hTs')
      (x := fun t => U t (j v) - j (E t v)) (fun t => ?_) t
    · simp only [U.map_zero, one_apply_eq_self, hE0, sub_self, norm_zero, norm_eq_zero] at h1
      exact sub_eq_zero.1 h1
    · obtain ⟨hv, -⟩ := hcl v
      obtain ⟨h2, h2'⟩ := hsol ⟨j v, hv⟩ t
      obtain ⟨h3, h3'⟩ := hcl (E t v)
      refine ⟨sub_mem h2 h3, (h2'.sub (hE' v t)).congr_deriv ?_⟩
      rw [← h3', ← smul_sub, ← LinearPMap.map_sub]
      rfl
  -- the action on `V`, by approximation
  have hact : ∀ t v, ∃ w, j w = U t (j v) ∧
      ∀ i, j (X i w) = U t (j (X i v)) + (t * (I * ħ)⁻¹ * c i) • U t (j v) := fun t v => by
    obtain ⟨u, hu, hlim⟩ := hD.exists_seq v
    have hconv : ∀ B ∈ algebra X, Tendsto (fun n => U t (j (B (u n)))) atTop
        (𝓝 (U t (j (B v)))) := fun B hB => ((U t).continuous.tendsto _).comp (hlim B hB)
    obtain ⟨w, hw⟩ := h.exists_tendsto (l := atTop) (w := fun n => E t ⟨u n, hu n⟩) fun A hA => by
      obtain ⟨A', hA', hDA, hAA⟩ := hD.exists_apply_expSum hc h (t * (I * ħ)⁻¹) hA
      refine ((hconv A' hA').congr fun n => ?_).cauchy_map
      have h1 := hAA ⟨u n, hu n⟩ 1 (one_mem _)
      simp only [one_apply_eq_self] at h1
      rw [h1]
      exact (hUE ⟨A' (u n), hDA _ (hu n)⟩ t)
    have h1 : j w = U t (j v) := by
      refine tendsto_nhds_unique (hw 1 (one_mem _)) ((hconv 1 (one_mem _)).congr fun n => ?_)
      exact hUE ⟨u n, hu n⟩ t
    refine ⟨w, h1, fun i => ?_⟩
    have hXi : X i ∈ algebra X := Algebra.subset_adjoin ⟨i, rfl⟩
    refine tendsto_nhds_unique (hw (X i) hXi) (((hconv (X i) hXi).add
      ((hconv 1 (one_mem _)).const_smul (t * (I * ħ)⁻¹ * c i))).congr fun n => ?_)
    have h2 := hD.obs_expSum hc h (t * (I * ħ)⁻¹) i ⟨u n, hu n⟩ (one_mem _)
    simp only [one_apply_eq_self] at h2 ⊢
    rw [h2]
    exact congrArg₂ _ (hUE ⟨X i (u n), hD.obs_mem i _ (hu n)⟩ t)
      (congrArg _ (hUE ⟨u n, hu n⟩ t))
  refine ⟨U, ⟨fun t v => (hact t v).imp fun _ => And.left, fun v => ?_⟩, fun i t v w hw => ?_⟩
  · obtain ⟨hv, hv'⟩ := hcl v
    obtain ⟨h2, h2'⟩ := hsol ⟨j v, hv⟩ 0
    refine h2'.congr_deriv ?_
    rw [← hv']
    congr 2
    exact Subtype.ext (congrArg (fun S : H →L[ℂ] H => S (j v)) U.map_zero)
  · obtain ⟨w', hw', hX⟩ := hact t v
    rw [← hX i]
    -- `X i` does not depend on the choice of `w`
    refine h.denseRange.eq_of_inner_left ℂ fun x => ?_
    rw [h.inner_obs, h.inner_obs, hw, hw']

end IsEntireDomain

end QuantumEnsembles
