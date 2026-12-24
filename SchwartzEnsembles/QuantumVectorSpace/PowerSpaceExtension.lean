/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import SchwartzEnsembles.QuantumVectorSpace.AddObservables
public import SchwartzEnsembles.QuantumVectorSpace.SmoothStates

/-!
# The space of all powers of a generator, with more observables

Let `A` generate a unitary group that maps `V` to itself, and let `Ā` be its closure. The states on
which all powers of `Ā` are finite form a space `V_A ⊇ V`, and `V` is dense in it
(`SmoothStates`). So an operator `B` on `V` extends to `V_A`, if `‖Aᵏ B v‖` is bounded by finitely
many `‖Aⁱ v‖`. The equations between such operators extend too, and `V_A` is a quantum vector space
with `Ā` and the extended observables.

In section 9 of the note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`) `A` is the energy of the field and the `B` are the fields.

## Main definitions

* `IsPowerBoundedBy j A B`: for every `k` there are `m` and `C` with
  `‖Aᵏ B v‖ ≤ C ∑_{i ≤ m} ‖Aⁱ v‖`;
* `IsGeneratedOn.extendOp`: the extension of such a `B` to `V_A`.

## Main results

* `IsGeneratedOn.denseRange_powerMap`: `V` is dense in `V_A`;
* `IsGeneratedOn.eq_of_powerMap`: continuous linear maps on `V_A` that agree on `V` are equal;
* `IsGeneratedOn.inner_extendOp`: the extension of a symmetric operator is symmetric;
* `IsGeneratedOn.isStateSpace_extend`: `V_A` with the extended observables;
* `IsGeneratedOn.exists_extend_unitary`: the same for unitary operators.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {ħ : ℝ}

/-- **`B` is bounded by the powers of `A`**: `‖Aᵏ B v‖ ≤ C ∑_{i ≤ m} ‖Aⁱ v‖`. -/
def IsPowerBoundedBy (j : V →ₗ[ℂ] H) (A B : Module.End ℂ V) : Prop :=
  ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ v, ‖j ((A ^ k) (B v))‖ ≤ C * ∑ i ∈ Finset.range (m + 1), ‖j ((A ^ i) v)‖

variable {A B B' : Module.End ℂ V}

lemma isPowerBoundedBy_self : IsPowerBoundedBy j A A := fun k => ⟨k + 1, 1, fun v => by
  rw [one_mul, ← mul_apply_eq_comp, ← pow_succ]
  exact Finset.single_le_sum (f := fun i => ‖j ((A ^ i) v)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_self _))⟩

lemma isPowerBoundedBy_one : IsPowerBoundedBy j A 1 := fun k => ⟨k, 1, fun v => by
  rw [one_mul]
  exact Finset.single_le_sum (f := fun i => ‖j ((A ^ i) v)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_self _))⟩

lemma IsPowerBoundedBy.smul_add_smul (hB : IsPowerBoundedBy j A B) (hB' : IsPowerBoundedBy j A B')
    (s t : ℂ) : IsPowerBoundedBy j A (s • B + t • B') := fun k => by
  obtain ⟨m, C, hC⟩ := hB k
  obtain ⟨m', C', hC'⟩ := hB' k
  have hmono : ∀ {a b : ℕ} (v : V), a ≤ b → ∑ i ∈ Finset.range (a + 1), ‖j ((A ^ i) v)‖ ≤
      ∑ i ∈ Finset.range (b + 1), ‖j ((A ^ i) v)‖ := fun v hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _
  refine ⟨max m m', ‖s‖ * |C| + ‖t‖ * |C'|, fun v => ?_⟩
  have h1 := (hC v).trans (mul_le_mul (le_abs_self C) (hmono v (le_max_left m m'))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _))
  have h2 := (hC' v).trans (mul_le_mul (le_abs_self C') (hmono v (le_max_right m m'))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_assoc]
  gcongr

namespace IsGeneratedOn

variable [CompleteSpace H] {U : StronglyContinuousUnitaryGroup H}
  (hħ : ħ ≠ 0) (hj : DenseRange j) (h : IsGeneratedOn ħ j A U)

/-- The space `V_A` of the states on which all powers of `Ā` are finite. -/
local notation "V_A" => powerSpace (closureOp j (j ∘ₗ A))

/-- The part `V` of `V_A`. -/
local notation "J" => powerMap (mem_graph hħ hj h)

include hħ hj h

/-- Every state of `V_A` is a limit of states of `V`, together with all powers of `Ā`. -/
lemma exists_seq_tendsto (x : V_A) :
    ∃ v : ℕ → V, ∀ k, Tendsto (fun n => j ((A ^ k) (v n))) atTop (𝓝 (x.1 k)) := by
  choose v hv using fun n : ℕ =>
    h.exists_norm_pow_sub_lt hħ hj x n (Nat.one_div_pos_of_nat (n := n))
  refine ⟨v, fun k => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [norm_sub_rev]
  exact (hv n k hn).le

/-- **`V` is dense in `V_A`.** -/
theorem denseRange_powerMap : DenseRange J := by
  intro x
  obtain ⟨v, hv⟩ := h.exists_seq_tendsto hħ hj x
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => J (v n)) ?_
    (.of_forall fun n => ⟨_, rfl⟩)
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  exact hv

/-- Continuous maps on `V_A` that agree on `V` are equal. -/
lemma eq_of_powerMap {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : V_A → Y}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ v, f (J v) = g (J v)) : f = g :=
  (h.denseRange_powerMap hħ hj).equalizer hf hg (funext hfg)

omit h hħ hj in
omit [CompleteSpace H] in
lemma continuous_val (T : H →ₗ.[ℂ] H) (k : ℕ) : Continuous fun x : powerSpace T => x.1 k :=
  (continuous_apply k).comp continuous_subtypeVal

omit h hħ hj in
omit [CompleteSpace H] in
lemma continuous_powerInclusion (T : H →ₗ.[ℂ] H) : Continuous (powerInclusion T) :=
  continuous_val T 0

/-- **An operator that is bounded by the powers of `A` extends to `V_A`.** -/
theorem exists_extendOp (hB : IsPowerBoundedBy j A B) :
    ∃ B' : V_A →L[ℂ] V_A, ∀ v, B' (J v) = J (B v) := by
  have hcl : IsClosed (V_A : Set (ℕ → H)) := isClosed_powerSpace (h.isSelfAdjoint hħ hj).isClosed
  have : CompleteSpace V_A := hcl.completeSpace_coe
  have : IsUniformAddGroup V_A := .comap (Submodule.subtype V_A)
  let : UniformSpace V := .comap J inferInstance
  have hu : IsUniformInducing J := ⟨rfl⟩
  have : IsUniformAddGroup V := .comap (powerMap (mem_graph hħ hj h))
  have : ContinuousConstSMul ℂ V := ⟨fun c => hu.isInducing.continuous_iff.2 (by
    have h1 : (J ∘ fun v => c • v) = fun v => c • J v := funext fun v => map_smul J c v
    rw [h1]
    exact hu.isInducing.continuous.const_smul c)⟩
  let e : V →L[ℂ] V_A := ⟨J, hu.isInducing.continuous⟩
  have hc : Continuous (J ∘ₗ B) := by
    refine continuous_induced_rng.2 (continuous_pi fun k => ?_)
    obtain ⟨m, C, hC⟩ := hB k
    let L : V →ₗ[ℂ] H := j ∘ₗ (A ^ k) ∘ₗ B
    change Continuous L
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hg : Continuous fun v : V => C * ∑ i ∈ Finset.range (m + 1), ‖j ((A ^ i) v)‖ :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((continuous_val _ i).comp hu.isInducing.continuous).norm)
    refine squeeze_zero (fun _ => norm_nonneg _) hC ?_
    simpa using hg.tendsto 0
  let f : V →L[ℂ] V_A := ⟨J ∘ₗ B, hc⟩
  exact ⟨f.extend e, fun v => ContinuousLinearMap.extend_eq f (h.denseRange_powerMap hħ hj) hu v⟩

/-- **The extension of `B` to `V_A`.** -/
def extendOp (hB : IsPowerBoundedBy j A B) : V_A →L[ℂ] V_A := (h.exists_extendOp hħ hj hB).choose

lemma extendOp_powerMap (hB : IsPowerBoundedBy j A B) (v : V) :
    h.extendOp hħ hj hB (J v) = J (B v) := (h.exists_extendOp hħ hj hB).choose_spec v

/-- The extension of `A` is `Ā`. -/
lemma extendOp_self : ⇑(h.extendOp hħ hj isPowerBoundedBy_self) =
    powerShift (closureOp j (j ∘ₗ A)) := by
  refine h.eq_of_powerMap hħ hj (ContinuousLinearMap.continuous _) ?_ fun v => ?_
  · exact Continuous.subtype_mk (continuous_pi fun i => continuous_val _ (i + 1)) _
  · rw [extendOp_powerMap, powerShift_powerMap]

lemma extendOp_one : ⇑(h.extendOp hħ hj isPowerBoundedBy_one) = id :=
  h.eq_of_powerMap hħ hj (ContinuousLinearMap.continuous _) continuous_id fun v => by
    rw [extendOp_powerMap, one_apply_eq_self, id]

/-- The extension of `B`, applied to a state of `V`. -/
lemma powerInclusion_extendOp (hB : IsPowerBoundedBy j A B) {x : V_A} {v : V}
    (hx : powerInclusion _ x = j v) : powerInclusion _ (h.extendOp hħ hj hB x) = j (B v) := by
  obtain rfl : x = J v := injective_powerInclusion _ hx
  rw [extendOp_powerMap, powerInclusion_powerMap]

/-- **If `B'` is the adjoint of `B` on `V`, then so are the extensions.** -/
theorem inner_extendOp (hB : IsPowerBoundedBy j A B) (hB' : IsPowerBoundedBy j A B')
    (hBB' : ∀ v w, ⟪j (B v), j w⟫_ℂ = ⟪j v, j (B' w)⟫_ℂ) (x y : V_A) :
    ⟪powerInclusion _ (h.extendOp hħ hj hB x), powerInclusion _ y⟫_ℂ =
      ⟪powerInclusion _ x, powerInclusion _ (h.extendOp hħ hj hB' y)⟫_ℂ := by
  have hι := continuous_powerInclusion (closureOp j (j ∘ₗ A))
  have h1 : ∀ v y, ⟪powerInclusion _ (h.extendOp hħ hj hB (J v)), powerInclusion _ y⟫_ℂ =
      ⟪powerInclusion _ (J v), powerInclusion _ (h.extendOp hħ hj hB' y)⟫_ℂ := fun v y =>
    congrFun (h.eq_of_powerMap hħ hj (continuous_const.inner hι)
      (continuous_const.inner (hι.comp (ContinuousLinearMap.continuous _))) fun w => by
        rw [Function.comp_apply, extendOp_powerMap, extendOp_powerMap]
        exact hBB' v w) y
  exact congrFun (h.eq_of_powerMap hħ hj ((hι.comp (ContinuousLinearMap.continuous _)).inner
    continuous_const) (hι.inner continuous_const) fun v => h1 v y) x

/-- A bound `‖Aᵏ B v‖ ≤ C ‖Aᵏ v‖` extends to `V_A`. -/
lemma norm_extendOp_le (hB : IsPowerBoundedBy j A B) {C : ℝ} {k l : ℕ}
    (hC : ∀ v, ‖j ((A ^ k) (B v))‖ ≤ C * ‖j ((A ^ l) v)‖) (x : V_A) :
    ‖(h.extendOp hħ hj hB x).1 k‖ ≤ C * ‖x.1 l‖ := by
  refine (h.denseRange_powerMap hħ hj).induction_on
    (p := fun x => ‖(h.extendOp hħ hj hB x).1 k‖ ≤ C * ‖x.1 l‖) x
    (isClosed_le ((continuous_val _ k).comp (ContinuousLinearMap.continuous _)).norm
      (continuous_const.mul (continuous_val _ l).norm)) fun v => ?_
  rw [extendOp_powerMap]
  exact hC v

/-- **`V_A` with the extended observables is a quantum vector space**, with the topology of the
powers of `Ā`. Here `X` contains `A`, and all observables are bounded by the powers of `A`. -/
theorem isStateSpace_extend [SecondCountableTopology H] {κ : Type*} {X : κ → Module.End ℂ V}
    (hX : ∀ a, IsPowerBoundedBy j A (X a)) (hs : ∀ a v w, ⟪j (X a v), j w⟫_ℂ = ⟪j v, j (X a w)⟫_ℂ)
    {a₀ : κ} (ha₀ : X a₀ = A) :
    IsStateSpace (powerInclusion (closureOp j (j ∘ₗ A)))
        (fun a => (h.extendOp hħ hj (hX a) : Module.End ℂ V_A)) ∧
      topology (core (powerInclusion (closureOp j (j ∘ₗ A))))
        (fun a => (h.extendOp hħ hj (hX a) : Module.End ℂ V_A)) = instTopologicalSpaceSubtype := by
  have hsa := h.isSelfAdjoint hħ hj
  have hd : DenseRange (powerInclusion (closureOp j (j ∘ₗ A))) :=
    hj.mono (by rintro _ ⟨v, rfl⟩; exact ⟨J v, rfl⟩)
  have hV := isStateSpace_powerSpace hsa.isClosed hsa.isFormalAdjoint hd
  have hself : (h.extendOp hħ hj (hX a₀) : Module.End ℂ V_A) =
      powerShift (closureOp j (j ∘ₗ A)) := by
    subst ha₀
    exact LinearMap.ext fun x => congrFun (h.extendOp_self hħ hj) x
  have ht : topology (core (powerInclusion (closureOp j (j ∘ₗ A))))
      (fun a => (h.extendOp hħ hj (hX a) : Module.End ℂ V_A)) =
        topology (core (powerInclusion (closureOp j (j ∘ₗ A))))
          (fun _ : Unit => powerShift (closureOp j (j ∘ₗ A))) := by
    refine topology_eq_of_continuous (fun _ => ?_) fun a => ?_
    · rw [← hself]
      exact Algebra.subset_adjoin ⟨a₀, rfl⟩
    · rw [topology_powerSpace]
      exact (h.extendOp hħ hj (hX a)).continuous
  exact ⟨hV.of_topology_eq (fun a => h.inner_extendOp hħ hj (hX a) (hX a) (hs a)) ht,
    ht.trans topology_powerSpace⟩

/-- **A unitary operator that maps `V` to itself maps `V_A` to itself**, if `‖Aᵏ W v‖` is bounded by
finitely many `‖Aⁱ v‖`. A bound `‖Aᵏ W v‖ ≤ C ‖Aᵏ v‖` holds on `V_A` too. -/
theorem exists_extend_unitary {W : H ≃ₗᵢ[ℂ] H} (hW : ∀ v, ∃ w, j w = W (j v)) {C : ℕ → ℝ}
    (hC : ∀ k v w, j w = W (j v) → ‖j ((A ^ k) w)‖ ≤ C k * ‖j ((A ^ k) v)‖) (x : V_A) :
    ∃ y : V_A, powerInclusion _ y = W (powerInclusion _ x) ∧ ∀ k, ‖y.1 k‖ ≤ C k * ‖x.1 k‖ := by
  obtain ⟨v, hv⟩ := h.exists_seq_tendsto hħ hj x
  choose w hw using fun n => hW (v n)
  -- the sequences `Aᵏ W vₙ` are Cauchy
  have hcau : ∀ k, CauchySeq fun n => j ((A ^ k) (w n)) := fun k => by
    have hc := (hv k).cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hc ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hc.const_mul (C k))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
    exact hC k _ _ (by rw [map_sub, map_sub, map_sub, hw, hw])
  choose y hy using fun k => cauchySeq_tendsto_of_complete (hcau k)
  have hcl := (h.isSelfAdjoint hħ hj).isClosed
  refine ⟨⟨y, fun k => ?_⟩, ?_, fun k => ?_⟩
  · refine IsClosed.mem_of_tendsto hcl ((hy k).prodMk_nhds (hy (k + 1))) (.of_forall fun n => ?_)
    rw [pow_succ', mul_apply_eq_comp]
    exact h.mem_graph hħ hj _
  · refine tendsto_nhds_unique (hy 0) ?_
    exact ((W.continuous.tendsto _).comp (hv 0)).congr fun n => (hw n).symm
  · exact le_of_tendsto_of_tendsto' (hy k).norm ((hv k).norm.const_mul (C k)) fun n =>
      hC k _ _ (hw n)

end IsGeneratedOn

end QuantumEnsembles
