/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import SchwartzEnsembles.QuantumVectorSpace.PowerSpace
public import SchwartzEnsembles.QuantumVectorSpace.UnitaryGroup

/-!
# The states that change smoothly under a unitary group

Let the unitary group `U t = e^{t A / (i ħ)}` act on `V`, let `A` be its generator on `V`, and let
`Ā` be the closure of `A`. This file proves two facts on the space of all states on which all powers
of `Ā` are finite.

* It consists of the states `ψ` for which `t ↦ U t ψ` can be differentiated any number of times.
* `V` is dense in it, in the topology of the powers of `Ā`. So a dense subspace that the group maps
  to itself determines the powers of `Ā`, and not only `Ā`.

They are used in section 9 of the note
"The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`).

## Main results

* `IsGeneratedOn.mem_graph_iff_hasDerivAt`: `Ā ψ = φ` iff `d/dt U t ψ = φ / (i ħ)` at `t = 0`;
* `IsGeneratedOn.exists_powerInclusion_iff_contDiff`: the first fact;
* `IsGeneratedOn.denseRange_shift_pow`: `(A + i)ᵏ V` is dense for every `k`;
* `IsGeneratedOn.exists_norm_pow_sub_lt`: the second fact.
-/

open Filter Topology QuantumMechanics Complex
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {ħ : ℝ}

/-- A state determines the sequence `v, T v, T² v, …`. -/
lemma injective_powerInclusion (T : H →ₗ.[ℂ] H) : Function.Injective (powerInclusion T) := by
  intro x y hxy
  refine Subtype.ext (funext fun k => ?_)
  induction k with
  | zero => exact hxy
  | succ k ih =>
    obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff _).1 (x.2 k)
    obtain ⟨c, hc, hc'⟩ := (LinearPMap.mem_graph_iff _).1 (y.2 k)
    simp only at ha ha' hc hc'
    rw [← ha', ← hc', Subtype.ext (ha.trans (ih.trans hc.symm))]

/-- `T` on the states on which all its powers are finite is symmetric, if `T` is. -/
lemma inner_powerShift {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T) (x y : powerSpace T) :
    ⟪powerInclusion T (powerShift T x), powerInclusion T y⟫_ℂ =
      ⟪powerInclusion T x, powerInclusion T (powerShift T y)⟫_ℂ := by
  obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph x)
  obtain ⟨b, hb, hb'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph y)
  simp only at ha ha' hb hb'
  rw [← ha, ← ha', ← hb, ← hb']
  exact hT a b

/-- `V` as a part of the space of all states on which the powers of `T` are finite. -/
def powerMap {A : Module.End ℂ V} {T : H →ₗ.[ℂ] H}
    (hT : ∀ v, (j v, j (A v)) ∈ T.graph) : V →ₗ[ℂ] powerSpace T where
  toFun v := ⟨fun k => j ((A ^ k) v), fun k => by
    change (j ((A ^ k) v), j ((A ^ (k + 1)) v)) ∈ _
    rw [pow_succ', mul_apply_eq_comp]
    exact hT _⟩
  map_add' v w := Subtype.ext (funext fun k => by
    change j ((A ^ k) (v + w)) = j ((A ^ k) v) + j ((A ^ k) w)
    rw [map_add, map_add])
  map_smul' c v := Subtype.ext (funext fun k => by
    change j ((A ^ k) (c • v)) = c • j ((A ^ k) v)
    rw [map_smul, map_smul])

lemma powerMap_apply {A : Module.End ℂ V} {T : H →ₗ.[ℂ] H}
    (hT : ∀ v, (j v, j (A v)) ∈ T.graph) (v : V) (k : ℕ) :
    (powerMap hT v).1 k = j ((A ^ k) v) := rfl

lemma powerInclusion_powerMap {A : Module.End ℂ V} {T : H →ₗ.[ℂ] H}
    (hT : ∀ v, (j v, j (A v)) ∈ T.graph) (v : V) :
    powerInclusion T (powerMap hT v) = j v := rfl

lemma powerShift_powerMap {A : Module.End ℂ V} {T : H →ₗ.[ℂ] H}
    (hT : ∀ v, (j v, j (A v)) ∈ T.graph) (v : V) :
    powerShift T (powerMap hT v) = powerMap hT (A v) := Subtype.ext (funext fun k => by
  change j ((A ^ (k + 1)) v) = j ((A ^ k) (A v))
  rw [pow_succ, mul_apply_eq_comp])

/-- `‖v‖ ≤ ‖(A + i) v‖` and `‖A v‖ ≤ ‖(A + i) v‖` for a symmetric `A`. -/
lemma norm_le_norm_add_I {A : Module.End ℂ V}
    (hA : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A w)⟫_ℂ) (v : V) :
    ‖j v‖ ≤ ‖j ((A + I • (1 : Module.End ℂ V)) v)‖ ∧
      ‖j (A v)‖ ≤ ‖j ((A + I • (1 : Module.End ℂ V)) v)‖ := by
  have h1 : ‖j ((A + I • (1 : Module.End ℂ V)) v)‖ ^ 2 = ‖j (A v)‖ ^ 2 + ‖j v‖ ^ 2 := by
    have h2 : j ((A + I • (1 : Module.End ℂ V)) v) = j (A v) + I • j v := by
      simp [map_add, map_smul]
    have h3 : (⟪j (A v), I • j v⟫_ℂ).re = 0 := by
      have h4 : (starRingEnd ℂ) ⟪j (A v), j v⟫_ℂ = ⟪j (A v), j v⟫_ℂ := by
        rw [inner_conj_symm, ← hA]
      have h5 := conj_eq_iff_im.1 h4
      rw [inner_smul_right, mul_re, I_re, I_im, h5]
      ring
    have h6 := norm_add_sq (𝕜 := ℂ) (j (A v)) (I • j v)
    rw [h2, h6, norm_smul, norm_I, one_mul]
    change _ + 2 * (⟪j (A v), I • j v⟫_ℂ).re + _ = _
    rw [h3]
    ring
  constructor
  · exact le_of_sq_le_sq (by rw [h1]; nlinarith [sq_nonneg ‖j (A v)‖]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by rw [h1]; nlinarith [sq_nonneg ‖j v‖]) (norm_nonneg _)

/-- `‖Aᵐ v‖ ≤ ‖(A + i)ᴷ v‖` for `m ≤ K` and a symmetric `A`. -/
lemma norm_pow_le_norm_add_I_pow {A : Module.End ℂ V}
    (hA : ∀ v w, ⟪j (A v), j w⟫_ℂ = ⟪j v, j (A w)⟫_ℂ) {m K : ℕ} (hm : m ≤ K) (v : V) :
    ‖j ((A ^ m) v)‖ ≤ ‖j (((A + I • (1 : Module.End ℂ V)) ^ K) v)‖ := by
  set B := A + I • (1 : Module.End ℂ V)
  have hcomm : Commute A B := (Commute.refl A).add_right ((Commute.one_right A).smul_right I)
  induction K generalizing m v with
  | zero =>
    obtain rfl := Nat.le_zero.1 hm
    simp
  | succ K ih =>
    rcases m with _ | m
    · refine (ih (Nat.zero_le _) v).trans ?_
      rw [pow_succ' B, mul_apply_eq_comp]
      exact (norm_le_norm_add_I hA _).1
    · have h1 : (A ^ (m + 1)) v = (A ^ m) (A v) := by rw [pow_succ, mul_apply_eq_comp]
      have h2 : (B ^ K) (A v) = A ((B ^ K) v) := by
        have h3 := LinearMap.congr_fun (hcomm.pow_right K).eq v
        exact h3.symm
      rw [h1]
      refine (ih (Nat.le_of_succ_le_succ hm) (A v)).trans ?_
      rw [h2, pow_succ' B, mul_apply_eq_comp]
      exact (norm_le_norm_add_I hA _).2

namespace IsGeneratedOn

variable [CompleteSpace H] {A : Module.End ℂ V} {U : StronglyContinuousUnitaryGroup H}
  (hħ : ħ ≠ 0) (hj : DenseRange j) (h : IsGeneratedOn ħ j A U)

include hħ hj h

/-- `Ā` extends `A`. -/
lemma mem_graph (v : V) : (j v, j (A v)) ∈ (closureOp j (j ∘ₗ A)).graph := by
  obtain ⟨h1, h2⟩ := exists_mem_closureOp (B := j ∘ₗ A) (B' := j ∘ₗ A) hj (h.inner_apply hħ) v
  exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, h1⟩, rfl, h2⟩

/-- `U t` is `e^{t Ā / (i ħ)}` in the sense of the spectral theorem. -/
lemma eq_schrodingerPropagator (t : ℝ) :
    U t = schrodingerPropagator hħ (h.isSelfAdjoint hħ hj) t := by
  have hsa := h.isSelfAdjoint hħ hj
  refine ContinuousLinearMap.ext fun x => congrFun (hj.equalizer (U t).continuous
    (schrodingerPropagator hħ hsa t).continuous (funext fun v => ?_)) x
  obtain ⟨h0, h0'⟩ := exists_mem_closureOp (B := j ∘ₗ A) (B' := j ∘ₗ A) hj (h.inner_apply hħ) v
  have hP := solvesSchrodinger_schrodingerPropagator hħ hsa ⟨j v, h0⟩
  have h1 := norm_eq_of_hasDerivAt (ħ := ħ) (S := closureOp j (j ∘ₗ A)) hsa.isFormalAdjoint
    (x := fun t => U t (j v) - schrodingerPropagator hħ hsa t (j v)) (fun t => by
      obtain ⟨w, hw, hw'⟩ := h.exists_hasDerivAt hħ v t
      obtain ⟨h2, h2'⟩ := exists_mem_closureOp (B := j ∘ₗ A) (B' := j ∘ₗ A) hj
        (h.inner_apply hħ) w
      obtain ⟨h3, h3'⟩ := hP t
      rw [hw] at h2
      refine ⟨Submodule.sub_mem _ h2 h3, (hw'.sub h3').congr_deriv ?_⟩
      rw [← smul_sub]
      congr 1
      have h4 : closureOp j (j ∘ₗ A) ⟨U t (j v), h2⟩ = j (A w) := by
        refine Eq.trans ?_ h2'
        congr 1
        exact Subtype.ext hw.symm
      rw [← h4, ← LinearPMap.map_sub]
      rfl) t
  rw [U.map_zero, schrodingerPropagator_zero, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h1
  exact h1

/-- **`Ā ψ = φ` iff `d/dt U t ψ = φ / (i ħ)` at `t = 0`.** -/
theorem mem_graph_iff_hasDerivAt {ψ φ : H} : (ψ, φ) ∈ (closureOp j (j ∘ₗ A)).graph ↔
    HasDerivAt (fun t => U t ψ) ((I * ħ)⁻¹ • φ) 0 := by
  have hsa := h.isSelfAdjoint hħ hj
  have hU : (fun t => U t ψ) = fun t => schrodingerPropagator hħ hsa t ψ :=
    funext fun t => by rw [h.eq_schrodingerPropagator hħ hj]
  have key : ∀ hψ : ψ ∈ (closureOp j (j ∘ₗ A)).domain, HasDerivAt (fun t => U t ψ)
      ((I * ħ)⁻¹ • closureOp j (j ∘ₗ A) ⟨ψ, hψ⟩) 0 := fun hψ => by
    obtain ⟨h1, h2⟩ := solvesSchrodinger_schrodingerPropagator hħ hsa ⟨ψ, hψ⟩ 0
    rw [hU]
    refine h2.congr_deriv ?_
    congr 2
    refine Subtype.ext ?_
    simp [schrodingerPropagator_zero]
  have hne : (I * ħ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ))
  constructor
  · intro hψ
    obtain ⟨⟨y, hy⟩, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hψ
    obtain rfl : y = ψ := h1
    rw [← show _ = φ from h2]
    exact key hy
  · intro hd
    have hψ : ψ ∈ (closureOp j (j ∘ₗ A)).domain :=
      (differentiableAt_schrodingerPropagator_iff hħ hsa ψ 0).1 (hU ▸ hd.differentiableAt)
    have h1 := smul_right_injective H hne ((key hψ).unique hd)
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨ψ, hψ⟩, rfl, h1⟩

/-- `d/dt U t ψ = U t (Ā ψ) / (i ħ)` for `ψ` in the domain of `Ā`. -/
lemma hasDerivAt_of_mem_graph {ψ φ : H} (hψ : (ψ, φ) ∈ (closureOp j (j ∘ₗ A)).graph) (t : ℝ) :
    HasDerivAt (fun s => U s ψ) ((I * ħ)⁻¹ • U t φ) t := by
  have h0 := (h.mem_graph_iff_hasDerivAt hħ hj).1 hψ
  have h1 := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have h2 : HasDerivAt (fun s : ℝ => U t (U s ψ)) ((I * ħ)⁻¹ • U t φ) (t - t) := by
    rw [sub_self]
    exact h1.congr_deriv (map_smul (U t) _ _)
  refine (h2.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
  change U s ψ = (U t * U (s - t)) ψ
  rw [← U.map_add, add_sub_cancel]

/-- **The smooth states of a unitary group.** All powers of the generator `Ā` are finite on `ψ` iff
`t ↦ e^{t Ā / (i ħ)} ψ` can be differentiated any number of times. -/
theorem exists_powerInclusion_iff_contDiff {ψ : H} :
    (∃ x, powerInclusion (closureOp j (j ∘ₗ A)) x = ψ) ↔ ContDiff ℝ ∞ fun t => U t ψ := by
  set T := closureOp j (j ∘ₗ A)
  have hne : (I * ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ)
  constructor
  · rintro ⟨x, rfl⟩
    refine contDiff_infty.2 fun n => ?_
    have key : ∀ (n : ℕ) (k : ℕ), ContDiff ℝ n fun t => U t (x.1 k) := fun n => by
      induction n with
      | zero =>
        exact fun k => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
          (h.hasDerivAt_of_mem_graph hħ hj (x.2 k) t).continuousAt)
      | succ n ih =>
        intro k
        have h1 := fun t => h.hasDerivAt_of_mem_graph hħ hj (x.2 k) t
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
        rw [show deriv (fun t => U t (x.1 k)) = fun t => (I * ħ : ℂ)⁻¹ • U t (x.1 (k + 1)) from
          funext fun t => (h1 t).deriv]
        exact (ih (k + 1)).const_smul _
    exact key n 0
  · intro hψ
    refine (range_powerInclusion ψ).2 fun k => ?_
    induction k generalizing ψ with
    | zero => simp
    | succ k ih =>
      have h1 := (hψ.differentiable (by simp) 0).hasDerivAt
      set φ : H := (I * ħ : ℂ) • deriv (fun t => U t ψ) 0
      have h2 : (ψ, φ) ∈ T.graph := (h.mem_graph_iff_hasDerivAt hħ hj).2 (by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        exact h1)
      have h3 : ContDiff ℝ ∞ fun t => U t φ := by
        have h4 : (fun t => U t φ) = fun t => (I * ħ : ℂ) • deriv (fun t => U t ψ) t := by
          funext t
          rw [(h.hasDerivAt_of_mem_graph hħ hj h2 t).deriv, smul_smul,
            mul_inv_cancel₀ hne, one_smul]
        rw [h4]
        exact (contDiff_infty_iff_deriv.1 hψ).2.const_smul _
      obtain ⟨⟨y, hy⟩, h5, h6⟩ := (LinearPMap.mem_graph_iff _).1 h2
      obtain rfl : y = ψ := h5
      exact LinearPMap.mem_domainPow_succ.2 ⟨hy, (show _ = φ from h6) ▸ ih h3⟩

/-- **`(A + i)ᵏ V` is dense** for every `k`, if `V` is dense and the group maps `V` to itself. -/
theorem denseRange_shift_pow (k : ℕ) :
    DenseRange (j ∘ₗ (A + I • (1 : Module.End ℂ V)) ^ k) := by
  set B := A + I • (1 : Module.End ℂ V)
  -- the group commutes with the powers of `A + i`
  have hB : ∀ k t v w, j w = U t (j v) → j ((B ^ k) w) = U t (j ((B ^ k) v)) := fun k => by
    induction k with
    | zero => exact fun t v w hw => hw
    | succ k ih =>
      intro t v w hw
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have h1 := ih t v w hw
      have h2 := h.apply_apply hħ h1
      simp only [B, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
        map_smul]
      rw [h2, h1]
  induction k with
  | zero => simpa using hj
  | succ k ih =>
    have hd : Dense (LinearMap.range (j ∘ₗ B ^ (k + 1)) : Set H) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro χ hχ
      have hχ' : ∀ v, ⟪χ, j ((B ^ (k + 1)) v)⟫_ℂ = 0 := fun v =>
        (Submodule.mem_orthogonal' _ _).1 hχ _ ⟨v, rfl⟩
      refine ih.eq_zero_of_inner_left ℂ fun v => ?_
      -- `f t = ⟨χ, U t (A + i)ᵏ v⟩` solves `f' = - f / ħ` and is bounded
      have h1 := eq_zero_of_hasDerivAt_of_norm_le (f := fun t => ⟪χ, U t (j ((B ^ k) v))⟫_ℂ)
        (c := -ħ⁻¹) (M := ‖χ‖ * ‖j ((B ^ k) v)‖) (neg_ne_zero.2 (inv_ne_zero hħ)) (fun t => ?_)
        fun t => ?_
      · simpa [U.map_zero] using h1
      · have h2 := ((innerSL ℂ χ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
          (h.hasDerivAt t ((B ^ k) v))
        refine h2.congr_deriv ?_
        change ⟪χ, (I * ħ)⁻¹ • U t (j (A ((B ^ k) v)))⟫_ℂ = _
        obtain ⟨w, hw⟩ := h.exists_eq t v
        have h3 : j (A ((B ^ k) v)) = j ((B ^ (k + 1)) v) - I • j ((B ^ k) v) := by
          rw [pow_succ', mul_apply_eq_comp]
          simp [B]
        have h4 := hχ' w
        rw [hB _ t v w hw] at h4
        rw [h3, map_sub, map_smul, inner_smul_right, inner_sub_right, h4, inner_smul_right]
        have h5 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
        push_cast
        field_simp
        ring
      · refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [show ‖U t (j ((B ^ k) v))‖ = ‖j ((B ^ k) v)‖ from
          Unitary.norm_map ⟨U t, U.mem_unitary t⟩ _]
    exact hd

/-- **`V` is dense in the space of all states on which the powers of `Ā` are finite**, in the
topology of these powers, if the group maps `V` to itself. -/
theorem exists_norm_pow_sub_lt (x : powerSpace (closureOp j (j ∘ₗ A))) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ v, ∀ k ≤ K, ‖x.1 k - j ((A ^ k) v)‖ < ε := by
  let T := closureOp j (j ∘ₗ A)
  have hs := inner_powerShift (h.isSelfAdjoint hħ hj).isFormalAdjoint
  set S := powerShift T + I • (1 : Module.End ℂ (powerSpace T))
  set B := A + I • (1 : Module.End ℂ V)
  let J := powerMap (h.mem_graph hħ hj)
  have hJ : ∀ v, S (J v) = J (B v) := fun v => by
    simp only [S, B, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
      map_smul]
    rw [powerShift_powerMap]
  have hJ' : ∀ k v, (S ^ k) (J v) = J ((B ^ k) v) := fun k v => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hJ, pow_succ', mul_apply_eq_comp]
  obtain ⟨v, hv⟩ := (h.denseRange_shift_pow hħ hj K).exists_dist_lt
    (powerInclusion T ((S ^ K) x)) hε
  refine ⟨v, fun k hk => ?_⟩
  have h1 := norm_pow_le_norm_add_I_pow hs hk (x - J v)
  rw [powerInclusion_pow] at h1
  refine lt_of_le_of_lt (show ‖x.1 k - j ((A ^ k) v)‖ ≤ _ from h1) ?_
  change ‖powerInclusion T ((S ^ K) (x - J v))‖ < ε
  rw [map_sub, hJ', map_sub, ← dist_eq_norm]
  exact hv

end IsGeneratedOn

end QuantumEnsembles
