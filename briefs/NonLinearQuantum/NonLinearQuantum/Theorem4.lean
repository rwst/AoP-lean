/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import NonLinearQuantum
public import ForPhyslib.QuantumMechanics.UnitaryEquivalence

/-!
# Non-linear representations: Theorem 4

Theorem 4 of the brief says that condition QMLIN is false: "whenever quantum states are represented
as rays of a Hilbert space, superpositions, observables, and evolution must be represented using
the ordinary linear structure of that Hilbert space". The brief does not define a representation;
this module does, and proves the theorem.

* `IsQuantumRep f`  a bijection `f : H → K` between separable complex Hilbert spaces carries the
  quantum model of `H` (QST:H) onto rays of `K`: it keeps rays, norms and the Born rule, and comes
  with a real-linear bijection `D` of the operators that maps density operators exactly onto
  density operators, sends the pure state of each unit vector `x` to that of `f x`, and keeps the
  von Neumann entropy. The density operators thus carry over through the pure states, as in the
  brief's "density operators will be left unchanged together with their entropy".
* `IsLinearRep f`  superpositions, observables and evolution are represented with the linear
  structure of `K`: `f (x + y)` is a nonzero multiple of `f x + f y` (the same state), and for
  every self-adjoint `A` and unitary `U` on `H` there is a self-adjoint `B` and a unitary `V` on
  `K` with `f ∘ A = B ∘ f` and `f ∘ U = V ∘ f`.
* `QMLIN`  every representation is linear.

Results:
* `isQuantumRep_nlMap`  for every `v` and `θ`, the brief's `m` is a representation, with `D`
  the identity: `m` does not move any ray, so it does not move any pure
  state (`proj_nlMap`), and the density operators are literally unchanged;
* `not_superposition_nlMap`, `not_observable_nlMap`, `not_evolution_nlMap`  for `θ ∈ (0, 2π)`
  and an orthonormal pair `v, w`, none of the three clauses of `IsLinearRep` holds for `m` (the
  third in dimension two, where the swap is unitary);
* `theorem4`  **Theorem 4**: QMLIN is false.

Two checks that the definitions are not vacuous:
* `isQuantumRep_of_unitary`, `isLinearRep_of_unitary`  a unitary `e : H ≃ₗᵢ K` is a linear
  representation, with `D ρ = e ρ e⁻¹`;
* `isLinearRep_twistedIsometry` (module `NonLinearQuantum.DensityOperators`)  in particular `m`,
  read as a map into `m(E)` with the structure carried over along it, is a linear representation.
  So Theorem 4 holds because "that Hilbert space" is `H` with its given addition; `m(H)` with its
  own addition satisfies QMLIN.
-/

open scoped InnerProductSpace
open QuantumMechanics QuantumMechanics.Wigner Complex

@[expose] public noncomputable section

namespace NonLinearQuantum

/-! ### Representations and QMLIN -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `x` and `y` represent the same state: `y` is a nonzero multiple of `x`. -/
def SameState (x y : E) : Prop := ∃ c : ℂ, c ≠ 0 ∧ y = c • x

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- QST:H carried over by `f : H → K`: the pure states of `H`, as rays, become rays of `K` with
the same Born rule, and the density operators of `H` become those of `K`, pure state by pure
state, with the same entropy. -/
structure IsQuantumRep (f : H → K) : Prop where
  bijective : Function.Bijective f
  sameState_iff : ∀ x y, SameState (f x) (f y) ↔ SameState x y
  norm_map : ∀ x, ‖f x‖ = ‖x‖
  born_map : ∀ x y, born (f x) (f y) = born x y
  ensembles : ∃ D : (H →L[ℂ] H) ≃ₗ[ℝ] (K →L[ℂ] K),
    (∀ ρ, IsDensityOperator (D ρ) ↔ IsDensityOperator ρ) ∧
    (∀ x, ‖x‖ = 1 → D (proj x) = proj (f x)) ∧
    ∀ ρ, IsDensityOperator ρ → vonNeumannEntropy (D ρ) = vonNeumannEntropy ρ

/-- QMLIN for `f`: superpositions are represented by vector addition of `K` (up to the state),
observables by self-adjoint operators of `K`, and evolution by unitary operators of `K`. -/
structure IsLinearRep (f : H → K) : Prop where
  superposition : ∀ x y, SameState (f x + f y) (f (x + y))
  observables : ∀ A : H →L[ℂ] H, IsSelfAdjoint A →
    ∃ B : K →L[ℂ] K, IsSelfAdjoint B ∧ ∀ x, f (A x) = B (f x)
  evolution : ∀ U ∈ unitary (H →L[ℂ] H),
    ∃ V ∈ unitary (K →L[ℂ] K), ∀ x, f (U x) = V (f x)

end Defs

/-- **Condition QMLIN**: whenever the quantum model of a separable Hilbert space `H` is represented
on the rays of a separable Hilbert space `K`, the representation is linear. -/
def QMLIN : Prop :=
  ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (f : H → K),
    IsQuantumRep f → IsLinearRep f

/-! ### The brief's `m` is a representation -/

section NlMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) (θ : ℝ)

/-- `m` does not move any pure state: `|m x⟩⟨m x| = |x⟩⟨x|`. -/
theorem proj_nlMap (x : E) : proj (nlMap v θ x) = proj x := by
  ext y
  have h : (starRingEnd ℂ) (phase v θ x) * phase v θ x = 1 := by
    rw [conj_mul', norm_phase]
    simp
  simp only [proj_apply, nlMap, inner_smul_left, smul_smul]
  rw [mul_comm _ (phase v θ x), ← mul_assoc, mul_comm (phase v θ x), h, one_mul]

theorem sameState_nlMap_iff (x y : E) :
    SameState (nlMap v θ x) (nlMap v θ y) ↔ SameState x y := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨(phase v θ y)⁻¹ * c * phase v θ x,
      mul_ne_zero (mul_ne_zero (inv_ne_zero (phase_ne_zero v θ y)) hc) (phase_ne_zero v θ x), ?_⟩
    simp only [nlMap] at h
    rw [mul_assoc, mul_smul, ← smul_smul c, ← h, smul_smul,
      inv_mul_cancel₀ (phase_ne_zero v θ y), one_smul]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, nlMap_smul v θ c x⟩

section

variable {v} {w : E}

/-- Superpositions are not represented by vector addition, not even up to the state:
`m (v + w)` is not a multiple of `m v + m w`. -/
theorem not_superposition_nlMap (hvw : Orthonormal ℂ ![v, w]) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ SameState (nlMap v θ v + nlMap v θ w) (nlMap v θ (v + w)) := by
  rintro ⟨c, -, h⟩
  rw [nlMap_add hvw, nlMap_left hvw, nlMap_right hvw] at h
  have h1 := congrArg (inner ℂ w) h
  have h2 := congrArg (inner ℂ v) h
  simp only [inner_add_right, inner_smul_right, inner_right_left hvw, inner_right_right hvw,
    inner_left_left hvw, inner_left_right hvw, mul_zero, zero_add, add_zero, mul_one] at h1 h2
  rw [← h1] at h2
  have hne : exp ((θ / 2 : ℝ) * I) ≠ 0 := exp_ne_zero _
  have : exp (θ * I) = 1 := by
    have := mul_left_cancel₀ hne (h2.symm.trans (mul_one _).symm)
    exact this
  exact exp_mul_I_ne_one hθ.1 hθ.2 this

/-- The swap `A` is self-adjoint, but `m ∘ A = B ∘ m` holds for no additive `B`, in particular
for no self-adjoint operator. -/
theorem not_observable_nlMap (hvw : Orthonormal ℂ ![v, w]) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ ∃ B : E →L[ℂ] E, ∀ x, nlMap v θ (swapOp v w x) = B (nlMap v θ x) := by
  rintro ⟨B, hB⟩
  have h : ∀ y, nlMap v θ (swapOp v w (nlMap v (-θ) y)) = B y := fun y => by
    rw [hB, nlMap_nlMap_neg]
  apply not_map_add_transport_swapOp hvw hθ
  rw [h, h, h, map_add]

end

variable [CompleteSpace E]

/-- For every `v` and `θ`, the brief's `m` is a representation of the quantum model of `E` on the
rays of `E`, and the density operators are left unchanged (`D` is the identity). -/
theorem isQuantumRep_nlMap : IsQuantumRep (nlMap v θ) where
  bijective := (nlHomeomorph v θ).bijective
  sameState_iff := sameState_nlMap_iff v θ
  norm_map := norm_nlMap v θ
  born_map := born_nlMap v θ
  ensembles := ⟨LinearEquiv.refl ℝ _, fun _ => Iff.rfl,
    fun x _ => (proj_nlMap v θ x).symm, fun _ _ => rfl⟩

variable {v} {w : E}

/-- `m ∘ A = V ∘ m` holds for no unitary `V`; in dimension two the swap `A` is itself unitary
(`swapOp_mem_unitary`). -/
theorem not_evolution_nlMap (hvw : Orthonormal ℂ ![v, w]) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ ∃ V ∈ unitary (E →L[ℂ] E), ∀ x, nlMap v θ (swapOp v w x) = V (nlMap v θ x) :=
  fun ⟨V, _, hV⟩ => not_observable_nlMap hvw hθ ⟨V, hV⟩

/-- For `θ ∈ (0, 2π)` and an orthonormal pair `v, w`, `m` is a representation that is not linear:
none of the three clauses of QMLIN holds for it. In dimension two the swap is self-adjoint and
unitary, so it is a counterexample for observables and for evolution. -/
theorem not_isLinearRep_nlMap (hE : Module.finrank ℂ E = 2) (hvw : Orthonormal ℂ ![v, w])
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    IsQuantumRep (nlMap v θ) ∧
    ¬ SameState (nlMap v θ v + nlMap v θ w) (nlMap v θ (v + w)) ∧
    (IsSelfAdjoint (swapOp v w) ∧
      ¬ ∃ B : E →L[ℂ] E, IsSelfAdjoint B ∧ ∀ x, nlMap v θ (swapOp v w x) = B (nlMap v θ x)) ∧
    (swapOp v w ∈ unitary (E →L[ℂ] E) ∧
      ¬ ∃ V ∈ unitary (E →L[ℂ] E), ∀ x, nlMap v θ (swapOp v w x) = V (nlMap v θ x)) :=
  ⟨isQuantumRep_nlMap v θ, not_superposition_nlMap hvw hθ,
    ⟨isSelfAdjoint_swapOp, fun ⟨B, _, hB⟩ => not_observable_nlMap hvw hθ ⟨B, hB⟩⟩,
    ⟨swapOp_mem_unitary hE hvw, not_evolution_nlMap hvw hθ⟩⟩

end NlMap

/-! ### Theorem 4 -/

/-- **Theorem 4**: condition QMLIN is false. The counterexample is the brief's: `m` on `ℂ²` with
`v = |z+⟩`, `w = |z-⟩` and `θ = π`. -/
theorem theorem4 : ¬ QMLIN := by
  intro h
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hvw : Orthonormal ℂ ![b 0, b 1] := by
    convert b.orthonormal
    ext i : 1
    fin_cases i <;> rfl
  have hθ : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  exact not_superposition_nlMap hvw hθ
    ((h _ _ _ (isQuantumRep_nlMap (b 0) Real.pi)).superposition (b 0) (b 1))

/-! ### Unitaries are linear representations -/

section Unitary

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (e : H ≃ₗᵢ[ℂ] K)

lemma conjStarAlgEquiv_proj (x : H) : e.conjStarAlgEquiv (proj x) = proj (e x) := by
  ext y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, proj_apply, proj_apply, map_smul,
    ← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- A unitary is a representation, with `D ρ = e ρ e⁻¹`. -/
theorem isQuantumRep_of_unitary : IsQuantumRep e where
  bijective := e.bijective
  sameState_iff x y := by
    refine ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, e.injective (by rw [h, map_smul])⟩,
      fun ⟨c, hc, h⟩ => ⟨c, hc, by rw [h, map_smul]⟩⟩
  norm_map := e.norm_map
  born_map x y := by simp only [born, e.inner_map_map, e.norm_map]
  ensembles := ⟨e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.restrictScalars ℝ,
    fun _ => isDensityOperator_conjStarAlgEquiv_iff, fun x _ => conjStarAlgEquiv_proj e x,
    fun _ hρ => hρ.vonNeumannEntropy_conjStarAlgEquiv⟩

/-- A unitary is a linear representation. -/
theorem isLinearRep_of_unitary : IsLinearRep e where
  superposition x y := ⟨1, one_ne_zero, by rw [one_smul, map_add]⟩
  observables A hA := ⟨e.conjStarAlgEquiv A, isSelfAdjoint_conjStarAlgEquiv_iff.mpr hA,
    fun x => by rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]⟩
  evolution U hU := ⟨e.conjStarAlgEquiv U, by
    rw [Unitary.mem_iff] at hU ⊢
    rw [← map_star, ← map_mul, ← map_mul, hU.1, hU.2, map_one, and_self],
    fun x => by rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]⟩

end Unitary

end NonLinearQuantum
