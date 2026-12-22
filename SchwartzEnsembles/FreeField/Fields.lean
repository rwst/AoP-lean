/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Data.Finsupp.Encodable
public import QuantumVectorSpaces.FurtherResults.Irreducibility
public import SchwartzEnsembles.FreeField.Basic
public import SchwartzEnsembles.QuantumVectorSpace.Commutator

/-!
# The free scalar field: `V` is a quantum vector space

Proposition 7 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), for arbitrary values `h j ≥ c > 0` of the one-particle observable and
countably many modes. See `SchwartzEnsembles.FreeField.Basic` for the model.

## Main definitions

* `field ħ f`, `momentum ħ f`: `Φ(f) = √(ħ/2) (a(f) + a†(f))` and `Π(f) = -i √(ħ/2) (a(f) - a†(f))`;
* `FieldIndex ι`, `fieldObs h ħ`: the defining observables `Φⱼ`, `Πⱼ`, `I` and `D`;
* `smearedObs h ħ`: these, and all `Φ(f)` and `Π(f)`.

For real `f` these are the smeared fields of the note. They are defined for complex `f` too, and
`Π(f) = Φ(i f)` (`momentum_eq_field`), so that one proof is enough for both.

## Main results

* `isQuantumVectorSpace_fock`, `isStateSpace_fock`: **Proposition 7 (1)**, `V` is a quantum vector
  space, with the Lie algebra of an oscillator with the modes `ι`;
* `isFullGenerator_fock`: **Proposition 7 (2)**, the powers of `1 + D` generate the topology, and
  `V` contains every state on which all of them are finite;
* `isSelfAdjoint_field`, `isSelfAdjoint_momentum`, `isSelfAdjoint_fockOp`: **Proposition 7 (3)**,
  the defining observables are generators, and so are all `Φ(f)` and `Π(f)`. The proof is the
  commutator theorem of Nelson, as in part (5) of the note, not his theorem on analytic vectors;
* `exists_eq_smul_one_of_commute`, `isIrreducible_fock`: **Proposition 7 (4)**;
* `continuous_annihilation`, `continuous_creation`, `isStateSpace_smeared`, `topology_smeared_eq`:
  **Proposition 7 (5)**, the smeared fields are continuous on `V`, and to add them to the defining
  observables does not change the topology.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace Complex

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

/-! ### Identities for the commutators

They are stated for the operators on an arbitrary vector space `W` and used for `W = V`. -/

section Algebra

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private lemma commutator_ladder {a b a' b' : Module.End ℂ W} {z w s : ℂ}
    (h1 : a * b' - b' * a = z • (1 : Module.End ℂ W))
    (h2 : a' * b - b * a' = w • (1 : Module.End ℂ W)) (h3 : a * a' = a' * a)
    (h4 : b * b' = b' * b) :
    (s • (a + b)) * (s • (a' + b')) - (s • (a' + b')) * (s • (a + b)) =
      (s * s * (z - w)) • (1 : Module.End ℂ W) := by
  have h5 : (s • (a + b)) * (s • (a' + b')) - (s • (a' + b')) * (s • (a + b)) =
      (s * s) • ((a * b' - b' * a) - (a' * b - b * a') +
        (a * a' - a' * a) + (b * b' - b' * b)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
    module
  rw [h5, h1, h2, h3, h4, sub_self, sub_self, add_zero, add_zero, ← sub_smul, smul_smul]

lemma commutator_sum {a b a' b' d : Module.End ℂ W} {s : ℂ} (h1 : a * d - d * a = a')
    (h2 : d * b - b * d = b') : (s • (a + b)) * d - d * (s • (a + b)) =
      I • ((-I * s) • (a' - b')) := by
  have h3 : I * (-I * s) = s := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [smul_smul, h3, ← h1, ← h2]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  module

private lemma sub_eq_neg_smul {a b c : Module.End ℂ W} {z w : ℂ}
    (h1 : a * b - b * a = z • c) (h2 : w = -z) :
    b * a - a * b = w • c := by
  rw [h2, neg_smul, ← h1, neg_sub]

private lemma one_comm (a : Module.End ℂ W) : a * 1 - 1 * a = 0 := by simp

private lemma one_comm' (a : Module.End ℂ W) : 1 * a - a * 1 = 0 := by simp

private lemma self_comm (a : Module.End ℂ W) : a * a - a * a = 0 := sub_self _

private lemma eq_of_add_of_sub {a b a' b' : W} (h1 : a + b = a' + b')
    (h2 : a - b = a' - b') : a = a' := by
  have h3 : (2 : ℂ) • a = (2 : ℂ) • a' := by
    have h4 : ∀ x y : W, (2 : ℂ) • x = (x + y) + (x - y) := fun x y => by module
    rw [h4 a b, h4 a' b', h1, h2]
  exact smul_right_injective _ two_ne_zero h3

/-- What commutes with `s (a + b)` and `-i s (a - b)` commutes with `a` and `b`. -/
lemma commute_ladder {T a b : Module.End ℂ W} {s : ℂ} (hs : s ≠ 0)
    (h1 : T * (s • (a + b)) = (s • (a + b)) * T)
    (h2 : T * ((-I * s) • (a - b)) = ((-I * s) • (a - b)) * T) (x : W) :
    T (a x) = a (T x) ∧ T (b x) = b (T x) := by
  have h3 := LinearMap.congr_fun h1 x
  have h4 := LinearMap.congr_fun h2 x
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map_smul, map_add, map_sub] at h3 h4
  have h5 := smul_right_injective _ hs h3
  have h6 := smul_right_injective _ (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hs) h4
  have h7 := eq_of_add_of_sub h5 h6
  exact ⟨h7, by rw [h7] at h5; exact add_left_cancel h5⟩

end Algebra

/-! ### The fields -/

/-- The field `Φ(f) = √(ħ/2) (a(f) + a†(f))`. -/
def field (ħ : ℝ) (f : OneParticle h) : Module.End ℂ (FockSpace h) :=
  ((√(ħ / 2) : ℝ) : ℂ) • (annihilation f + creation f)

/-- The conjugate field `Π(f) = -i √(ħ/2) (a(f) - a†(f))`. -/
def momentum (ħ : ℝ) (f : OneParticle h) : Module.End ℂ (FockSpace h) :=
  (-I * ((√(ħ / 2) : ℝ) : ℂ)) • (annihilation f - creation f)

/-- `Π(f) = Φ(i f)`. -/
lemma momentum_eq_field (f : OneParticle h) : momentum ħ f = field ħ (I • f) := by
  rw [momentum, field, annihilation_smul, creation_smul, conj_I]
  module

lemma field_ofReal_smul (c : ℝ) (f : OneParticle h) :
    field ħ ((c : ℂ) • f) = (c : ℂ) • field ħ f := by
  rw [field, field, annihilation_smul, creation_smul, conj_ofReal]
  module

/-- `Φ(f)` is symmetric. -/
theorem inner_field (f : OneParticle h) (ψ φ : FockSpace h) :
    ⟪incl h (field ħ f ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (field ħ f φ)⟫_ℂ := by
  simp only [field, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, inner_annihilation, inner_creation,
    conj_ofReal]
  ring

/-- `Π(f)` is symmetric. -/
theorem inner_momentum (f : OneParticle h) (ψ φ : FockSpace h) :
    ⟪incl h (momentum ħ f ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (momentum ħ f φ)⟫_ℂ := by
  rw [momentum_eq_field]
  exact inner_field _ ψ φ

/-- **The commutation relations of the fields**: `[Φ(f), Φ(g)] = i ħ Im ⟨f, g⟩`. -/
theorem field_mul_field (hħ : 0 ≤ ħ) (f g : OneParticle h) :
    field ħ f * field ħ g - field ħ g * field ħ f =
      (I * ħ) • (((⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ).im : ℂ) • 1) := by
  have h1 := annihilation_mul_creation f g
  have h2 := annihilation_mul_creation g f
  have h3 := annihilation_mul_annihilation f g
  have h4 := creation_mul_creation f g
  set z := ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ
  have h5 : ⟪diagonalInclusion h g, diagonalInclusion h f⟫_ℂ = conj z := (inner_conj_symm _ _).symm
  rw [h5] at h2
  have h6 : ((√(ħ / 2) : ℝ) : ℂ) * ((√(ħ / 2) : ℝ) : ℂ) = ħ / 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have h8 : z - conj z = 2 * z.im * I := by rw [sub_conj]; push_cast; rfl
  refine (commutator_ladder h1 h2 h3 h4).trans ?_
  rw [h6, h8, smul_smul]
  congr 1
  ring

/-- `[Φ(f), Π(g)] = i ħ Re ⟨f, g⟩`. -/
theorem field_mul_momentum (hħ : 0 ≤ ħ) (f g : OneParticle h) :
    field ħ f * momentum ħ g - momentum ħ g * field ħ f =
      (I * ħ) • (((⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ).re : ℂ) • 1) := by
  rw [momentum_eq_field, field_mul_field hħ, map_smul, inner_smul_right]
  simp

/-- `[Φ(f), D] = i Π(h f)`. -/
theorem field_mul_fockOp (f : OneParticle h) :
    field ħ f * fockOp h - fockOp h * field ħ f = I • momentum ħ (diagonalOp h f) := by
  exact commutator_sum (annihilation_mul_fockOp f) (fockOp_mul_creation f)

/-- `[Π(f), D] = -i Φ(h f)`. -/
theorem momentum_mul_fockOp (f : OneParticle h) :
    momentum ħ f * fockOp h - fockOp h * momentum ħ f = -I • field ħ (diagonalOp h f) := by
  rw [momentum_eq_field, field_mul_fockOp, map_smul, momentum_eq_field, smul_smul, I_mul_I]
  have h1 := field_ofReal_smul (ħ := ħ) (-1) (diagonalOp h f)
  push_cast at h1
  rw [h1]
  module

/-! ### Continuity -/

/-- The norm of `a(f) ψ` is bounded by that of `(1 + D) ψ`. -/
lemma exists_norm_annihilation_le (f : OneParticle h) : ∃ c : ℝ, 0 ≤ c ∧ ∀ ψ : FockSpace h,
    ‖incl h (annihilation f ψ)‖ ≤ c * ‖incl h ((1 + fockOp h) ψ)‖ := by
  have hs : 0 ≤ ∑' j, (h j)⁻¹ * ‖coeff f j‖ ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (inv_nonneg.2 (pos h j).le) (sq_nonneg _)
  refine ⟨√(∑' j, (h j)⁻¹ * ‖coeff f j‖ ^ 2), Real.sqrt_nonneg _, fun ψ => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hs]
  refine (norm_annihilation_sq_le f ψ).trans (mul_le_mul_of_nonneg_left ?_ hs)
  have h1 : ‖incl h ((1 + fockOp h) ψ)‖ ^ 2 = ‖incl h ψ‖ ^ 2 +
      2 * (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re + ‖incl h (fockOp h ψ)‖ ^ 2 := by
    rw [LinearMap.add_apply, map_add, one_apply_eq_self, norm_add_sq (𝕜 := ℂ)]
    rfl
  have h2 : 0 ≤ (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re :=
    (hasSum_inner_diagonalOp ψ).nonneg fun n => mul_nonneg (fockValue_nonneg n) (sq_nonneg _)
  nlinarith [sq_nonneg ‖incl h ψ‖, sq_nonneg ‖incl h (fockOp h ψ)‖]

variable (h) in
/-- The topology of `V`, defined by the powers of `D`. -/
@[instance_reducible]
def fockTopology : TopologicalSpace (FockSpace h) :=
  topology (core (incl h)) fun _ : Unit => fockOp h

variable [Countable ι]

/-- **`a(f)` is continuous on `V`.** -/
theorem continuous_annihilation (f : OneParticle h) :
    Continuous[fockTopology h, fockTopology h] (annihilation f) := by
  refine continuous_of_powerSum_le fockValue_nonneg fun k => ?_
  obtain ⟨C, hC, hk⟩ := (isFieldBound_fockValue (h := h)).exists_powerSum_annihilate_le
  refine ⟨k + 1, (∑' j, ‖coeff f j‖ₑ ^ 2).toReal * C, fun ψ => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (tsum_sq_ne_top f), mul_assoc,
    show coeff (annihilation f ψ) = _ from funext (coeff_annihilation f ψ)]
  exact hk k _ _

/-- **`a†(f)` is continuous on `V`.** -/
theorem continuous_creation (f : OneParticle h) :
    Continuous[fockTopology h, fockTopology h] (creation f) := by
  refine continuous_of_powerSum_le fockValue_nonneg fun k => ?_
  obtain ⟨C, hC, hk⟩ := (isFieldBound_fockValue (h := h)).exists_powerSum_create_le
  refine ⟨k + 1, (powerSum h k (coeff f)).toReal * C, fun ψ => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (show powerSum h k (coeff f) ≠ ⊤ from tsum_mul_sq_ne_top f k), mul_assoc,
    show coeff (creation f ψ) = _ from funext (coeff_creation f ψ)]
  exact hk k _ _

/-- **`Φ(f)` is continuous on `V`.** -/
theorem continuous_field (f : OneParticle h) :
    Continuous[fockTopology h, fockTopology h] (field ħ f) := by
  let := fockTopology h
  have hp : WithSeminorms (seminormFamily (core (incl h)) fun _ : Unit => fockOp h) :=
    withSeminorms _ _
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact ((continuous_annihilation f).add (continuous_creation f)).const_smul _

/-- **`Π(f)` is continuous on `V`.** -/
theorem continuous_momentum (f : OneParticle h) :
    Continuous[fockTopology h, fockTopology h] (momentum ħ f) := by
  rw [momentum_eq_field]
  exact continuous_field _

/-! ### The defining observables -/

/-- The labels of the defining observables: `Φⱼ`, `Πⱼ`, `I` and `D`. -/
inductive FieldIndex (ι : Type u) : Type u
  | field (j : ι)
  | momentum (j : ι)
  | one
  | sum

variable (h ħ) in
/-- The defining observables `Φⱼ`, `Πⱼ`, `I` and `D` of the field. -/
def fieldObs : FieldIndex ι → Module.End ℂ (FockSpace h)
  | .field j => field ħ (mode h j)
  | .momentum j => momentum ħ (mode h j)
  | .one => 1
  | .sum => fockOp h

variable (h ħ) in
/-- The defining observables, together with all `Φ(f)` and `Π(f)`. -/
def smearedObs : FieldIndex ι ⊕ (OneParticle h ⊕ OneParticle h) → Module.End ℂ (FockSpace h) :=
  Sum.elim (fieldObs h ħ) (Sum.elim (field ħ) (momentum ħ))

omit [Countable ι] in
lemma fockOp_mem_algebra : fockOp h ∈ algebra (fieldObs h ħ) := Algebra.subset_adjoin ⟨.sum, rfl⟩

omit [Countable ι] in
lemma fockOp_mem_algebra_smeared : fockOp h ∈ algebra (smearedObs h ħ) :=
  Algebra.subset_adjoin ⟨.inl .sum, rfl⟩

lemma inner_fieldObs (i : FieldIndex ι) (ψ φ : FockSpace h) :
    ⟪incl h (fieldObs h ħ i ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (fieldObs h ħ i φ)⟫_ℂ := by
  cases i with
  | field j => exact inner_field _ ψ φ
  | momentum j => exact inner_momentum _ ψ φ
  | one => rfl
  | sum => exact inner_diagonalOp ψ φ

lemma continuous_fieldObs (i : FieldIndex ι) :
    Continuous[fockTopology h, fockTopology h] (fieldObs h ħ i) := by
  cases i with
  | field j => exact continuous_field _
  | momentum j => exact continuous_momentum _
  | one => exact @continuous_id _ (fockTopology h)
  | sum => exact continuous_of_mem_algebra (Algebra.subset_adjoin ⟨(), rfl⟩)

/-- The defining observables generate the topology that the powers of `D` define. -/
theorem topology_field_eq : topology (core (incl h)) (fieldObs h ħ) = fockTopology h :=
  topology_eq_of_continuous (fun _ => fockOp_mem_algebra) continuous_fieldObs

/-- **Proposition 7 (1): `V` is a quantum vector space** with the defining observables `Φⱼ`, `Πⱼ`,
`I` and `D`, and Fock space is its Hilbert completion. -/
theorem isStateSpace_fock : IsStateSpace (incl h) (fieldObs h ħ) :=
  isStateSpace_diagonal.of_topology_eq inner_fieldObs topology_field_eq

/-- **Proposition 7 (2)**: the powers of `1 + D` generate the topology of `V`, and `V` contains
every state on which all of them are finite. -/
theorem isFullGenerator_fock : IsFullGenerator (incl h) (fieldObs h ħ) (1 + fockOp h) :=
  (isFullGenerator_diagonal fockValue_nonneg).of_topology_eq
    (add_mem (one_mem _) fockOp_mem_algebra) topology_field_eq

/-- **Proposition 7 (5): to add the smeared fields changes nothing.** The topology of `V` is the
same if all `Φ(f)` and `Π(f)` are added to the defining observables. -/
theorem topology_smeared_eq : topology (core (incl h)) (smearedObs h ħ) = fockTopology h := by
  refine topology_eq_of_continuous (fun _ => fockOp_mem_algebra_smeared) ?_
  rintro (i | f | f)
  · exact continuous_fieldObs i
  · exact continuous_field f
  · exact continuous_momentum f

/-- **Proposition 7 (5)**: `V` is a quantum vector space also with the smeared fields as defining
observables. -/
theorem isStateSpace_smeared : IsStateSpace (incl h) (smearedObs h ħ) := by
  refine isStateSpace_diagonal.of_topology_eq ?_ topology_smeared_eq
  rintro (i | f | f)
  · exact inner_fieldObs i
  · exact inner_field f
  · exact inner_momentum f

/-! ### The Lie algebra -/

open scoped Classical in
variable (h ħ) in
/-- The structure constants of the Lie algebra of the defining observables. -/
def fieldConst : FieldIndex ι → FieldIndex ι → FieldIndex ι →₀ ℂ
  | .field j, .momentum k => if j = k then single .one 1 else 0
  | .momentum j, .field k => if j = k then single .one (-1) else 0
  | .field j, .sum => single (.momentum j) ((h j / ħ : ℝ) : ℂ)
  | .sum, .field j => single (.momentum j) (-(h j / ħ : ℝ) : ℂ)
  | .momentum j, .sum => single (.field j) (-(h j / ħ : ℝ) : ℂ)
  | .sum, .momentum j => single (.field j) ((h j / ħ : ℝ) : ℂ)
  | _, _ => 0

omit [IsBoundedBelow h] [Countable ι] in
lemma inner_mode [DecidableEq ι] (j k : ι) :
    ⟪diagonalInclusion h (mode h j), diagonalInclusion h (mode h k)⟫_ℂ =
      if j = k then 1 else 0 := by
  rw [diagonalInclusion_basisState, diagonalInclusion_basisState]
  exact orthonormal_iff_ite.1 (diagonalBasis ι).orthonormal j k

omit [IsBoundedBelow h] [Countable ι] in
/-- The modes are the eigenstates of `h`. -/
lemma diagonalOp_mode (j : ι) : diagonalOp h (mode h j) = (h j : ℂ) • mode h j := by
  classical
  ext k
  rw [coeff_diagonalOp, coeff_smul, coeff_basisState]
  split_ifs with hk
  · rw [hk]
  · simp

/-- **Proposition 7 (1), the Lie algebra**: `[Φⱼ, Πₖ] = i ħ δⱼₖ I`, `[D, Φⱼ] = -i hⱼ Πⱼ` and
`[D, Πⱼ] = i hⱼ Φⱼ`, and the other commutators vanish. So `V` is a quantum vector space in the sense
of the brief "Physical vector spaces for quantum mechanics", with countably many defining
observables. -/
theorem isQuantumVectorSpace_fock (hħ : 0 < ħ) :
    IsQuantumVectorSpace (core (incl h)) (fieldObs h ħ) ħ (fieldConst h ħ) where
  isSymmetric := inner_fieldObs
  completeSpace := isStateSpace_fock.completeSpace
  secondCountableTopology := isStateSpace_fock.secondCountableTopology
  comm i k := by
    classical
    have h1 : ∀ j : ι, field ħ (mode h j) * fockOp h - fockOp h * field ħ (mode h j) =
        (I * h j) • momentum ħ (mode h j) := fun j => by
      rw [field_mul_fockOp, diagonalOp_mode, momentum_eq_field, momentum_eq_field, smul_comm I,
        field_ofReal_smul, smul_smul]
    have h2 : ∀ j : ι, momentum ħ (mode h j) * fockOp h - fockOp h * momentum ħ (mode h j) =
        (-I * h j) • field ħ (mode h j) := fun j => by
      rw [momentum_mul_fockOp, diagonalOp_mode, field_ofReal_smul, smul_smul]
    have h3 : ∀ j : ι, I * ħ * ((h j / ħ : ℝ) : ℂ) = I * h j := fun j => by
      have hne : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
      push_cast
      field_simp
    have h4 : ∀ j k : ι, field ħ (mode h j) * field ħ (mode h k) -
        field ħ (mode h k) * field ħ (mode h j) = 0 := fun j k => by
      rw [field_mul_field hħ.le, inner_mode]
      split_ifs <;> simp
    have h5 : ∀ j k : ι, momentum ħ (mode h j) * momentum ħ (mode h k) -
        momentum ħ (mode h k) * momentum ħ (mode h j) = 0 := fun j k => by
      rw [momentum_eq_field, momentum_eq_field, field_mul_field hħ.le, map_smul, map_smul,
        inner_smul_left, inner_smul_right, inner_mode]
      split_ifs <;> simp
    have h6 : ∀ j k : ι, field ħ (mode h j) * momentum ħ (mode h k) -
        momentum ħ (mode h k) * field ħ (mode h j) =
          (I * ħ * if j = k then 1 else 0) • 1 := fun j k => by
      rw [field_mul_momentum hħ.le, inner_mode, smul_smul]
      split_ifs <;> simp
    have h0 : (I * ħ) • linearCombination ℂ (fieldObs h ħ) 0 = 0 := by rw [map_zero, smul_zero]
    cases i with
    | field j =>
      cases k with
      | field k => exact (h4 j k).trans h0.symm
      | momentum k =>
        refine (h6 j k).trans ?_
        by_cases hjk : j = k
        · simp only [fieldConst, ite_eq_left hjk, linearCombination_single, fieldObs, smul_smul]
        · simp only [fieldConst, ite_eq_right hjk, map_zero, mul_zero, zero_smul, smul_zero]
      | one => exact (one_comm _).trans h0.symm
      | sum =>
        refine (h1 j).trans ?_
        rw [fieldConst, linearCombination_single, smul_smul, h3]
        rfl
    | momentum j =>
      cases k with
      | field k =>
        refine (sub_eq_neg_smul (h6 k j) rfl).trans ?_
        by_cases hjk : j = k
        · simp only [fieldConst, ite_eq_left hjk, ite_eq_left hjk.symm,
            linearCombination_single, fieldObs, smul_smul, mul_neg]
        · simp only [fieldConst, ite_eq_right hjk, ite_eq_right (Ne.symm hjk), map_zero,
            mul_zero, neg_zero, zero_smul, smul_zero]
      | momentum k => exact (h5 j k).trans h0.symm
      | one => exact (one_comm _).trans h0.symm
      | sum =>
        refine (h2 j).trans ?_
        rw [fieldConst, linearCombination_single, smul_smul, mul_neg, h3, neg_mul]
        rfl
    | one =>
      cases k with
      | field k => exact (one_comm' _).trans h0.symm
      | momentum k => exact (one_comm' _).trans h0.symm
      | one => exact (self_comm _).trans h0.symm
      | sum => exact (one_comm' _).trans h0.symm
    | sum =>
      cases k with
      | field k =>
        refine (sub_eq_neg_smul (h1 k) rfl).trans ?_
        rw [fieldConst, linearCombination_single, smul_smul, mul_neg, h3]
        rfl
      | momentum k =>
        refine (sub_eq_neg_smul (h2 k) rfl).trans ?_
        rw [fieldConst, linearCombination_single, smul_smul, h3, neg_mul, neg_neg]
        rfl
      | one => exact (one_comm _).trans h0.symm
      | sum => exact (self_comm _).trans h0.symm

/-! ### Generators -/

/-- **Proposition 7 (3): every `Φ(f)` is a generator**, its closure is self-adjoint. In particular
this holds for the `Φⱼ`. -/
theorem isSelfAdjoint_field (f : OneParticle h) :
    IsSelfAdjoint (closureOp (incl h) (incl h ∘ₗ field ħ f)) := by
  have hΔ := isFullGenerator_diagonal (a := fockValue h) fockValue_nonneg
  obtain ⟨c₁, hc₁, h₁⟩ := exists_norm_annihilation_le f
  have hh : 0 ≤ ∑' j, (h j)⁻¹ * ‖coeff (diagonalOp h f) j‖ ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (inv_nonneg.2 (pos h j).le) (sq_nonneg _)
  set K := ∑' j, (h j)⁻¹ * ‖coeff (diagonalOp h f) j‖ ^ 2
  set s := √(ħ / 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  -- the bound by `1 + D`
  have hbound : ∀ ψ, ‖incl h (field ħ f ψ)‖ ≤
      (s * (2 * c₁ + ‖diagonalInclusion h f‖) + s * √K) * ‖incl h ((1 + fockOp h) ψ)‖ := by
    intro ψ
    have h2 : ‖incl h ψ‖ ≤ ‖incl h ((1 + fockOp h) ψ)‖ := by
      simpa using hΔ.norm_le_norm_pow zero_le_one ψ
    have h3 : ‖incl h (creation f ψ)‖ ≤
        ‖incl h (annihilation f ψ)‖ + ‖diagonalInclusion h f‖ * ‖incl h ψ‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_creation_sq]
      nlinarith [mul_nonneg (norm_nonneg (incl h (annihilation f ψ)))
        (mul_nonneg (norm_nonneg (diagonalInclusion h f)) (norm_nonneg (incl h ψ)))]
    have h4 : ‖incl h (field ħ f ψ)‖ ≤
        s * (‖incl h (annihilation f ψ)‖ + ‖incl h (creation f ψ)‖) := by
      rw [field, LinearMap.smul_apply, map_smul, norm_smul, norm_real, Real.norm_of_nonneg hs,
        LinearMap.add_apply, map_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    have h5 := h₁ ψ
    have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (diagonalInclusion h f))
    refine h4.trans ?_
    have h7 : ‖incl h (annihilation f ψ)‖ + ‖incl h (creation f ψ)‖ ≤
        (2 * c₁ + ‖diagonalInclusion h f‖) * ‖incl h ((1 + fockOp h) ψ)‖ := by linarith
    refine (mul_le_mul_of_nonneg_left h7 hs).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [mul_nonneg hs (Real.sqrt_nonneg K)]
  refine hΔ.isSelfAdjoint_of_commutator isStateSpace_diagonal
    (A := incl h ∘ₗ field ħ f) (inner_field f) (by positivity) hbound fun ψ => ?_
  -- the commutator with `1 + D` is `-i Π(h f)`, and it is bounded by `1 + D`
  set q := (⟪incl h ψ, incl h ((1 + fockOp h) ψ)⟫_ℂ).re
  have hq1 : ‖incl h ψ‖ ^ 2 ≤ q := hΔ.sq_norm_le ψ
  have hq0 : 0 ≤ q := (sq_nonneg _).trans hq1
  have hq2 : (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re ≤ q := by
    have h2 : q = ‖incl h ψ‖ ^ 2 + (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re := by
      simp only [q, LinearMap.add_apply, map_add, inner_add_right, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K, add_re]
      have h3 : (((‖incl h ψ‖ : ℝ) : ℂ) ^ 2).re = ‖incl h ψ‖ ^ 2 := by
        rw [← ofReal_pow, ofReal_re]
      exact congrArg (· + _) h3
    linarith [sq_nonneg ‖incl h ψ‖]
  have ha : ‖incl h (annihilation (diagonalOp h f) ψ)‖ ≤ √K * √q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hh, Real.sq_sqrt hq0]
    exact (norm_annihilation_sq_le _ ψ).trans (mul_le_mul_of_nonneg_left hq2 hh)
  have hψ : ‖incl h ψ‖ ≤ √q := Real.le_sqrt_of_sq_le hq1
  have him : (⟪incl h ((1 + fockOp h) ψ), incl h (field ħ f ψ)⟫_ℂ).im =
      s * (⟪incl h (annihilation (diagonalOp h f) ψ), incl h ψ⟫_ℂ).im := by
    -- twice the imaginary part is the commutator
    have h1 := LinearMap.congr_fun (field_mul_fockOp (ħ := ħ) f) ψ
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    have h2 : ⟪incl h ((1 + fockOp h) ψ), incl h (field ħ f ψ)⟫_ℂ -
        ⟪incl h (field ħ f ψ), incl h ((1 + fockOp h) ψ)⟫_ℂ =
          -I * ⟪incl h ψ, incl h (momentum ħ (diagonalOp h f) ψ)⟫_ℂ := by
      have h3 : incl h (field ħ f ((1 + fockOp h) ψ)) - incl h ((1 + fockOp h) (field ħ f ψ)) =
          I • incl h (momentum ħ (diagonalOp h f) ψ) := by
        rw [← map_smul, ← h1]
        simp only [LinearMap.add_apply, one_apply_eq_self, map_add, map_sub]
        exact add_sub_add_left_eq_sub _ _ _
      rw [inner_one_add_diagonalOp, inner_field, ← inner_sub_right,
        ← neg_sub (incl h (field ħ f _)), h3, inner_neg_right, inner_smul_right, neg_mul]
    have h4 : ⟪incl h ψ, incl h (momentum ħ (diagonalOp h f) ψ)⟫_ℂ =
        -I * s * (⟪incl h ψ, incl h (annihilation (diagonalOp h f) ψ)⟫_ℂ -
          ⟪incl h (annihilation (diagonalOp h f) ψ), incl h ψ⟫_ℂ) := by
      rw [momentum, LinearMap.smul_apply, map_smul, inner_smul_right, LinearMap.sub_apply, map_sub,
        inner_sub_right, ← inner_annihilation]
    rw [h4, ← inner_conj_symm (incl h (field ħ f ψ)), ← inner_conj_symm (incl h ψ) (incl h
      (annihilation _ _)), sub_conj] at h2
    set w := ⟪incl h ((1 + fockOp h) ψ), incl h (field ħ f ψ)⟫_ℂ
    set z := ⟪incl h (annihilation (diagonalOp h f) ψ), incl h ψ⟫_ℂ
    have h5 : conj z - z = -((2 * z.im : ℝ) * I) := by rw [← sub_conj]; ring
    rw [h5] at h2
    have h6 := congrArg Complex.im h2
    have h7 : -I * (-I * s * -((2 * z.im : ℝ) * I)) = ((2 * (s * z.im) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (-2 * (s : ℂ) * z.im * I) * I_sq
    rw [h7] at h6
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at h6
    linarith
  change |(⟪incl h ((1 + fockOp h) ψ), incl h (field ħ f ψ)⟫_ℂ).im| ≤ _
  rw [him, abs_mul, abs_of_nonneg hs]
  have h1 : |(⟪incl h (annihilation (diagonalOp h f) ψ), incl h ψ⟫_ℂ).im| ≤ √K * q := by
    refine (abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ √K * √q * √q := mul_le_mul ha hψ (norm_nonneg _) (by positivity)
      _ = √K * q := by rw [mul_assoc, Real.mul_self_sqrt hq0]
  calc _ ≤ s * (√K * q) := mul_le_mul_of_nonneg_left h1 hs
    _ ≤ _ := by
      have h2 : 0 ≤ s * (2 * c₁ + ‖diagonalInclusion h f‖) * q := by positivity
      linarith

/-- **Proposition 7 (3): every `Π(f)` is a generator.** -/
theorem isSelfAdjoint_momentum (f : OneParticle h) :
    IsSelfAdjoint (closureOp (incl h) (incl h ∘ₗ momentum ħ f)) := by
  rw [momentum_eq_field]
  exact isSelfAdjoint_field _

omit [IsBoundedBelow h] in
/-- **Proposition 7 (3): `D` is a generator.** -/
theorem isSelfAdjoint_fockOp : IsSelfAdjoint (closureOp (incl h) (incl h ∘ₗ fockOp h)) :=
  isSelfAdjoint_diagonalOp

/-! ### Irreducibility -/

variable (h) in
/-- The state with the occupation number `n`. The vacuum is `occ h 0`. -/
abbrev occ (n : ι →₀ ℕ) : FockSpace h := basisState (fockValue h) n

omit [Countable ι] in
/-- `a†ⱼ |n⟩ = √(nⱼ + 1) |n + δⱼ⟩`. -/
theorem creation_mode_occ (j : ι) (n : ι →₀ ℕ) :
    creation (mode h j) (occ h n) = ((√((n j : ℝ) + 1) : ℝ) : ℂ) • occ h (n + single j 1) := by
  classical
  ext m
  rw [coeff_creation_mode, coeff_smul, coeff_basisState, coeff_basisState]
  by_cases hm : m j = 0
  · have h1 : m ≠ n + single j 1 := fun h => by simp [h] at hm
    simp [hm, h1]
  · have h1 : m - single j 1 = n ↔ m = n + single j 1 :=
      ⟨fun h => by rw [← h, sub_single_add hm], fun h => by rw [h, add_tsub_cancel_right]⟩
    by_cases h2 : m = n + single j 1
    · rw [ite_eq_left (h1.2 h2), ite_eq_left h2, h2]
      simp
    · rw [ite_eq_right (mt h1.1 h2), ite_eq_right h2, mul_zero, mul_zero]

omit [Countable ι] in
/-- The vacuum is annihilated by every `aⱼ`. -/
theorem annihilation_occ_zero (f : OneParticle h) : annihilation f (occ h 0) = 0 := by
  classical
  ext n
  rw [coeff_annihilation_eq, coeff_zero]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  have h1 : n + single j 1 ≠ 0 := fun h => by simpa using DFunLike.congr_fun h j
  rw [coeff_basisState, ite_eq_right h1, mul_zero, mul_zero]

omit [IsBoundedBelow h] in
/-- **Irreducibility.** Let `V` be the space of an observable with the values `a n` on the
occupation numbers. A continuous linear map of `V` to `V` that commutes with the operators that
remove or add a particle in the mode `j`, for every `j`, is a multiple of the identity. -/
theorem exists_eq_smul_one_of_commute {a : (ι →₀ ℕ) → ℝ} (ha : ∀ n, 0 ≤ a n)
    {T : Module.End ℂ (diagonalSpace a)} (hT :
      letI := topology (core (diagonalInclusion a)) fun _ : Unit => diagonalOp a
      Continuous T) {A B : ι → Module.End ℂ (diagonalSpace a)}
    (hA : ∀ j ψ n, coeff (A j ψ) n = √((n j : ℝ) + 1) * coeff ψ (n + single j 1))
    (hB : ∀ j ψ n, coeff (B j ψ) n = √(n j : ℝ) * coeff ψ (n - single j 1))
    (hTA : ∀ j ψ, T (A j ψ) = A j (T ψ)) (hTB : ∀ j ψ, T (B j ψ) = B j (T ψ)) :
    ∃ z : ℂ, T = z • 1 := by
  classical
  -- `T Ω` is annihilated by all `aⱼ`, so it is a multiple of the vacuum `Ω`
  set z := coeff (T (basisState a 0)) 0
  have hA0 : ∀ j, A j (basisState a 0) = 0 := fun j => by
    ext n
    have h1 : n + single j 1 ≠ 0 := fun h => by simpa using DFunLike.congr_fun h j
    rw [hA, coeff_basisState, ite_eq_right h1, mul_zero, coeff_zero]
  have hBn : ∀ j n, B j (basisState a n) =
      ((√((n j : ℝ) + 1) : ℝ) : ℂ) • basisState a (n + single j 1) := fun j n => by
    ext m
    rw [hB, coeff_smul, coeff_basisState, coeff_basisState]
    by_cases hm : m j = 0
    · have h1 : m ≠ n + single j 1 := fun h => by simp [h] at hm
      simp [hm, h1]
    · have h1 : m - single j 1 = n ↔ m = n + single j 1 :=
        ⟨fun h => by rw [← h, sub_single_add hm], fun h => by rw [h, add_tsub_cancel_right]⟩
      by_cases h2 : m = n + single j 1
      · rw [ite_eq_left (h1.2 h2), ite_eq_left h2, h2]
        simp
      · rw [ite_eq_right (mt h1.1 h2), ite_eq_right h2, mul_zero, mul_zero]
  have h0 : T (basisState a 0) = z • basisState a 0 := by
    ext n
    rw [coeff_smul, coeff_basisState]
    split_ifs with hn
    · rw [hn, mul_one]
    · obtain ⟨j, hj⟩ := support_nonempty_iff.2 hn
      rw [mem_support_iff] at hj
      have h1 := hTA j (basisState a 0)
      rw [hA0, map_zero] at h1
      have h2 := congrArg (fun ψ => coeff ψ (n - single j 1)) h1
      simp only [coeff_zero, hA, sub_single_add hj] at h2
      rw [mul_zero]
      refine (mul_eq_zero.1 h2.symm).resolve_left (ofReal_ne_zero.2 ?_)
      exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hocc : ∀ n : ι →₀ ℕ, T (basisState a n) = z • basisState a n := fun n => by
    refine induction_add_single_one (P := fun n => T (basisState a n) = z • basisState a n) n h0
      fun n j ih => ?_
    have h4 := hTB j (basisState a n)
    rw [ih, map_smul, hBn, map_smul, smul_comm] at h4
    refine smul_right_injective _ (ofReal_ne_zero.2 ?_) h4
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  -- the finite combinations of the `|n⟩` are dense
  refine ⟨z, LinearMap.ext fun ψ => ?_⟩
  have h1 := tendsto_sum_basisState ha ψ
  have h2 := (@Continuous.tendsto _ _ (_) (_) _ hT ψ).comp h1
  have h3 := tendsto_topology_iff.1 h2 1 (one_mem _)
  have h4 := (tendsto_topology_iff.1 h1 1 (one_mem _)).const_smul z
  have h5 : diagonalInclusion a (T ψ) = z • diagonalInclusion a ψ := by
    refine tendsto_nhds_unique h3 (h4.congr fun s => ?_)
    simp only [Function.comp_apply, one_apply_eq_self, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hocc n, map_smul, smul_comm]
  ext n
  exact congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) h5

/-- **Proposition 7 (4): `V` is irreducible.** A continuous linear map of `V` to `V` that commutes
with all defining observables is a multiple of the identity. -/
theorem isIrreducible_fock (hħ : 0 < ħ) :
    FurtherResults.IsIrreducible (core (incl h)) (fieldObs h ħ) := by
  intro T hT hcomm
  rw [topology_field_eq] at hT
  have hs : ((√(ħ / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 := fun j => commute_ladder hs (hcomm (.field j)) (hcomm (.momentum j))
  exact exists_eq_smul_one_of_commute fockValue_nonneg hT (A := fun j => annihilation (mode h j))
    (B := fun j => creation (mode h j)) coeff_annihilation_mode coeff_creation_mode
      (fun j ψ => (h1 j ψ).1) fun j ψ => (h1 j ψ).2

end QuantumEnsembles.FreeField
