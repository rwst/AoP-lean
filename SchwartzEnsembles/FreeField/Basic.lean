/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Occupation
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalSpace

/-!
# The free scalar field: the space `V` and the operators `a(f)`, `a†(f)`

Definition 6 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and the bounds behind its Proposition 7.

**The model.** Let `ι` be the set of the modes `eⱼ` of one particle, the eigenstates of a
one-particle observable `h` with the values `h j`. A state of the field is given by its amplitudes
for the occupation numbers `n : ι →₀ ℕ`, so Fock space is `ℓ²(ι →₀ ℕ)`. The observable `D = dΓ(h)`,
the sum of `h` over all particles, has the value `∑ⱼ nⱼ hⱼ` on `n`. The space `V` of the note
consists of the states on which all powers of `D` are finite. The identification of `ℓ²(ι →₀ ℕ)`
with the symmetric functions of the particles is in `SchwartzEnsembles.FreeField.ParticleFunctions`.

Everything here holds for arbitrary numbers `h j ≥ c > 0`. In the note `h` is an oscillator in `ℝ³`,
with the values `2k + 3`. A one-particle state `f` on which all powers of `h` are finite is an
element of `OneParticle h`; in the note these are the Schwartz functions.

## Main definitions

* `OneParticle h`, `FockSpace h`: the one-particle states on which all powers of `h` are finite, and
  the states of the field on which all powers of `D` are finite, that is `V`;
* `fockOp h`: the observable `D`;
* `annihilation f`, `creation f`: the operators `a(f)` and `a†(f)` on `V`.

## Main results

* `exists_fockSpace_iff`: `V` in terms of the amplitudes, as in Definition 6;
* `inner_annihilation`: `a†(f)` is the adjoint of `a(f)`;
* `annihilation_mul_creation`, `annihilation_mul_annihilation`, `creation_mul_creation`: the
  canonical commutation relations;
* `fockOp_mul_creation`, `annihilation_mul_fockOp`: `[D, a†(f)] = a†(h f)`, `[a(f), D] = a(h f)`;
* `norm_annihilation_sq_le`, `norm_creation_sq`: **Eq. (9)**, `‖a(f) ψ‖² ≤ ‖h^{-1/2} f‖² ⟨ψ, D ψ⟩`
  and `‖a†(f) ψ‖² = ‖a(f) ψ‖² + ‖f‖² ‖ψ‖²`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u}

/-- The values `h j` of the one-particle observable `h` are bounded below by some `c > 0`. -/
class IsBoundedBelow (h : ι → ℝ) : Prop where
  out : ∃ c, 0 < c ∧ ∀ j, c ≤ h j

lemma pos (h : ι → ℝ) [hh : IsBoundedBelow h] (j : ι) : 0 < h j := by
  obtain ⟨c, hc, hj⟩ := hh.out
  exact hc.trans_le (hj j)

variable (h : ι → ℝ)

/-- The value `∑ⱼ nⱼ hⱼ` of `D = dΓ(h)` on the occupation number `n`. -/
abbrev fockValue (n : ι →₀ ℕ) : ℝ := weight h n

/-- The one-particle states on which all powers of `h` are finite. For the oscillator in `ℝ³` these
are the Schwartz functions. -/
abbrev OneParticle : Type u := diagonalSpace h

/-- **Definition 6: the space `V`** of the states of the field on which all powers of `D = dΓ(h)`
are finite. -/
abbrev FockSpace : Type u := diagonalSpace (fockValue h)

/-- The inclusion of `V` into Fock space. -/
abbrev incl : FockSpace h →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) := diagonalInclusion (fockValue h)

/-- The observable `D = dΓ(h)`, the sum of `h` over all particles. -/
abbrev fockOp : Module.End ℂ (FockSpace h) := diagonalOp (fockValue h)

/-- The one-particle state `eⱼ`: one particle in the mode `j`. -/
abbrev mode (j : ι) : OneParticle h := basisState h j

variable {h} [IsBoundedBelow h]

lemma fockValue_nonneg (n : ι →₀ ℕ) : 0 ≤ fockValue h n := weight_nonneg (fun j => (pos h j).le) n

/-- **Definition 6, in terms of the amplitudes**: `φ` gives a state of `V` if and only if
`‖Dᵏ φ‖² = ∑ₙ (∑ⱼ hⱼ nⱼ)²ᵏ |φₙ|²` is finite for every `k`. -/
theorem exists_fockSpace_iff (φ : (ι →₀ ℕ) → ℂ) : (∃ ψ : FockSpace h, coeff ψ = φ) ↔
    ∀ k : ℕ, ∑' n, ENNReal.ofReal (fockValue h n ^ (2 * k)) * ‖φ n‖ₑ ^ 2 ≠ ⊤ :=
  exists_coeff_eq_iff_pow fockValue_nonneg φ

lemma tsum_sq_ne_top (f : OneParticle h) : ∑' j, ‖coeff f j‖ₑ ^ 2 ≠ ⊤ := by
  have h1 := powerSum_ne_top (fun j => (pos h j).le) f 0
  simpa [powerSum] using h1

lemma tsum_mul_sq_ne_top (f : OneParticle h) (k : ℕ) :
    ∑' j, ENNReal.ofReal ((1 + h j) ^ (2 * k)) * ‖coeff f j‖ₑ ^ 2 ≠ ⊤ :=
  powerSum_ne_top (fun j => (pos h j).le) f k

lemma tsum_sq_fock_ne_top (ψ : FockSpace h) : ∑' n, ‖coeff ψ n‖ₑ ^ 2 ≠ ⊤ := by
  have h1 := powerSum_ne_top fockValue_nonneg ψ 0
  simpa [powerSum] using h1

/-- An observable with the values `a n` on the occupation numbers `n`, whose powers bound the
operators `a(f)` and `a†(f)`: it grows if a particle is added, by a factor of at most `1 + h j` for
`1 + a`, and `1 + a` bounds the number of particles. This holds for `D` (`isFieldBound_fockValue`).
-/
structure IsFieldBound (h : ι → ℝ) (a : (ι →₀ ℕ) → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ a n
  le_add_single : ∀ n j, a n ≤ a (n + single j 1)
  add_single_le : ∀ n j, 1 + a (n + single j 1) ≤ (1 + h j) * (1 + a n)
  exists_degree_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ι →₀ ℕ, (n.degree : ℝ) + 1 ≤ C * (1 + a n)

lemma isFieldBound_fockValue : IsFieldBound h (fockValue h) where
  nonneg := fockValue_nonneg
  le_add_single n j := weight_mono (fun j => (pos h j).le) (by simp)
  add_single_le n j := by
    have h0 := fockValue_nonneg (h := h) n
    have h1 := pos h j
    rw [fockValue, map_add, weight_single_one]
    nlinarith
  exists_degree_le := by
    obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
    refine ⟨c⁻¹ + 1, by positivity, fun n => ?_⟩
    have h1 := mul_degree_le_weight hj n
    have h2 : (n.degree : ℝ) ≤ c⁻¹ * fockValue h n := by
      rw [le_inv_mul_iff₀ hc]
      exact h1
    have h3 := fockValue_nonneg (h := h) n
    have h4 : 0 < c⁻¹ := inv_pos.2 hc
    nlinarith

namespace IsFieldBound

variable {a : (ι →₀ ℕ) → ℝ}

omit [IsBoundedBelow h] in
/-- `∑ₙ (1 + a)²ᵏ (N + 1) |ψₙ|² ≤ C ∑ₙ (1 + a)²ᵏ⁺² |ψₙ|²`. -/
lemma exists_tsum_degree_le (ha : IsFieldBound h a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (ψ : (ι →₀ ℕ) → ℂ),
      ∑' n, ENNReal.ofReal ((1 + a n) ^ (2 * k)) * (((n.degree : ℝ≥0∞) + 1) * ‖ψ n‖ₑ ^ 2) ≤
        ENNReal.ofReal C * powerSum a (k + 1) ψ := by
  obtain ⟨C, hC, hn⟩ := ha.exists_degree_le
  refine ⟨C, hC, fun k ψ => ?_⟩
  rw [powerSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h0 := ha.nonneg n
  have h1 : (n.degree : ℝ≥0∞) + 1 = ENNReal.ofReal ((n.degree : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h2 : (1 : ℝ) ≤ 1 + a n := by linarith
  calc (1 + a n) ^ (2 * k) * ((n.degree : ℝ) + 1)
      ≤ (1 + a n) ^ (2 * k) * (C * (1 + a n)) := by gcongr; exact hn n
    _ = C * (1 + a n) ^ (2 * k + 1) := by ring
    _ ≤ C * (1 + a n) ^ (2 * (k + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by omega)) hC

omit [IsBoundedBelow h] in
/-- The bound for `a(f)`: `‖(1 + a)ᵏ a(f) ψ‖² ≤ C ‖f‖² ‖(1 + a)ᵏ⁺¹ ψ‖²`. -/
lemma exists_powerSum_annihilate_le (ha : IsFieldBound h a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ),
      powerSum a k (annihilate f ψ) ≤
        (∑' j, ‖f j‖ₑ ^ 2) * (ENNReal.ofReal C * powerSum a (k + 1) ψ) := by
  obtain ⟨C, hC, hn⟩ := ha.exists_tsum_degree_le
  refine ⟨C, hC, fun k f ψ => ?_⟩
  have h1 := tsum_annihilate_le (g := fun _ : ι => (1 : ℝ)) (fun _ => one_pos)
    (fun n => ENNReal.ofReal ((1 + a n) ^ (2 * k))) (fun n j => by
      have h0 := ha.nonneg n
      have h2 := ha.le_add_single n j
      gcongr) f ψ
  refine h1.trans ?_
  simp only [inv_one, ENNReal.ofReal_one, one_mul]
  refine mul_le_mul_right (le_trans ?_ (hn k ψ)) _
  refine tsum_le_tsum fun n => ?_
  have h3 : weight (fun _ : ι => (1 : ℝ)) n = n.degree := by
    rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
    simp
  rw [h3, ENNReal.ofReal_natCast]
  gcongr
  exact le_self_add

/-- The bound for `a†(f)`: `‖(1 + a)ᵏ a†(f) ψ‖² ≤ C ‖(1 + h)ᵏ f‖² ‖(1 + a)ᵏ⁺¹ ψ‖²`. -/
lemma exists_powerSum_create_le (ha : IsFieldBound h a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ),
      powerSum a k (create f ψ) ≤
        powerSum h k f * (ENNReal.ofReal C * powerSum a (k + 1) ψ) := by
  obtain ⟨C, hC, hn⟩ := ha.exists_tsum_degree_le
  refine ⟨C, hC, fun k f ψ => ?_⟩
  refine (tsum_create_le (fun n => ENNReal.ofReal ((1 + a n) ^ (2 * k)))
    (fun j => ENNReal.ofReal ((1 + h j) ^ (2 * k))) (fun n j => ?_) f ψ).trans
      (mul_le_mul_right (hn k ψ) _)
  have h1 := pos h j
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ (ha.add_single_le n j) _)
  linarith [ha.nonneg (n + single j 1)]

end IsFieldBound

lemma tsum_degree_ne_top (ψ : FockSpace h) :
    ∑' n, (n.degree : ℝ≥0∞) * ‖coeff ψ n‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := (isFieldBound_fockValue (h := h)).exists_tsum_degree_le
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (powerSum_ne_top fockValue_nonneg ψ 1)) (le_trans ?_ (hC 0 (coeff ψ)))
  refine tsum_le_tsum fun n => ?_
  simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
  gcongr
  exact le_self_add

/-! ### The operators `a(f)` and `a†(f)` -/

/-- **The annihilation operator `a(f)` on `V`.** -/
def annihilation (f : OneParticle h) : Module.End ℂ (FockSpace h) where
  toFun ψ := mk fockValue_nonneg (annihilate (coeff f) (coeff ψ)) fun k => by
    obtain ⟨C, -, hC⟩ := (isFieldBound_fockValue (h := h)).exists_powerSum_annihilate_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (tsum_sq_ne_top f) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (powerSum_ne_top fockValue_nonneg ψ _))) (hC k _ _)
  map_add' ψ φ := by
    ext n
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk, annihilate, annihilate, annihilate,
      ← (summable_annihilate (tsum_sq_ne_top f) (tsum_degree_ne_top ψ) n).tsum_add
        (summable_annihilate (tsum_sq_ne_top f) (tsum_degree_ne_top φ) n)]
    exact tsum_congr fun j => by rw [coeff_add]; ring
  map_smul' c ψ := by
    ext n
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_mk, annihilate, annihilate, ← tsum_mul_left]
    exact tsum_congr fun j => by rw [coeff_smul]; ring

/-- **The creation operator `a†(f)` on `V`.** -/
def creation (f : OneParticle h) : Module.End ℂ (FockSpace h) where
  toFun ψ := mk fockValue_nonneg (create (coeff f) (coeff ψ)) fun k => by
    obtain ⟨C, -, hC⟩ := (isFieldBound_fockValue (h := h)).exists_powerSum_create_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (tsum_mul_sq_ne_top f k) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (powerSum_ne_top fockValue_nonneg ψ _))) (hC k _ _)
  map_add' ψ φ := by
    ext n
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk, create, create, create, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_add]; ring
  map_smul' c ψ := by
    ext n
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_mk, create, create, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_smul]; ring

@[simp] lemma coeff_annihilation (f : OneParticle h) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (annihilation f ψ) n = annihilate (coeff f) (coeff ψ) n := by
  simp only [annihilation, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

@[simp] lemma coeff_creation (f : OneParticle h) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (creation f ψ) n = create (coeff f) (coeff ψ) n := by
  simp only [creation, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- `(a(f) ψ)(n) = ∑ⱼ conj (fⱼ) √(nⱼ + 1) ψ(n + δⱼ)`. -/
theorem coeff_annihilation_eq (f : OneParticle h) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (annihilation f ψ) n =
      ∑' j, conj (coeff f j) * (√((n j : ℝ) + 1) * coeff ψ (n + single j 1)) :=
  coeff_annihilation f ψ n

/-- `(a†(f) ψ)(n) = ∑ⱼ fⱼ √nⱼ ψ(n - δⱼ)`, over the modes with `nⱼ ≠ 0`. -/
theorem coeff_creation_eq (f : OneParticle h) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (creation f ψ) n =
      ∑ j ∈ n.support, coeff f j * (√(n j : ℝ) * coeff ψ (n - single j 1)) :=
  coeff_creation f ψ n

/-- The annihilation operator of the mode `j` removes a particle, with the factor `√nⱼ`. -/
theorem coeff_annihilation_mode (j : ι) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (annihilation (mode h j) ψ) n = √((n j : ℝ) + 1) * coeff ψ (n + single j 1) := by
  classical
  rw [coeff_annihilation_eq, tsum_eq_single j fun k hk => by rw [coeff_basisState]; simp [hk]]
  rw [coeff_basisState]
  simp

/-- The creation operator of the mode `j` adds a particle, with the factor `√(nⱼ + 1)`. -/
theorem coeff_creation_mode (j : ι) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (creation (mode h j) ψ) n = √(n j : ℝ) * coeff ψ (n - single j 1) := by
  classical
  rw [coeff_creation, create_eq_tsum, tsum_eq_single j fun k hk => by
    rw [coeff_basisState]; simp [hk]]
  rw [coeff_basisState]
  simp

/-- **`a†(f)` is the adjoint of `a(f)`** on `V`. -/
theorem inner_annihilation (f : OneParticle h) (ψ φ : FockSpace h) :
    ⟪incl h (annihilation f ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (creation f φ)⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  simp only [coeff_annihilation, coeff_creation]
  exact tsum_conj_annihilate_mul (tsum_sq_ne_top f) (tsum_degree_ne_top ψ) (tsum_sq_fock_ne_top φ)

theorem inner_creation (f : OneParticle h) (ψ φ : FockSpace h) :
    ⟪incl h (creation f ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (annihilation f φ)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_annihilation, inner_conj_symm]

/-- **The commutation relations** `[a(f), a†(g)] = ⟨f, g⟩`. -/
theorem annihilation_mul_creation (f g : OneParticle h) :
    annihilation f * creation g - creation g * annihilation f =
      ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ • 1 := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [inner_eq_tsum]
  have h1 := annihilate_create_sub (tsum_sq_ne_top f) (tsum_sq_ne_top g) (tsum_degree_ne_top ψ) n
  rw [LinearMap.sub_apply, coeff_sub, mul_apply_eq_comp, mul_apply_eq_comp, coeff_annihilation,
    coeff_creation, LinearMap.smul_apply, coeff_smul, one_apply_eq_self, ← h1]
  congr 2
  · exact funext fun m => coeff_creation g ψ m
  · exact funext fun m => coeff_annihilation f ψ m

/-- `[D, a†(f)] = a†(h f)`. -/
theorem fockOp_mul_creation (f : OneParticle h) :
    fockOp h * creation f - creation f * fockOp h = creation (diagonalOp h f) := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  have h1 := weight_mul_create (g := h) (f := coeff f) (ψ := coeff ψ) n
  rw [LinearMap.sub_apply, coeff_sub, mul_apply_eq_comp, mul_apply_eq_comp, coeff_diagonalOp,
    coeff_creation, coeff_creation, coeff_creation]
  convert h1 using 2
  · exact congrArg (fun φ => create (coeff f) φ n) (funext fun m => coeff_diagonalOp ψ m)
  · exact funext fun j => coeff_diagonalOp f j

/-- `[a(f), D] = a(h f)`. -/
theorem annihilation_mul_fockOp (f : OneParticle h) :
    annihilation f * fockOp h - fockOp h * annihilation f = annihilation (diagonalOp h f) := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  have hf := tsum_sq_ne_top (diagonalOp h f)
  simp only [coeff_diagonalOp] at hf
  have h1 := annihilate_weight_mul (g := h) (tsum_sq_ne_top f) hf (tsum_degree_ne_top ψ) n
  rw [LinearMap.sub_apply, coeff_sub, mul_apply_eq_comp, mul_apply_eq_comp, coeff_diagonalOp,
    coeff_annihilation, coeff_annihilation, coeff_annihilation]
  convert h1 using 2
  · exact congrArg (fun φ => annihilate (coeff f) φ n) (funext fun m => coeff_diagonalOp ψ m)
  · exact funext fun j => coeff_diagonalOp f j

lemma annihilation_smul (c : ℂ) (f : OneParticle h) :
    annihilation (c • f) = conj c • annihilation f := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.smul_apply, coeff_smul, coeff_annihilation_eq, coeff_annihilation_eq,
    ← tsum_mul_left]
  exact tsum_congr fun j => by rw [coeff_smul, map_mul]; ring

lemma creation_smul (c : ℂ) (f : OneParticle h) : creation (c • f) = c • creation f := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.smul_apply, coeff_smul, coeff_creation_eq, coeff_creation_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_smul]; ring

/-- The creation operators commute. -/
theorem creation_mul_creation (f g : OneParticle h) :
    creation f * creation g = creation g * creation f := by
  classical
  refine LinearMap.ext fun ψ => ?_
  ext n
  have key : ∀ f g : OneParticle h, coeff ((creation f * creation g) ψ) n =
      ∑ j ∈ n.support, ∑ k ∈ n.support, coeff f j * coeff g k *
        (√((n j : ℝ) * ((n - single j 1 : ι →₀ ℕ) k : ℝ)) *
          coeff ψ (n - (single j 1 + single k 1))) := fun f g => by
    rw [mul_apply_eq_comp, coeff_creation_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_creation, create_eq_sum _ _ (support_mono (tsub_le_self : n - single j 1 ≤ n)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), tsub_tsub]
    push_cast
    ring
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 : (n k : ℝ) * ((n - single k 1 : ι →₀ ℕ) j : ℝ) =
      (n j : ℝ) * ((n - single j 1 : ι →₀ ℕ) k : ℝ) := by
    by_cases hjk : j = k
    · rw [hjk]
    · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, single_eq_of_ne hjk, single_eq_of_ne' hjk]
      simp only [tsub_zero]
      ring
  rw [h1, add_comm (single k 1) (single j 1)]
  ring

/-- The annihilation operators commute. -/
theorem annihilation_mul_annihilation (f g : OneParticle h) :
    annihilation f * annihilation g = annihilation g * annihilation f := by
  refine LinearMap.ext fun ψ => ?_
  have h1 : incl h ((annihilation f * annihilation g) ψ) =
      incl h ((annihilation g * annihilation f) ψ) := by
    refine (denseRange_diagonalInclusion (a := fockValue h)).eq_of_inner_left ℂ fun φ => ?_
    change ⟪incl h (annihilation f (annihilation g ψ)), incl h φ⟫_ℂ =
      ⟪incl h (annihilation g (annihilation f ψ)), incl h φ⟫_ℂ
    rw [inner_annihilation, inner_annihilation, inner_annihilation, inner_annihilation,
      ← mul_apply_eq_comp, creation_mul_creation, mul_apply_eq_comp]
  ext n
  exact congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) h1

/-- **Eq. (9) of the note, for `a(f)`**: `‖a(f) ψ‖² ≤ ‖h^{-1/2} f‖² ⟨ψ, D ψ⟩`. -/
theorem norm_annihilation_sq_le (f : OneParticle h) (ψ : FockSpace h) :
    ‖incl h (annihilation f ψ)‖ ^ 2 ≤
      (∑' j, (h j)⁻¹ * ‖coeff f j‖ ^ 2) * (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re := by
  have h1 := tsum_annihilate_le (pos h) (fun _ => 1) (fun _ _ => le_rfl) (coeff f) (coeff ψ)
  simp only [one_mul] at h1
  have h2 : ∑' n, ‖annihilate (coeff f) (coeff ψ) n‖ₑ ^ 2 = ‖incl h (annihilation f ψ)‖ₑ ^ 2 := by
    rw [enorm_sq_eq_tsum]
    exact tsum_congr fun n => by rw [← coeff_annihilation]; rfl
  have h3 := hasSum_inner_diagonalOp ψ
  have h4 : ∑' n, ENNReal.ofReal (fockValue h n) * ‖coeff ψ n‖ₑ ^ 2 =
      ENNReal.ofReal (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re := by
    rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (fockValue_nonneg n) (sq_nonneg _)) h3.summable]
    exact tsum_congr fun n => by
      rw [ENNReal.ofReal_mul (fockValue_nonneg n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h5 : ∑' j, ENNReal.ofReal (h j)⁻¹ * ‖coeff f j‖ₑ ^ 2 =
      ENNReal.ofReal (∑' j, (h j)⁻¹ * ‖coeff f j‖ ^ 2) := by
    have hs : Summable fun j => (h j)⁻¹ * ‖coeff f j‖ ^ 2 := by
      obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
      have h6 : Summable fun j => ‖coeff f j‖ ^ 2 := by
        have h7 := ENNReal.summable_toReal (tsum_sq_ne_top f)
        simpa using h7
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (inv_nonneg.2 (pos h j).le)
        (sq_nonneg _)) (fun j => ?_) (h6.mul_left c⁻¹)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hj j)) (sq_nonneg _)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (inv_nonneg.2 (pos h j).le)
      (sq_nonneg _)) hs]
    exact tsum_congr fun n => by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (pos h n).le), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
  have h8 : 0 ≤ ∑' j, (h j)⁻¹ * ‖coeff f j‖ ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (inv_nonneg.2 (pos h j).le) (sq_nonneg _)
  have h9 : 0 ≤ (⟪incl h ψ, incl h (fockOp h ψ)⟫_ℂ).re :=
    h3.nonneg fun n => mul_nonneg (fockValue_nonneg n) (sq_nonneg _)
  rw [h2, h4, h5, ← ENNReal.ofReal_mul h8, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h8 h9)).1 h1

/-- **Eq. (9) of the note, for `a†(f)`**: `‖a†(f) ψ‖² = ‖a(f) ψ‖² + ‖f‖² ‖ψ‖²`. -/
theorem norm_creation_sq (f : OneParticle h) (ψ : FockSpace h) :
    ‖incl h (creation f ψ)‖ ^ 2 =
      ‖incl h (annihilation f ψ)‖ ^ 2 + ‖diagonalInclusion h f‖ ^ 2 * ‖incl h ψ‖ ^ 2 := by
  have h1 : annihilation f (creation f ψ) =
      creation f (annihilation f ψ) + ⟪diagonalInclusion h f, diagonalInclusion h f⟫_ℂ • ψ := by
    have h2 := LinearMap.congr_fun (annihilation_mul_creation f f) ψ
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_iff_eq_add'] at h2
    exact h2
  have h3 : ⟪incl h (creation f ψ), incl h (creation f ψ)⟫_ℂ =
      ⟪incl h (annihilation f ψ), incl h (annihilation f ψ)⟫_ℂ +
        ⟪diagonalInclusion h f, diagonalInclusion h f⟫_ℂ * ⟪incl h ψ, incl h ψ⟫_ℂ := by
    rw [inner_creation, h1, map_add, inner_add_right, map_smul, inner_smul_right,
      ← inner_annihilation]
  simp only [inner_self_eq_norm_sq_to_K] at h3
  exact_mod_cast h3

end QuantumEnsembles.FreeField
