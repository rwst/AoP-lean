/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.Fields
public import SchwartzEnsembles.QuantumVectorSpace.DiagonalMap
public import SchwartzEnsembles.QuantumVectorSpace.SymmetricPolynomials

/-!
# The free scalar field: the white noise space

Definition 17 and Proposition 18 (1)–(3) of the note "The free massive scalar field as a quantum
vector space" (`book-problems/QF1/QF1.tex`), for countably many modes with values `h j ≥ c > 1` of
the one-particle observable. See `SchwartzEnsembles.FreeField.Basic` for the model.

The observable `G = Γ(h)` is the *product* of `h` over all particles. On the occupation number `n`
it has the value `∏ⱼ hⱼ^{nⱼ}`, where `D` has the value `∑ⱼ nⱼ hⱼ`. The white noise space `V_G`
consists of the states on which all powers of `G` are finite. It is contained in `V`, and the fields
act on it.

In the note `h ≥ 3`. Here `h ≥ c > 1` is enough for everything except `D ≤ G`, which needs `h ≥ 2`.

## Main definitions

* `prodValue h n`: the value of `G` on the occupation number `n`;
* `WhiteNoiseSpace h`, `inclG h`, `prodOp h`: the space `V_G`, its inclusion in Fock space, and `G`;
* `toFock h`: the inclusion `V_G → V`;
* `annihilationG f`, `creationG f`, `fieldG ħ f`, `momentumG ħ f`: the operators `a(f)`, `a†(f)`,
  `Φ(f)` and `Π(f)` on `V_G`;
* `prodObs h ħ`: the observables `Φⱼ`, `Πⱼ`, `I` and `G`.

## Main results

* `exists_whiteNoise_iff`: **Definition 17** in terms of the amplitudes;
* `isQuantumVectorSpace_whiteNoise`, `isStateSpace_whiteNoise`, `isFullGenerator_whiteNoise`,
  `isSelfAdjoint_fieldG`, `isSelfAdjoint_momentumG`, `isSelfAdjoint_prodOp`,
  `isIrreducible_whiteNoise`: **Proposition 18 (1)**;
* `fockValue_le_prodValue`, `continuous_toFock`, `exists_whiteNoise_iff_exists_fock`:
  **Proposition 18 (2)**, `D ≤ G`, `V_G ⊆ V`, and both spaces have the same states with a bounded
  number of particles;
* `continuous_fieldG`, `continuous_momentumG`, `topology_smearedG_eq`, `exists_sum_on_whiteNoise`:
  **Proposition 18 (3)** for the smeared fields and for `D`.

Proposition 18 (3) for `dΓ(b)` with a general one-particle operator `b` is in `OneBody`. Not
formalized: the description of the states with `n` particles as functions. Proposition 18 (4) on
other choices of `h` is not stated; for discrete values it follows from
`gamma_mapsTo_whiteNoise_iff` in `GammaBounds`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace Complex

universe u

variable {ι : Type u}

/-! ### The product of `h` over all particles -/

/-- The values `h j` of the one-particle observable `h` are bounded below by some `c > 1`. -/
class IsBoundedBelowOne (h : ι → ℝ) : Prop where
  out : ∃ c, 1 < c ∧ ∀ j, c ≤ h j

instance (priority := 100) {h : ι → ℝ} [hh : IsBoundedBelowOne h] : IsBoundedBelow h := by
  obtain ⟨c, hc, hj⟩ := hh.out
  exact ⟨c, one_pos.trans hc, hj⟩

lemma one_lt (h : ι → ℝ) [hh : IsBoundedBelowOne h] (j : ι) : 1 < h j := by
  obtain ⟨c, hc, hj⟩ := hh.out
  exact hc.trans_le (hj j)

/-- The value `∏ⱼ hⱼ^{nⱼ}` of `G = Γ(h)` on the occupation number `n`. -/
def prodValue (h : ι → ℝ) (n : ι →₀ ℕ) : ℝ := n.prod fun j k => h j ^ k

variable {h : ι → ℝ}

@[simp] lemma prodValue_zero : prodValue h 0 = 1 := prod_zero_index

lemma prodValue_add (n m : ι →₀ ℕ) : prodValue h (n + m) = prodValue h n * prodValue h m :=
  prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

lemma prodValue_single (j : ι) (k : ℕ) : prodValue h (single j k) = h j ^ k :=
  prod_single_index (pow_zero _)

lemma prodValue_add_single (n : ι →₀ ℕ) (j : ι) :
    prodValue h (n + single j 1) = h j * prodValue h n := by
  rw [prodValue_add, prodValue_single, pow_one, mul_comm]

/-- `cᴺ ≤ G`, if `hⱼ ≥ c`. -/
lemma pow_degree_le_prodValue {c : ℝ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j) (n : ι →₀ ℕ) :
    c ^ n.degree ≤ prodValue h n := by
  refine induction_add_single_one (P := fun n => c ^ n.degree ≤ prodValue h n) n (by simp)
    fun n j ih => ?_
  rw [prodValue_add_single, map_add, degree_single, pow_succ']
  exact mul_le_mul (hj j) ih (pow_nonneg hc _) (hc.trans (hj j))

/-- **Proposition 18 (2)**: `D ≤ G`, if `hⱼ ≥ 2`. -/
theorem fockValue_le_prodValue (hj : ∀ j, 2 ≤ h j) (n : ι →₀ ℕ) :
    fockValue h n ≤ prodValue h n := by
  refine induction_add_single_one (P := fun n => fockValue h n ≤ prodValue h n) n (by simp)
    fun n j ih => ?_
  have h2 := hj j
  rw [prodValue_add_single, fockValue, map_add, weight_single_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 2 ≤ prodValue h n := by
      refine le_trans ?_ (pow_degree_le_prodValue zero_le_two hj n)
      exact le_self_pow₀ one_le_two (mt (degree_eq_zero_iff n).1 hn)
    have ih' : weight h n ≤ prodValue h n := ih
    nlinarith

variable [IsBoundedBelowOne h]

lemma one_le_prodValue (n : ι →₀ ℕ) : 1 ≤ prodValue h n := by
  simpa using pow_degree_le_prodValue zero_le_one (fun j => (one_lt h j).le) n

lemma prodValue_pos (n : ι →₀ ℕ) : 0 < prodValue h n := one_pos.trans_le (one_le_prodValue n)

lemma prodValue_nonneg (n : ι →₀ ℕ) : 0 ≤ prodValue h n := (prodValue_pos n).le

/-- `G ≤ Dᴺ`: on the states with `N` particles, `G` is bounded by a power of `D`. -/
lemma prodValue_le_pow (n : ι →₀ ℕ) : prodValue h n ≤ fockValue h n ^ n.degree := by
  rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, prodValue, Finsupp.prod]
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (pos h j).le _) fun j hj => ?_
  refine pow_le_pow_left₀ (pos h j).le ?_ _
  rw [fockValue, weight_eq_sum_support]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (n i : ℝ) * h i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos h i).le) hj)
  have h1 : (1 : ℝ) ≤ n j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hj)
  exact le_mul_of_one_le_left (pos h j).le h1

/-- `D ≤ N G`. -/
lemma fockValue_le_degree_mul (n : ι →₀ ℕ) : fockValue h n ≤ n.degree * prodValue h n := by
  refine induction_add_single_one (P := fun n => fockValue h n ≤ n.degree * prodValue h n) n
    (by simp) fun n j ih => ?_
  have h1 := one_lt h j
  have h2 := one_le_prodValue (h := h) n
  have ih' : weight h n ≤ n.degree * prodValue h n := ih
  rw [prodValue_add_single, fockValue, map_add, weight_single_one, map_add, degree_single]
  push_cast
  have h3 : (0 : ℝ) ≤ n.degree * prodValue h n := by positivity
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h1.le), mul_nonneg (pos h j).le (sub_nonneg.2 h2)]

/-- `a(f)` and `a†(f)` are bounded by powers of `G`. -/
lemma isFieldBound_prodValue : IsFieldBound h (prodValue h) where
  nonneg := prodValue_nonneg
  le_add_single n j := by
    rw [prodValue_add_single]
    exact le_mul_of_one_le_left (prodValue_nonneg n) (one_lt h j).le
  add_single_le n j := by
    have h1 := one_lt h j
    have h2 := prodValue_pos (h := h) n
    rw [prodValue_add_single]
    nlinarith
  exists_degree_le := by
    obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelowOne h).out
    have hc1 : 0 < c - 1 := sub_pos.2 hc
    refine ⟨(c - 1)⁻¹ + 1, by positivity, fun n => ?_⟩
    -- Bernoulli's inequality
    have h1 := (one_add_mul_le_pow (a := c - 1) (by linarith) n.degree).trans
      (by simpa using pow_degree_le_prodValue (by linarith) hj n)
    have h2 : (n.degree : ℝ) ≤ (c - 1)⁻¹ * prodValue h n := by
      rw [le_inv_mul_iff₀ hc1]
      linarith
    have h3 := prodValue_pos (h := h) n
    have h4 : 0 < (c - 1)⁻¹ := inv_pos.2 hc1
    nlinarith

/-- `D` is bounded by a power of `G`. -/
lemma isPowerBounded_fockValue : IsPowerBounded (fockValue h) (prodValue h) where
  nonneg_left := fockValue_nonneg
  nonneg_right := prodValue_nonneg
  exists_le := by
    obtain ⟨C, hC, hn⟩ := (isFieldBound_prodValue (h := h)).exists_degree_le
    refine ⟨C, 2, hC, fun n => ?_⟩
    have h1 := fockValue_le_degree_mul (h := h) n
    have h2 := one_le_prodValue (h := h) n
    calc 1 + fockValue h n ≤ ((n.degree : ℝ) + 1) * (1 + prodValue h n) := by
          nlinarith [(Nat.cast_nonneg n.degree : (0 : ℝ) ≤ n.degree)]
      _ ≤ C * (1 + prodValue h n) * (1 + prodValue h n) :=
          mul_le_mul_of_nonneg_right (hn n) (by linarith)
      _ = _ := by ring

/-! ### The white noise space -/

variable (h)

/-- **Definition 17: the white noise space `V_G`** of the states of the field on which all powers of
`G = Γ(h)` are finite. -/
abbrev WhiteNoiseSpace : Type u := diagonalSpace (prodValue h)

/-- The inclusion of `V_G` into Fock space. -/
abbrev inclG : WhiteNoiseSpace h →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) := diagonalInclusion (prodValue h)

/-- The observable `G = Γ(h)`, the product of `h` over all particles. -/
abbrev prodOp : Module.End ℂ (WhiteNoiseSpace h) := diagonalOp (prodValue h)

/-- The inclusion of `V_G` in `V`. -/
abbrev toFock : WhiteNoiseSpace h →ₗ[ℂ] FockSpace h := diagonalMap isPowerBounded_fockValue

/-- The topology of `V_G`, defined by the powers of `G`. -/
@[instance_reducible]
def whiteNoiseTopology : TopologicalSpace (WhiteNoiseSpace h) :=
  topology (core (inclG h)) fun _ : Unit => prodOp h

variable {h}

/-- **Definition 17, in terms of the amplitudes**: `φ` gives a state of `V_G` if and only if
`‖Gᵏ φ‖² = ∑ₙ (∏ⱼ hⱼ^{nⱼ})²ᵏ |φₙ|²` is finite for every `k`. -/
theorem exists_whiteNoise_iff (φ : (ι →₀ ℕ) → ℂ) : (∃ ψ : WhiteNoiseSpace h, coeff ψ = φ) ↔
    ∀ k : ℕ, ∑' n, ENNReal.ofReal (prodValue h n ^ (2 * k)) * ‖φ n‖ₑ ^ 2 ≠ ⊤ :=
  exists_coeff_eq_iff_pow prodValue_nonneg φ

/-- **Proposition 18 (2)**: `V_G ⊆ V`, as sets of states in Fock space. -/
theorem range_inclG_le : LinearMap.range (inclG h) ≤ LinearMap.range (incl h) := by
  rintro _ ⟨ψ, rfl⟩
  exact ⟨toFock h ψ, diagonalInclusion_diagonalMap _ ψ⟩

/-- **Proposition 18 (2)**: a state with at most `N` particles is in `V_G` if and only if it is in
`V`. -/
theorem exists_whiteNoise_iff_exists_fock {φ : (ι →₀ ℕ) → ℂ} {N : ℕ}
    (hφ : ∀ n : ι →₀ ℕ, N < n.degree → φ n = 0) :
    (∃ ψ : WhiteNoiseSpace h, coeff ψ = φ) ↔ ∃ ψ : FockSpace h, coeff ψ = φ := by
  refine ⟨fun ⟨ψ, hψ⟩ => ⟨toFock h ψ, by rw [← hψ]; exact funext (coeff_diagonalMap _ ψ)⟩,
    fun hV => ?_⟩
  rw [exists_coeff_eq_iff fockValue_nonneg] at hV
  rw [exists_whiteNoise_iff]
  refine fun k => ne_top_of_le_ne_top (hV (N * k)) (tsum_le_tsum fun n => ?_)
  by_cases hn : N < n.degree
  · simp [hφ n hn]
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h0 := fockValue_nonneg (h := h) n
    have h1 : prodValue h n ≤ (1 + fockValue h n) ^ N :=
      (prodValue_le_pow n).trans ((pow_le_pow_left₀ h0 (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (not_lt.1 hn)))
    calc prodValue h n ^ (2 * k) ≤ ((1 + fockValue h n) ^ N) ^ (2 * k) :=
          pow_le_pow_left₀ (prodValue_nonneg n) h1 _
      _ = (1 + fockValue h n) ^ (2 * (N * k)) := by rw [← pow_mul]; congr 1; ring

/-! ### The operators on `V_G` -/

/-- **The annihilation operator `a(f)` on `V_G`.** -/
def annihilationG (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  restrictDiagonal isPowerBounded_fockValue (annihilation f) fun k => by
    obtain ⟨C, hC, hk⟩ := (isFieldBound_prodValue (h := h)).exists_powerSum_annihilate_le
    refine ⟨k + 1, (∑' j, ‖coeff f j‖ₑ ^ 2).toReal * C, fun ψ => ?_⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (tsum_sq_ne_top f),
      mul_assoc, show coeff (annihilation f _) = _ from funext (coeff_annihilation f _),
      show coeff (toFock h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ)]
    exact hk k _ _

/-- **The creation operator `a†(f)` on `V_G`.** -/
def creationG (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  restrictDiagonal isPowerBounded_fockValue (creation f) fun k => by
    obtain ⟨C, hC, hk⟩ := (isFieldBound_prodValue (h := h)).exists_powerSum_create_le
    refine ⟨k + 1, (powerSum h k (coeff f)).toReal * C, fun ψ => ?_⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (show powerSum h k (coeff f) ≠ ⊤ from tsum_mul_sq_ne_top f k), mul_assoc,
      show coeff (creation f _) = _ from funext (coeff_creation f _),
      show coeff (toFock h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ)]
    exact hk k _ _

/-- The field `Φ(f) = √(ħ/2) (a(f) + a†(f))` on `V_G`. -/
def fieldG (ħ : ℝ) (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  ((√(ħ / 2) : ℝ) : ℂ) • (annihilationG f + creationG f)

/-- The conjugate field `Π(f) = -i √(ħ/2) (a(f) - a†(f))` on `V_G`. -/
def momentumG (ħ : ℝ) (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  (-I * ((√(ħ / 2) : ℝ) : ℂ)) • (annihilationG f - creationG f)

variable {ħ : ℝ}

@[simp] lemma toFock_annihilationG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    toFock h (annihilationG f ψ) = annihilation f (toFock h ψ) :=
  diagonalMap_restrictDiagonal _ _ ψ

@[simp] lemma toFock_creationG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    toFock h (creationG f ψ) = creation f (toFock h ψ) :=
  diagonalMap_restrictDiagonal _ _ ψ

/-- `Φ(f)` on `V_G` is the restriction of `Φ(f)` on `V`. -/
@[simp] lemma toFock_fieldG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    toFock h (fieldG ħ f ψ) = field ħ f (toFock h ψ) := by
  simp only [fieldG, field, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    toFock_annihilationG, toFock_creationG]

/-- `Π(f)` on `V_G` is the restriction of `Π(f)` on `V`. -/
@[simp] lemma toFock_momentumG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    toFock h (momentumG ħ f ψ) = momentum ħ f (toFock h ψ) := by
  simp only [momentumG, momentum, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    toFock_annihilationG, toFock_creationG]

/-- The commutation relations of the fields hold on `V_G`: `[Φ(f), Φ(g)] = i ħ Im ⟨f, g⟩`. -/
theorem fieldG_mul_fieldG (hħ : 0 ≤ ħ) (f g : OneParticle h) :
    fieldG ħ f * fieldG ħ g - fieldG ħ g * fieldG ħ f =
      (I * ħ) • (((⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ).im : ℂ) • 1) := by
  refine LinearMap.ext fun ψ => diagonalMap_injective isPowerBounded_fockValue ?_
  have h1 := LinearMap.congr_fun (field_mul_field hħ f g) (toFock h ψ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    map_sub, map_smul, toFock_fieldG] at h1 ⊢
  exact h1

/-- `[Φ(f), Π(g)] = i ħ Re ⟨f, g⟩` on `V_G`. -/
theorem fieldG_mul_momentumG (hħ : 0 ≤ ħ) (f g : OneParticle h) :
    fieldG ħ f * momentumG ħ g - momentumG ħ g * fieldG ħ f =
      (I * ħ) • (((⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ).re : ℂ) • 1) := by
  refine LinearMap.ext fun ψ => diagonalMap_injective isPowerBounded_fockValue ?_
  have h1 := LinearMap.congr_fun (field_mul_momentum hħ f g) (toFock h ψ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    map_sub, map_smul, toFock_fieldG, toFock_momentumG] at h1 ⊢
  exact h1

/-- `G a†(f) = a†(h f) G`. -/
theorem prodOp_mul_creationG (f : OneParticle h) :
    prodOp h * creationG f = creationG (diagonalOp h f) * prodOp h := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_diagonalOp, ← coeff_diagonalMap
    isPowerBounded_fockValue (creationG f ψ), toFock_creationG, coeff_creation_eq, Finset.mul_sum,
    ← coeff_diagonalMap isPowerBounded_fockValue (creationG _ _), toFock_creationG,
    coeff_creation_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : prodValue h n = h j * prodValue h (n - single j 1) := by
    conv_lhs => rw [← sub_single_add (mem_support_iff.1 hj), prodValue_add_single]
  rw [coeff_diagonalMap, coeff_diagonalMap, coeff_diagonalOp, coeff_diagonalOp, h1]
  push_cast
  ring

/-- `a(f) G = G a(h f)`. -/
theorem annihilationG_mul_prodOp (f : OneParticle h) :
    annihilationG f * prodOp h = prodOp h * annihilationG (diagonalOp h f) := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_diagonalOp, ← coeff_diagonalMap
    isPowerBounded_fockValue (annihilationG f _), toFock_annihilationG, coeff_annihilation_eq,
    ← coeff_diagonalMap isPowerBounded_fockValue (annihilationG _ _), toFock_annihilationG,
    coeff_annihilation_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [coeff_diagonalMap, coeff_diagonalMap, coeff_diagonalOp, coeff_diagonalOp,
    prodValue_add_single, map_mul, conj_ofReal]
  push_cast
  ring

/-- `Φ(f)` is symmetric on `V_G`. -/
theorem inner_fieldG (f : OneParticle h) (ψ φ : WhiteNoiseSpace h) :
    ⟪inclG h (fieldG ħ f ψ), inclG h φ⟫_ℂ = ⟪inclG h ψ, inclG h (fieldG ħ f φ)⟫_ℂ := by
  simp only [← diagonalInclusion_diagonalMap isPowerBounded_fockValue, toFock_fieldG]
  exact inner_field f _ _

/-- `Π(f)` is symmetric on `V_G`. -/
theorem inner_momentumG (f : OneParticle h) (ψ φ : WhiteNoiseSpace h) :
    ⟪inclG h (momentumG ħ f ψ), inclG h φ⟫_ℂ = ⟪inclG h ψ, inclG h (momentumG ħ f φ)⟫_ℂ := by
  simp only [← diagonalInclusion_diagonalMap isPowerBounded_fockValue, toFock_momentumG]
  exact inner_momentum f _ _

/-! ### Continuity -/

variable [Countable ι]

/-- **Proposition 18 (2): the inclusion of `V_G` in `V` is continuous.** -/
theorem continuous_toFock : Continuous[whiteNoiseTopology h, fockTopology h] (toFock h) :=
  continuous_diagonalMap _

theorem continuous_annihilationG (f : OneParticle h) :
    Continuous[whiteNoiseTopology h, whiteNoiseTopology h] (annihilationG f) :=
  continuous_restrictDiagonal _ _

theorem continuous_creationG (f : OneParticle h) :
    Continuous[whiteNoiseTopology h, whiteNoiseTopology h] (creationG f) :=
  continuous_restrictDiagonal _ _

/-- **Proposition 18 (3): `Φ(f)` is continuous on `V_G`.** -/
theorem continuous_fieldG (f : OneParticle h) :
    Continuous[whiteNoiseTopology h, whiteNoiseTopology h] (fieldG ħ f) := by
  let := whiteNoiseTopology h
  have hp : WithSeminorms (seminormFamily (core (inclG h)) fun _ : Unit => prodOp h) :=
    withSeminorms _ _
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact ((continuous_annihilationG f).add (continuous_creationG f)).const_smul _

/-- **Proposition 18 (3): `Π(f)` is continuous on `V_G`.** -/
theorem continuous_momentumG (f : OneParticle h) :
    Continuous[whiteNoiseTopology h, whiteNoiseTopology h] (momentumG ħ f) := by
  let := whiteNoiseTopology h
  have hp : WithSeminorms (seminormFamily (core (inclG h)) fun _ : Unit => prodOp h) :=
    withSeminorms _ _
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  exact ((continuous_annihilationG f).sub (continuous_creationG f)).const_smul _

/-- **Proposition 18 (3), for `D`**: `D` maps `V_G` to `V_G` continuously. -/
theorem exists_sum_on_whiteNoise : ∃ S : Module.End ℂ (WhiteNoiseSpace h),
    (∀ ψ, toFock h (S ψ) = fockOp h (toFock h ψ)) ∧
      Continuous[whiteNoiseTopology h, whiteNoiseTopology h] S := by
  have hb : ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ ψ : WhiteNoiseSpace h,
      powerSum (prodValue h) k (coeff (fockOp h (toFock h ψ))) ≤
        ENNReal.ofReal C * powerSum (prodValue h) m (coeff ψ) := fun k => by
    obtain ⟨C, m, hC, hle⟩ := (isPowerBounded_fockValue (h := h)).exists_le
    refine ⟨k + m, C ^ 2, fun ψ => ?_⟩
    rw [powerSum, powerSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    have h0 := fockValue_nonneg (h := h) n
    have h1 := prodValue_nonneg (h := h) n
    rw [coeff_diagonalOp, coeff_diagonalMap, eNorm_mul, mul_pow, ← ofReal_norm (fockValue h n : ℂ),
      Complex.norm_of_nonneg h0, ← ENNReal.ofReal_pow h0, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h2 : fockValue h n ^ 2 ≤ (C * (1 + prodValue h n) ^ m) ^ 2 :=
      pow_le_pow_left₀ h0 (by linarith [hle n]) 2
    calc (1 + prodValue h n) ^ (2 * k) * fockValue h n ^ 2
        ≤ (1 + prodValue h n) ^ (2 * k) * (C * (1 + prodValue h n) ^ m) ^ 2 := by gcongr
      _ = C ^ 2 * (1 + prodValue h n) ^ (2 * (k + m)) := by ring
  exact ⟨restrictDiagonal isPowerBounded_fockValue (fockOp h) hb,
    diagonalMap_restrictDiagonal _ _, continuous_restrictDiagonal _ _⟩

/-! ### The defining observables -/

variable (h ħ) in
/-- The observables `Φⱼ`, `Πⱼ`, `I` and `G` on `V_G`. The labels are those of the defining
observables of `V`, with `G` in place of `D`. -/
def prodObs : FieldIndex ι → Module.End ℂ (WhiteNoiseSpace h)
  | .field j => fieldG ħ (mode h j)
  | .momentum j => momentumG ħ (mode h j)
  | .one => 1
  | .sum => prodOp h

variable (h ħ) in
/-- The observables `Φⱼ`, `Πⱼ`, `I` and `G`, together with all `Φ(f)` and `Π(f)`. -/
def smearedObsG :
    FieldIndex ι ⊕ (OneParticle h ⊕ OneParticle h) → Module.End ℂ (WhiteNoiseSpace h) :=
  Sum.elim (prodObs h ħ) (Sum.elim (fieldG ħ) (momentumG ħ))

omit [Countable ι] in
lemma prodOp_mem_algebra : prodOp h ∈ algebra (prodObs h ħ) := Algebra.subset_adjoin ⟨.sum, rfl⟩

lemma inner_prodObs (i : FieldIndex ι) (ψ φ : WhiteNoiseSpace h) :
    ⟪inclG h (prodObs h ħ i ψ), inclG h φ⟫_ℂ = ⟪inclG h ψ, inclG h (prodObs h ħ i φ)⟫_ℂ := by
  cases i with
  | field j => exact inner_fieldG _ ψ φ
  | momentum j => exact inner_momentumG _ ψ φ
  | one => rfl
  | sum => exact inner_diagonalOp ψ φ

lemma continuous_prodObs (i : FieldIndex ι) :
    Continuous[whiteNoiseTopology h, whiteNoiseTopology h] (prodObs h ħ i) := by
  cases i with
  | field j => exact continuous_fieldG _
  | momentum j => exact continuous_momentumG _
  | one => exact @continuous_id _ (whiteNoiseTopology h)
  | sum => exact continuous_of_mem_algebra (Algebra.subset_adjoin ⟨(), rfl⟩)

/-- The observables `Φⱼ`, `Πⱼ`, `I` and `G` generate the topology that the powers of `G` define. -/
theorem topology_prodObs_eq : topology (core (inclG h)) (prodObs h ħ) = whiteNoiseTopology h :=
  topology_eq_of_continuous (fun _ => prodOp_mem_algebra) continuous_prodObs

/-- **Proposition 18 (1)**: `V_G` is complete and second countable in the topology of the
observables `Φⱼ`, `Πⱼ`, `I` and `G`, and Fock space is its Hilbert completion. -/
theorem isStateSpace_whiteNoise : IsStateSpace (inclG h) (prodObs h ħ) :=
  isStateSpace_diagonal.of_topology_eq inner_prodObs topology_prodObs_eq

/-- **Definition 17 and Proposition 18 (1): `V_G` is a quantum vector space.** The defining
observables are `Φⱼ`, `Πⱼ`, `I` and `G`, together with a basis of their symmetric polynomials. The
topology is that of the powers of `G` (`topology_whiteNoise_eq`). -/
theorem isQuantumVectorSpace_whiteNoise (hħ : ħ ≠ 0) :
    IsQuantumVectorSpace (core (inclG h)) (withPolynomials (inclG h) (prodObs h ħ)) ħ
      (polynomialConst inner_prodObs ħ) :=
  isQuantumVectorSpace_withPolynomials isStateSpace_whiteNoise hħ

instance : Countable (FieldIndex ι) := by
  let e : FieldIndex ι → (ι ⊕ ι) ⊕ Bool
    | .field j => .inl (.inl j)
    | .momentum j => .inl (.inr j)
    | .one => .inr true
    | .sum => .inr false
  refine Function.Injective.countable (f := e) fun i k hik => ?_
  cases i <;> cases k <;> simp_all [e]

/-- The defining observables of `V_G` are countably many. -/
theorem countable_whiteNoiseIndex :
    Countable (FieldIndex ι ⊕ PolynomialIndex (inclG h) (prodObs h ħ)) :=
  have := countable_polynomialIndex (j := inclG h) (X := prodObs h ħ)
  inferInstance

/-- To add the symmetric polynomials does not change the topology. -/
theorem topology_whiteNoise_eq : topology (core (inclG h))
    (withPolynomials (inclG h) (prodObs h ħ)) = whiteNoiseTopology h :=
  topology_withPolynomials.trans topology_prodObs_eq

/-- **Proposition 18 (1)**: the powers of `1 + G` generate the topology of `V_G`, and `V_G` contains
every state on which all of them are finite. -/
theorem isFullGenerator_whiteNoise :
    IsFullGenerator (inclG h) (prodObs h ħ) (1 + prodOp h) :=
  (isFullGenerator_diagonal prodValue_nonneg).of_topology_eq
    (add_mem (one_mem _) prodOp_mem_algebra) topology_prodObs_eq

/-- **Proposition 18 (3): to add the smeared fields changes nothing.** The topology of `V_G` is the
same if all `Φ(f)` and `Π(f)` are added to the defining observables. -/
theorem topology_smearedG_eq :
    topology (core (inclG h)) (smearedObsG h ħ) = whiteNoiseTopology h := by
  refine topology_eq_of_continuous (fun _ => Algebra.subset_adjoin ⟨.inl .sum, rfl⟩) ?_
  rintro (i | f | f)
  · exact continuous_prodObs i
  · exact continuous_fieldG f
  · exact continuous_momentumG f

/-- **Proposition 18 (1): every `Φ(f)` is a generator** on `V_G`. Its closure is the same as on `V`.
-/
theorem isSelfAdjoint_fieldG (f : OneParticle h) :
    IsSelfAdjoint (closureOp (inclG h) (inclG h ∘ₗ fieldG ħ f)) := by
  rw [closureOp_eq_of_diagonalMap isPowerBounded_fockValue (toFock_fieldG f) (continuous_field f)]
  exact isSelfAdjoint_field f

/-- **Proposition 18 (1): every `Π(f)` is a generator** on `V_G`. -/
theorem isSelfAdjoint_momentumG (f : OneParticle h) :
    IsSelfAdjoint (closureOp (inclG h) (inclG h ∘ₗ momentumG ħ f)) := by
  rw [closureOp_eq_of_diagonalMap isPowerBounded_fockValue (toFock_momentumG f)
    (continuous_momentum f)]
  exact isSelfAdjoint_momentum f

omit [IsBoundedBelowOne h] in
/-- **Proposition 18 (1): `G` is a generator.** -/
theorem isSelfAdjoint_prodOp : IsSelfAdjoint (closureOp (inclG h) (inclG h ∘ₗ prodOp h)) :=
  isSelfAdjoint_diagonalOp

/-- **Proposition 18 (1): `V_G` is irreducible.** A continuous linear map of `V_G` to `V_G` that
commutes with the `Φⱼ` and `Πⱼ` is a multiple of the identity. -/
theorem isIrreducible_whiteNoise (hħ : 0 < ħ) :
    FurtherResults.IsIrreducible (core (inclG h)) (prodObs h ħ) := by
  intro T hT hcomm
  rw [topology_prodObs_eq] at hT
  have hs : ((√(ħ / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 := fun j => commute_ladder hs (hcomm (.field j)) (hcomm (.momentum j))
  refine exists_eq_smul_one_of_commute prodValue_nonneg hT (A := fun j => annihilationG (mode h j))
    (B := fun j => creationG (mode h j)) (fun j ψ n => ?_) (fun j ψ n => ?_)
      (fun j ψ => (h1 j ψ).1) fun j ψ => (h1 j ψ).2
  · rw [← coeff_diagonalMap isPowerBounded_fockValue, toFock_annihilationG, coeff_annihilation_mode,
      coeff_diagonalMap]
  · rw [← coeff_diagonalMap isPowerBounded_fockValue, toFock_creationG, coeff_creation_mode,
      coeff_diagonalMap]

end QuantumEnsembles.FreeField
