/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.SecondQuantization
public import SchwartzEnsembles.FreeField.WhiteNoise

/-!
# The free scalar field: sums over the particles

Lemma 13 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`), and its analogue on the white noise space (Proposition 18 (3)), in
the mode model. Let `b` be a linear map of `𝒮` to `𝒮`, where `𝒮` is the space `OneParticle h` of the
one-particle states on which all powers of `h` are finite. The operator `dΓ(b)` is the sum of `b`
over all particles. In the mode model it is

`dΓ(b) = ∑ⱼ a†(b eⱼ) aⱼ`,

the sum over all modes `eⱼ`. If `b` is symmetric, `dΓ(b)` is an observable on `V`. Examples are the
energy, the momentum and the angular momentum of the field.

**The assumption on the modes** is that `∑ⱼ hⱼ⁻ᵖ` is finite for some `p`. For the oscillator in `ℝ³`
this holds for `p = 4`. The note does not need it, because it writes the states of `n` particles as
functions of `n` momenta. Here it makes the sum over the modes converge: `b eⱼ` grows at most like a
power of `hⱼ`, and `aⱼ ψ` decreases faster than every power, because `D ≥ hⱼ` if there is a particle
in the mode `j`.

## Main definitions

* `IsPowerSummable h`: `∑ⱼ hⱼ⁻ᵖ` is finite for some `p`;
* `IsBoundedOneBody b`: `b` is continuous on `𝒮`, in terms of the powers of `h`;
* `dGamma b hb`, `dGammaG b hb`: the operator `dΓ(b)` on `V` and on `V_G`.

## Main results

* `isBoundedOneBody_of_inner`: `b` is continuous if it has an adjoint on `𝒮`, for example if it is
  symmetric;
* `continuous_dGamma`, `continuous_dGammaG`: **Lemma 13** and Proposition 18 (3): `dΓ(b)` is
  continuous;
* `inner_dGamma`, `inner_dGammaG`: `dΓ(b)` is symmetric if `b` is;
* `dGamma_mul_creation`, `annihilation_mul_dGamma`: `[dΓ(b), a†(f)] = a†(b f)`,
  `[a(f), dΓ(b)] = a(b f)`;
* `dGamma_vacuum`, `dGamma_prodState`: `dΓ(b)` acts on a product state as a derivation;
* `dGamma_diagonalOp`: `dΓ(h) = D`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h]

/-- `∑ⱼ hⱼ⁻ᵖ` is finite for some `p`. -/
class IsPowerSummable (h : ι → ℝ) : Prop where
  out : ∃ p : ℕ, Summable fun j => (h j ^ p)⁻¹

/-- The linear map `b` of `𝒮` to `𝒮` is bounded in the powers of `h`: for every `k` there are `m`
and `C` with `‖(1 + h)ᵏ b f‖² ≤ C ‖(1 + h)ᵐ f‖²`. -/
def IsBoundedOneBody (b : Module.End ℂ (OneParticle h)) : Prop :=
  ∀ k, ∃ (m : ℕ) (C : ℝ), ∀ f,
    powerSum h k (coeff (b f)) ≤ ENNReal.ofReal C * powerSum h m (coeff f)

/-! ### The sum over the modes -/

omit [IsBoundedBelow h] in
/-- The sum of the squares is bounded with weights `gⱼ`: `(∑ⱼ xⱼ)² ≤ (∑ⱼ gⱼ⁻¹) ∑ⱼ gⱼ xⱼ²`. -/
lemma sq_tsum_le_mul_tsum {g : ι → ℝ} (hg : ∀ j, 0 < g j) (x : ι → ℝ≥0∞) :
    (∑' j, x j) ^ 2 ≤ (∑' j, ENNReal.ofReal (g j)⁻¹) * ∑' j, ENNReal.ofReal (g j) * x j ^ 2 := by
  have h1 := sq_tsum_mul_le (fun j => ENNReal.ofReal √(g j)⁻¹) fun j => ENNReal.ofReal √(g j) * x j
  have h2 : ∀ j, ENNReal.ofReal √(g j)⁻¹ * (ENNReal.ofReal √(g j) * x j) = x j := fun j => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul
      (inv_nonneg.2 (hg j).le), inv_mul_cancel₀ (hg j).ne', Real.sqrt_one, ENNReal.ofReal_one,
      one_mul]
  simp only [h2, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (inv_nonneg.2 (hg _).le), Real.sq_sqrt (hg _).le] at h1
  exact h1

omit [IsBoundedBelow h] in
lemma powerSum_mode (j : ι) (k : ℕ) :
    powerSum h k (coeff (mode h j)) = ENNReal.ofReal ((1 + h j) ^ (2 * k)) := by
  classical
  rw [powerSum, tsum_eq_single j fun i hi => by rw [coeff_basisState]; simp [hi], coeff_basisState]
  simp

/-- The amplitudes of the terms `a†(b eⱼ) aⱼ ψ`. -/
def oneBodyTerm (b : Module.End ℂ (OneParticle h)) (ψ : (ι →₀ ℕ) → ℂ) (j : ι) (n : ι →₀ ℕ) : ℂ :=
  create (coeff (b (mode h j))) (lower j ψ) n

/-- **The estimate behind Lemma 13**, for an observable with the values `a n`, such that `a n ≥ hⱼ`
if there is a particle in the mode `j`. -/
theorem exists_tsum_oneBodyTerm_le [hs : IsPowerSummable h] {a : (ι →₀ ℕ) → ℝ}
    (ha : IsFieldBound h a) (haj : ∀ n j, h j ≤ a (n + single j 1))
    {b : Module.End ℂ (OneParticle h)} (hb : IsBoundedOneBody b) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), ∀ ψ : (ι →₀ ℕ) → ℂ,
      ∑' n, ENNReal.ofReal ((1 + a n) ^ (2 * k)) * (∑' j, ‖oneBodyTerm b ψ j n‖ₑ) ^ 2 ≤
        ENNReal.ofReal C * powerSum a m ψ := by
  obtain ⟨p, hp⟩ := hs.out
  obtain ⟨m, C₁, hm⟩ := hb k
  obtain ⟨C₂, hC₂, hc⟩ := ha.exists_powerSum_create_le
  obtain ⟨C₃, hC₃, hd⟩ := ha.exists_tsum_degree_le
  set S := ∑' j, ENNReal.ofReal (h j ^ p)⁻¹
  have hS : S ≠ ⊤ := hp.tsum_ofReal_ne_top
  have hpos : ∀ j, 0 < h j ^ p := fun j => pow_pos (pos h j) p
  -- the sum over the modes, with the weights `hⱼᵖ`
  have h1 : ∀ ψ : (ι →₀ ℕ) → ℂ,
      ∑' n, ENNReal.ofReal ((1 + a n) ^ (2 * k)) * (∑' j, ‖oneBodyTerm b ψ j n‖ₑ) ^ 2 ≤
        S * ∑' j, ENNReal.ofReal (h j ^ p) * powerSum a k (oneBodyTerm b ψ j) := fun ψ => by
    calc _ ≤ ∑' n, ENNReal.ofReal ((1 + a n) ^ (2 * k)) *
          (S * ∑' j, ENNReal.ofReal (h j ^ p) * ‖oneBodyTerm b ψ j n‖ₑ ^ 2) :=
          tsum_le_tsum fun n => mul_le_mul_right (sq_tsum_le_mul_tsum hpos _) _
      _ = _ := by
          simp only [powerSum, ← ENNReal.tsum_mul_left]
          rw [_root_.tsum_comm]
          exact tsum_congr fun j => tsum_congr fun n => by ring
  -- one term
  have h2 : ∀ (ψ : (ι →₀ ℕ) → ℂ) j, ENNReal.ofReal (h j ^ p) * powerSum a k (oneBodyTerm b ψ j) ≤
      ENNReal.ofReal C₁ * ENNReal.ofReal C₂ * ∑' n, ENNReal.ofReal
        ((1 + a (n + single j 1)) ^ (2 * (k + 1 + m + p))) * ‖lower j ψ n‖ₑ ^ 2 := fun ψ j => by
    have h3 := hm (mode h j)
    rw [powerSum_mode] at h3
    calc _ ≤ ENNReal.ofReal (h j ^ p) * ((ENNReal.ofReal C₁ * ENNReal.ofReal ((1 + h j) ^ (2 * m)))
          * (ENNReal.ofReal C₂ * powerSum a (k + 1) (lower j ψ))) := by
          gcongr
          exact (hc k _ _).trans (mul_le_mul_left h3 _)
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal C₂ * (ENNReal.ofReal (h j ^ p * (1 + h j) ^ (2 * m)) *
            powerSum a (k + 1) (lower j ψ)) := by
          rw [ENNReal.ofReal_mul (hpos j).le]
          ring
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [powerSum, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun n => ?_
          have h4 := pos h j
          have h5 := haj n j
          have h6 := ha.nonneg n
          have h7 := ha.le_add_single n j
          have h8 : 1 ≤ 1 + a (n + single j 1) := by linarith
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc h j ^ p * (1 + h j) ^ (2 * m) * (1 + a n) ^ (2 * (k + 1))
              ≤ (1 + a (n + single j 1)) ^ p * (1 + a (n + single j 1)) ^ (2 * m) *
                  (1 + a (n + single j 1)) ^ (2 * (k + 1)) := by gcongr; linarith
            _ = (1 + a (n + single j 1)) ^ (2 * (k + 1 + m) + p) := by ring
            _ ≤ _ := pow_le_pow_right₀ h8 (by omega)
  -- the sum over the occupation numbers
  refine ⟨k + 1 + m + p + 1, S.toReal * (C₁.toNNReal * C₂ * C₃), fun ψ => (h1 ψ).trans ?_⟩
  have h9 := tsum_weight_mul (w := fun _ : ι => (1 : ℝ)) (fun _ => zero_le_one)
    (fun n => ENNReal.ofReal ((1 + a n) ^ (2 * (k + 1 + m + p)))) ψ
  simp only [ENNReal.ofReal_one, one_mul] at h9
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS, mul_assoc]
  refine mul_le_mul_right ((tsum_le_tsum (h2 ψ)).trans ?_) _
  rw [ENNReal.tsum_mul_left, ← h9, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  change _ ≤ ENNReal.ofReal C₁ * _ * _ * _
  rw [mul_assoc (ENNReal.ofReal C₁ * ENNReal.ofReal C₂)]
  refine mul_le_mul_right (le_trans (tsum_le_tsum fun n => ?_) (hd _ ψ)) _
  have h10 : weight (fun _ : ι => (1 : ℝ)) n = n.degree := by
    rw [weight_eq_sum_support, degree_apply, Nat.cast_sum]
    simp
  rw [h10, ENNReal.ofReal_natCast, mul_left_comm]
  gcongr
  exact le_self_add

/-! ### `dΓ(b)` on `V` -/

lemma le_fockValue_add_single (n : ι →₀ ℕ) (j : ι) : h j ≤ fockValue h (n + single j 1) := by
  rw [fockValue, map_add, weight_single_one]
  exact le_add_of_nonneg_left (fockValue_nonneg n)

section

variable [IsPowerSummable h] {b : Module.End ℂ (OneParticle h)}

lemma exists_powerSum_oneBody_le {a : (ι →₀ ℕ) → ℝ}
    (ha : IsFieldBound h a) (haj : ∀ n j, h j ≤ a (n + single j 1)) (hb : IsBoundedOneBody b)
    (k : ℕ) : ∃ (m : ℕ) (C : ℝ), ∀ ψ : (ι →₀ ℕ) → ℂ,
      powerSum a k (fun n => ∑' j, oneBodyTerm b ψ j n) ≤ ENNReal.ofReal C * powerSum a m ψ := by
  obtain ⟨m, C, hC⟩ := exists_tsum_oneBodyTerm_le ha haj hb k
  exact ⟨m, C, fun ψ => (tsum_le_tsum fun n => mul_le_mul_right
    (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2) _).trans (hC ψ)⟩

lemma summable_oneBodyTerm (hb : IsBoundedOneBody b) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    Summable fun j => oneBodyTerm b (coeff ψ) j n := by
  obtain ⟨m, C, hC⟩ := exists_tsum_oneBodyTerm_le isFieldBound_fockValue
    le_fockValue_add_single hb 0
  have h1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (powerSum_ne_top fockValue_nonneg ψ m)) (hC (coeff ψ))
  have h2 := _root_.ne_top_of_tsum_ne_top h1 n
  simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul] at h2
  exact summable_of_tsum_enorm_ne_top fun htop => h2 (by rw [htop]; rfl)

/-- **The sum `dΓ(b)` of `b` over all particles**, on `V`. -/
def dGamma (b : Module.End ℂ (OneParticle h)) (hb : IsBoundedOneBody b) :
    Module.End ℂ (FockSpace h) where
  toFun ψ := mk fockValue_nonneg (fun n => ∑' j, oneBodyTerm b (coeff ψ) j n) fun k => by
    obtain ⟨m, C, hC⟩ := exists_powerSum_oneBody_le isFieldBound_fockValue
      le_fockValue_add_single hb k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (powerSum_ne_top fockValue_nonneg ψ m)) (hC _)
  map_add' ψ φ := by
    ext n
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk,
      ← (summable_oneBodyTerm hb ψ n).tsum_add (summable_oneBodyTerm hb φ n)]
    refine tsum_congr fun j => ?_
    rw [oneBodyTerm, oneBodyTerm, oneBodyTerm, create, create, create, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [lower, lower, lower, coeff_add]; ring
  map_smul' c ψ := by
    ext n
    rw [coeff_mk, RingHom.id_apply, coeff_smul, coeff_mk, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [oneBodyTerm, oneBodyTerm, create, create, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lower, lower, coeff_smul]; ring

@[simp] lemma coeff_dGamma (hb : IsBoundedOneBody b) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (dGamma b hb ψ) n = ∑' j, oneBodyTerm b (coeff ψ) j n := by
  simp only [dGamma, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- `dΓ(b) = ∑ⱼ a†(b eⱼ) aⱼ`, for the amplitudes. -/
theorem coeff_dGamma_eq (hb : IsBoundedOneBody b) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (dGamma b hb ψ) n =
      ∑' j, coeff (creation (b (mode h j)) (annihilation (mode h j) ψ)) n := by
  rw [coeff_dGamma]
  refine tsum_congr fun j => ?_
  rw [coeff_creation, oneBodyTerm]
  congr 1
  exact funext fun m => (coeff_annihilation_mode j ψ m).symm

/-- **Lemma 13 of the note: `dΓ(b)` is continuous on `V`.** -/
theorem continuous_dGamma [Countable ι] (hb : IsBoundedOneBody b) :
    Continuous[fockTopology h, fockTopology h] (dGamma b hb) := by
  refine continuous_of_powerSum_le fockValue_nonneg fun k => ?_
  obtain ⟨m, C, hC⟩ := exists_powerSum_oneBody_le isFieldBound_fockValue
    le_fockValue_add_single hb k
  refine ⟨m, C, fun ψ => ?_⟩
  rw [show coeff (dGamma b hb ψ) = _ from funext (coeff_dGamma hb ψ)]
  exact hC _

/-- `dΓ(h) = D`. -/
theorem dGamma_diagonalOp (hb : IsBoundedOneBody (diagonalOp h)) :
    dGamma (diagonalOp h) hb = fockOp h := by
  classical
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [coeff_dGamma, coeff_diagonalOp, fockValue]
  have h1 : ∀ j, oneBodyTerm (diagonalOp h) (coeff ψ) j n = ((n j * h j : ℝ) : ℂ) * coeff ψ n :=
    fun j => by
      rw [oneBodyTerm, create_eq_tsum, tsum_eq_single j fun i hi => by
        rw [coeff_diagonalOp, coeff_basisState]; simp [hi]]
      rw [coeff_diagonalOp, coeff_basisState, ite_eq_left rfl, mul_one, lower]
      by_cases hn : n j = 0
      · simp [hn]
      · have h2 : (((n - single j 1 : ι →₀ ℕ) j : ℝ) + 1) = n j := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)
        have h3 : (√(n j : ℝ) : ℂ) * √(n j : ℝ) = n j := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          push_cast
          rfl
        rw [h2, sub_single_add hn]
        push_cast
        linear_combination (h j * coeff ψ n) * h3
  simp only [h1]
  rw [tsum_mul_right, weight_eq_sum_support, tsum_eq_sum (s := n.support) fun j hj => by
    rw [Finsupp.notMem_support_iff.1 hj]; simp]
  push_cast
  rfl

/-! ### The commutators -/

omit [IsPowerSummable h] in
/-- Two operators on `V` that are continuous and agree on the product states are equal. -/
lemma end_eq_of_prodState [Countable ι] {S T : Module.End ℂ (FockSpace h)}
    (hS : Continuous[fockTopology h, fockTopology h] S)
    (hT : Continuous[fockTopology h, fockTopology h] T)
    (hST : ∀ l, S (prodState h l) = T (prodState h l)) : S = T := by
  have hinj : Function.Injective (incl h) := fun x y hxy => by
    ext n
    exact congrArg (fun z : ℓ²(ι →₀ ℕ, ℂ) => z n) hxy
  refine LinearMap.ext fun ψ => hinj ?_
  have h1 := tendsto_sum_basisState (a := fockValue h) fockValue_nonneg ψ
  have h2 := tendsto_topology_iff.1 ((@Continuous.tendsto _ _ (_) (_) _ hS ψ).comp h1) 1 (one_mem _)
  have h3 := tendsto_topology_iff.1 ((@Continuous.tendsto _ _ (_) (_) _ hT ψ).comp h1) 1 (one_mem _)
  refine tendsto_nhds_unique h2 (h3.congr fun s => ?_)
  simp only [Function.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
  have hc : basisState (fockValue h) n = c • prodState h l := hc
  simp only [hc, map_smul, hST]

omit [IsPowerSummable h] in
/-- `b f = ∑ⱼ fⱼ b eⱼ`, for the amplitudes. -/
lemma hasSum_coeff_oneBody [Countable ι] (hb : IsBoundedOneBody b) (f : OneParticle h) (i : ι) :
    HasSum (fun j => coeff f j * coeff (b (mode h j)) i) (coeff (b f) i) := by
  have hc := continuous_of_powerSum_le (fun j => (pos h j).le) hb
  have h1 := tendsto_sum_basisState (a := h) (fun j => (pos h j).le) f
  have h2 := tendsto_topology_iff.1 ((@Continuous.tendsto _ _ (_) (_) _ hc f).comp h1) 1 (one_mem _)
  have h3 : Continuous fun x : ℓ²(ι, ℂ) => x i := by
    simp only [← inner_diagonalBasis]
    fun_prop
  refine ((h3.tendsto _).comp h2).congr fun s => ?_
  change coeff (b _) i = _
  rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, coeff_smul]

/-- `aⱼ a†(f) ψ = a†(f) aⱼ ψ + fⱼ ψ`, for the amplitudes. -/
private lemma lower_create (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) (j : ι) (n : ι →₀ ℕ) :
    lower j (create f ψ) n = create f (lower j ψ) n + f j * ψ n :=
  sqrt_mul_create_add_single n j

/-- **`[dΓ(b), a†(f)] = a†(b f)`.** -/
theorem dGamma_mul_creation [Countable ι] (hb : IsBoundedOneBody b) (f : OneParticle h) :
    dGamma b hb * creation f - creation f * dGamma b hb = creation (b f) := by
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.sub_apply, coeff_sub, mul_apply_eq_comp, mul_apply_eq_comp, coeff_dGamma,
    sub_eq_iff_eq_add]
  -- one mode
  have h1 : ∀ j, oneBodyTerm b (coeff (creation f ψ)) j n =
      ∑ i ∈ n.support, coeff f j * coeff (b (mode h j)) i * (√(n i : ℝ) * coeff ψ (n - single i 1))
        + ∑ i ∈ n.support, coeff f i * (√(n i : ℝ) * oneBodyTerm b (coeff ψ) j (n - single i 1)) :=
    fun j => by
      have h2 : coeff (creation f ψ) = create (coeff f) (coeff ψ) := funext (coeff_creation f ψ)
      have h3 : lower j (create (coeff f) (coeff ψ)) =
          fun m => create (coeff f) (lower j (coeff ψ)) m + coeff f j * coeff ψ m :=
        funext fun m => lower_create _ _ j m
      have h4 : create (coeff (b (mode h j))) (create (coeff f) (lower j (coeff ψ))) n =
          create (coeff f) (create (coeff (b (mode h j))) (lower j (coeff ψ))) n := by
        have h5 := LinearMap.congr_fun (creation_mul_creation (b (mode h j)) f)
          (annihilation (mode h j) ψ)
        have h6 : coeff (annihilation (mode h j) ψ) = lower j (coeff ψ) :=
          funext fun m => coeff_annihilation_mode j ψ m
        have h7 := congrArg (fun x => coeff x n) h5
        simp only [mul_apply_eq_comp, coeff_creation] at h7
        rwa [show coeff (creation f _) = _ from funext (coeff_creation f _),
          show coeff (creation (b (mode h j)) _) = _ from funext (coeff_creation _ _), h6] at h7
      rw [oneBodyTerm, h2, h3]
      have h8 : create (coeff (b (mode h j)))
          (fun m => create (coeff f) (lower j (coeff ψ)) m + coeff f j * coeff ψ m) n =
          create (coeff (b (mode h j))) (create (coeff f) (lower j (coeff ψ))) n +
            coeff f j * create (coeff (b (mode h j))) (coeff ψ) n := by
        rw [create, create, create, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h8, h4, add_comm, create, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have hs1 : ∀ i ∈ n.support, HasSum (fun j => coeff f j * coeff (b (mode h j)) i *
      (√(n i : ℝ) * coeff ψ (n - single i 1)))
        (coeff (b f) i * (√(n i : ℝ) * coeff ψ (n - single i 1))) := fun i _ =>
    (hasSum_coeff_oneBody hb f i).mul_right _
  have hs2 : ∀ i ∈ n.support, HasSum (fun j => coeff f i *
      (√(n i : ℝ) * oneBodyTerm b (coeff ψ) j (n - single i 1)))
        (coeff f i * (√(n i : ℝ) * coeff (dGamma b hb ψ) (n - single i 1))) := fun i _ => by
    rw [coeff_dGamma]
    exact ((summable_oneBodyTerm hb ψ _).hasSum.mul_left _).mul_left _
  have h9 := (hasSum_sum hs1).add (hasSum_sum hs2)
  rw [tsum_congr h1, h9.tsum_eq, coeff_creation_eq, coeff_creation_eq]

/-- `dΓ(b) Ω = 0`. -/
theorem dGamma_vacuum (hb : IsBoundedOneBody b) : dGamma b hb (occ h 0) = 0 := by
  ext n
  rw [coeff_dGamma_eq, coeff_zero]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rw [annihilation_occ_zero, map_zero, coeff_zero]

omit [IsBoundedBelow h] [IsPowerSummable h] in
variable (b) in
/-- The lists in which `b` is applied to one element. -/
def derivList : List (OneParticle h) → List (List (OneParticle h))
  | [] => []
  | f :: l => (b f :: l) :: (derivList l).map (f :: ·)

/-- **`dΓ(b)` acts on a product state as a derivation**:
`dΓ(b) a†(f₁) ⋯ a†(fₙ) Ω = ∑ᵢ a†(f₁) ⋯ a†(b fᵢ) ⋯ a†(fₙ) Ω`. -/
theorem dGamma_prodState [Countable ι] (hb : IsBoundedOneBody b) (l : List (OneParticle h)) :
    dGamma b hb (prodState h l) = ((derivList b l).map (prodState h)).sum := by
  induction l with
  | nil =>
    rw [prodState, dGamma_vacuum]
    rfl
  | cons f l ih =>
    have h1 := LinearMap.congr_fun (dGamma_mul_creation hb f) (prodState h l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    rw [prodState, eq_add_of_sub_eq h1, ih, derivList, List.map_cons, List.sum_cons, map_list_sum,
      List.map_map, List.map_map]
    rfl

/-- **`[a(f), dΓ(b)] = a(b' f)`**, if `b'` is the adjoint of `b` on `𝒮`. -/
theorem annihilation_mul_dGamma [Countable ι] (hb : IsBoundedOneBody b)
    {b' : Module.End ℂ (OneParticle h)} (hbb' : ∀ f g, ⟪diagonalInclusion h (b' f),
      diagonalInclusion h g⟫_ℂ = ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ)
    (f : OneParticle h) :
    annihilation f * dGamma b hb - dGamma b hb * annihilation f = annihilation (b' f) := by
  let := fockTopology h
  have hp : WithSeminorms (seminormFamily (core (incl h)) fun _ : Unit => fockOp h) :=
    withSeminorms _ _
  have := hp.isTopologicalAddGroup
  refine end_eq_of_prodState (((continuous_annihilation f).comp (continuous_dGamma hb)).sub
    ((continuous_dGamma hb).comp (continuous_annihilation f))) (continuous_annihilation _)
    fun l => ?_
  induction l with
  | nil =>
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, prodState, dGamma_vacuum,
      annihilation_occ_zero, map_zero, sub_zero]
  | cons g l ih =>
    have h1 := fun ψ => LinearMap.congr_fun (dGamma_mul_creation hb g) ψ
    have h2 := fun f g ψ => LinearMap.congr_fun (annihilation_mul_creation (h := h) f g) ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h1 h2 ih ⊢
    rw [sub_eq_iff_eq_add] at ih
    rw [prodState, eq_add_of_sub_eq (h1 _), map_add, eq_add_of_sub_eq (h2 _ _ _),
      eq_add_of_sub_eq (h2 _ _ _), ih, eq_add_of_sub_eq (h2 _ _ _), map_add, map_add, map_smul,
      eq_add_of_sub_eq (h1 _), eq_add_of_sub_eq (h2 (b' f) g _), hbb']
    abel

/-- **Lemma 13 of the note: `dΓ(b)` is symmetric on `V`**, if `b` is symmetric. More generally
`dΓ(b')` is the adjoint of `dΓ(b)`, if `b'` is the adjoint of `b`. -/
theorem inner_dGamma [Countable ι] (hb : IsBoundedOneBody b) {b' : Module.End ℂ (OneParticle h)}
    (hb' : IsBoundedOneBody b') (hbb' : ∀ f g, ⟪diagonalInclusion h (b' f),
      diagonalInclusion h g⟫_ℂ = ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ)
    (ψ φ : FockSpace h) :
    ⟪incl h (dGamma b' hb' ψ), incl h φ⟫_ℂ = ⟪incl h ψ, incl h (dGamma b hb φ)⟫_ℂ := by
  -- product states
  have h1 : ∀ l φ, ⟪incl h (dGamma b' hb' (prodState h l)), incl h φ⟫_ℂ =
      ⟪incl h (prodState h l), incl h (dGamma b hb φ)⟫_ℂ := fun l => by
    induction l with
    | nil =>
      intro φ
      -- `⟨Ω, dΓ(b) φ⟩ = 0`, since `dΓ(b) = ∑ⱼ a†(b eⱼ) aⱼ`
      rw [prodState, dGamma_vacuum, map_zero, inner_zero_left, diagonalInclusion_basisState,
        inner_diagonalBasis]
      change 0 = coeff (dGamma b hb φ) 0
      rw [coeff_dGamma]
      exact (tsum_congr fun j => by simp [oneBodyTerm, create]).trans tsum_zero |>.symm
    | cons f l ih =>
      intro φ
      have h2 := LinearMap.congr_fun (dGamma_mul_creation hb' f) (prodState h l)
      have h3 := LinearMap.congr_fun (annihilation_mul_dGamma hb hbb' f) φ
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2 h3
      rw [prodState, eq_add_of_sub_eq h2, map_add, inner_add_left, inner_creation, inner_creation,
        inner_creation, ih, eq_add_of_sub_eq h3, map_add, inner_add_right, add_comm]
  -- the limit
  have h4 := tendsto_sum_basisState (a := fockValue h) fockValue_nonneg ψ
  have h5 := tendsto_topology_iff.1 h4 1 (one_mem _)
  have h6 := tendsto_topology_iff.1
    ((@Continuous.tendsto _ _ (_) (_) _ (continuous_dGamma hb') ψ).comp h4) 1 (one_mem _)
  refine tendsto_nhds_unique (h6.inner tendsto_const_nhds)
    ((h5.inner tendsto_const_nhds).congr fun s => ?_)
  simp only [Function.comp_apply, map_sum, map_smul, sum_inner, one_apply_eq_self]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
  have hc : basisState (fockValue h) n = c • prodState h l := hc
  rw [hc]
  simp only [map_smul, inner_smul_left, h1]

end

/-! ### `dΓ(b)` on the white noise space -/

section WhiteNoise

variable {g : ι → ℝ} [IsBoundedBelowOne g] [IsPowerSummable g] {b : Module.End ℂ (OneParticle g)}

omit [IsPowerSummable g] in
lemma le_prodValue_add_single (n : ι →₀ ℕ) (j : ι) : g j ≤ prodValue g (n + single j 1) := by
  rw [prodValue_add_single]
  exact le_mul_of_one_le_right (pos g j).le (one_le_prodValue n)

/-- **The sum `dΓ(b)` of `b` over all particles**, on the white noise space `V_G`. -/
def dGammaG (b : Module.End ℂ (OneParticle g)) (hb : IsBoundedOneBody b) :
    Module.End ℂ (WhiteNoiseSpace g) :=
  restrictDiagonal isPowerBounded_fockValue (dGamma b hb) fun k => by
    obtain ⟨m, C, hC⟩ := exists_powerSum_oneBody_le isFieldBound_prodValue
      le_prodValue_add_single hb k
    refine ⟨m, C, fun ψ => ?_⟩
    rw [show coeff (dGamma b hb _) = _ from funext (coeff_dGamma hb _),
      show coeff (diagonalMap isPowerBounded_fockValue ψ) = coeff ψ from
        funext (coeff_diagonalMap _ ψ)]
    exact hC _

/-- `dΓ(b)` on `V_G` is the restriction of `dΓ(b)` on `V`. -/
@[simp] lemma toFock_dGammaG (hb : IsBoundedOneBody b) (ψ : WhiteNoiseSpace g) :
    toFock g (dGammaG b hb ψ) = dGamma b hb (toFock g ψ) :=
  diagonalMap_restrictDiagonal _ _ ψ

/-- **Proposition 18 (3): `dΓ(b)` is continuous on `V_G`.** -/
theorem continuous_dGammaG [Countable ι] (hb : IsBoundedOneBody b) :
    Continuous[whiteNoiseTopology g, whiteNoiseTopology g] (dGammaG b hb) :=
  continuous_restrictDiagonal _ _

/-- **Proposition 18 (3): `dΓ(b)` is symmetric on `V_G`**, if `b` is symmetric. -/
theorem inner_dGammaG [Countable ι] (hb : IsBoundedOneBody b) {b' : Module.End ℂ (OneParticle g)}
    (hb' : IsBoundedOneBody b') (hbb' : ∀ f f', ⟪diagonalInclusion g (b' f),
      diagonalInclusion g f'⟫_ℂ = ⟪diagonalInclusion g f, diagonalInclusion g (b f')⟫_ℂ)
    (ψ φ : WhiteNoiseSpace g) :
    ⟪inclG g (dGammaG b' hb' ψ), inclG g φ⟫_ℂ = ⟪inclG g ψ, inclG g (dGammaG b hb φ)⟫_ℂ := by
  simp only [← diagonalInclusion_diagonalMap isPowerBounded_fockValue, toFock_dGammaG]
  exact inner_dGamma hb hb' hbb' _ _

end WhiteNoise

/-! ### Symmetric operators on `𝒮` are continuous -/

/-- **A linear map of `𝒮` to `𝒮` with an adjoint on `𝒮` is continuous**, in particular every
symmetric one. The note uses the closed graph theorem. -/
theorem isBoundedOneBody_of_inner [Countable ι] {b b' : Module.End ℂ (OneParticle h)}
    (hbb' : ∀ f g, ⟪diagonalInclusion h (b' f), diagonalInclusion h g⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ) : IsBoundedOneBody b := fun k => by
  -- `B = b' (1 + h)²ᵏ b` is symmetric, and `‖(1 + h)ᵏ b f‖² = ⟨f, B f⟩`
  have hS := isStateSpace_diagonal (a := h)
  have h0 : ∀ i, 0 ≤ h i := fun i => (pos h i).le
  have hbb'' : ∀ f g, ⟪diagonalInclusion h (b f), diagonalInclusion h g⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h (b' g)⟫_ℂ := fun f g => by
    rw [← inner_conj_symm, ← hbb', inner_conj_symm]
  have hpow : ∀ (r : ℕ) (f g : OneParticle h),
      ⟪diagonalInclusion h (((1 + diagonalOp h) ^ r) f), diagonalInclusion h g⟫_ℂ =
        ⟪diagonalInclusion h f, diagonalInclusion h (((1 + diagonalOp h) ^ r) g)⟫_ℂ := fun r => by
    induction r with
    | zero => exact fun f g => rfl
    | succ r ih =>
      intro f g
      rw [pow_succ, mul_apply_eq_comp, ih, inner_one_add_diagonalOp, ← mul_apply_eq_comp,
        ← pow_succ', ← pow_succ]
  set P := (1 + diagonalOp h) ^ k
  have hB : IsObservable (diagonalInclusion h) (diagonalInclusion h ∘ₗ (b' * (P * (P * b)))) :=
    fun f g => by
      simp only [LinearMap.comp_apply, mul_apply_eq_comp]
      rw [← hbb'', ← hpow, ← hpow, hbb', hpow, hpow]
  obtain ⟨A, hA, hBA⟩ := hB.exists_norm_le hS
  obtain ⟨m, D, hD, hm⟩ := (isFullGenerator_diagonal h0).exists_norm_le_pow hS hA
  refine ⟨m, D, fun f => ?_⟩
  have h1 : ‖diagonalInclusion h (P (b f))‖ ^ 2 ≤
      D * ‖diagonalInclusion h (((1 + diagonalOp h) ^ m) f)‖ ^ 2 := by
    have h2 : ⟪diagonalInclusion h (P (b f)), diagonalInclusion h (P (b f))⟫_ℂ =
        ⟪diagonalInclusion h f, diagonalInclusion h ((b' * (P * (P * b))) f)⟫_ℂ := by
      simp only [mul_apply_eq_comp]
      rw [← hbb'', hpow]
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (diagonalInclusion h f)
      (diagonalInclusion h ((b' * (P * (P * b))) f))
    rw [← h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
    have h4 := (isFullGenerator_diagonal h0).norm_le_norm_pow (Nat.zero_le m) f
    rw [pow_zero, one_apply_eq_self] at h4
    calc _ ≤ _ := h3
      _ ≤ ‖diagonalInclusion h (((1 + diagonalOp h) ^ m) f)‖ *
          (D * ‖diagonalInclusion h (((1 + diagonalOp h) ^ m) f)‖) :=
        mul_le_mul h4 ((hBA f).trans (hm f)) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  rw [← enorm_sq_one_add_pow h0, ← enorm_sq_one_add_pow h0, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_mul hD.le]
  exact ENNReal.ofReal_le_ofReal h1

end QuantumEnsembles.FreeField
