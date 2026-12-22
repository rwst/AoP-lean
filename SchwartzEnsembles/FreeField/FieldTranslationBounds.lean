/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldActions
public import SchwartzEnsembles.FreeField.FieldTranslation

/-!
# The free scalar field: field translations on `V` and on the white noise space

Theorem 10 of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`) in the mode model: the field translations `W(f)` map `V` to `V`
and `V_G` to `V_G` if and only if `f ∈ 𝒮`, they act continuously on the ensembles, and
`W(f)† D W(f) = D + a†(h f) + a(h f) + ⟨f, h f⟩`.

**The bounds.** With `aⱼ W(f) = W(f) (aⱼ + fⱼ)` they follow by induction on the power of `D`, or on
the number of particles, as for `Γ(u)`:

* `‖Dᵏ W(f) ψ‖ ≤ C ‖(1 + D)ᵏ ψ‖` with the same power `k` on both sides (Eq. (21));
* `‖Gᵏ W(f) ψ‖ ≤ e^{‖hᵏ f‖²} ‖Gᵏ⁺¹ ψ‖` for `h ≥ 3` (Eq. (19)).

For the second one, let `S_N(ψ)` be the mean of `G²ᵏ` in the part of `ψ` with `N` particles. The
relation above gives `S_N(W(f) ψ) ≤ ∑_M b(N, M) S_M(ψ)`, where `∑_N b(N, M) xᴺ` is
`e^{2 x ‖hᵏ f‖²} (1 + 2x)ᴹ`. At `x = 1` this is `e^{2 ‖hᵏ f‖²} 3ᴹ`.

## Main definitions

* `weylV f`, `weylG f`: `W(f)` as a map of `V` and of `V_G`, for `f ∈ 𝒮`;
* `shiftedFockOp f`: the observable `D_f = D + a†(h f) + a(h f) + ⟨f, h f⟩`.

## Main results

* `exists_fock_weyl_iff`, `exists_whiteNoise_weyl_iff`: **Theorem 10 (1), (4)**;
* `fockOp_weylV`: **Theorem 10 (2)**, Eq. (17) of the note;
* `exists_norm_fockOp_pow_weyl_le`, `norm_prodOp_pow_weyl_le`: the bounds;
* `isControlledAction_weyl`, `isControlledAction_weylG`, `continuous_weylV`, `continuous_weylG`,
  `continuous_weyl_act`, `continuous_weylG_act`: **Theorem 10 (3)**: `(f, ψ) ↦ W(f) ψ` and
  `(f, ρ) ↦ W(f) ρ W(f)†` are continuous;
* `sqrt_moment_weyl_le`: `√E[D | W(f) ρ W(f)†] ≤ √E[D | ρ] + √⟨f, h f⟩`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} [Countable ι] {ħ : ℝ}

/-! ### The space `V` -/

section Fock

variable {h : ι → ℝ} [IsBoundedBelow h]

/-- `W(f)` as a map of `V` to itself, for `f ∈ 𝒮`. -/
def weylV (f : OneParticle h) : Module.End ℂ (FockSpace h) :=
  restrictMap (weylIso (diagonalInclusion h f)) (exists_fock_weylIso f)

lemma incl_weylV (f : OneParticle h) (ψ : FockSpace h) :
    incl h (weylV f ψ) = weylIso (diagonalInclusion h f) (incl h ψ) :=
  diagonalInclusion_restrictMap _ _ ψ

omit [Countable ι] in
/-- The inclusion of `V` in `NumberSpace ι` commutes with the annihilation operators. -/
lemma toNumber_annihilation (g : OneParticle h) (ψ : FockSpace h) :
    toNumber h (annihilation g ψ) =
      annihilation (toOne (diagonalInclusion h g)) (toNumber h ψ) := by
  ext n
  rw [coeff_diagonalMap, coeff_annihilation_eq, coeff_annihilation_eq]
  refine tsum_congr fun j => ?_
  rw [coeff_diagonalMap, coeff_toOne]
  rfl

omit [Countable ι] in
/-- The inclusion of `V` in `NumberSpace ι` commutes with the creation operators. -/
lemma toNumber_creation (g : OneParticle h) (ψ : FockSpace h) :
    toNumber h (creation g ψ) = creation (toOne (diagonalInclusion h g)) (toNumber h ψ) := by
  ext n
  rw [coeff_diagonalMap, coeff_creation_eq, coeff_creation_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_diagonalMap, coeff_toOne]
  rfl

lemma toNumber_weylV (f : OneParticle h) (ψ : FockSpace h) :
    toNumber h (weylV f ψ) = weylN (diagonalInclusion h f) (toNumber h ψ) :=
  injective_diagonalInclusion _ (by
    rw [diagonalInclusion_diagonalMap, inclN_weylN, diagonalInclusion_diagonalMap]
    exact incl_weylV f ψ)

/-- **Theorem 10 (2) of the note, the first part**: `a(g) W(f) = W(f) (a(g) + ⟨g, f⟩)` on `V`. For
the mode `g = eⱼ` it is `W(f)† aⱼ W(f) = aⱼ + fⱼ`. -/
theorem annihilation_weylV (f g : OneParticle h) (ψ : FockSpace h) :
    annihilation g (weylV f ψ) = weylV f (annihilation g ψ +
      ⟪diagonalInclusion h g, diagonalInclusion h f⟫_ℂ • ψ) := by
  refine diagonalMap_injective (isPowerBounded_one h) ?_
  change toNumber h _ = toNumber h _
  rw [toNumber_annihilation, toNumber_weylV, weylN_annihilation, toNumber_weylV, map_add, map_smul,
    toNumber_annihilation, map_add, map_smul, diagonalInclusion_toOne]

/-- `a†(g) W(f) = W(f) (a†(g) + ⟨f, g⟩)` on `V`. -/
theorem creation_weylV (f g : OneParticle h) (ψ : FockSpace h) :
    creation g (weylV f ψ) = weylV f (creation g ψ +
      ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ • ψ) := by
  refine diagonalMap_injective (isPowerBounded_one h) ?_
  change toNumber h _ = toNumber h _
  rw [toNumber_creation, toNumber_weylV, toNumber_weylV, map_add, map_smul, toNumber_creation,
    map_add, map_smul, weylN_creation, diagonalInclusion_toOne]
  module

/-- **The observable `D_f = D + a†(h f) + a(h f) + ⟨f, h f⟩`.** -/
def shiftedFockOp (f : OneParticle h) : Module.End ℂ (FockSpace h) :=
  fockOp h + creation (diagonalOp h f) + annihilation (diagonalOp h f) +
    ⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h f)⟫_ℂ • 1

omit [Countable ι] in
lemma shiftedFockOp_apply (f : OneParticle h) (ψ : FockSpace h) :
    shiftedFockOp f ψ = fockOp h ψ + creation (diagonalOp h f) ψ + annihilation (diagonalOp h f) ψ +
      ⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h f)⟫_ℂ • ψ := rfl

lemma coeff_weylV_vacuum (f : OneParticle h) :
    coeff (weylV f (occ h 0)) = coherentAmp (coeff f) := by
  have h1 : inclN ι (occ _ 0) = incl h (occ h 0) := by
    rw [diagonalInclusion_basisState, diagonalInclusion_basisState]
  have h2 := weylIso_vacuum (diagonalInclusion h f)
  rw [h1, ← incl_weylV] at h2
  refine funext fun n => (congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) h2).trans ?_
  exact congrFun (coeff_coherentN _) n

omit [Countable ι] in
/-- `D ψ_f = a†(h f) ψ_f` for the coherent state. -/
lemma fockOp_eq_creation_of_coherent {f : OneParticle h} {χ : FockSpace h}
    (hχ : coeff χ = coherentAmp (coeff f)) : fockOp h χ = creation (diagonalOp h f) χ := by
  ext n
  rw [coeff_diagonalOp, coeff_creation_eq, fockValue, weight_eq_sum_support, Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := sub_single_add (mem_support_iff.1 hj)
  have h2 := sqrt_mul_coherentAmp (coeff f) (n - single j 1) j
  have h3 : ((n - single j 1 : ι →₀ ℕ) j : ℝ) + 1 = n j := by
    have h4 := DFunLike.congr_fun h1 j
    rw [Finsupp.add_apply, single_eq_same] at h4
    exact_mod_cast h4
  rw [h1, h3] at h2
  have h4 : ((√(n j : ℝ) : ℝ) : ℂ) * ((√(n j : ℝ) : ℝ) : ℂ) = ((n j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [coeff_diagonalOp, hχ, Complex.ofReal_mul, ← h4]
  linear_combination ((√(n j : ℝ) : ℝ) : ℂ) * (h j : ℂ) * h2

/-- **Theorem 10 (2) of the note, Eq. (17)**: `W(f)† D W(f) = D + a†(h f) + a(h f) + ⟨f, h f⟩` on
`V`. -/
theorem fockOp_weylV (f : OneParticle h) (ψ : FockSpace h) :
    fockOp h (weylV f ψ) = weylV f (shiftedFockOp f ψ) := by
  -- product states
  have h1 : ∀ l, fockOp h (weylV f (prodState h l)) = weylV f (shiftedFockOp f (prodState h l)) :=
    fun l => by
      induction l with
      | nil =>
        have h2 : fockOp h (occ h 0) = 0 := by
          classical
          ext n
          rw [coeff_diagonalOp, coeff_basisState, coeff_zero]
          split_ifs with hn
          · rw [hn, fockValue, map_zero, Complex.ofReal_zero, zero_mul]
          · rw [mul_zero]
        rw [prodState, fockOp_eq_creation_of_coherent (coeff_weylV_vacuum f), creation_weylV,
          shiftedFockOp_apply, h2, annihilation_occ_zero, zero_add, add_zero]
      | cons g l ih =>
        set ψ := prodState h l
        set s := ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ
        have h2 : weylV f (creation g ψ) = creation g (weylV f ψ) - s • weylV f ψ := by
          rw [creation_weylV, map_add, map_smul, add_sub_cancel_right]
        have h3 := LinearMap.congr_fun (fockOp_mul_creation g) (weylV f ψ)
        have h4 := LinearMap.congr_fun (fockOp_mul_creation g) ψ
        have h5 := LinearMap.congr_fun (annihilation_mul_creation (diagonalOp h f) g) ψ
        have h6 := LinearMap.congr_fun (creation_mul_creation (diagonalOp h f) g) ψ
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          one_apply_eq_self] at h3 h4 h5 h6
        have h7 : ⟪diagonalInclusion h (diagonalOp h f), diagonalInclusion h g⟫_ℂ =
            ⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h g)⟫_ℂ := inner_diagonalOp f g
        have h8 : shiftedFockOp f (creation g ψ) = creation g (shiftedFockOp f ψ) +
            creation (diagonalOp h g) ψ +
              ⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h g)⟫_ℂ • ψ := by
          rw [shiftedFockOp_apply, shiftedFockOp_apply, eq_add_of_sub_eq h4, eq_add_of_sub_eq h5,
            h6, h7, map_add, map_add, map_add, map_smul]
          abel
        rw [prodState, h2, map_sub, map_smul, eq_add_of_sub_eq h3, ih, h8, creation_weylV,
          creation_weylV]
        simp only [map_add, map_smul]
        abel
  -- both sides are continuous in the norm of `NumberSpace`, amplitude by amplitude
  ext n
  let := fockTopology h
  have hi : Continuous (incl h) := continuous_iff_continuousAt.2 fun ψ =>
    tendsto_topology_iff.1 (@tendsto_id _ (𝓝 ψ)) 1 (one_mem _)
  have hW : Continuous fun ψ => coeff (weylV f ψ) n := by
    have h2 : (fun ψ => coeff (weylV f ψ) n) =
        fun ψ => weylIso (diagonalInclusion h f) (incl h ψ) n :=
      funext fun ψ => congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) (incl_weylV f ψ)
    rw [h2]
    exact (continuous_coord n).comp ((weylIso _).continuous.comp hi)
  have hD : Continuous (fockOp h) := by
    simpa [fieldObs] using continuous_fieldObs (h := h) (ħ := 1) .sum
  have hS : Continuous (shiftedFockOp f) := by
    have := isStateSpace_fock (h := h) (ħ := 1)
    have h2 : ∀ {A B : Module.End ℂ (FockSpace h)}, Continuous A → Continuous B →
        Continuous (A + B) := fun {A B} hA hB => by
      refine continuous_iff_continuousAt.2 fun ψ => tendsto_topology_iff.2 fun P hP => ?_
      have h3 := tendsto_topology_iff.1 (hA.tendsto ψ) P hP
      have h4 := tendsto_topology_iff.1 (hB.tendsto ψ) P hP
      simpa only [LinearMap.add_apply, map_add] using h3.add h4
    have h3 : ∀ {c : ℂ}, Continuous (c • (1 : Module.End ℂ (FockSpace h))) := fun {c} => by
      refine continuous_iff_continuousAt.2 fun ψ => tendsto_topology_iff.2 fun P hP => ?_
      have h4 := tendsto_topology_iff.1 (@tendsto_id _ (𝓝 ψ)) P hP
      simpa only [LinearMap.smul_apply, map_smul, one_apply_eq_self, id] using h4.const_smul c
    exact h2 (h2 (h2 hD (continuous_creation _)) (continuous_annihilation _)) h3
  let coordV : FockSpace h →ₗ[ℂ] ℂ := coordL n ∘ₗ incl h
  have h2 : coordV ∘ₗ fockOp h ∘ₗ weylV f = coordV ∘ₗ weylV f ∘ₗ shiftedFockOp f := by
    refine fock_ext ?_ (hW.comp hS) fun l => congrArg coordV (h1 l)
    have h3 : ⇑(coordV ∘ₗ fockOp h ∘ₗ weylV f) =
        fun ψ => (fockValue h n : ℂ) * coeff (weylV f ψ) n := funext fun ψ => coeff_diagonalOp _ n
    rw [h3]
    exact hW.const_mul _
  exact LinearMap.congr_fun h2 ψ

omit [Countable ι] [IsBoundedBelow h] in
lemma one_add_pow_two_mul_ge {x : ℝ} (hx : 0 ≤ x) {i k : ℕ} (hi : i ≤ 2 * k) :
    x ^ i ≤ 1 + x ^ (2 * k) := by
  rcases le_total x 1 with h1 | h1
  · exact (pow_le_one₀ hx h1).trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · exact (pow_le_pow_right₀ h1 hi).trans (le_add_of_nonneg_left zero_le_one)

/-- **The bound on `V`**: `‖Dᵏ W(f) ψ‖ ≤ C ‖(1 + D)ᵏ ψ‖`, with the same power of `D` on both sides.
The constant depends only on `k` and on a bound for `‖f‖` and `‖hᵏ f‖`. -/
theorem exists_norm_fockOp_pow_weyl_le (h : ι → ℝ) [IsBoundedBelow h] (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OneParticle h, ‖diagonalInclusion h f‖ ≤ M →
      ‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ≤ M → ∀ ψ φ : FockSpace h,
        incl h φ = weylIso (diagonalInclusion h f) (incl h ψ) →
          ‖incl h ((fockOp h ^ k) φ)‖ ≤ C * ‖incl h (((1 + fockOp h) ^ k) ψ)‖ := by
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  obtain ⟨A, hA, hle⟩ := exists_sumPow_weylIso_le hh
    (M := ENNReal.ofReal (M ^ 2) + ENNReal.ofReal (M ^ 2)) (by finiteness) (2 * k)
  refine ⟨√(A.toReal * (2 * k + 1 : ℕ)), Real.sqrt_nonneg _, fun f hf hf' ψ φ hφ => ?_⟩
  have hF : ∀ i ≤ 2 * k, ∑' j, ENNReal.ofReal (h j ^ i) * ‖diagonalInclusion h f j‖ₑ ^ 2 ≤
      ENNReal.ofReal (M ^ 2) + ENNReal.ofReal (M ^ 2) := fun i hi => by
    calc _ ≤ ∑' j, (‖coeff f j‖ₑ ^ 2 + ENNReal.ofReal (h j ^ (2 * k)) * ‖coeff f j‖ₑ ^ 2) := by
          refine tsum_le_tsum fun j => ?_
          rw [← one_add_mul, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (pow_nonneg (hh j) _)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_add_pow_two_mul_ge (hh j) hi)) _
      _ = ‖diagonalInclusion h f‖ₑ ^ 2 +
            ‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ₑ ^ 2 := by
          rw [_root_.tsum_add, enorm_sq_diagonalOp_pow hh, enorm_sq_eq_tsum]
          rfl
      _ ≤ _ := by
          rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal]
          gcongr
  have h1 := hle (diagonalInclusion h f) hF (toNumber h ψ)
  rw [show inclN ι (toNumber h ψ) = incl h ψ from diagonalInclusion_diagonalMap _ ψ,
    show coeff (toNumber h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ), ← hφ] at h1
  have h2 : ∀ i ∈ Finset.range (2 * k + 1), sumPow h i (coeff ψ) ≤
      ‖incl h (((1 + fockOp h) ^ k) ψ)‖ₑ ^ 2 := fun i hi => by
    rw [enorm_sq_one_add_pow fockValue_nonneg]
    refine tsum_le_tsum fun n => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 := fockValue_nonneg (h := h) n
    exact (pow_le_pow_left₀ h3 (by linarith) i).trans (pow_le_pow_right₀ (by linarith)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have h3 : ‖incl h ((fockOp h ^ k) φ)‖ₑ ^ 2 ≤
      A * ((2 * k + 1 : ℕ) * ‖incl h (((1 + fockOp h) ^ k) ψ)‖ₑ ^ 2) := by
    rw [enorm_sq_diagonalOp_pow fockValue_nonneg]
    refine h1.trans (mul_le_mul_right ((Finset.sum_le_sum h2).trans (le_of_eq ?_)) _)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at h3
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

omit [IsBoundedBelow h] [Countable ι] in
/-- The norms `‖hᵏ f‖` are continuous on `𝒮`. -/
lemma continuous_diagonalInclusion_pow (k : ℕ) :
    Continuous fun f : OneParticle h => diagonalInclusion h ((diagonalOp h ^ k) f) := by
  have h1 : (fun f : OneParticle h => diagonalInclusion h ((diagonalOp h ^ k) f)) =
      fun f => f.1 k := funext fun f => powerInclusion_pow k f
  rw [h1]
  exact (continuous_apply k).comp continuous_subtypeVal

omit [IsBoundedBelow h] [Countable ι] in
lemma continuous_diagonalInclusion : Continuous (diagonalInclusion h) := by
  simpa using continuous_diagonalInclusion_pow (h := h) 0

/-- **Theorem 10 (3) of the note, for `V`**: the field translations `W(f)`, `f ∈ 𝒮`, map `V` to `V`
with bounds that are locally uniform in `f`. The topology of `𝒮 = OneParticle h` is that of the
norms `‖hᵏ f‖` (`topology_powerSpace`). -/
theorem isControlledAction_weyl : IsControlledAction (incl h) (fieldObs h ħ)
    fun f : OneParticle h => weyl (diagonalInclusion h f) := by
  refine isControlledAction_of_pow fockValue_nonneg isStateSpace_fock isFullGenerator_fock
    (fun x => (continuous_weylIso x).comp continuous_diagonalInclusion)
    exists_fock_weylIso fun k f₀ => ?_
  set M := max ‖diagonalInclusion h f₀‖ ‖diagonalInclusion h ((diagonalOp h ^ k) f₀)‖ + 1
  obtain ⟨C, hC, hle⟩ := exists_norm_fockOp_pow_weyl_le h k M
  refine ⟨k, C, hC, ?_⟩
  have h1 := (continuous_diagonalInclusion (h := h)).norm.continuousAt.eventually_lt
    (continuousAt_const (y := M)) (x₀ := f₀) (by
      have := le_max_left ‖diagonalInclusion h f₀‖ ‖diagonalInclusion h ((diagonalOp h ^ k) f₀)‖
      simp only [M]; linarith)
  have h2 := (continuous_diagonalInclusion_pow (h := h) k).norm.continuousAt.eventually_lt
    (continuousAt_const (y := M)) (x₀ := f₀) (by
      have := le_max_right ‖diagonalInclusion h f₀‖ ‖diagonalInclusion h ((diagonalOp h ^ k) f₀)‖
      simp only [M]; linarith)
  filter_upwards [h1, h2] with f hf hf' ψ φ hφ
  exact hle f hf.le hf'.le ψ φ hφ

/-- **Theorem 10 (3)**: `(f, ψ) ↦ W(f) ψ` is a continuous map from `𝒮 × V` to `V`. -/
theorem continuous_weylV : Continuous[@instTopologicalSpaceProd _ _ _ (fockTopology h),
    fockTopology h] fun q : OneParticle h × FockSpace h => weylV q.1 q.2 := by
  rw [← topology_field_eq (h := h) (ħ := 1)]
  let := topology (core (incl h)) (fieldObs h 1)
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_topology_iff.2 fun D hD => ?_
  exact isControlledAction_weyl.tendsto_apply_prod isStateSpace_fock (g := Prod.fst) (v := Prod.snd)
    continuousAt_fst (tendsto_topology_iff.1 (continuous_snd.tendsto q₀))
    (fun q => incl_weylV q.1 q.2) (incl_weylV q₀.1 q₀.2) hD

/-- **Theorem 10 (3)**: `(f, ρ) ↦ W(f) ρ W(f)†` is a continuous map from `𝒮 × 𝒟(V)` to `𝒟(V)`. It
respects mixing (`IsControlledAction.act_mix`) and leaves the entropy unchanged
(`IsControlledAction.entropy_act`). -/
theorem continuous_weyl_act :
    Continuous fun q : OneParticle h × Ensembles (incl h) (fieldObs h ħ) =>
      isControlledAction_weyl.act isStateSpace_fock q.1 q.2 :=
  isControlledAction_weyl.continuous_act isStateSpace_fock

/-- **Theorem 10 (1), (4)**: `W(f)` maps `V` to `V` if and only if `f ∈ 𝒮`. -/
theorem exists_fock_weyl_iff (f : ℓ²(ι, ℂ)) :
    (∀ ψ : FockSpace h, ∃ φ : FockSpace h, incl h φ = weyl f (incl h ψ)) ↔
      ∃ g : OneParticle h, diagonalInclusion h g = f := by
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := hf (occ h 0)
    have h1 : incl h (occ h 0) = inclN ι (occ _ 0) := by
      rw [diagonalInclusion_basisState, diagonalInclusion_basisState]
    rw [h1, weyl_apply, weylIso_vacuum] at hφ
    obtain ⟨g, hg⟩ := exists_oneParticle_of_coherent (h := h) (f := f) ⟨φ, funext fun n =>
      (congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) hφ).trans (congrFun (coeff_coherentN f) n)⟩
    exact ⟨g, lp.ext hg⟩
  · rintro ⟨g, rfl⟩ ψ
    exact exists_fock_weylIso g ψ

/-! ### The average of `D` -/

/-- `⟨W(f) ψ, D W(f) ψ⟩ ≤ (1 + ε) ⟨ψ, D ψ⟩ + (1 + 1/ε) ⟨f, h f⟩ ‖ψ‖²`. -/
lemma sumPow_one_weylIso_le {ε : ℝ} (hε : 0 < ε) (f : ℓ²(ι, ℂ)) (ψ : NumberSpace ι) :
    sumPow h 1 (weylIso f (inclN ι ψ)) ≤ ENNReal.ofReal (1 + ε) * sumPow h 1 (coeff ψ) +
      ENNReal.ofReal (1 + ε⁻¹) * ((∑' j, ENNReal.ofReal (h j) * ‖f j‖ₑ ^ 2) *
        ‖inclN ι ψ‖ₑ ^ 2) := by
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have h1 : ∀ φ : (ι →₀ ℕ) → ℂ, sumPow h 1 φ =
      ∑' j, ENNReal.ofReal (h j) * ∑' n, ‖lower j φ n‖ₑ ^ 2 := fun φ => by
    rw [sumPow_succ hh]
    simp [sumPow_zero]
  have h2 : ∀ x y : ℂ, ‖x + y‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 + ε) * ‖x‖ₑ ^ 2 + ENNReal.ofReal (1 + ε⁻¹) * ‖y‖ₑ ^ 2 := fun x y => by
    have h3 : ‖x + y‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2 + (1 + ε⁻¹) * ‖y‖ ^ 2 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
      have h5 : ε * (‖x‖ - ε⁻¹ * ‖y‖) ^ 2 = ε * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ + ε⁻¹ * ‖y‖ ^ 2 := by
        field_simp
        ring
      nlinarith [mul_nonneg hε.le (sq_nonneg (‖x‖ - ε⁻¹ * ‖y‖))]
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h3
  have h3 : ∀ j, ∑' n, ‖lower j (weylIso f (inclN ι ψ)) n‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 + ε) * ∑' n, ‖lower j (coeff ψ) n‖ₑ ^ 2 +
        ENNReal.ofReal (1 + ε⁻¹) * (‖f j‖ₑ ^ 2 * ‖inclN ι ψ‖ₑ ^ 2) := fun j => by
    rw [lower_weylIso, ← enorm_sq_eq_tsum, enorm_sq_eq_ofReal, (weylIso f).norm_map,
      ← enorm_sq_eq_ofReal, enorm_sq_eq_tsum, enorm_sq_eq_tsum (inclN ι ψ),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← _root_.tsum_add]
    refine tsum_le_tsum fun n => ?_
    have h4 : inclN ι (annihilation (mode _ j) ψ + f j • ψ) n =
        lower j (coeff ψ) n + f j * coeff ψ n := by
      change coeff _ n = _
      rw [coeff_add, coeff_smul, coeff_annihilation_mode]
      rfl
    rw [h4]
    refine (h2 _ _).trans (le_of_eq ?_)
    rw [eNorm_mul, mul_pow]
    rfl
  rw [h1, h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    ← _root_.tsum_add]
  refine tsum_le_tsum fun j => (mul_le_mul_right (h3 j) _).trans (le_of_eq ?_)
  ring

/-- **Theorem 10 (3) of the note, the average of `D`**:
`√E[D | W(f) ρ W(f)†] ≤ √E[D | ρ] + √⟨f, h f⟩` for every ensemble `ρ` over `V`. -/
theorem sqrt_moment_weyl_le (f : OneParticle h) (ρ : Ensembles (incl h) (fieldObs h ħ)) :
    √(moment (fockValue h) 1 (isControlledAction_weyl.act isStateSpace_fock f ρ).1) ≤
      √(moment (fockValue h) 1 ρ.1) +
        √(⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h f)⟫_ℂ).re := by
  obtain ⟨κ, _, p, v, hv, hp, -, hdec⟩ := isStateSpace_fock.exists_decomposition ρ.2
  set b := diagonalBasis (ι →₀ ℕ)
  set W := weyl (diagonalInclusion h f)
  obtain ⟨hE, hE'⟩ := energy_one_eq_moment ρ.2
  obtain ⟨hE₁, hE₁'⟩ :=
    energy_one_eq_moment (isControlledAction_weyl.act isStateSpace_fock f ρ).2
  set E := moment (fockValue h) 1 ρ.1
  set E₁ := moment (fockValue h) 1 (isControlledAction_weyl.act isStateSpace_fock f ρ).1
  set F := (⟪diagonalInclusion h f, diagonalInclusion h (diagonalOp h f)⟫_ℂ).re
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have hF0 := hasSum_inner_diagonalOp f
  have hF : ∑' j, ENNReal.ofReal (h j) * ‖diagonalInclusion h f j‖ₑ ^ 2 = ENNReal.ofReal F := by
    change _ = ENNReal.ofReal (⟪_, _⟫_ℂ).re
    rw [← hF0.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hh j) (sq_nonneg _))
      hF0.summable]
    exact tsum_congr fun j => by
      rw [ENNReal.ofReal_mul (hh j), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rfl
  have hF1 : 0 ≤ F := hF0.nonneg fun j => mul_nonneg (hh j) (sq_nonneg _)
  -- the decomposition of the transformed ensemble
  have hdec' : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (W (incl h (v i))) x)
      (W.conjStarAlgEquiv ρ.1 x) := fun x => by
    refine ((hdec (W.symm x)).mapL
      W.toContinuousLinearEquiv.toContinuousLinearMap).congr_fun fun i => ?_
    rw [map_smul, ← conjStarAlgEquiv_proj_apply]
    rfl
  have h1 := energy_eq_tsum (b := b) (ω := fockValue h) (fun i => (hp i).le) hdec
  have h2 := energy_eq_tsum (b := b) (ω := fockValue h) (fun i => (hp i).le) hdec'
  -- the probabilities add up to one
  have h3 : ∑' i, ENNReal.ofReal (p i) = 1 := by
    have h4 := energy_eq_tsum (b := b) (ω := fun _ => 1) (fun i => (hp i).le) hdec
    simp only [energy, ENNReal.ofReal_one, one_mul, b.tsum_eNorm_inner_sq] at h4
    rw [← ContinuousLinearMap.posTrace_eq_tsum ρ.2.1.nonneg b, ρ.2.1.posTrace_eq_one] at h4
    refine Eq.trans (tsum_congr fun i => ?_) h4.symm
    rw [enorm_sq_eq_ofReal, hv.1 i, one_pow, ENNReal.ofReal_one, mul_one]
  have key : ∀ ε : ℝ, 0 < ε → E₁ ≤ (1 + ε) * E + (1 + ε⁻¹) * F := fun ε hε => by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [← hE₁']
    refine h2.trans_le ?_
    have h4 : ∀ i, ∑' n, ENNReal.ofReal (fockValue h n) * ‖⟪b n, W (incl h (v i))⟫_ℂ‖ₑ ^ 2 ≤
        ENNReal.ofReal (1 + ε) * ∑' n, ENNReal.ofReal (fockValue h n) *
          ‖⟪b n, incl h (v i)⟫_ℂ‖ₑ ^ 2 + ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal F := fun i => by
      have h5 := sumPow_one_weylIso_le (h := h) hε (diagonalInclusion h f) (toNumber h (v i))
      rw [show inclN ι (toNumber h (v i)) = incl h (v i) from diagonalInclusion_diagonalMap _ _,
        show coeff (toNumber h (v i)) = coeff (v i) from funext (coeff_diagonalMap _ _), hF,
        enorm_sq_eq_ofReal, hv.1 i, one_pow, ENNReal.ofReal_one, mul_one] at h5
      simp only [sumPow, pow_one] at h5
      simp only [b, inner_diagonalBasis]
      exact h5
    calc _ ≤ ∑' i, ENNReal.ofReal (p i) * _ := tsum_le_tsum fun i => mul_le_mul_right (h4 i) _
      _ = ENNReal.ofReal (1 + ε) * energy b (fockValue h) ρ.1 +
            ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal F := by
          rw [h1, ← ENNReal.tsum_mul_left]
          simp only [mul_add]
          rw [_root_.tsum_add, ENNReal.tsum_mul_right, h3, one_mul]
          congr 1
          exact tsum_congr fun i => by ring
      _ = _ := by
          rw [hE', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- the best `ε` is `√F / √E`; here `√E + δ` and `√F + δ` with `δ → 0`
  have h4 : ∀ δ : ℝ, 0 < δ → √E₁ ≤ (√E + δ) + (√F + δ) := fun δ hδ => by
    have hx : 0 < √E + δ := by positivity
    have hy : 0 < √F + δ := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, (key ((√F + δ) / (√E + δ)) (by positivity)).trans ?_⟩
    have h5 : E ≤ (√E + δ) ^ 2 := by nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E]
    have h6 : F ≤ (√F + δ) ^ 2 := by nlinarith [Real.sq_sqrt hF1, Real.sqrt_nonneg F]
    calc _ ≤ (1 + (√F + δ) / (√E + δ)) * (√E + δ) ^ 2 +
          (1 + ((√F + δ) / (√E + δ))⁻¹) * (√F + δ) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  refine le_of_forall_pos_le_add fun δ hδ => (h4 (δ / 2) (by positivity)).trans (le_of_eq ?_)
  ring

end Fock

/-! ### The white noise space -/

section WhiteNoise

/-- The coefficient of `xᴺ` in `e^{2 x F} (1 + 2x)ᴹ`. -/
def shiftCoeff (F : ℝ≥0∞) (N M : ℕ) : ℝ≥0∞ := ∑ p ∈ Finset.antidiagonal N,
  ((M.choose p.1 : ℝ≥0∞) * 2 ^ p.1) * ((2 * F) ^ p.2 / (p.2.factorial : ℝ≥0∞))

lemma shiftCoeff_zero (F : ℝ≥0∞) (M : ℕ) : shiftCoeff F 0 M = 1 := by simp [shiftCoeff]

/-- `(N + 1) b(N + 1, M) = 2 M b(N, M - 1) + 2 F b(N, M)`. -/
lemma shiftCoeff_succ (F : ℝ≥0∞) (N M : ℕ) : ((N : ℝ≥0∞) + 1) * shiftCoeff F (N + 1) M =
    2 * (M * shiftCoeff F N (M - 1)) + 2 * (F * shiftCoeff F N M) := by
  let A : ℕ → ℕ → ℝ≥0∞ := fun M i => (M.choose i : ℝ≥0∞) * 2 ^ i
  let B : ℕ → ℝ≥0∞ := fun l => (2 * F) ^ l / (l.factorial : ℝ≥0∞)
  have hA : ∀ i : ℕ, ((i : ℝ≥0∞) + 1) * A M (i + 1) = 2 * (M * A (M - 1) i) := fun i => by
    have h1 : (i + 1) * M.choose (i + 1) = M * (M - 1).choose i := by
      rcases M with _ | M
      · simp
      · rw [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]
    have h2 : ((i : ℝ≥0∞) + 1) * (M.choose (i + 1) : ℝ≥0∞) = M * ((M - 1).choose i : ℝ≥0∞) := by
      exact_mod_cast h1
    simp only [A]
    rw [← mul_assoc, h2, pow_succ]
    ring
  have hB : ∀ l : ℕ, ((l : ℝ≥0∞) + 1) * B (l + 1) = 2 * (F * B l) := fun l => by
    have h1 : ((l : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have h2 : ((l : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
    simp only [B]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl h1) (.inl h2), ENNReal.div_eq_inv_mul, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel h1 h2, one_mul, pow_succ]
    ring
  have h1 : ((N : ℝ≥0∞) + 1) * shiftCoeff F (N + 1) M =
      ∑ p ∈ Finset.antidiagonal (N + 1), (p.1 : ℝ≥0∞) * A M p.1 * B p.2 +
        ∑ p ∈ Finset.antidiagonal (N + 1), A M p.1 * ((p.2 : ℝ≥0∞) * B p.2) := by
    rw [shiftCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 : (N : ℝ≥0∞) + 1 = p.1 + p.2 := by
      exact_mod_cast (Finset.mem_antidiagonal.1 hp).symm
    rw [h2]
    simp only [A, B]
    ring
  rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one, hA, hB]
  rw [shiftCoeff, shiftCoeff, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by simp only [A, B]; ring

/-- `∑_N b(N, M) = 3ᴹ e^{2F}`. -/
lemma tsum_shiftCoeff {F : ℝ} (hF : 0 ≤ F) (M : ℕ) :
    ∑' N, shiftCoeff (ENNReal.ofReal F) N M = 3 ^ M * ENNReal.ofReal (Real.exp (2 * F)) := by
  let A : ℕ → ℝ≥0∞ := fun i => (M.choose i : ℝ≥0∞) * 2 ^ i
  let B : ℕ → ℝ≥0∞ := fun l => (2 * ENNReal.ofReal F) ^ l / (l.factorial : ℝ≥0∞)
  have h1 : ∑' N, shiftCoeff (ENNReal.ofReal F) N M = ∑' p : ℕ × ℕ, A p.1 * B p.2 := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, _root_.tsum_sigma']
    refine tsum_congr fun N => ?_
    rw [tsum_fintype, shiftCoeff, ← Finset.sum_coe_sort]
    rfl
  have h2 : ∑' i, A i = 3 ^ M := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun i hi => by
      simp only [A]
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, zero_mul]]
    have h3 := add_pow (2 : ℝ≥0∞) 1 M
    rw [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => by simp only [A, one_pow, mul_one]; ring
  have h3 : ∑' l, B l = ENNReal.ofReal (Real.exp (2 * F)) := by
    have h4 := NormedSpace.expSeries_div_hasSum_exp (2 * F)
    rw [← Real.exp_eq_exp_ℝ] at h4
    rw [← h4.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) h4.summable]
    refine tsum_congr fun l => ?_
    simp only [B]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [h1, _root_.tsum_prod', ← h2, ← h3, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun i => ENNReal.tsum_mul_left (a := A i) (f := B)

/-- **The bound for `Γ(w)` after a field translation**, for the part with `N` particles, with
`w ≥ 1` and `F = ∑ⱼ wⱼ |fⱼ|²`. -/
theorem sumProd_weylIso_le {w : ι → ℝ} (hw : ∀ j, 1 ≤ w j) (f : ℓ²(ι, ℂ)) (N : ℕ)
    (ψ : NumberSpace ι) : sumProd w N (weylIso f (inclN ι ψ)) ≤
      ∑' M, shiftCoeff (∑' j, ENNReal.ofReal (w j) * ‖f j‖ₑ ^ 2) N M * sumProd w M (coeff ψ) := by
  have hw0 : ∀ j, 0 ≤ w j := fun j => zero_le_one.trans (hw j)
  set F := ∑' j, ENNReal.ofReal (w j) * ‖f j‖ₑ ^ 2
  induction N generalizing ψ with
  | zero =>
    simp only [shiftCoeff_zero, one_mul]
    rw [sumProd_zero, tsum_sumProd]
    calc _ ≤ ∑' n, ‖weylIso f (inclN ι ψ) n‖ₑ ^ 2 :=
          le_tsum (fun n => ‖weylIso f (inclN ι ψ) n‖ₑ ^ 2) 0
      _ = ∑' n, ‖coeff ψ n‖ₑ ^ 2 := by
          rw [← enorm_sq_eq_tsum, enorm_sq_eq_ofReal, (weylIso f).norm_map, ← enorm_sq_eq_ofReal,
            enorm_sq_eq_tsum]
          rfl
      _ ≤ _ := by
          refine tsum_le_tsum fun n => le_mul_of_one_le_left zero_le ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Finset.one_le_prod₀ fun j _ => one_le_pow₀ (hw j))
  | succ N ih =>
    set S := fun M => sumProd w M (coeff ψ)
    have h1 : ((N : ℝ≥0∞) + 1) * sumProd w (N + 1) (weylIso f (inclN ι ψ)) ≤
        ((N : ℝ≥0∞) + 1) * ∑' M, shiftCoeff F (N + 1) M * S M := by
      rw [sumProd_succ hw0]
      have h2 : ∀ M j, sumProd w M (coeff (annihilation (mode _ j) ψ + f j • ψ)) ≤
          2 * (sumProd w M (lower j (coeff ψ)) + ‖f j‖ₑ ^ 2 * S M) := fun M j => by
        simp only [S]
        rw [sumProd, sumProd, sumProd, ← ENNReal.tsum_mul_left, ← _root_.tsum_add,
          ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun n => ?_
        have h3 : coeff (annihilation (mode _ j) ψ + f j • ψ) n =
            lower j (coeff ψ) n + f j * coeff ψ n := by
          rw [coeff_add, coeff_smul, coeff_annihilation_mode]
          rfl
        rw [h3]
        refine (mul_le_mul_right (enorm_add_sq_le _ _) _).trans (le_of_eq ?_)
        rw [eNorm_mul]
        ring
      calc ∑' j, ENNReal.ofReal (w j) * sumProd w N (lower j (weylIso f (inclN ι ψ)))
          ≤ ∑' j, ENNReal.ofReal (w j) * ∑' M, shiftCoeff F N M *
              (2 * (sumProd w M (lower j (coeff ψ)) + ‖f j‖ₑ ^ 2 * S M)) := by
            refine tsum_le_tsum fun j => mul_le_mul_right ?_ _
            rw [lower_weylIso]
            exact (ih _).trans (tsum_le_tsum fun M => mul_le_mul_right (h2 M j) _)
        _ = ∑' M, shiftCoeff F N M * (2 * (∑' j, ENNReal.ofReal (w j) *
              sumProd w M (lower j (coeff ψ)) + F * S M)) := by
            simp only [← ENNReal.tsum_mul_left]
            rw [_root_.tsum_comm]
            refine tsum_congr fun M => ?_
            simp only [F]
            rw [← ENNReal.tsum_mul_right, ← _root_.tsum_add, ← ENNReal.tsum_mul_left,
              ← ENNReal.tsum_mul_left]
            exact tsum_congr fun j => by ring
        _ = ∑' M, 2 * (((M + 1 : ℕ) : ℝ≥0∞) * shiftCoeff F N (M + 1 - 1) * S (M + 1)) +
              ∑' M, 2 * (F * shiftCoeff F N M * S M) := by
            rw [← _root_.tsum_add]
            refine tsum_congr fun M => ?_
            rw [← sumProd_succ hw0]
            simp only [S]
            push_cast
            ring
        _ = ∑' M : ℕ, 2 * ((M : ℝ≥0∞) * shiftCoeff F N (M - 1) * S M) +
              ∑' M, 2 * (F * shiftCoeff F N M * S M) := by
            congr 1
            rw [tsum_eq_zero_add' (f := fun M : ℕ => 2 * ((M : ℝ≥0∞) * shiftCoeff F N (M - 1) *
              S M)) CompleteLattice.summable]
            simp
        _ = _ := by
            rw [← _root_.tsum_add, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun M => ?_
            rw [← mul_assoc ((N : ℝ≥0∞) + 1), shiftCoeff_succ]
            ring
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).1 h1

variable {h : ι → ℝ} [IsBoundedBelowOne h]

omit [Countable ι] in
lemma toNumber_toFock (ψ : WhiteNoiseSpace h) :
    inclN ι (toNumber h (toFock h ψ)) = inclG h ψ ∧
      coeff (toNumber h (toFock h ψ)) = coeff ψ := by
  refine ⟨by rw [diagonalInclusion_diagonalMap, diagonalInclusion_diagonalMap], funext fun n => ?_⟩
  rw [coeff_diagonalMap, coeff_diagonalMap]

/-- The bound on `V_G`, for the sums over the occupation numbers. -/
lemma tsum_prodValue_weyl_le {c : ℝ} {s : ℕ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j) (hs : 3 ≤ c ^ (2 * s))
    (f : OneParticle h) (k : ℕ) (ψ : WhiteNoiseSpace h) :
    ∑' n, ENNReal.ofReal (prodValue h n ^ (2 * k)) *
      ‖weylIso (diagonalInclusion h f) (inclG h ψ) n‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (2 * ‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ^ 2)) *
          ‖inclG h ((prodOp h ^ (k + s)) ψ)‖ₑ ^ 2 := by
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have h1 : ∑' j, ENNReal.ofReal (h j ^ (2 * k)) * ‖diagonalInclusion h f j‖ₑ ^ 2 =
      ENNReal.ofReal (‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ^ 2) := by
    rw [← enorm_sq_eq_ofReal, enorm_sq_diagonalOp_pow hh]
    rfl
  obtain ⟨h2, h3⟩ := toNumber_toFock ψ
  have h4 := fun N => sumProd_weylIso_le (w := fun j => h j ^ (2 * k))
    (fun j => one_le_pow₀ (one_lt h j).le) (diagonalInclusion h f) N (toNumber h (toFock h ψ))
  simp only [h1, h2, h3] at h4
  rw [tsum_prodValue_pow]
  refine (tsum_le_tsum h4).trans ?_
  rw [_root_.tsum_comm]
  simp only [ENNReal.tsum_mul_right, tsum_shiftCoeff (sq_nonneg _)]
  calc ∑' M, 3 ^ M *
        ENNReal.ofReal (Real.exp (2 * ‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ^ 2)) *
        sumProd (fun j => h j ^ (2 * k)) M (coeff ψ)
      = ENNReal.ofReal (Real.exp (2 * ‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ^ 2)) *
          ∑' M, 3 ^ M * sumProd (fun j => h j ^ (2 * k)) M (coeff ψ) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun M => by ring
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [enorm_sq_diagonalOp_pow prodValue_nonneg]
        have h5 : ∀ M, 3 ^ M * sumProd (fun j => h j ^ (2 * k)) M (coeff ψ) ≤
            ∑' n : ι →₀ ℕ, if n.degree = M then
              ENNReal.ofReal (prodValue h n ^ (2 * (k + s))) * ‖coeff ψ n‖ₑ ^ 2 else 0 :=
          fun M => by
          rw [sumProd, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun n => ?_
          split_ifs with hn
          · rw [← mul_assoc]
            refine mul_le_mul_left ?_ _
            have h6 : (n.prod fun j l => (h j ^ (2 * k)) ^ l) = prodValue h n ^ (2 * k) := by
              rw [prodValue, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
              exact Finset.prod_congr rfl fun j _ => pow_right_comm _ _ _
            have h7 : (3 : ℝ≥0∞) ^ M = ENNReal.ofReal (3 ^ M) := by
              rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
            rw [h6, h7, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h8 := pow_degree_le_prodValue hc hj n
            have h9 := prodValue_nonneg (h := h) n
            rw [hn] at h8
            calc (3 : ℝ) ^ M * prodValue h n ^ (2 * k)
                ≤ (c ^ (2 * s)) ^ M * prodValue h n ^ (2 * k) := by gcongr
              _ = (c ^ M) ^ (2 * s) * prodValue h n ^ (2 * k) := by rw [pow_right_comm]
              _ ≤ prodValue h n ^ (2 * s) * prodValue h n ^ (2 * k) := by gcongr
              _ = _ := by rw [← pow_add]; congr 1; ring
          · simp
        refine (tsum_le_tsum h5).trans (le_of_eq ?_)
        rw [_root_.tsum_comm]
        refine tsum_congr fun n => ?_
        rw [tsum_eq_single n.degree fun M hM => ite_eq_right hM.symm, ite_eq_left rfl]

/-- **Theorem 10 (3) of the note, the bound on `V_G`**:
`‖Gᵏ W(f) ψ‖ ≤ e^{‖hᵏ f‖²} ‖Gᵏ⁺ˢ ψ‖`, if `h ≥ c` and `c²ˢ ≥ 3`. In the note `c = 3`, so that
`s = 1`. -/
theorem norm_prodOp_pow_weyl_le {c : ℝ} {s : ℕ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j)
    (hs : 3 ≤ c ^ (2 * s)) (f : OneParticle h) (k : ℕ) {ψ φ : WhiteNoiseSpace h}
    (hφ : inclG h φ = weylIso (diagonalInclusion h f) (inclG h ψ)) :
    ‖inclG h ((prodOp h ^ k) φ)‖ ≤
      Real.exp (‖diagonalInclusion h ((diagonalOp h ^ k) f)‖ ^ 2) *
        ‖inclG h ((prodOp h ^ (k + s)) ψ)‖ := by
  have h1 := tsum_prodValue_weyl_le hc hj hs f k ψ
  rw [← hφ] at h1
  have h2 := (enorm_sq_diagonalOp_pow (a := prodValue h) prodValue_nonneg k φ).trans_le h1
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine le_of_sq_le_sq (h2.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num

omit [Countable ι] in
lemma exists_three_le_pow (h : ι → ℝ) [IsBoundedBelowOne h] :
    ∃ (c : ℝ) (s : ℕ), 0 ≤ c ∧ (∀ j, c ≤ h j) ∧ 3 ≤ c ^ (2 * s) := by
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelowOne h).out
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt 3 hc
  exact ⟨c, s, by linarith, hj, hs.le.trans (pow_le_pow_right₀ hc.le (by omega))⟩

/-- `W(f)` maps `V_G` to `V_G`, for `f ∈ 𝒮`. -/
theorem exists_whiteNoise_weylIso (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    ∃ φ : WhiteNoiseSpace h, inclG h φ = weylIso (diagonalInclusion h f) (inclG h ψ) := by
  obtain ⟨c, s, hc, hj, hs⟩ := exists_three_le_pow h
  obtain ⟨φ, hφ⟩ := (exists_whiteNoise_iff (h := h)
    (weylIso (diagonalInclusion h f) (inclG h ψ))).2 fun k =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness))
        (tsum_prodValue_weyl_le hc hj hs f k ψ)
  exact ⟨φ, lp.ext hφ⟩

/-- `W(f)` as a map of `V_G` to itself, for `f ∈ 𝒮`. -/
def weylG (f : OneParticle h) : Module.End ℂ (WhiteNoiseSpace h) :=
  restrictMap (weylIso (diagonalInclusion h f)) (exists_whiteNoise_weylIso f)

lemma inclG_weylG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    inclG h (weylG f ψ) = weylIso (diagonalInclusion h f) (inclG h ψ) :=
  diagonalInclusion_restrictMap _ _ ψ

lemma toFock_weylG (f : OneParticle h) (ψ : WhiteNoiseSpace h) :
    toFock h (weylG f ψ) = weylV f (toFock h ψ) :=
  injective_diagonalInclusion _ (by
    rw [diagonalInclusion_diagonalMap]
    refine (inclG_weylG f ψ).trans ((incl_weylV f _).trans ?_).symm
    rw [diagonalInclusion_diagonalMap])

/-- **Theorem 10 (1), (4)**: `W(f)` maps `V_G` to `V_G` if and only if `f ∈ 𝒮`. If it maps `V_G` to
`V`, then `f ∈ 𝒮` too. -/
theorem exists_whiteNoise_weyl_iff (f : ℓ²(ι, ℂ)) :
    [∀ ψ : WhiteNoiseSpace h, ∃ φ : WhiteNoiseSpace h, inclG h φ = weyl f (inclG h ψ),
      ∀ ψ : WhiteNoiseSpace h, ∃ φ : FockSpace h, incl h φ = weyl f (inclG h ψ),
      ∃ g : OneParticle h, diagonalInclusion h g = f].TFAE := by
  tfae_have 1 → 2 := fun hf ψ => by
    obtain ⟨φ, hφ⟩ := hf ψ
    exact ⟨toFock h φ, (diagonalInclusion_diagonalMap _ φ).trans hφ⟩
  tfae_have 2 → 3 := fun hf => by
    obtain ⟨φ, hφ⟩ := hf (basisState _ 0)
    have h1 : inclG h (basisState _ 0) = inclN ι (occ _ 0) := by
      rw [diagonalInclusion_basisState, diagonalInclusion_basisState]
    rw [h1, weyl_apply, weylIso_vacuum] at hφ
    obtain ⟨g, hg⟩ := exists_oneParticle_of_coherent (h := h) (f := f) ⟨φ, funext fun n =>
      (congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) hφ).trans (congrFun (coeff_coherentN f) n)⟩
    exact ⟨g, lp.ext hg⟩
  tfae_have 3 → 1 := by
    rintro ⟨g, rfl⟩ ψ
    exact exists_whiteNoise_weylIso g ψ
  tfae_finish

/-- **Theorem 10 (3) of the note, for `V_G`**: the field translations `W(f)`, `f ∈ 𝒮`, map `V_G` to
`V_G` with bounds that are locally uniform in `f`. -/
theorem isControlledAction_weylG : IsControlledAction (inclG h) (prodObs h ħ)
    fun f : OneParticle h => weyl (diagonalInclusion h f) := by
  obtain ⟨c, s, hc, hj, hs⟩ := exists_three_le_pow h
  refine isControlledAction_of_pow prodValue_nonneg isStateSpace_whiteNoise
    isFullGenerator_whiteNoise
    (fun x => (continuous_weylIso x).comp continuous_diagonalInclusion)
    exists_whiteNoise_weylIso fun k f₀ => ?_
  set M := ‖diagonalInclusion h ((diagonalOp h ^ k) f₀)‖ + 1
  refine ⟨k + s, Real.exp (M ^ 2), (Real.exp_pos _).le, ?_⟩
  have h2 := (continuous_diagonalInclusion_pow (h := h) k).norm.continuousAt.eventually_lt
    (continuousAt_const (y := M)) (x₀ := f₀) (lt_add_one _)
  filter_upwards [h2] with f hf ψ φ hφ
  refine (norm_prodOp_pow_weyl_le hc hj hs f k hφ).trans (mul_le_mul (Real.exp_le_exp.2
    (pow_le_pow_left₀ (norm_nonneg _) hf.le 2)) (norm_diagonalOp_pow_le prodValue_nonneg _ ψ)
      (norm_nonneg _) (Real.exp_pos _).le)

/-- **Theorem 10 (3)**: `(f, ψ) ↦ W(f) ψ` is a continuous map from `𝒮 × V_G` to `V_G`. -/
theorem continuous_weylG : Continuous[@instTopologicalSpaceProd _ _ _ (whiteNoiseTopology h),
    whiteNoiseTopology h] fun q : OneParticle h × WhiteNoiseSpace h => weylG q.1 q.2 := by
  rw [← topology_prodObs_eq (h := h) (ħ := 1)]
  let := topology (core (inclG h)) (prodObs h 1)
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_topology_iff.2 fun D hD => ?_
  exact isControlledAction_weylG.tendsto_apply_prod isStateSpace_whiteNoise (g := Prod.fst)
    (v := Prod.snd) continuousAt_fst (tendsto_topology_iff.1 (continuous_snd.tendsto q₀))
    (fun q => inclG_weylG q.1 q.2) (inclG_weylG q₀.1 q₀.2) hD

/-- **Theorem 10 (3)**: `(f, ρ) ↦ W(f) ρ W(f)†` is a continuous map from `𝒮 × 𝒟(V_G)` to
`𝒟(V_G)`. -/
theorem continuous_weylG_act :
    Continuous fun q : OneParticle h × Ensembles (inclG h) (prodObs h ħ) =>
      isControlledAction_weylG.act isStateSpace_whiteNoise q.1 q.2 :=
  isControlledAction_weylG.continuous_act isStateSpace_whiteNoise

end WhiteNoise

end QuantumEnsembles.FreeField
