/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.SupNorm
public import SchwartzEnsembles.FreeField.EvolutionGrowth
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The means of the powers of `h` and the smoothness of the wave function

One particle in `ℝ³` with a square integrable wave function, which need not be smooth. The mean of
`hᵏ` for `h = p²/ħ² + x²` (in units of the length `ℓ`) is a number in `[0, ∞]`. This file shows what
a finite mean says on the wave function `f` as a function of the momentum:

* if the mean of `h²` is finite, `f` is continuous;
* if the mean of `h³` is finite, `f` is continuous and has continuous partial derivatives,

after a change on a set of measure zero. So a jump of `f` makes the mean of `h²` infinite, and a
kink makes the mean of `h³` infinite. This is used for the massless particle in
`SchwartzEnsembles.FreeField.MasslessEvolution` and `SchwartzEnsembles.FreeField.MasslessBoost`
(Proposition 11 of the note "The dynamics of the free massive scalar field",
`book-problems/QF1/QF1-op1.tex`).

**The proof.** A Schwartz function `f` satisfies `|f(p)|² ≤ C ⟨h²⟩` (Sobolev), and multiplication
by `xᵢ = iħ ∂/∂pᵢ` raises the power of `h` by one half: `⟨hᵏ⟩` of `xᵢ f` is at most `2ᵏ ⟨hᵏ⁺¹⟩` of
`f`. So the expansion of `f` in the modes converges uniformly, and in the second case also the
expansion of its derivatives.

## Main definitions

* `modeMean k x`: the mean `⟨hᵏ⟩ ∈ [0, ∞]` in the state `x`.

## Main results

* `modeMean_le_of_tendsto`: the mean is lower semicontinuous;
* `modeMean_coordMulCLM_le`: `⟨hᵏ⟩` of `xᵢ f` is at most `2ᵏ ⟨hᵏ⁺¹⟩` of `f`;
* `exists_continuous_of_modeMean_two`: a finite mean of `h²` makes `f` continuous;
* `exists_hasDerivAt_of_modeMean_three`: a finite mean of `h³` makes `f` differentiable.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles LineDeriv
open scoped InnerProductSpace SchwartzMap ENNReal lp LineDeriv BoundedContinuousFunction

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-! ### The mean of a power of `h` -/

/-- **The mean `⟨hᵏ⟩ ∈ [0, ∞]`** in the one-particle state with the amplitudes `x`. -/
def modeMean (k : ℕ) (x : (Fin 3 → ℕ) → ℂ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (modeValue j ^ k) * ‖x j‖ₑ ^ 2

lemma one_le_modeValue_pow (k : ℕ) (j : Fin 3 → ℕ) : 1 ≤ modeValue j ^ k :=
  one_le_pow₀ (by linarith [three_le_modeValue j])

lemma modeMean_mono {k l : ℕ} (hkl : k ≤ l) (x : (Fin 3 → ℕ) → ℂ) : modeMean k x ≤ modeMean l x :=
  tsum_le_tsum fun j => mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (by linarith [three_le_modeValue j]) hkl)) _

lemma modeMean_zero (x : ℓ²(Fin 3 → ℕ, ℂ)) : modeMean 0 x = ‖x‖ₑ ^ 2 := by
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [pow_zero, ENNReal.ofReal_one, one_mul]

/-- **The means are lower semicontinuous**: a bound for the means of a sequence of states holds for
the limit, also if only the amplitudes converge. -/
lemma modeMean_le_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {y : β → (Fin 3 → ℕ) → ℂ}
    {x : (Fin 3 → ℕ) → ℂ} (h : ∀ j, Tendsto (fun b => y b j) l (𝓝 (x j))) {k : ℕ} {C : ℝ≥0∞}
    (hC : ∀ᶠ b in l, modeMean k (y b) ≤ C) : modeMean k x ≤ C := by
  rw [modeMean, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h1 : Tendsto (fun b => ∑ j ∈ s, ENNReal.ofReal (modeValue j ^ k) * ‖y b j‖ₑ ^ 2) l
      (𝓝 (∑ j ∈ s, ENNReal.ofReal (modeValue j ^ k) * ‖x j‖ₑ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.pow (h j).eNorm) (.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto h1 (hC.mono fun b hb => (sum_le_tsum s).trans hb)

lemma coeff_toOneParticle_eq (g : 𝓢₃) : coeff (toOneParticle g) = fun α => hermiteCoeff α g :=
  funext (coeff_toOneParticle g)

/-- The means in a state in `𝒮` are finite. -/
lemma modeMean_ne_top (k : ℕ) (f : OneParticle modeValue) : modeMean k (coeff f) ≠ ⊤ := by
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  refine ne_top_of_le_ne_top (tsum_modeValue_pow_ne_top g k) ?_
  rw [coeff_toOneParticle_eq]
  exact modeMean_mono (by omega) _

/-! ### The multiplication by the position -/

/-- The mode with one more quantum in the direction `i`. -/
private def up (i : Fin 3) (α : Fin 3 → ℕ) : Fin 3 → ℕ := Function.update α i (α i + 1)

private lemma up_injective (i : Fin 3) : Function.Injective (up i) := fun α β h => by
  funext j
  have h1 := congrFun h j
  by_cases hj : j = i
  · subst hj
    simpa [up] using h1
  · simpa [up, hj] using h1

private lemma modeValue_up (i : Fin 3) (α : Fin 3 → ℕ) : modeValue (up i α) = modeValue α + 2 := by
  have h1 : ∑ j, ((up i α) j : ℝ) = ∑ j, (α j : ℝ) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (α j : ℝ)) (Finset.mem_univ i)]
    have h2 : ∑ j ∈ Finset.univ.erase i, ((up i α) j : ℝ) = ∑ j ∈ Finset.univ.erase i, (α j : ℝ) :=
      Finset.sum_congr rfl fun j hj => by simp [up, Finset.ne_of_mem_erase hj]
    rw [h2]
    simp only [up, Function.update_self]
    push_cast
    ring
  rw [modeValue, modeValue, h1]
  ring

/-- **The multiplication by `xᵢ` raises the power of `h` by one half**: `⟨hᵏ⟩` of `xᵢ g` is at most
`2ᵏ ⟨hᵏ⁺¹⟩` of `g`. -/
theorem modeMean_coordMulCLM_le (k : ℕ) (i : Fin 3) (g : 𝓢₃) :
    modeMean k (fun α => hermiteCoeff α (coordMulCLM i g)) ≤
      2 ^ k * modeMean (k + 1) (fun α => hermiteCoeff α g) := by
  set c : (Fin 3 → ℕ) → ℝ≥0∞ := fun α => ‖hermiteCoeff α g‖ₑ ^ 2 with hc
  have h0 : ∀ α, 0 ≤ modeValue α := modeValue_nonneg
  -- one amplitude
  have h1 : ∀ α, ‖hermiteCoeff α (coordMulCLM i g)‖ₑ ^ 2 ≤ ENNReal.ofReal (α i + 1) * c (up i α) +
      ENNReal.ofReal (α i) * c (Function.update α i (α i - 1)) := fun α => by
    rw [hermiteCoeff_coordMulCLM]
    set a := hermiteCoeff (Function.update α i (α i + 1)) g with ha
    set b := hermiteCoeff (Function.update α i (α i - 1)) g with hb
    have h2 : ‖(√(((α i : ℝ) + 1) / 2) : ℂ) * a + (√((α i : ℝ) / 2) : ℂ) * b‖ ^ 2 ≤
        ((α i : ℝ) + 1) * ‖a‖ ^ 2 + (α i : ℝ) * ‖b‖ ^ 2 := by
      have h3 := norm_add_le ((√(((α i : ℝ) + 1) / 2) : ℂ) * a) ((√((α i : ℝ) / 2) : ℂ) * b)
      have h4 : ‖(√(((α i : ℝ) + 1) / 2) : ℂ) * a‖ ^ 2 = ((α i : ℝ) + 1) / 2 * ‖a‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by positivity)]
      have h5 : ‖(√((α i : ℝ) / 2) : ℂ) * b‖ ^ 2 = (α i : ℝ) / 2 * ‖b‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by positivity)]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖(√(((α i : ℝ) + 1) / 2) : ℂ) * a‖ - ‖(√((α i : ℝ) / 2) : ℂ) * b‖)]
    have h7 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm] at h7
    exact h7
  -- the first sum
  have h2 : ∑' α, ENNReal.ofReal (modeValue α ^ k) * (ENNReal.ofReal (α i + 1) * c (up i α)) ≤
      ∑' β, ENNReal.ofReal (modeValue β ^ k * β i) * c β := by
    refine le_trans (tsum_le_tsum fun α => ?_)
      (tsum_comp_le_tsum_of_injective (up_injective i) _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (h0 α) k), modeValue_up]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : (((up i α) i : ℕ) : ℝ) = α i + 1 := by simp [up]
    rw [h3]
    have := h0 α
    gcongr
    linarith
  -- the second sum
  have h3 : ∑' α, ENNReal.ofReal (modeValue α ^ k) *
      (ENNReal.ofReal (α i) * c (Function.update α i (α i - 1))) =
        ∑' β, ENNReal.ofReal ((modeValue β + 2) ^ k * (β i + 1)) * c β := by
    rw [← (up_injective i).tsum_eq]
    · refine tsum_congr fun β => ?_
      have h4 : Function.update (up i β) i ((up i β) i - 1) = β := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [up]
        · simp [up, hj]
      have h5 : (((up i β) i : ℕ) : ℝ) = β i + 1 := by simp [up]
      rw [h4, h5, modeValue_up, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith [h0 β]) k)]
    · intro α hα
      have h4 : α i ≠ 0 := fun h => hα (by simp [h])
      refine ⟨Function.update α i (α i - 1), funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [up, Function.update_self]
        omega
      · simp [up, hj]
  calc _ ≤ ∑' α, (ENNReal.ofReal (modeValue α ^ k) * (ENNReal.ofReal (α i + 1) * c (up i α)) +
          ENNReal.ofReal (modeValue α ^ k) *
            (ENNReal.ofReal (α i) * c (Function.update α i (α i - 1)))) :=
        tsum_le_tsum fun α => (mul_le_mul_right (h1 α) _).trans (mul_add _ _ _).le
    _ ≤ ∑' β, (ENNReal.ofReal (modeValue β ^ k * β i) * c β +
          ENNReal.ofReal ((modeValue β + 2) ^ k * (β i + 1)) * c β) := by
        rw [tsum_add, tsum_add, h3]
        exact add_le_add_left h2 _
    _ ≤ _ := by
        rw [modeMean, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun β => ?_
        have h4 := h0 β
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) by
            rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h5 : 2 * (β i : ℝ) + 3 ≤ modeValue β := by
          rw [modeValue]
          have := Finset.single_le_sum (f := fun j => (β j : ℝ)) (fun j _ => Nat.cast_nonneg _)
            (Finset.mem_univ i)
          linarith
        have h6 : (modeValue β + 2) ^ k ≤ 2 ^ k * modeValue β ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith) (by linarith [three_le_modeValue β]) k
        have h7 : modeValue β ^ k ≤ 2 ^ k * modeValue β ^ k :=
          le_mul_of_one_le_left (pow_nonneg h4 k) (one_le_pow₀ one_le_two)
        have h8 : (0 : ℝ) ≤ β i := Nat.cast_nonneg _
        have h9 : 0 ≤ 2 ^ k * modeValue β ^ k := by positivity
        calc _ ≤ 2 ^ k * modeValue β ^ k * β i + 2 ^ k * modeValue β ^ k * (β i + 1) := by gcongr
          _ = 2 ^ k * modeValue β ^ k * (2 * β i + 1) := by ring
          _ ≤ 2 ^ k * modeValue β ^ k * modeValue β :=
            mul_le_mul_of_nonneg_left (by linarith) h9
          _ = _ := by ring

/-! ### The value at a point -/

lemma enorm_toMomentum_sq (hħ : 0 < ħ) (g : 𝓢₃) :
    ‖schwartzInclusion 3 (toMomentum hħ g)‖ₑ ^ 2 = modeMean 0 (fun α => hermiteCoeff α g) := by
  have h1 : (fun α => hermiteCoeff α g) = diagonalInclusion modeValue (toOneParticle g) :=
    funext fun α => (coeff_toOneParticle g α).symm
  rw [h1, modeMean_zero, ← fromModes_toOneParticle, ← ofReal_norm, ← ofReal_norm, norm_fromModes]

/-- The derivative in the direction `pᵢ` is the multiplication by `xᵢ/(iħ)`. -/
lemma lineDerivOp_toMomentum (hħ : 0 < ħ) (i : Fin 3) (g : 𝓢₃) :
    ∂_{unitVec 3 i} (toMomentum hħ g) = (I * ħ)⁻¹ • toMomentum hħ (coordMulCLM i g) := by
  have h1 : (I * ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ.ne')
  rw [← positionOp_toMomentum]
  change _ = (I * ħ)⁻¹ • -((-I * ħ) • ∂_{unitVec 3 i} (toMomentum hħ g))
  rw [neg_mul, neg_smul, neg_neg, inv_smul_smul₀ h1]

/-- **The value at a point is bounded by the mean of `h²`**, for Schwartz functions of the
momentum. -/
theorem exists_enorm_toMomentum_sq_le (hħ : 0 < ħ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (g : 𝓢₃) (p : EuclideanSpace ℝ (Fin 3)),
      ‖toMomentum hħ g p‖ₑ ^ 2 ≤ C * modeMean 2 (fun α => hermiteCoeff α g) := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_toLp_two (H := ℂ) (EuclideanSpace.basisFun (Fin 3) ℝ)
    (N := 2) (by rw [finrank_euclideanSpace_fin]; norm_num)
  set K : ℝ := C * (1 + 3 * (ħ⁻¹ ^ 2 * √2)) with hK
  refine ⟨ENNReal.ofReal (K ^ 2), ENNReal.ofReal_ne_top, fun g p => ?_⟩
  have hfin : modeMean 2 (fun α => hermiteCoeff α g) ≠ ⊤ := by
    have h1 := modeMean_ne_top 2 (toOneParticle g)
    rwa [coeff_toOneParticle_eq] at h1
  set s := (modeMean 2 (fun α => hermiteCoeff α g)).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  -- the norms of `g` and of `xᵢ² g`
  have key : ∀ (f : 𝓢₃) (a : ℝ), 0 ≤ a → modeMean 0 (fun α => hermiteCoeff α f) ≤
      ENNReal.ofReal a * modeMean 2 (fun α => hermiteCoeff α g) →
        ‖(toMomentum hħ f).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))‖ ≤ √a * √s :=
    fun f a ha hf => by
      rw [← enorm_toMomentum_sq hħ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ha,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hf
      rw [← Real.sqrt_mul ha]
      exact Real.le_sqrt_of_sq_le hf
  have h1 := key g 1 zero_le_one (by
    rw [ENNReal.ofReal_one, one_mul]
    exact modeMean_mono (Nat.zero_le _) _)
  have h2 : ∀ i, ‖((∂_{EuclideanSpace.basisFun (Fin 3) ℝ i})^[2] (toMomentum hħ g)).toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))‖ ≤ ħ⁻¹ ^ 2 * √2 * √s := fun i => by
    have h3 : (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i})^[2] (toMomentum hħ g) =
        ((I * ħ)⁻¹ * (I * ħ)⁻¹) • toMomentum hħ (coordMulCLM i (coordMulCLM i g)) := by
      have h4 : EuclideanSpace.basisFun (Fin 3) ℝ i = unitVec 3 i :=
        EuclideanSpace.basisFun_apply _ _ i
      rw [h4, Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        lineDerivOp_toMomentum, lineDerivOp_smul, lineDerivOp_toMomentum, smul_smul]
    have h5 : ‖(I * ħ : ℂ)⁻¹ * (I * ħ)⁻¹‖ = ħ⁻¹ ^ 2 := by
      rw [norm_mul, norm_inv, norm_mul, norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hħ.le, sq]
    have h6 := key (coordMulCLM i (coordMulCLM i g)) 2 zero_le_two (by
      refine (modeMean_coordMulCLM_le 0 i _).trans ?_
      rw [pow_zero, one_mul, ENNReal.ofReal_ofNat]
      simpa using modeMean_coordMulCLM_le 1 i g)
    rw [h3]
    change ‖toLpCLM ℂ ℂ 2 volume (_ • toMomentum hħ (coordMulCLM i (coordMulCLM i g)))‖ ≤ _
    rw [map_smul, norm_smul, h5, mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h7 : ‖toMomentum hħ g p‖ ≤ K * √s := by
    refine (h _ p).trans ?_
    rw [hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_one, nsmul_eq_mul]
    push_cast
    ring
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h7 2).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hs0]

/-! ### The expansion in the modes -/

/-- A finite part of the expansion of `x` in the modes. -/
def modeSum (x : (Fin 3 → ℕ) → ℂ) (s : Finset (Fin 3 → ℕ)) : OneParticle modeValue :=
  ∑ j ∈ s, x j • mode modeValue j

lemma coeff_modeSum (x : (Fin 3 → ℕ) → ℂ) (s : Finset (Fin 3 → ℕ)) (i : Fin 3 → ℕ) :
    coeff (modeSum x s) i = if i ∈ s then x i else 0 := by
  classical
  rw [modeSum, coeff_sum]
  simp only [coeff_smul, coeff_basisState, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

lemma modeMean_modeSum (k : ℕ) (x : (Fin 3 → ℕ) → ℂ) (s : Finset (Fin 3 → ℕ)) :
    modeMean k (coeff (modeSum x s)) =
      ∑ j ∈ s, ENNReal.ofReal (modeValue j ^ k) * ‖x j‖ₑ ^ 2 := by
  rw [modeMean, tsum_eq_sum (s := s) fun j hj => by simp [coeff_modeSum, hj]]
  exact Finset.sum_congr rfl fun j hj => by rw [coeff_modeSum, ite_eq_left hj]

/-- If a linear map from `𝒮` to a Banach space is bounded by the mean of `hᵏ`, then the expansion of
every state with a finite mean of `hᵏ` is mapped to a convergent series. -/
lemma summable_smul_of_modeMean {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] (T : OneParticle modeValue →ₗ[ℂ] W) {k : ℕ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ f, ‖T f‖ₑ ^ 2 ≤ C * modeMean k (coeff f)) {x : (Fin 3 → ℕ) → ℂ}
    (hx : modeMean k x ≠ ⊤) : Summable fun j => x j • T (mode modeValue j) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have h1 : 0 < ENNReal.ofReal (ε ^ 2) / (C + 1) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.add_ne_top.2 ⟨hC, by simp⟩)
  obtain ⟨s, hs⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hx).eventually
    (gt_mem_nhds h1)).exists
  refine ⟨s, fun t ht => ?_⟩
  have h2 : ∑ j ∈ t, x j • T (mode modeValue j) = T (modeSum x t) := by
    rw [modeSum, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  have h3 : modeMean k (coeff (modeSum x t)) < ENNReal.ofReal (ε ^ 2) / (C + 1) := by
    refine lt_of_le_of_lt ?_ hs
    rw [modeMean_modeSum, ← Finset.tsum_subtype t
      fun j => ENNReal.ofReal (modeValue j ^ k) * ‖x j‖ₑ ^ 2]
    exact tsum_comp_le_tsum_of_injective
      (f := fun j : (t : Set (Fin 3 → ℕ)) => (⟨j.1, Finset.disjoint_left.1 ht j.2⟩ :
        {j // j ∉ s})) (fun a b h => Subtype.ext (Subtype.mk.inj h))
      fun j : {j // j ∉ s} => ENNReal.ofReal (modeValue j.1 ^ k) * ‖x j.1‖ₑ ^ 2
  have h4 : ‖T (modeSum x t)‖ₑ ^ 2 < ENNReal.ofReal (ε ^ 2) := by
    refine lt_of_le_of_lt (hT _) ?_
    refine lt_of_le_of_lt (mul_le_mul_left (le_self_add (b := 1)) _) ?_
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (ENNReal.add_ne_top.2
      ⟨hC, by simp⟩))).1 h3
  rw [h2]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h4
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h4

/-- The function of the momentum of a state in `𝒮`, as a bounded continuous function. -/
def momentumBCF (hħ : 0 < ħ) : OneParticle modeValue →ₗ[ℂ] (EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) :=
  (toBoundedContinuousFunctionCLM ℂ (EuclideanSpace ℝ (Fin 3)) ℂ).toLinearMap ∘ₗ
    (fromModes hħ).toLinearMap

lemma momentumBCF_apply (hħ : 0 < ħ) (f : OneParticle modeValue) (p : EuclideanSpace ℝ (Fin 3)) :
    momentumBCF hħ f p = fromModes hħ f p := rfl

/-- The derivative in the direction `pᵢ` of the function of the momentum. -/
def momentumDerivBCF (hħ : 0 < ħ) (i : Fin 3) :
    OneParticle modeValue →ₗ[ℂ] (EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) :=
  (toBoundedContinuousFunctionCLM ℂ (EuclideanSpace ℝ (Fin 3)) ℂ).toLinearMap ∘ₗ
    (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) (unitVec 3 i)).toLinearMap ∘ₗ
      (fromModes hħ).toLinearMap

lemma momentumDerivBCF_apply (hħ : 0 < ħ) (i : Fin 3) (f : OneParticle modeValue)
    (p : EuclideanSpace ℝ (Fin 3)) :
    momentumDerivBCF hħ i f p = ∂_{unitVec 3 i} (fromModes hħ f) p := rfl

lemma enorm_bcf_sq_le {u : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ} {C : ℝ≥0∞}
    (h : ∀ p, ‖u p‖ₑ ^ 2 ≤ C) : ‖u‖ₑ ^ 2 ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hC
  · exact le_top
  have h1 : ‖u‖ ≤ √C.toReal := by
    refine (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).2 fun p => ?_
    have h2 := h p
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal hC,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
    exact Real.le_sqrt_of_sq_le h2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal hC]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_)
  exact Real.sq_sqrt ENNReal.toReal_nonneg

lemma exists_enorm_momentumBCF_sq_le (hħ : 0 < ħ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ f, ‖momentumBCF hħ f‖ₑ ^ 2 ≤ C * modeMean 2 (coeff f) := by
  obtain ⟨C, hC, h⟩ := exists_enorm_toMomentum_sq_le hħ
  refine ⟨C, hC, fun f => enorm_bcf_sq_le fun p => ?_⟩
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  rw [momentumBCF_apply, fromModes_toOneParticle,
    coeff_toOneParticle_eq]
  exact h g p

lemma exists_enorm_momentumDerivBCF_sq_le (hħ : 0 < ħ) (i : Fin 3) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ f, ‖momentumDerivBCF hħ i f‖ₑ ^ 2 ≤ C * modeMean 3 (coeff f) := by
  obtain ⟨C, hC, h⟩ := exists_enorm_toMomentum_sq_le hħ
  refine ⟨‖(I * ħ : ℂ)⁻¹‖ₑ ^ 2 * (C * 2 ^ 2), ENNReal.mul_ne_top
    (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.mul_ne_top hC (by simp)),
    fun f => enorm_bcf_sq_le fun p => ?_⟩
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  rw [momentumDerivBCF_apply, fromModes_toOneParticle, lineDerivOp_toMomentum,
    coeff_toOneParticle_eq]
  change ‖(I * ħ : ℂ)⁻¹ * toMomentum hħ (coordMulCLM i g) p‖ₑ ^ 2 ≤ _
  rw [eNorm_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul_right ((h _ p).trans (mul_le_mul_right (modeMean_coordMulCLM_le 2 i g) _)) _

/-- The expansion of a state in the modes converges to its function of the momentum. If it converges
uniformly to `G`, then `G` is this function. -/
lemma modesIsometry_ae_eq (hħ : 0 < ħ) (x : ℓ²(Fin 3 → ℕ, ℂ)) {G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hG : ∀ p, Tendsto (fun s => fromModes hħ (modeSum x s) p) atTop (𝓝 (G p))) :
    modesIsometry hħ x =ᵐ[volume] G := by
  have h1 : Tendsto (fun s => diagonalInclusion modeValue (modeSum x s)) atTop (𝓝 x) := by
    have h2 := (diagonalBasis (Fin 3 → ℕ)).hasSum_repr x
    refine h2.congr fun s => ?_
    rw [modeSum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, diagonalInclusion_basisState]; rfl
  have h3 : Tendsto (fun s => schwartzInclusion 3 (fromModes hħ (modeSum x s))) atTop
      (𝓝 (modesIsometry hħ x)) := by
    simp only [schwartzInclusion_fromModes]
    exact (modesIsometry hħ).continuous.continuousAt.tendsto.comp h1
  obtain ⟨ns, hns, h4⟩ := (tendstoInMeasure_of_tendsto_Lp h3).exists_seq_tendsto_ae'
  have h5 : ∀ᵐ p, ∀ n, schwartzInclusion 3 (fromModes hħ (modeSum x (ns n))) p =
      fromModes hħ (modeSum x (ns n)) p :=
    ae_all_iff.2 fun n => (fromModes hħ (modeSum x (ns n))).coeFn_toLp 2 volume
  filter_upwards [h4, h5] with p h6 h7
  simp only [h7] at h6
  exact tendsto_nhds_unique h6 ((hG p).comp hns)

/-- The expansion of a state with a finite mean of `h²` converges uniformly. -/
lemma summable_momentumBCF (hħ : 0 < ħ) {x : (Fin 3 → ℕ) → ℂ} (hx : modeMean 2 x ≠ ⊤) :
    Summable fun j => x j • momentumBCF hħ (mode modeValue j) := by
  obtain ⟨C, hC, h⟩ := exists_enorm_momentumBCF_sq_le hħ
  exact summable_smul_of_modeMean _ hC h hx

private lemma sum_smul_apply (T : OneParticle modeValue →ₗ[ℂ] (EuclideanSpace ℝ (Fin 3) →ᵇ ℂ))
    (x : (Fin 3 → ℕ) → ℂ) (s : Finset (Fin 3 → ℕ)) :
    ∑ j ∈ s, x j • T (mode modeValue j) = T (modeSum x s) := by
  rw [modeSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm

private lemma tendstoUniformly_modeSum (T : OneParticle modeValue →ₗ[ℂ]
    (EuclideanSpace ℝ (Fin 3) →ᵇ ℂ)) {x : (Fin 3 → ℕ) → ℂ}
    (hs : Summable fun j => x j • T (mode modeValue j)) :
    TendstoUniformly (fun s p => T (modeSum x s) p)
      (∑' j, x j • T (mode modeValue j) : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) atTop := by
  have h1 := hs.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at h1
  simp only [sum_smul_apply] at h1
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h1

/-- **If the mean of `h²` is finite, the wave function is a continuous function of the
momentum.** -/
theorem exists_continuous_of_modeMean_two (hħ : 0 < ħ) {x : ℓ²(Fin 3 → ℕ, ℂ)}
    (hx : modeMean 2 x ≠ ⊤) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous G ∧ modesIsometry hħ x =ᵐ[volume] G := by
  have h1 := tendstoUniformly_modeSum (momentumBCF hħ) (summable_momentumBCF hħ hx)
  exact ⟨_, BoundedContinuousFunction.continuous _,
    modesIsometry_ae_eq hħ x fun p => h1.tendsto_at p⟩

/-- **If the mean of `h³` is finite, the wave function is a continuous function of the momentum with
continuous partial derivatives.** -/
theorem exists_hasDerivAt_of_modeMean_three (hħ : 0 < ħ) {x : ℓ²(Fin 3 → ℕ, ℂ)}
    (hx : modeMean 3 x ≠ ⊤) (i : Fin 3) :
    ∃ G G' : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous G ∧ Continuous G' ∧
      modesIsometry hħ x =ᵐ[volume] G ∧
        ∀ (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
          HasDerivAt (fun t : ℝ => G (p + t • unitVec 3 i)) (G' (p + t • unitVec 3 i)) t := by
  have hx2 : modeMean 2 x ≠ ⊤ := ne_top_of_le_ne_top hx (modeMean_mono (by norm_num) _)
  have h1 := tendstoUniformly_modeSum (momentumBCF hħ) (summable_momentumBCF hħ hx2)
  obtain ⟨C, hC, h⟩ := exists_enorm_momentumDerivBCF_sq_le hħ i
  have h2 := tendstoUniformly_modeSum (momentumDerivBCF hħ i)
    (summable_smul_of_modeMean _ hC h hx)
  refine ⟨_, (∑' j, x j • momentumDerivBCF hħ i (mode modeValue j) :
    EuclideanSpace ℝ (Fin 3) →ᵇ ℂ), BoundedContinuousFunction.continuous _,
    BoundedContinuousFunction.continuous _,
    modesIsometry_ae_eq hħ x fun p => h1.tendsto_at p, fun p t => ?_⟩
  refine hasDerivAt_of_tendstoUniformly (h2.comp fun t : ℝ => p + t • unitVec 3 i)
    (.of_forall fun s t => ?_) (fun t => h1.tendsto_at _) t
  set f := fromModes hħ (modeSum x s)
  have h3 : HasDerivAt (fun t : ℝ => p + t • unitVec 3 i) (unitVec 3 i) t := by
    simpa using ((hasDerivAt_id t).smul_const (unitVec 3 i)).const_add p
  have h4 := (f.hasFDerivAt (x := p + t • unitVec 3 i)).comp_hasDerivAt t h3
  rw [← lineDerivOp_apply_eq_fderiv] at h4
  exact h4

end QuantumEnsembles.FreeField
