/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Monomials in position and momentum on the Schwartz space

On `𝓢(ℝ^ι)` let `Xᵢ` be multiplication by `xᵢ` and `Pᵢ = -i ∂ᵢ` (at `ħ = 1`). The `Xᵢ` commute with
each other, so do the `Pᵢ`, and `[Xᵢ, Pⱼ] = i δᵢⱼ`. For multi-indices `n`, `m` this file studies the
monomials `Xⁿ Pᵐ` and `Pᵐ Xⁿ`.

**The bound.** With `r = |n| + |m|` and the eigenvalues `λ_α = |α| + dim/2` of the oscillator `N`,
`‖Xⁿ Pᵐ f‖² ≤ 2^r ∑_α (λ_α + r)^r |c_α(f)|²`, that is `‖Xⁿ Pᵐ f‖ ≤ 2^{r/2} ‖(N + r)^{r/2} f‖`.
One factor `Xᵢ` or `Pᵢ` raises or lowers `αᵢ` by one, and the ladder relations give
`∑_α (|α| + t)^j |c_α(Xᵢ f)|² ≤ 2 ∑_α (|α| + t + 1)^{j+1} |c_α(f)|²`; this is iterated `r` times.

**Ordering.** The commutation relations write every polynomial in the `Xᵢ`, `Pᵢ` as a linear
combination of the `Pᵐ Xⁿ`. This is applied to the powers of `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²)`.

## Main definitions

* `SchwartzMap.coordMomentumCLM i`: the momentum `Pᵢ = -i ∂ᵢ`;
* `SchwartzMap.posMonomial n`, `SchwartzMap.momMonomial m`: the monomials `Xⁿ`, `Pᵐ`.

## Main results

* `SchwartzMap.enorm_toLp_monomial_sq_le`: the bound above;
* `SchwartzMap.inner_posMonomial_mul_momMonomial`: `⟪Pᵐ Xⁿ f, g⟫ = ⟪f, Xⁿ Pᵐ g⟫`;
* `SchwartzMap.oscillatorCLM_eq_sum`: `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²)`;
* `SchwartzMap.oscillatorCLM_pow_mem_span`: `N^k` is a linear combination of the `Pᵐ Xⁿ`.
-/

open MeasureTheory Finset
open scoped SchwartzMap LineDeriv InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace SchwartzMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `𝓢(ℝ^ι) →L[ℂ] 𝓢(ℝ^ι)`, the ring of continuous linear operators. -/
local notation "𝓛" => 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ)

/-! ### The commutation relations -/

/-- The momentum `Pᵢ = -i ∂ᵢ`, at `ħ = 1`. -/
def coordMomentumCLM (i : ι) : 𝓛 := (-Complex.I) • coordDerivCLM i

lemma coordMomentumCLM_apply (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    coordMomentumCLM i f = (-Complex.I) • coordDerivCLM i f :=
  rfl

omit [DecidableEq ι] in
lemma commute_coordMulCLM (i j : ι) : Commute (coordMulCLM i : 𝓛) (coordMulCLM j) := by
  ext f x
  simp only [mul_apply_eq_comp, coordMulCLM_apply]
  ring

lemma commute_coordDerivCLM (i j : ι) : Commute (coordDerivCLM i : 𝓛) (coordDerivCLM j) := by
  ext f x
  simp only [mul_apply_eq_comp, coordDerivCLM_apply]
  have h (a b : EuclideanSpace ℝ ι) :
      ∂_{a} (∂_{b} f) x = iteratedFDeriv ℝ 2 f x ![a, b] :=
    iteratedLineDerivOp_eq_iteratedFDeriv (m := ![a, b])
  rw [h, h]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ContDiffAt.isSymmSndFDerivAt ((f.smooth ⊤).contDiffAt (x := x)) (by simp) _ _

lemma commute_coordMomentumCLM (i j : ι) :
    Commute (coordMomentumCLM i : 𝓛) (coordMomentumCLM j) :=
  ((commute_coordDerivCLM i j).smul_left _).smul_right _

/-- The product rule `∂ⱼ (xᵢ f) = δᵢⱼ f + xᵢ ∂ⱼ f`. -/
lemma coordDerivCLM_mul_coordMulCLM (i j : ι) :
    (coordDerivCLM j * coordMulCLM i : 𝓛) =
      (if i = j then 1 else 0) + coordMulCLM i * coordDerivCLM j := by
  ext f x
  set L : EuclideanSpace ℝ ι →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL : ∀ y, L y = ((y i : ℝ) : ℂ) := fun y => rfl
  have he : ⇑(coordMulCLM i f) = ⇑L * ⇑f := funext fun y => by
    rw [coordMulCLM_apply, Pi.mul_apply, hL]
  have hd := (L.hasFDerivAt (x := x)).mul (f.differentiableAt (x := x)).hasFDerivAt
  rw [mul_apply_eq_comp, coordDerivCLM_apply, _root_.add_apply, add_apply, mul_apply_eq_comp,
    coordMulCLM_apply, coordDerivCLM_apply, lineDerivOp_apply_eq_fderiv,
    lineDerivOp_apply_eq_fderiv, he, hd.fderiv]
  split_ifs with hij
  · simp [hL, hij]; ring
  · simp [hL, hij]

/-- The canonical commutation relations `Xᵢ Pⱼ = Pⱼ Xᵢ + i δᵢⱼ`. -/
lemma coordMulCLM_mul_coordMomentumCLM (i j : ι) :
    (coordMulCLM i * coordMomentumCLM j : 𝓛) =
      coordMomentumCLM j * coordMulCLM i + (if i = j then Complex.I else 0) • 1 := by
  rw [coordMomentumCLM, smul_mul_assoc, coordDerivCLM_mul_coordMulCLM, mul_smul_comm]
  split_ifs <;> simp

/-! ### Monomials -/

omit [DecidableEq ι] in
/-- Induction on multi-indices: from `n` to `n + eᵢ`. -/
lemma multiIndex_induction [DecidableEq ι] {Q : (ι → ℕ) → Prop} (h0 : Q 0)
    (h : ∀ n i, Q n → Q (n + Pi.single i 1)) (n : ι → ℕ) : Q n := by
  induction hs : ∑ i, n i generalizing n with
  | zero =>
    obtain rfl : n = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hs) i (mem_univ i)
    exact h0
  | succ s ih =>
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! hn
      simp [hn] at hs
    have hn : Function.update n i (n i - 1) + Pi.single i 1 = n := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)
      · simp [hj]
    rw [← hn]
    refine h _ i (ih _ ?_)
    have : ∑ j, (Function.update n i (n i - 1) + Pi.single i 1 : ι → ℕ) j = s + 1 := by
      rw [hn, hs]
    simpa [Finset.sum_add_distrib] using this

omit [DecidableEq ι] in
private lemma noncommProd_pow_add_single [DecidableEq ι] {M : Type*} [Monoid M] (a : ι → M)
    (n : ι → ℕ) (i : ι)
    (h1 : ((univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun j => a j ^ (n + Pi.single i 1 : ι → ℕ) j))
    (h2 : ((univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute fun j => a j ^ n j)) :
    univ.noncommProd (fun j => a j ^ (n + Pi.single i 1 : ι → ℕ) j) h1 =
      a i * univ.noncommProd (fun j => a j ^ n j) h2 := by
  rw [← mul_noncommProd_erase univ (mem_univ i) _ h1,
    ← mul_noncommProd_erase univ (mem_univ i) _ h2, ← mul_assoc]
  congr 1
  · simp [pow_succ']
  · exact noncommProd_congr rfl (fun j hj => by simp [Finset.ne_of_mem_erase hj]) _

/-- The monomial `Xⁿ = ∏ᵢ Xᵢ^{nᵢ}`. -/
def posMonomial (n : ι → ℕ) : 𝓛 :=
  univ.noncommProd (fun i => coordMulCLM i ^ n i) fun _ _ _ _ _ =>
    (commute_coordMulCLM _ _).pow_pow _ _

/-- The monomial `Pᵐ = ∏ᵢ Pᵢ^{mᵢ}`. -/
def momMonomial (m : ι → ℕ) : 𝓛 :=
  univ.noncommProd (fun i => coordMomentumCLM i ^ m i) fun _ _ _ _ _ =>
    (commute_coordMomentumCLM _ _).pow_pow _ _

omit [DecidableEq ι] in
@[simp] lemma posMonomial_zero : posMonomial (0 : ι → ℕ) = 1 := by
  simp [posMonomial, noncommProd_eq_pow_card _ _ _ (1 : 𝓛) fun _ _ => rfl]

@[simp] lemma momMonomial_zero : momMonomial (0 : ι → ℕ) = 1 := by
  simp [momMonomial, noncommProd_eq_pow_card _ _ _ (1 : 𝓛) fun _ _ => rfl]

lemma posMonomial_add_single (n : ι → ℕ) (i : ι) :
    posMonomial (n + Pi.single i 1) = coordMulCLM i * posMonomial n :=
  noncommProd_pow_add_single _ n i _ _

lemma momMonomial_add_single (m : ι → ℕ) (i : ι) :
    momMonomial (m + Pi.single i 1) = coordMomentumCLM i * momMonomial m :=
  noncommProd_pow_add_single _ m i _ _

omit [DecidableEq ι] in
lemma commute_coordMulCLM_posMonomial (i : ι) (n : ι → ℕ) :
    Commute (coordMulCLM i) (posMonomial n) :=
  noncommProd_commute _ _ _ _ fun _ _ => (commute_coordMulCLM _ _).pow_right _

lemma commute_coordMomentumCLM_momMonomial (i : ι) (m : ι → ℕ) :
    Commute (coordMomentumCLM i) (momMonomial m) :=
  noncommProd_commute _ _ _ _ fun _ _ => (commute_coordMomentumCLM _ _).pow_right _

/-! ### The bound -/

/-- `∑_α (|α| + t)^j |c_α(f)|²`. -/
def coeffEnergy (j t : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) : ℝ≥0∞ :=
  ∑' α, ((∑ i, α i + t : ℕ) : ℝ≥0∞) ^ j * ‖hermiteCoeff α f‖ₑ ^ 2

lemma sum_update_succ (α : ι → ℕ) (i : ι) :
    ∑ j, Function.update α i (α i + 1) j = ∑ j, α j + 1 := by
  have := hermiteWeight_update α i (α i + 1)
  simp only [hermiteWeight] at this
  omega

omit [Fintype ι] in
lemma update_succ_injective (i : ι) :
    Function.Injective fun α : ι → ℕ => Function.update α i (α i + 1) := by
  intro α β h
  funext j
  have := congrFun h j
  rcases eq_or_ne j i with rfl | hj
  · simpa using this
  · simpa [hj] using this

private lemma two_mul_enorm_sqrt_half_sq (k : ℕ) : 2 * ‖((√((k : ℝ) / 2) : ℝ) : ℂ)‖ₑ ^ 2 = k := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num),
    ENNReal.ofReal_natCast]

private lemma add_sq_le_two_mul (p q : ℝ≥0∞) : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
  wlog h : p ≤ q generalizing p q
  · rw [add_comm p, add_comm (2 * p ^ 2)]
    exact this q p (le_of_not_ge h)
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  calc (p + (p + d)) ^ 2 ≤ (p + (p + d)) ^ 2 + d ^ 2 := le_self_add
    _ = _ := by ring

/-- The common estimate for `Xᵢ` and `Pᵢ`: a combination of the two neighbouring coefficients
with the ladder factors. -/
private lemma tsum_le_coeffEnergy (j t : ℕ) (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (z : (ι → ℕ) → ℂ) (hz : ∀ α, ‖z α‖ₑ ≤
      ‖((√(((α i : ℝ) + 1) / 2) : ℝ) : ℂ)‖ₑ * ‖hermiteCoeff (Function.update α i (α i + 1)) f‖ₑ +
        ‖((√((α i : ℝ) / 2) : ℝ) : ℂ)‖ₑ * ‖hermiteCoeff (Function.update α i (α i - 1)) f‖ₑ) :
    ∑' α, ((∑ i, α i + t : ℕ) : ℝ≥0∞) ^ j * ‖z α‖ₑ ^ 2 ≤ 2 * coeffEnergy (j + 1) (t + 1) f := by
  set u : (ι → ℕ) → (ι → ℕ) := fun α => Function.update α i (α i + 1)
  set c : (ι → ℕ) → ℝ≥0∞ := fun α => ‖hermiteCoeff α f‖ₑ ^ 2
  set w : (ι → ℕ) → ℝ≥0∞ := fun α => ((∑ i, α i + t : ℕ) : ℝ≥0∞)
  have hui : ∀ α, u α i = α i + 1 := fun α => by simp [u]
  have hud : ∀ α, Function.update (u α) i (u α i - 1) = α := fun α => by simp [u]
  -- each coefficient
  have h1 : ∀ α, ‖z α‖ₑ ^ 2 ≤ ((α i + 1 : ℕ) : ℝ≥0∞) * c (u α) +
      (α i : ℝ≥0∞) * c (Function.update α i (α i - 1)) := by
    intro α
    refine (pow_le_pow_left₀ zero_le (hz α) 2).trans ?_
    set p := ‖((√(((α i : ℝ) + 1) / 2) : ℝ) : ℂ)‖ₑ *
      ‖hermiteCoeff (Function.update α i (α i + 1)) f‖ₑ with hp
    set q := ‖((√((α i : ℝ) / 2) : ℝ) : ℂ)‖ₑ * ‖hermiteCoeff (Function.update α i (α i - 1)) f‖ₑ
      with hq
    have hp2 : 2 * p ^ 2 = ((α i + 1 : ℕ) : ℝ≥0∞) * c (u α) := by
      rw [hp, mul_pow, ← mul_assoc, ← Nat.cast_add_one, two_mul_enorm_sqrt_half_sq]
    have hq2 : 2 * q ^ 2 = (α i : ℝ≥0∞) * c (Function.update α i (α i - 1)) := by
      rw [hq, mul_pow, ← mul_assoc, two_mul_enorm_sqrt_half_sq]
    rw [← hp2, ← hq2]
    exact add_sq_le_two_mul p q
  -- the raised coefficients
  have h2 : ∑' α, w α ^ j * (((α i + 1 : ℕ) : ℝ≥0∞) * c (u α)) ≤
      ∑' β, (w β + 1) ^ j * ((β i : ℝ≥0∞) * c β) := by
    refine le_trans (tsum_le_tsum fun α => ?_) (tsum_comp_le_tsum_of_injective
      (update_succ_injective i) fun β => (w β + 1) ^ j * ((β i : ℝ≥0∞) * c β))
    change _ ≤ (w (u α) + 1) ^ j * ((u α i : ℝ≥0∞) * c (u α))
    rw [hui]
    gcongr
    simp only [w, u, sum_update_succ]
    exact_mod_cast (by omega : ∑ i, α i + t ≤ ∑ i, α i + 1 + t + 1)
  -- the lowered coefficients
  have h3 : ∑' α, w α ^ j * ((α i : ℝ≥0∞) * c (Function.update α i (α i - 1))) =
      ∑' β, (w β + 1) ^ j * (((β i + 1 : ℕ) : ℝ≥0∞) * c β) := by
    rw [← (update_succ_injective i).tsum_eq
      (f := fun α => w α ^ j * ((α i : ℝ≥0∞) * c (Function.update α i (α i - 1))))]
    · refine tsum_congr fun β => ?_
      change w (u β) ^ j * ((u β i : ℝ≥0∞) * c (Function.update (u β) i (u β i - 1))) = _
      rw [hud, hui]
      congr 2
      simp only [w, u, sum_update_succ]
      push_cast
      ring
    · intro α hα
      have h0 : α i ≠ 0 := fun h => hα (by simp [h])
      refine ⟨Function.update α i (α i - 1), ?_⟩
      simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
  calc ∑' α, w α ^ j * ‖z α‖ₑ ^ 2
      ≤ ∑' α, (w α ^ j * (((α i + 1 : ℕ) : ℝ≥0∞) * c (u α)) +
          w α ^ j * ((α i : ℝ≥0∞) * c (Function.update α i (α i - 1)))) :=
        tsum_le_tsum fun α => by
          rw [← mul_add]
          gcongr
          exact h1 α
    _ ≤ ∑' β, (w β + 1) ^ j * ((β i : ℝ≥0∞) * c β) +
          ∑' β, (w β + 1) ^ j * (((β i + 1 : ℕ) : ℝ≥0∞) * c β) := by
        rw [tsum_add, h3]
        gcongr
    _ ≤ ∑' β, 2 * (((∑ i, β i + (t + 1) : ℕ) : ℝ≥0∞) ^ (j + 1) * c β) := by
        rw [← tsum_add]
        refine tsum_le_tsum fun β => ?_
        have hw : w β + 1 = ((∑ i, β i + (t + 1) : ℕ) : ℝ≥0∞) := by
          simp only [w]; push_cast; ring
        have hi : β i ≤ ∑ i, β i :=
          Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ i)
        change (w β + 1) ^ j * ((β i : ℝ≥0∞) * c β) +
          (w β + 1) ^ j * (((β i + 1 : ℕ) : ℝ≥0∞) * c β) ≤ _
        rw [hw]
        calc _ = ((∑ i, β i + (t + 1) : ℕ) : ℝ≥0∞) ^ j * ((β i + (β i + 1) : ℕ) : ℝ≥0∞) * c β := by
              push_cast; ring
          _ ≤ ((∑ i, β i + (t + 1) : ℕ) : ℝ≥0∞) ^ j *
                ((2 * (∑ i, β i + (t + 1)) : ℕ) : ℝ≥0∞) * c β := by
              gcongr
              omega
          _ = _ := by push_cast; ring
    _ = 2 * coeffEnergy (j + 1) (t + 1) f := ENNReal.tsum_mul_left

lemma coeffEnergy_coordMulCLM_le (j t : ℕ) (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    coeffEnergy j t (coordMulCLM i f) ≤ 2 * coeffEnergy (j + 1) (t + 1) f :=
  tsum_le_coeffEnergy j t i f _ fun α => by
    rw [hermiteCoeff_coordMulCLM]
    exact (eNorm_add_le _ _).trans_eq (by rw [eNorm_mul, eNorm_mul])

lemma coeffEnergy_coordMomentumCLM_le (j t : ℕ) (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    coeffEnergy j t (coordMomentumCLM i f) ≤ 2 * coeffEnergy (j + 1) (t + 1) f :=
  tsum_le_coeffEnergy j t i f _ fun α => by
    have hI : ‖-Complex.I‖ₑ = 1 := by simp [← ofReal_norm]
    rw [coordMomentumCLM_apply, map_smul, smul_eq_mul, eNorm_mul, hI, one_mul,
      hermiteCoeff_coordDerivCLM]
    exact eNorm_sub_le.trans_eq (by rw [eNorm_mul, eNorm_mul])

lemma coeffEnergy_posMonomial_le (n : ι → ℕ) : ∀ (j t : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)),
    coeffEnergy j t (posMonomial n f) ≤
      2 ^ (∑ i, n i) * coeffEnergy (j + ∑ i, n i) (t + ∑ i, n i) f := by
  induction n using multiIndex_induction with
  | h0 => intro j t f; simp
  | h n i ih =>
    intro j t f
    have hs : ∑ k, (n + Pi.single i 1 : ι → ℕ) k = ∑ k, n k + 1 := by simp [sum_add_distrib]
    rw [posMonomial_add_single, mul_apply_eq_comp, hs]
    refine (coeffEnergy_coordMulCLM_le j t i _).trans ?_
    refine (mul_le_mul_right (ih (j + 1) (t + 1) f) 2).trans_eq ?_
    rw [pow_succ', mul_assoc, show j + 1 + ∑ k, n k = j + (∑ k, n k + 1) by ring,
      show t + 1 + ∑ k, n k = t + (∑ k, n k + 1) by ring]

lemma coeffEnergy_momMonomial_le (n : ι → ℕ) : ∀ (j t : ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)),
    coeffEnergy j t (momMonomial n f) ≤
      2 ^ (∑ i, n i) * coeffEnergy (j + ∑ i, n i) (t + ∑ i, n i) f := by
  induction n using multiIndex_induction with
  | h0 => intro j t f; simp
  | h n i ih =>
    intro j t f
    have hs : ∑ k, (n + Pi.single i 1 : ι → ℕ) k = ∑ k, n k + 1 := by simp [sum_add_distrib]
    rw [momMonomial_add_single, mul_apply_eq_comp, hs]
    refine (coeffEnergy_coordMomentumCLM_le j t i _).trans ?_
    refine (mul_le_mul_right (ih (j + 1) (t + 1) f) 2).trans_eq ?_
    rw [pow_succ', mul_assoc, show j + 1 + ∑ k, n k = j + (∑ k, n k + 1) by ring,
      show t + 1 + ∑ k, n k = t + (∑ k, n k + 1) by ring]

/-- **The bound for monomials**: `‖Xⁿ Pᵐ f‖² ≤ 2^r ∑_α (λ_α + r)^r |c_α(f)|²` with
`r = |n| + |m|` and `λ_α = |α| + dim/2`, that is `‖Xⁿ Pᵐ f‖ ≤ 2^{r/2} ‖(N + r)^{r/2} f‖`. -/
theorem enorm_toLp_monomial_sq_le (n m : ι → ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) {r : ℕ}
    (hr : r = ∑ i, n i + ∑ i, m i) :
    ‖((posMonomial n * momMonomial m) f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι))‖ₑ ^ 2 ≤
      2 ^ r * ∑' α, ENNReal.ofReal ((oscillatorEigenvalue ι α + r) ^ r) *
        ‖hermiteCoeff α f‖ₑ ^ 2 := by
  have h0 : ‖((posMonomial n * momMonomial m) f).toLp 2
      (volume : Measure (EuclideanSpace ℝ ι))‖ₑ ^ 2 =
        coeffEnergy 0 0 ((posMonomial n * momMonomial m) f) := by
    simp [coeffEnergy, tsum_enorm_hermiteCoeff_sq]
  have h1 : coeffEnergy 0 0 ((posMonomial n * momMonomial m) f) ≤ 2 ^ r * coeffEnergy r r f := by
    rw [mul_apply_eq_comp, hr]
    refine (coeffEnergy_posMonomial_le n 0 0 _).trans ?_
    refine (mul_le_mul_right (coeffEnergy_momMonomial_le m _ _ f) _).trans_eq ?_
    rw [← mul_assoc, ← pow_add, zero_add]
  rw [h0]
  refine h1.trans ?_
  gcongr
  refine tsum_le_tsum fun α => ?_
  change _ * _ ≤ _ * _
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  rw [oscillatorEigenvalue]
  push_cast
  have : (0 : ℝ) ≤ Fintype.card ι / 2 := by positivity
  linarith

/-! ### Symmetry -/

omit [DecidableEq ι] in
lemma inner_toLp_eq_integral (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ⟪f.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)), g.toLp 2⟫_ℂ =
      ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp f two_ne_zero volume, coeFn_toLp g two_ne_zero volume] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

omit [DecidableEq ι] in
lemma inner_coordMulCLM (i : ι) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ⟪(coordMulCLM i f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)), g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (coordMulCLM i g).toLp 2⟫_ℂ := by
  simp only [inner_toLp_eq_integral, coordMulCLM_apply, map_mul, Complex.conj_ofReal]
  congr 1
  funext x
  ring

lemma inner_coordMomentumCLM (i : ι) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ⟪(coordMomentumCLM i f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)), g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (coordMomentumCLM i g).toLp 2⟫_ℂ := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have hL : ∀ u v, L u v = starRingEnd ℂ u * v := fun _ _ => by simp [L]
  have hibp := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L
    (EuclideanSpace.single i (1 : ℝ))
  simp only [hL] at hibp
  simp only [inner_toLp_eq_integral, coordMomentumCLM_apply, coordDerivCLM_apply, smul_apply,
    smul_eq_mul, map_mul, map_neg, Complex.conj_I]
  generalize (∂_{EuclideanSpace.single i (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ ι, ℂ)) = f',
    (∂_{EuclideanSpace.single i (1 : ℝ)} g : 𝓢(EuclideanSpace ℝ ι, ℂ)) = g' at *
  have h1 : (fun x => -(-Complex.I) * starRingEnd ℂ (f' x) * g x) =
      fun x => Complex.I * (starRingEnd ℂ (f' x) * g x) := by funext x; ring
  have h2 : (fun x => starRingEnd ℂ (f x) * (-Complex.I * g' x)) =
      fun x => -Complex.I * (starRingEnd ℂ (f x) * g' x) := by funext x; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hibp]
  ring

lemma inner_posMonomial (n : ι → ℕ) : ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
    ⟪(posMonomial n f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)), g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (posMonomial n g).toLp 2⟫_ℂ := by
  induction n using multiIndex_induction with
  | h0 => simp
  | h n i ih =>
    intro f g
    rw [posMonomial_add_single, mul_apply_eq_comp, inner_coordMulCLM, ih, ← mul_apply_eq_comp,
      ← (commute_coordMulCLM_posMonomial i n).eq]

lemma inner_momMonomial (m : ι → ℕ) : ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
    ⟪(momMonomial m f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)), g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (momMonomial m g).toLp 2⟫_ℂ := by
  induction m using multiIndex_induction with
  | h0 => simp
  | h m i ih =>
    intro f g
    rw [momMonomial_add_single, mul_apply_eq_comp, inner_coordMomentumCLM, ih,
      ← mul_apply_eq_comp, ← (commute_coordMomentumCLM_momMonomial i m).eq]

/-- The formal adjoint of `Xⁿ Pᵐ` is `Pᵐ Xⁿ`. -/
theorem inner_posMonomial_mul_momMonomial (n m : ι → ℕ) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ⟪((momMonomial m * posMonomial n) f).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)),
      g.toLp 2⟫_ℂ = ⟪f.toLp 2, ((posMonomial n * momMonomial m) g).toLp 2⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, inner_momMonomial, inner_posMonomial]

/-! ### Ordering -/

/-- The oscillator is `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²)`. -/
theorem oscillatorCLM_eq_sum :
    (oscillatorCLM : 𝓛) = (2⁻¹ : ℂ) • ∑ i, (coordMulCLM i * coordMulCLM i +
      coordMomentumCLM i * coordMomentumCLM i) := by
  rw [oscillatorCLM]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordMomentumCLM, smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
    ← sub_eq_add_neg]
  rfl

variable (ι) in
/-- The span of the ordered monomials `Pᵐ Xⁿ`. -/
def orderedSpan : Submodule ℂ 𝓛 :=
  Submodule.span ℂ (Set.range fun q : (ι → ℕ) × (ι → ℕ) => momMonomial q.1 * posMonomial q.2)

lemma momMonomial_mul_posMonomial_mem (m n : ι → ℕ) :
    momMonomial m * posMonomial n ∈ orderedSpan ι :=
  Submodule.subset_span ⟨(m, n), rfl⟩

lemma coordMomentumCLM_mul_mem (i : ι) {A : 𝓛} (hA : A ∈ orderedSpan ι) :
    coordMomentumCLM i * A ∈ orderedSpan ι := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨⟨m, n⟩, rfl⟩ := h
    dsimp only
    rw [← mul_assoc, ← momMonomial_add_single]
    exact momMonomial_mul_posMonomial_mem _ _
  | zero => simp
  | add A B _ _ hA hB => rw [mul_add]; exact add_mem hA hB
  | smul c A _ hA => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hA

/-- `Xᵢ Pᵐ = Pᵐ Xᵢ + B`, with `B` such that every `B Xⁿ` is a combination of ordered monomials. -/
lemma exists_coordMulCLM_mul_momMonomial (i : ι) (m : ι → ℕ) :
    ∃ B : 𝓛, coordMulCLM i * momMonomial m = momMonomial m * coordMulCLM i + B ∧
      ∀ n, B * posMonomial n ∈ orderedSpan ι := by
  induction m using multiIndex_induction with
  | h0 => exact ⟨0, by simp, by simp⟩
  | h m j ih =>
    obtain ⟨B, hB, hBn⟩ := ih
    refine ⟨coordMomentumCLM j * B + (if i = j then Complex.I else 0) • momMonomial m, ?_,
      fun n => ?_⟩
    · rw [momMonomial_add_single, ← mul_assoc, coordMulCLM_mul_coordMomentumCLM, add_mul,
        mul_assoc, hB, smul_mul_assoc, one_mul, mul_add, mul_assoc, add_assoc]
    · rw [add_mul, mul_assoc, smul_mul_assoc]
      exact add_mem (coordMomentumCLM_mul_mem j (hBn n))
        (Submodule.smul_mem _ _ (momMonomial_mul_posMonomial_mem _ _))

lemma coordMulCLM_mul_mem (i : ι) {A : 𝓛} (hA : A ∈ orderedSpan ι) :
    coordMulCLM i * A ∈ orderedSpan ι := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨⟨m, n⟩, rfl⟩ := h
    obtain ⟨B, hB, hBn⟩ := exists_coordMulCLM_mul_momMonomial i m
    dsimp only
    rw [← mul_assoc, hB, add_mul, mul_assoc, ← posMonomial_add_single]
    exact add_mem (momMonomial_mul_posMonomial_mem _ _) (hBn n)
  | zero => simp
  | add A B _ _ hA hB => rw [mul_add]; exact add_mem hA hB
  | smul c A _ hA => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hA

/-- **The powers of the oscillator are linear combinations of ordered monomials** `Pᵐ Xⁿ`. -/
theorem oscillatorCLM_pow_mem_span (k : ℕ) : (oscillatorCLM ^ k : 𝓛) ∈ orderedSpan ι := by
  induction k with
  | zero => simpa using momMonomial_mul_posMonomial_mem (0 : ι → ℕ) 0
  | succ k ih =>
    rw [pow_succ', oscillatorCLM_eq_sum, smul_mul_assoc, sum_mul, ← oscillatorCLM_eq_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_mem (coordMulCLM_mul_mem i (coordMulCLM_mul_mem i ih))
      (coordMomentumCLM_mul_mem i (coordMomentumCLM_mul_mem i ih))

end SchwartzMap
