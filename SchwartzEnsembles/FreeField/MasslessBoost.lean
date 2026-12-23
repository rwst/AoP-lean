/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.MasslessEvolution

/-!
# The boosts of a massless particle leave the Schwartz space

Proposition 11 (2) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`), and its consequence for the field, a part of Proposition 11 (3).

A Lorentz transformation `Λ` that does not reverse the time acts on the states of one massless
particle by `(u(Λ) f)(p) = (|q|/|p|)^{1/2} f(q)`, where `(|q|, q) = Λ⁻¹ (|p|, p)`. Let `f ∈ 𝒮` be a
state with `f̂(0) ≠ 0`, and let `Λ⁰₀ = cosh η ≠ 1`: `Λ` is not a rotation. Then the mean of
`h = p²/ħ² + x²` in the state `u(Λ) f` is finite, and the mean of `h²` is infinite.

**The proof.** `u(Λ)` is the limit of the Lorentz transformations for a mass `m → 0`. The
derivatives of these functions are at most `C / |p|` near `p = 0`, uniformly in `m`, and `1/|p|` is
square integrable. This gives the finite mean of `h`. If the mean of `h²` were finite, `u(Λ) f`
would be continuous (`exists_continuous_of_modeMean_two`). But near `p = 0` it is `f̂(0)` times the square
root of `|q|/|p|`, which depends on the direction of `p`. So it has a jump at `p = 0`.

## Main definitions

* `boostFactor Λ p`: the square root of `|q|/|p|`;
* `masslessLorentz Λ`: the operator `u(Λ)` on `L²(ℝ³)`, a linear isometry;
* `oneMasslessLorentz`: the same for the amplitudes in the modes.

## Main results

* `masslessLorentz_schwartz`: the formula for `u(Λ) f`;
* `modeMean_one_oneMasslessLorentz_ne_top`: the mean of `h` is finite;
* `modeMean_two_oneMasslessLorentz_eq_top`: **the mean of `h²` is infinite**;
* `not_mapsTo_fock_masslessLorentz`, `not_mapsTo_whiteNoise_masslessLorentz`: **the boosts of the
  massless field do not map `V` to `V`, nor `V_G` to `V_G`.**
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity Matrix
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {μ ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The momenta. -/
local notation "𝓔" => EuclideanSpace ℝ (Fin 3)

/-! ### Bounds that are uniform in the mass -/

/-- The sum of the absolute values of the entries of a matrix. -/
def entrySum (M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : ℝ := ∑ a, ∑ b, |M a b|

lemma entrySum_nonneg (M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mulVec_fourMomentum_le (M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) (p : 𝓔)
    (a : Fin 1 ⊕ Fin 3) : (M *ᵥ fourMomentum μ p) a ≤ entrySum M * energyMomentum μ p := by
  have h1 : ∀ b, |fourMomentum μ p b| ≤ energyMomentum μ p := fun b => by
    rcases b with b | b
    · rw [fourMomentum_inl, abs_of_nonneg (energyMomentum_nonneg p)]
    · exact (PiLp.norm_apply_le p b).trans (norm_le_energyMomentum p)
  have h2 : (M *ᵥ fourMomentum μ p) a ≤ (∑ b, |M a b|) * energyMomentum μ p := by
    rw [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 b) (abs_nonneg _)
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (energyMomentum_nonneg p))
  exact Finset.single_le_sum (f := fun a => ∑ b, |M a b|)
    (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-- A bound for the entries of `Λ` and of `Λ⁻¹`. -/
def boostBound (Λ : orthochronous 3) : ℝ := 1 + entrySum (Λ⁻¹).1.1 + entrySum Λ.1.1

variable (Λ : orthochronous 3)

lemma one_le_boostBound : 1 ≤ boostBound Λ := by
  have := entrySum_nonneg (Λ⁻¹).1.1
  have := entrySum_nonneg Λ.1.1
  rw [boostBound]
  linarith

set_option quotPrecheck false in
/-- The momentum `q` with `P(q) = Λ⁻¹ P(p)`. -/
local notation "q_[" μ "]" => boostMomentum μ (Λ⁻¹).1.1

lemma energyMomentum_boost_le (p : 𝓔) :
    energyMomentum μ (q_[μ] p) ≤ boostBound Λ * energyMomentum μ p := by
  rw [energyMomentum_boostMomentum (Λ⁻¹).2]
  refine (mulVec_fourMomentum_le _ p _).trans
    (mul_le_mul_of_nonneg_right ?_ (energyMomentum_nonneg p))
  have := entrySum_nonneg Λ.1.1
  rw [boostBound]
  linarith

lemma boostMomentum_boost (p : 𝓔) : boostMomentum μ Λ.1.1 (q_[μ] p) = p :=
  (lorentzEquiv μ Λ).left_inv p

lemma energyMomentum_le_boost (p : 𝓔) :
    energyMomentum μ p ≤ boostBound Λ * energyMomentum μ (q_[μ] p) := by
  conv_lhs => rw [← boostMomentum_boost Λ p, energyMomentum_boostMomentum Λ.2]
  refine (mulVec_fourMomentum_le _ _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (energyMomentum_nonneg _))
  have := entrySum_nonneg (Λ⁻¹).1.1
  rw [boostBound]
  linarith

/-- For a mass with `|μ| ≤ 1`, a function that falls off in `q` falls off in `p`. -/
lemma inv_pow_boost_le (hμ : |μ| ≤ 1) (k : ℕ) (p : 𝓔) :
    ((1 + ‖q_[μ] p‖) ^ k)⁻¹ ≤ (2 * boostBound Λ) ^ k * ((1 + ‖p‖) ^ k)⁻¹ := by
  have hR := one_le_boostBound Λ
  have h1 : 1 + ‖p‖ ≤ 2 * boostBound Λ * (1 + ‖q_[μ] p‖) := by
    have h2 := (norm_le_energyMomentum (μ := μ) p).trans (energyMomentum_le_boost Λ p)
    have h3 := (energyMomentum_le (μ := μ) (q_[μ] p)).trans (add_le_add_right hμ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hR)
    have h5 := norm_nonneg (q_[μ] p)
    nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
    mul_comm (1 + ‖q_[μ] p‖)]
  exact pow_le_pow_left₀ (by positivity) h1 k

/-- The square root of `E(q)/E(p)`. -/
def boostFactor (μ : ℝ) (Λ : orthochronous 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(energyMomentum μ (boostMomentum μ (Λ⁻¹).1.1 p) / energyMomentum μ p)

lemma boostFactor_nonneg (p : 𝓔) : 0 ≤ boostFactor μ Λ p := Real.sqrt_nonneg _

lemma boostFactor_le (p : 𝓔) : boostFactor μ Λ p ≤ boostBound Λ := by
  have hR := one_le_boostBound Λ
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  refine (div_le_of_le_mul₀ (energyMomentum_nonneg p) (by linarith)
    (energyMomentum_boost_le Λ p)).trans ?_
  nlinarith

lemma boostFactor_pos (hμ : μ ≠ 0) (p : 𝓔) : 0 < boostFactor μ Λ p :=
  Real.sqrt_pos.2 (div_pos (energyMomentum_pos hμ _) (energyMomentum_pos hμ p))

lemma inv_boostFactor_le (hμ : μ ≠ 0) (p : 𝓔) : (boostFactor μ Λ p)⁻¹ ≤ boostBound Λ := by
  have hR := one_le_boostBound Λ
  have hp := energyMomentum_pos hμ p
  have hq := energyMomentum_pos hμ (q_[μ] p)
  rw [boostFactor, ← Real.sqrt_inv, inv_div]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  refine (div_le_of_le_mul₀ hq.le (by linarith) (energyMomentum_le_boost Λ p)).trans ?_
  nlinarith

/-- The derivative of the change of variable is bounded by the entries of `Λ⁻¹`. -/
lemma norm_boostMatrix_unitVec_le (hμ : μ ≠ 0) (p : 𝓔) (i : Fin 3) :
    ‖toEuclideanLin (boostMatrix μ (Λ⁻¹).1.1 p) (unitVec 3 i)‖ ≤ boostBound Λ := by
  set N := (Λ⁻¹).1.1
  set b := toEuclideanLin (boostMatrix μ N p) (unitVec 3 i)
  have hb : ∀ k, b k = N (.inr k) (.inl 0) * (p i / energyMomentum μ p) + N (.inr k) (.inr i) :=
    fun k => by
      change (boostMatrix μ N p *ᵥ (unitVec 3 i).ofLp) k = _
      have h1 : (unitVec 3 i).ofLp = Pi.single i 1 := by
        funext j
        simp [unitVec, PiLp.single_apply, Pi.single_apply]
      rw [h1, mulVec_single_one, col_apply, boostMatrix, of_apply]
  have hp := energyMomentum_pos hμ p
  have h2 : |p i / energyMomentum μ p| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact (PiLp.norm_apply_le p i).trans (norm_le_energyMomentum p)
  have h3 : ‖b‖ ≤ ∑ k, |b k| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun k _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
  have h4 : ∀ k, |b k| ≤ ∑ a, |N (.inr k) a| := fun k => by
    rw [hb, Fintype.sum_sum_type]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, Finset.univ_unique, Finset.sum_singleton]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    · exact Finset.single_le_sum (f := fun j => |N (.inr k) (.inr j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h5 : ∑ k : Fin 3, ∑ a, |N (.inr k) a| ≤ entrySum N := by
    rw [entrySum, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _)
  have := entrySum_nonneg Λ.1.1
  rw [boostBound]
  linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k]

/-- **The derivative after a boost is at most `C/|p|` near `p = 0`**, uniformly in the mass. -/
lemma norm_positionOp_lorentzCLE_le (hμ : μ ≠ 0) (hħ : 0 < ħ) (i : Fin 3) (f : 𝓢₃) {p : 𝓔}
    (hp0 : p ≠ 0) : ‖positionOp 3 ħ i (lorentzCLE hμ Λ f) p‖ ≤
      ħ * (boostBound Λ ^ 2 * (‖p‖⁻¹ * ‖f (q_[μ] p)‖ + ‖fderiv ℝ f (q_[μ] p)‖)) := by
  set R := boostBound Λ with hRdef
  have hR : 1 ≤ R := one_le_boostBound Λ
  set q := q_[μ] p with hq
  set b := toEuclideanLin (boostMatrix μ (Λ⁻¹).1.1 p) (unitVec 3 i) with hbdef
  have hb : ‖b‖ ≤ R := norm_boostMatrix_unitVec_le Λ hμ p i
  have hEp := energyMomentum_pos hμ p
  have hEq := energyMomentum_pos hμ q
  -- the derivatives along the line `p + r eᵢ`
  have hline : HasDerivAt (fun r : ℝ => p + r • unitVec 3 i) (unitVec 3 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec 3 i)).const_add p
  have h0 : p = p + (0 : ℝ) • unitVec 3 i := by rw [zero_smul, add_zero]
  have hqd : HasDerivAt (fun r : ℝ => q_[μ] (p + r • unitVec 3 i)) b 0 :=
    (hasFDerivAt_boostMomentum hμ (Λ⁻¹).1.1 p).comp_hasDerivAt_of_eq 0 hline h0
  have hq0 : q = q_[μ] (p + (0 : ℝ) • unitVec 3 i) := by rw [← h0]
  set a₁ := (energyMomentum μ q)⁻¹ * ⟪q, b⟫_ℝ with ha₁
  set a₂ := (energyMomentum μ p)⁻¹ * ⟪p, unitVec 3 i⟫_ℝ with ha₂
  have h1 : HasDerivAt (fun r : ℝ => energyMomentum μ (q_[μ] (p + r • unitVec 3 i))) a₁ 0 :=
    (hasFDerivAt_energyMomentum hμ q).comp_hasDerivAt_of_eq 0 hqd hq0
  have h2 : HasDerivAt (fun r : ℝ => energyMomentum μ (p + r • unitVec 3 i)) a₂ 0 :=
    (hasFDerivAt_energyMomentum hμ p).comp_hasDerivAt_of_eq 0 hline h0
  have ha₁' : |a₁| ≤ R := by
    rw [ha₁, abs_mul, abs_inv, abs_of_pos hEq, inv_mul_le_iff₀ hEq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_energyMomentum q) hb
      (norm_nonneg _) hEq.le)
  have ha₂' : |a₂| ≤ 1 := by
    rw [ha₂, abs_mul, abs_inv, abs_of_pos hEp, inv_mul_le_iff₀ hEp]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_energyMomentum p) ?_
      (norm_nonneg _) hEp.le)
    rw [unitVec, EuclideanSpace.single, PiLp.norm_single, norm_one]
  clear_value a₁ a₂
  set κ' := (a₁ * energyMomentum μ p - energyMomentum μ q * a₂) / energyMomentum μ p ^ 2 with hκ'
  have h3 : HasDerivAt (fun r : ℝ => boostFactor μ Λ (p + r • unitVec 3 i))
      (κ' / (2 * boostFactor μ Λ p)) 0 := by
    have h4 := (h1.div h2 (by rw [← h0]; exact hEp.ne')).sqrt
      (by rw [Pi.div_apply, ← h0]; exact (div_pos hEq hEp).ne')
    simp only [Pi.div_apply, ← h0] at h4
    exact h4
  have hκ : |κ'| ≤ 2 * R * ‖p‖⁻¹ := by
    have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have h4 : |a₁ * energyMomentum μ p - energyMomentum μ q * a₂| ≤
        2 * R * energyMomentum μ p := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hEp, abs_of_pos hEq]
      have h5 := mul_le_mul_of_nonneg_right ha₁' hEp.le
      have h6 : energyMomentum μ q * |a₂| ≤ R * energyMomentum μ p :=
        (mul_le_of_le_one_right hEq.le ha₂').trans (energyMomentum_boost_le Λ p)
      linarith
    rw [hκ', abs_div, abs_of_pos (pow_pos hEp 2), div_le_iff₀ (pow_pos hEp 2)]
    refine h4.trans ?_
    have h5 := norm_le_energyMomentum (μ := μ) p
    have h6 : 1 ≤ ‖p‖⁻¹ * energyMomentum μ p := by
      rw [inv_mul_eq_div]
      exact (one_le_div hn).2 h5
    calc 2 * R * energyMomentum μ p = 2 * R * energyMomentum μ p * 1 := (mul_one _).symm
      _ ≤ 2 * R * energyMomentum μ p * (‖p‖⁻¹ * energyMomentum μ p) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  -- the derivative of the product
  have h4 : HasDerivAt (fun r : ℝ => lorentzCLE hμ Λ f (p + r • unitVec 3 i))
      (((κ' / (2 * boostFactor μ Λ p) : ℝ) : ℂ) * f q +
        (boostFactor μ Λ p : ℂ) * fderiv ℝ f q b) 0 := by
    have h5 := h3.ofReal_comp.mul ((f.hasFDerivAt (x := q)).comp_hasDerivAt_of_eq 0 hqd hq0)
    simp only [Function.comp_apply, ← h0] at h5
    refine h5.congr_of_eventuallyEq (.of_forall fun r => ?_)
    exact lorentzCLE_apply hμ Λ f _
  have h5 := ((lorentzCLE hμ Λ f).hasFDerivAt (x := p)).comp_hasDerivAt_of_eq 0 hline h0
  rw [positionOp_apply, h5.unique h4, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hħ.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hħ.le
  have hs := boostFactor_pos Λ hμ p
  have h6 : ‖((κ' / (2 * boostFactor μ Λ p) : ℝ) : ℂ) * f q‖ ≤ R ^ 2 * (‖p‖⁻¹ * ‖f q‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * boostFactor μ Λ p), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h7 := inv_boostFactor_le Λ hμ p
    calc |κ'| / (2 * boostFactor μ Λ p) = |κ'| / 2 * (boostFactor μ Λ p)⁻¹ := by
          field_simp
      _ ≤ (R * ‖p‖⁻¹) * R := by
          refine mul_le_mul (by linarith) h7 (by positivity) (by positivity)
      _ = _ := by ring
  have h7 : ‖(boostFactor μ Λ p : ℂ) * fderiv ℝ f q b‖ ≤ R ^ 2 * ‖fderiv ℝ f q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc _ ≤ R * (‖fderiv ℝ f q‖ * R) := mul_le_mul (boostFactor_le Λ p)
          (((fderiv ℝ f q).le_opNorm b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
          (norm_nonneg _) (by linarith)
      _ = _ := by ring
  rw [mul_add]
  exact add_le_add h6 h7

/-! ### The Lorentz transformations of a massless particle -/

/-- The function `(|q|/|p|)^{1/2} f(q)`. -/
def boostFun (Λ : orthochronous 3) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (boostFactor 0 Λ p : ℂ) * f (boostMomentum 0 (Λ⁻¹).1.1 p)

lemma continuous_energyMomentum_uncurry :
    Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) => energyMomentum x.1 x.2 := by
  unfold energyMomentum
  fun_prop

lemma continuous_boostMomentum_uncurry (M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) => boostMomentum x.1 M x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h1 : (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (M *ᵥ fourMomentum x.1 x.2) (.inr i)) =
      fun x => M (.inr i) (.inl 0) * energyMomentum x.1 x.2 +
        ∑ k, M (.inr i) (.inr k) * x.2 k := funext fun x => boostMomentum_apply M x.2 i
  rw [h1]
  have := continuous_energyMomentum_uncurry
  fun_prop

/-- `u(Λ) f` is continuous in the mass and in the momentum, except at `m = 0`, `p = 0`. -/
lemma continuousAt_boost (f : 𝓢₃) {p : 𝓔} (hp : p ≠ 0) :
    ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (boostFactor x.1 Λ x.2 : ℂ) * f (boostMomentum x.1 (Λ⁻¹).1.1 x.2)) (0, p) := by
  have h1 := continuous_boostMomentum_uncurry (Λ⁻¹).1.1
  have h2 := continuous_energyMomentum_uncurry
  have h3 : energyMomentum 0 p ≠ 0 :=
    ((norm_pos_iff.2 hp).trans_le (norm_le_energyMomentum p)).ne'
  have h4 : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
      energyMomentum x.1 (boostMomentum x.1 (Λ⁻¹).1.1 x.2) := by
    have h5 := h2.comp (continuous_fst.prodMk h1)
    exact h5
  have h5 : ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => boostFactor x.1 Λ x.2)
      (0, p) := by
    have h7 := (h4.continuousAt (x := ((0 : ℝ), p))).div₀ h2.continuousAt h3
    have h8 := h7.sqrt
    exact h8
  have h6 : ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (boostFactor x.1 Λ x.2 : ℂ))
      (0, p) := Complex.continuous_ofReal.continuousAt.comp h5
  have h7 : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
      f (boostMomentum x.1 (Λ⁻¹).1.1 x.2) := f.continuous.comp h1
  exact h6.fun_mul h7.continuousAt

lemma tendsto_lorentzCLE (f : 𝓢₃) {p : 𝓔} (hp : p ≠ 0) :
    Tendsto (fun n => lorentzCLE (smallMass_pos n).ne' Λ f p) atTop (𝓝 (boostFun Λ f p)) := by
  have h1 : Tendsto (fun n => (smallMass n, p)) atTop (𝓝 ((0 : ℝ), p)) :=
    tendsto_smallMass.prodMk_nhds tendsto_const_nhds
  have h2 := (continuousAt_boost Λ f hp).tendsto.comp h1
  refine h2.congr fun n => ?_
  rw [lorentzCLE_apply]
  rfl

lemma ae_ne_zero : ∀ᵐ p : EuclideanSpace ℝ (Fin 3), p ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton 0)

lemma abs_smallMass_le (n : ℕ) : |smallMass n| ≤ 1 := by
  rw [abs_of_pos (smallMass_pos n), smallMass]
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))

/-- `|u(Λ) f(p)| ≤ A/(1 + |p|)ᵏ`, uniformly in the mass. -/
lemma exists_boost_le (f : 𝓢₃) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ μ : ℝ, |μ| ≤ 1 → ∀ p : 𝓔,
    ‖(boostFactor μ Λ p : ℂ) * f (q_[μ] p)‖ ≤ A * ((1 + ‖p‖) ^ k)⁻¹ := by
  obtain ⟨A, hA, h⟩ := exists_norm_le_inv_pow f k
  have hR := one_le_boostBound Λ
  refine ⟨boostBound Λ * (A * (2 * boostBound Λ) ^ k), by positivity, fun μ hμ p => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boostFactor_nonneg Λ p), mul_assoc,
    mul_assoc]
  refine mul_le_mul (boostFactor_le Λ p) ((h _).trans ?_) (norm_nonneg _) (by linarith)
  exact mul_le_mul_of_nonneg_left (inv_pow_boost_le Λ hμ k p) hA

lemma measurable_boostFun (f : 𝓢₃) : Measurable (boostFun Λ f) := by
  have h0 : Continuous fun p : 𝓔 => ((0 : ℝ), p) := by fun_prop
  have h1 : Continuous fun p : 𝓔 => boostMomentum 0 (Λ⁻¹).1.1 p := by
    have h2 := (continuous_boostMomentum_uncurry (Λ⁻¹).1.1).comp h0
    exact h2
  have h2 : Continuous fun p : 𝓔 => energyMomentum 0 p := by
    have h3 := continuous_energyMomentum_uncurry.comp h0
    exact h3
  have h3 : Measurable (boostFactor 0 Λ) := by
    have h4 : Continuous fun p : 𝓔 => energyMomentum 0 (boostMomentum 0 (Λ⁻¹).1.1 p) := h2.comp h1
    have h5 := (h4.measurable.fun_div h2.measurable).sqrt
    exact h5
  have h4 : Measurable fun p : 𝓔 => (boostFactor 0 Λ p : ℂ) := Complex.measurable_ofReal.comp h3
  have h5 : Continuous fun p : 𝓔 => f (boostMomentum 0 (Λ⁻¹).1.1 p) := f.continuous.comp h1
  exact h4.fun_mul h5.measurable

lemma memLp_boostFun (f : 𝓢₃) : MemLp (boostFun Λ f) 2 volume := by
  obtain ⟨A, hA, h⟩ := exists_boost_le Λ f 3
  have hm := (measurable_boostFun Λ f).aestronglyMeasurable (μ := volume)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine (integrable_decayWeight_sq.const_mul (A ^ 2)).mono' (hm.norm.pow 2)
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((h 0 (by simp) p).trans
    (mul_le_mul_of_nonneg_left (inv_pow_le_decayWeight p) hA)) 2

/-- The Lorentz transformation of a massless particle, on `𝓢(ℝ³)`. -/
def boostSchwartz (Λ : orthochronous 3) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →ₗ[ℂ] L2 (Fin 3) where
  toFun f := (memLp_boostFun Λ f).toLp
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_boostFun Λ (f + g)).coeFn_toLp, (memLp_boostFun Λ f).coeFn_toLp,
      (memLp_boostFun Λ g).coeFn_toLp, Lp.coeFn_add (memLp_boostFun Λ f).toLp
        (memLp_boostFun Λ g).toLp] with p h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    exact mul_add _ _ _
  map_smul' z f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_boostFun Λ (z • f)).coeFn_toLp, (memLp_boostFun Λ f).coeFn_toLp,
      Lp.coeFn_smul z (memLp_boostFun Λ f).toLp] with p h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
    exact mul_left_comm _ _ _

/-- The transformation preserves the norm, since it does so for every mass `m > 0`. -/
lemma norm_boostSchwartz (f : 𝓢₃) : ‖boostSchwartz Λ f‖ = ‖schwartzInclusion 3 f‖ := by
  obtain ⟨A, hA, h⟩ := exists_boost_le Λ f 3
  have h1 : Tendsto (fun n => ∫ p, ‖lorentzCLE (smallMass_pos n).ne' Λ f p‖ ^ 2) atTop
      (𝓝 (∫ p, ‖boostFun Λ f p‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => A ^ 2 * decayWeight p ^ 2)
      (fun n => ((lorentzCLE _ Λ f).continuous.norm.pow 2).aestronglyMeasurable)
      (integrable_decayWeight_sq.const_mul _) (fun n => .of_forall fun p => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, lorentzCLE_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) ((h _ (abs_smallMass_le n) p).trans
        (mul_le_mul_of_nonneg_left (inv_pow_le_decayWeight p) hA)) 2
    · filter_upwards [ae_ne_zero] with p hp
      exact (tendsto_lorentzCLE Λ f hp).norm.pow 2
  simp only [← norm_sq_eq_integral, norm_lorentzCLE] at h1
  have h2 : ‖boostSchwartz Λ f‖ ^ 2 = ∫ p, ‖boostFun Λ f p‖ ^ 2 := by
    rw [L2.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_boostFun Λ f).coeFn_toLp] with p hp
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp
  rw [← tendsto_nhds_unique tendsto_const_nhds h1] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The Lorentz transformation `u(Λ)` of a massless particle**, on `L²(ℝ³)`. -/
def masslessLorentz (Λ : orthochronous 3) : L2 (Fin 3) →ₗᵢ[ℂ] L2 (Fin 3) :=
  (boostSchwartz Λ).extendOfIsometry (e := schwartzInclusion 3)
    (isStateSpace_schwartz 3 one_ne_zero).denseRange (norm_boostSchwartz Λ)

/-- **`(u(Λ) f)(p) = (|q|/|p|)^{1/2} f(q)`** with `(|q|, q) = Λ⁻¹ (|p|, p)`. -/
theorem masslessLorentz_schwartz (f : 𝓢₃) :
    masslessLorentz Λ (schwartzInclusion 3 f) =ᵐ[volume] boostFun Λ f := by
  rw [masslessLorentz, LinearMap.extendOfIsometry_eq]
  exact (memLp_boostFun Λ f).coeFn_toLp

/-- The Lorentz transformation of a massless particle, for the amplitudes in the modes. -/
def oneMasslessLorentz (hħ : 0 < ħ) (Λ : orthochronous 3) :
    ℓ²(Fin 3 → ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ) :=
  (modesIsometry hħ).symm.toLinearIsometry.comp
    ((masslessLorentz Λ).comp (modesIsometry hħ).toLinearIsometry)

lemma oneMasslessLorentz_apply (hħ : 0 < ħ) (f : OneParticle modeValue) :
    oneMasslessLorentz hħ Λ (diagonalInclusion modeValue f) =
      (modesIsometry hħ).symm (masslessLorentz Λ (schwartzInclusion 3 (fromModes hħ f))) := by
  rw [schwartzInclusion_fromModes]
  rfl

/-! ### The means -/

/-- **Proposition 11 (2), first part: the mean of `h` stays finite** after a Lorentz transformation
of a massless particle. -/
theorem modeMean_one_oneMasslessLorentz_ne_top (hħ : 0 < ħ) (f : OneParticle modeValue) :
    modeMean 1 (oneMasslessLorentz hħ Λ (diagonalInclusion modeValue f)) ≠ ⊤ := by
  rw [oneMasslessLorentz_apply]
  set g := fromModes hħ f
  have hR := one_le_boostBound Λ
  set R := boostBound Λ
  obtain ⟨A, hA, h⟩ := exists_boost_le Λ g 4
  obtain ⟨A₀, hA₀, h0⟩ := exists_norm_le_inv_pow g 3
  obtain ⟨A₁, hA₁, h1⟩ := exists_norm_le_inv_pow (fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ g) 3
  set K := ħ * (R ^ 2 * ((2 * R) ^ 3 * A₀ + (2 * R) ^ 3 * A₁)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine modeMean_one_ne_top_of_le hħ (G := fun n => lorentzCLE (smallMass_pos n).ne' Λ g)
    (A := A + K) (B := A) (fun n p => ?_) ?_ (fun n i p hp => ?_) (fun n i p hp => ?_)
  · rw [lorentzCLE_apply]
    refine (h _ (abs_smallMass_le n) p).trans (mul_le_of_le_one_right hA (inv_le_one_of_one_le₀ ?_))
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg p))
  · filter_upwards [masslessLorentz_schwartz Λ g, ae_ne_zero] with p hp hp0
    rw [hp]
    exact tendsto_lorentzCLE Λ g hp0
  · rw [posOpN_apply, lorentzCLE_apply, norm_mul, Complex.norm_real]
    have h2 : ‖p i‖ ≤ 1 + ‖p‖ := (PiLp.norm_apply_le p i).trans (le_add_of_nonneg_left zero_le_one)
    calc _ ≤ (1 + ‖p‖) * (A * ((1 + ‖p‖) ^ 4)⁻¹) :=
          mul_le_mul h2 (h _ (abs_smallMass_le n) p) (norm_nonneg _) (by positivity)
      _ = A * ((1 + ‖p‖) ^ 3)⁻¹ := by field_simp
      _ ≤ (A + K) * decayWeight p := mul_le_mul (le_add_of_nonneg_right hK0)
          (inv_pow_le_decayWeight p) (by positivity) (by positivity)
  · refine (norm_positionOp_lorentzCLE_le Λ (smallMass_pos n).ne' hħ i g hp).trans ?_
    set q := q_[smallMass n] p
    have h2 := inv_pow_boost_le Λ (abs_smallMass_le n) 3 p
    have h3 : ‖p‖⁻¹ * ‖g q‖ ≤ (2 * R) ^ 3 * A₀ * decayWeight p := by
      calc _ ≤ ‖p‖⁻¹ * (A₀ * ((2 * R) ^ 3 * ((1 + ‖p‖) ^ 3)⁻¹)) :=
            mul_le_mul_of_nonneg_left ((h0 q).trans (mul_le_mul_of_nonneg_left h2 hA₀))
              (by positivity)
        _ = (2 * R) ^ 3 * A₀ * (‖p‖⁻¹ * ((1 + ‖p‖) ^ 3)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_mul_inv_pow_le_decayWeight p) (by positivity)
    have h4 : ‖fderiv ℝ g q‖ ≤ (2 * R) ^ 3 * A₁ * decayWeight p := by
      calc _ ≤ A₁ * ((2 * R) ^ 3 * ((1 + ‖p‖) ^ 3)⁻¹) :=
            (h1 q).trans (mul_le_mul_of_nonneg_left h2 hA₁)
        _ = (2 * R) ^ 3 * A₁ * ((1 + ‖p‖) ^ 3)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_pow_le_decayWeight p) (by positivity)
    calc _ ≤ ħ * (R ^ 2 * ((2 * R) ^ 3 * A₀ * decayWeight p +
          (2 * R) ^ 3 * A₁ * decayWeight p)) := by
          gcongr
      _ = K * decayWeight p := by rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (decayWeight_nonneg p)

/-- If `|q|/|p|` does not depend on the direction of `p`, then `Λ` is a rotation. -/
lemma eq_one_of_boostFactor_eq {a : ℝ} (h : ∀ p : 𝓔, p ≠ 0 → boostFactor 0 Λ p = a) :
    Λ.1.1 (.inl 0) (.inl 0) = 1 := by
  set N := (Λ⁻¹).1.1 with hN
  have hN0 : N (.inl 0) (.inl 0) = Λ.1.1 (.inl 0) (.inl 0) := by
    change minkowskiMatrix.dual Λ.1.1 (.inl 0) (.inl 0) = _
    rw [minkowskiMatrix.dual_apply, minkowskiMatrix.inl_0_inl_0, one_mul, mul_one]
  -- the value for the momentum `r e_k`, where `r = ±1`
  have h1 : ∀ (k : Fin 3) (r : ℝ), |r| = 1 →
      N (.inl 0) (.inl 0) + r * N (.inl 0) (.inr k) = a ^ 2 :=
    fun k r hr => by
      set p : 𝓔 := EuclideanSpace.single k r
      have hn : ‖p‖ = 1 := by 
        exact (PiLp.norm_single (p := 2) (β := fun _ : Fin 3 => ℝ) k r).trans hr
      have hE : energyMomentum 0 p = 1 := by
        rw [energyMomentum, hn]
        norm_num
      have hp : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
      have h2 : energyMomentum 0 (boostMomentum 0 N p) =
          N (.inl 0) (.inl 0) + r * N (.inl 0) (.inr k) := by
        rw [energyMomentum_boostMomentum (Λ⁻¹).2, mulVec, dotProduct, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          fourMomentum_inl, fourMomentum_inr, hE, mul_one]
        congr 1
        rw [Finset.sum_eq_single k]
        · rw [mul_comm]
          simp [p, hN]
        · intro j _ hj
          simp [p, hj]
        · simp
      rw [← h2, ← h p hp, boostFactor, hE, div_one, Real.sq_sqrt (energyMomentum_nonneg _)]
  have h2 : ∀ k, N (.inl 0) (.inr k) = 0 := fun k => by
    have h3 := h1 k 1 (by norm_num)
    have h4 := h1 k (-1) (by norm_num)
    linarith
  -- `(Λ⁰₀)² = 1 + ∑ₖ (Λ⁰ₖ)²`
  have h3 : N (.inl 0) (.inl 0) ^ 2 = 1 + ∑ k, N (.inl 0) (.inr k) ^ 2 := by
    have h4 := mulVec_sq_sub (LorentzGroup.transpose (Λ⁻¹).1) (Pi.single (.inl 0) 1)
    simp only [LorentzGroup.transpose_val, mulVec_single_one, col_apply, transpose_apply] at h4
    simp at h4
    change N (.inl 0) (.inl 0) ^ 2 - ∑ k, N (.inl 0) (.inr k) ^ 2 = 1 at h4
    linarith
  simp only [h2, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at h3
  have h4 : 0 ≤ Λ.1.1 (.inl 0) (.inl 0) := Λ.2
  rw [hN0] at h3
  nlinarith

/-- **Proposition 11 (2), second part: the mean of `h²` is infinite** after a Lorentz transformation
with `Λ⁰₀ ≠ 1`, for a massless particle in a state `f ∈ 𝒮` with `f̂(0) ≠ 0`. For a boost with the
rapidity `η` it is `Λ⁰₀ = cosh η`. -/
theorem modeMean_two_oneMasslessLorentz_eq_top (hħ : 0 < ħ)
    (hΛ : Λ.1.1 (.inl 0) (.inl 0) ≠ 1) {f : OneParticle modeValue} (hf : fromModes hħ f 0 ≠ 0) :
    modeMean 2 (oneMasslessLorentz hħ Λ (diagonalInclusion modeValue f)) = ⊤ := by
  by_contra hfin
  obtain ⟨G, hG, hae⟩ := exists_continuous_of_modeMean_two hħ hfin
  rw [oneMasslessLorentz_apply, LinearIsometryEquiv.apply_symm_apply] at hae
  set g := fromModes hħ f
  -- the two functions agree away from `p = 0`
  have h1 : Set.EqOn G (boostFun Λ g) {0}ᶜ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      (ae_restrict_of_ae (hae.symm.trans (masslessLorentz_schwartz Λ g)))
      isOpen_compl_singleton hG.continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_boost Λ g hp).comp (f := fun p => ((0 : ℝ), p))
      (continuous_const.prodMk continuous_id).continuousAt
  -- the limit at `p = 0` along a ray
  have hE : ∀ (r : ℝ) (p : 𝓔), 0 < r → energyMomentum 0 (r • p) = r * energyMomentum 0 p :=
    fun r p hr => by
      have h2 : ∀ p : 𝓔, energyMomentum 0 p = ‖p‖ := fun p => by
        rw [energyMomentum, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
      rw [h2, h2, norm_smul, Real.norm_of_nonneg hr.le]
  have hq : ∀ (r : ℝ) (p : 𝓔), 0 < r →
      boostMomentum 0 (Λ⁻¹).1.1 (r • p) = r • boostMomentum 0 (Λ⁻¹).1.1 p := fun r p hr => by
    ext i
    rw [PiLp.smul_apply, boostMomentum_apply, boostMomentum_apply, hE r p hr, smul_eq_mul, mul_add,
      Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul]
      ring
  have h2 : ∀ p : 𝓔, p ≠ 0 → G 0 = (boostFactor 0 Λ p : ℂ) * g 0 := fun p hp => by
    have h3 : Tendsto (fun r : ℝ => G (r • p)) (𝓝[>] 0) (𝓝 (G 0)) := by
      have h4 : Continuous fun r : ℝ => G (r • p) := by fun_prop
      have h5 := h4.tendsto 0
      rw [zero_smul] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun r : ℝ => (boostFactor 0 Λ p : ℂ) *
        g (r • boostMomentum 0 (Λ⁻¹).1.1 p)) (𝓝[>] 0) (𝓝 ((boostFactor 0 Λ p : ℂ) * g 0)) := by
      have h5 : Continuous fun r : ℝ => (boostFactor 0 Λ p : ℂ) *
          g (r • boostMomentum 0 (Λ⁻¹).1.1 p) := by
        have := g.continuous
        fun_prop
      have h6 := h5.tendsto 0
      rw [zero_smul] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h3.congr' ?_) h4
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    rw [h1 (smul_ne_zero hr0.ne' hp : r • p ∈ ({0}ᶜ : Set 𝓔)), boostFun, hq r p hr0, boostFactor,
      hq r p hr0, hE r _ hr0, hE r p hr0, mul_div_mul_left _ _ hr0.ne']
    rfl
  refine hΛ (eq_one_of_boostFactor_eq Λ (a := (G 0 / g 0).re) fun p hp => ?_)
  rw [h2 p hp, mul_div_cancel_right₀ _ hf, ofReal_re]

/-! ### The field -/

/-- **The boosts of a massless particle do not map `𝒮` to `𝒮`.** -/
theorem not_mapsOneParticle_masslessLorentz (hħ : 0 < ħ) (hΛ : Λ.1.1 (.inl 0) (.inl 0) ≠ 1) :
    ¬ MapsOneParticle modeValue modeValue (oneMasslessLorentz hħ Λ) := fun h => by
  obtain ⟨f, hf⟩ := exists_fromModes_zero_ne_zero hħ
  obtain ⟨f', hf'⟩ := h f
  refine modeMean_ne_top 2 f' ?_
  change modeMean 2 (diagonalInclusion modeValue f') = ⊤
  rw [hf']
  exact modeMean_two_oneMasslessLorentz_eq_top Λ hħ hΛ hf

/-- **Proposition 11 (3): the boosts of the massless field do not map `V` to `V`.** -/
theorem not_mapsTo_fock_masslessLorentz (hħ : 0 < ħ) (hΛ : Λ.1.1 (.inl 0) (.inl 0) ≠ 1) :
    ¬ ∀ ψ : FockSpace modeValue, ∃ φ : FockSpace modeValue,
      incl modeValue φ = gamma (oneMasslessLorentz hħ Λ) (incl modeValue ψ) :=
  fun h => not_mapsOneParticle_masslessLorentz Λ hħ hΛ (gamma_mapsTo_fock_iff.1 h)

/-- **Proposition 11 (3): the boosts of the massless field do not map `V_G` to `V_G`.** -/
theorem not_mapsTo_whiteNoise_masslessLorentz (hħ : 0 < ħ) (hΛ : Λ.1.1 (.inl 0) (.inl 0) ≠ 1) :
    ¬ ∀ ψ : WhiteNoiseSpace modeValue, ∃ φ : WhiteNoiseSpace modeValue,
      inclG modeValue φ = gamma (oneMasslessLorentz hħ Λ) (inclG modeValue ψ) :=
  fun h => not_mapsOneParticle_masslessLorentz Λ hħ hΛ (gamma_mapsTo_whiteNoise_iff.1 h)

end QuantumEnsembles.FreeField
