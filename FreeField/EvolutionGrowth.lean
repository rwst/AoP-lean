/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorWords
public import FreeField.FieldDynamics

/-!
# The growth bound for the time evolution of the free massive scalar field

Eq. (4) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`): for every `k` there is a number `C_k`, which depends only on `k`
and on `ħ/(m c ℓ)`, with

`‖Dᵏ U(t) ψ‖ ≤ C_k (1 + c |t| / ℓ)²ᵏ ‖Dᵏ ψ‖` for every `ψ ∈ V`.

It has the same power of `D` on both sides, and the number of particles is not limited. As in
`FixedTime`, lengths are in units of `ℓ`.

**The proof.** By `norm_fockOp_pow_gamma_le` it is enough to prove the bound for one particle, with
`h` in place of `D`. The norm `‖hᵏ f‖` is equivalent to the sum of the norms of all products of at
most `2k` factors `ℓ pᵢ/ħ` and `xᵢ/ℓ`, applied to `f`. The momenta do not change, and
`xᵢ e^{-iωt} f = e^{-iωt} (xᵢ + t vᵢ) f` with the velocity `v`. So every factor `xᵢ` gives at most
one factor `c |t|`, if the `uᵢ = vᵢ/c` are bounded for these norms. This follows by induction from

`x_j uᵢ = uᵢ x_j + i (δᵢⱼ w - uᵢ uⱼ w)`, `x_j w = w x_j - i uⱼ w²` with `w = ħ c / E(p)`,

because `|uᵢ| ≤ 1` and `w ≤ ħ/(|m| c)`. The note uses that the derivatives of all orders of `v/c`
are bounded.

## Main definitions

* `particleLetter ħ`: the operators `pᵢ/ħ` and `xᵢ = iħ ∂/∂pᵢ` on the functions of the momentum;
* `speedOp c m i`, `waveOp c m ħ`: the operators `uᵢ = vᵢ/c` and `w = ħ c / E(p)`.

## Main results

* `exists_words_evolution_le`: the bound for one particle and the products of `pᵢ/ħ` and `xᵢ`;
* `exists_oneParticleBound_evolution`: `‖hᵏ e^{-iωt} f‖ ≤ C_k (1 + c |t|)²ᵏ ‖hᵏ f‖`;
* `exists_norm_fieldEvolution_le`: **Eq. (4)**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Relativity FourierTransform
open scoped InnerProductSpace SchwartzMap LineDeriv ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

variable {n : ℕ} {c m ħ : ℝ}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions of the momentum. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-! ### One particle: the operators `v/c` and `ħ c / E` -/

/-- The operators `pᵢ/ħ` and `xᵢ = iħ ∂/∂pᵢ` on the functions of the momentum. -/
def particleLetter (n : ℕ) (ħ : ℝ) :
    Fin n ⊕ Fin n → Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  Sum.elim (fun i => (ħ : ℂ)⁻¹ • posOpN n i) (positionOp n ħ)

/-- The operator `uᵢ = vᵢ/c = c pᵢ/E(p)`: the velocity in units of the speed of light. -/
def speedOp (n : ℕ) (c m : ℝ) (i : Fin n) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (c : ℂ)⁻¹ • velocityOp n c m i

/-- The operator `w = ħ c / E(p)`. For a particle at rest this is the length `ħ/(m c)`. -/
def waveOp (n : ℕ) (c m ħ : ℝ) : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (c : ℂ) • (omegaPow n c m ħ (-1)).toLinearMap

lemma speedOp_apply (hc : 0 < c) (hm : m ≠ 0) (i : Fin n) (f : 𝓢ₙ)
    (p : EuclideanSpace ℝ (Fin n)) :
    speedOp n c m i f p = ((c * p i * (energy c m p)⁻¹ : ℝ) : ℂ) * f p := by
  change (c : ℂ)⁻¹ * velocityOp n c m i f p = _
  rw [velocityOp_apply hc hm, velocity, PiLp.smul_apply, smul_eq_mul]
  have h1 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  push_cast
  field_simp

lemma waveOp_apply (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (f : 𝓢ₙ)
    (p : EuclideanSpace ℝ (Fin n)) :
    waveOp n c m ħ f p = ((ħ * c * (energy c m p)⁻¹ : ℝ) : ℂ) * f p := by
  change (c : ℂ) * omegaPow n c m ħ (-1) f p = _
  rw [omegaPow_apply hc hm hħ, Real.rpow_neg_one, frequency, inv_div]
  push_cast
  ring

/-- `xⱼ (g f) = g (xⱼ f) + iħ (∂g/∂pⱼ) f`, for the multiplication by a function `g`. -/
lemma positionOp_mul {g : EuclideanSpace ℝ (Fin n) → ℝ} {f F : 𝓢ₙ} (hF : ∀ p, F p = g p * f p)
    (j : Fin n) {p : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hL : HasFDerivAt g L p) :
    positionOp n ħ j F p = g p * positionOp n ħ j f p + I * (ħ * L (unitVec n j) : ℝ) * f p := by
  have h1 : (F : EuclideanSpace ℝ (Fin n) → ℂ) = fun p => (g p : ℂ) * f p := funext hF
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp p hL).mul (f.hasFDerivAt (x := p))
  rw [positionOp_apply, h1]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ => I * ħ * L (unitVec n j))
    h2.fderiv).trans ?_
  rw [positionOp_apply]
  change I * ħ * ((g p : ℂ) * fderiv ℝ f p (unitVec n j) + f p * ((L (unitVec n j) : ℝ) : ℂ)) = _
  push_cast
  ring

lemma hasFDerivAt_inv_energy (hc : 0 < c) (hm : m ≠ 0) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) => (energy c m q)⁻¹)
      ((-(energy c m p ^ 2)⁻¹) • innerSL ℝ (velocity c m p)) p :=
  (hasDerivAt_inv (energy_pos hc hm p).ne').comp_hasFDerivAt p (hasFDerivAt_energy hc hm p)

lemma innerSL_unitVec (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    innerSL ℝ v (unitVec n j) = v j := by
  simp [unitVec, EuclideanSpace.inner_single_right]

/-- `xⱼ w = w xⱼ - i uⱼ w²`. -/
lemma positionOp_waveOp (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (j : Fin n) (f : 𝓢ₙ) :
    positionOp n ħ j (waveOp n c m ħ f) = waveOp n c m ħ (positionOp n ħ j f) -
      I • speedOp n c m j (waveOp n c m ħ (waveOp n c m ħ f)) := by
  ext p
  have h1 := (hasFDerivAt_inv_energy hc hm p).const_mul (ħ * c)
  rw [positionOp_mul (waveOp_apply hc hm hħ f) j h1]
  change _ = waveOp n c m ħ (positionOp n ħ j f) p -
    I * speedOp n c m j (waveOp n c m ħ (waveOp n c m ħ f)) p
  rw [speedOp_apply hc hm]
  simp only [waveOp_apply hc hm hħ, smul_apply, smul_eq_mul, innerSL_unitVec, velocity,
    PiLp.smul_apply]
  push_cast
  ring

/-- `xⱼ uᵢ = uᵢ xⱼ + i (δᵢⱼ w - uᵢ uⱼ w)`. -/
lemma positionOp_speedOp (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (i j : Fin n) (f : 𝓢ₙ) :
    positionOp n ħ j (speedOp n c m i f) = speedOp n c m i (positionOp n ħ j f) +
      I • ((if j = i then waveOp n c m ħ f else 0) -
        speedOp n c m i (speedOp n c m j (waveOp n c m ħ f))) := by
  ext p
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) => c * q i)
      (c • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) p :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.const_mul c
  have h1 := h0.mul (hasFDerivAt_inv_energy hc hm p)
  rw [positionOp_mul (speedOp_apply hc hm i f) j h1]
  change _ = speedOp n c m i (positionOp n ħ j f) p +
    I * ((if j = i then waveOp n c m ħ f else 0 : 𝓢ₙ) p -
      speedOp n c m i (speedOp n c m j (waveOp n c m ħ f)) p)
  have h2 : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (unitVec n j) =
      if j = i then 1 else 0 := by
    simp [unitVec, eq_comm]
  have h3 : (if j = i then waveOp n c m ħ f else 0 : 𝓢ₙ) p =
      ((if j = i then 1 else 0 : ℝ) : ℂ) * waveOp n c m ħ f p := by
    split_ifs <;> simp
  rw [h3]
  simp only [speedOp_apply hc hm, waveOp_apply hc hm hħ, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, innerSL_unitVec, velocity, PiLp.smul_apply, h2]
  push_cast
  ring

/-- A multiplication by a function with values in `[-M, M]` is bounded by `M`. -/
lemma l2Seminorm_mul_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {f F : 𝓢ₙ}
    (hF : ∀ p, F p = g p * f p) {M : ℝ} (hg : ∀ p, |g p| ≤ M) :
    l2Seminorm (Fin n) F ≤ M * l2Seminorm (Fin n) f := by
  change ‖F.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ≤
    M * ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [F.coeFn_toLp two_ne_zero volume, f.coeFn_toLp two_ne_zero volume] with p h1 h2
  rw [h1, h2, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hg p) (norm_nonneg _)

lemma l2Seminorm_speedOp_le (hc : 0 < c) (hm : m ≠ 0) (i : Fin n) (f : 𝓢ₙ) :
    l2Seminorm (Fin n) (speedOp n c m i f) ≤ 1 * l2Seminorm (Fin n) f := by
  refine l2Seminorm_mul_le (speedOp_apply hc hm i f) fun p => ?_
  have h1 := (norm_velocity_lt hc hm p).le
  have h2 : |velocity c m p i| ≤ c := (PiLp.norm_apply_le (velocity c m p) i).trans h1
  have h3 : c * p i * (energy c m p)⁻¹ = c⁻¹ * velocity c m p i := by
    rw [velocity, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]
  exact h2

lemma l2Seminorm_waveOp_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (f : 𝓢ₙ) :
    l2Seminorm (Fin n) (waveOp n c m ħ f) ≤ ħ / (|m| * c) * l2Seminorm (Fin n) f := by
  refine l2Seminorm_mul_le (waveOp_apply hc hm hħ f) fun p => ?_
  have h0 := energy_pos hc hm p
  have hm' : 0 < |m| := abs_pos.2 hm
  have h1 : |m| * c ^ 2 ≤ energy c m p := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : (|m| * c ^ 2) ^ 2 = m ^ 2 * c ^ 4 := by rw [mul_pow, sq_abs]; ring
    rw [h2]
    exact le_add_of_nonneg_left (by positivity)
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ h0 (by positivity)]
  calc ħ * c * (|m| * c) = ħ * (|m| * c ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hħ.le

/-- **The growth bound for one particle**, for the products of at most `K` factors `pᵢ/ħ` and `xᵢ`:
the constant depends only on `K`, the dimension and the length `ħ/(|m| c)`. -/
theorem exists_words_evolution_le (n K : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c m ħ : ℝ}, 0 < c → m ≠ 0 → 0 < ħ → ħ / (|m| * c) ≤ L →
      ∀ (t : ℝ) (f : 𝓢ₙ), (l2Seminorm (Fin n)).words (particleLetter n ħ) K
        (evolutionCLM n c m ħ t f) ≤
          C * (1 + c * |t|) ^ K * (l2Seminorm (Fin n)).words (particleLetter n ħ) K f := by
  choose B hB1 hB using fun k => Seminorm.exists_words_velocity_le (ι := Fin n)
    (l2Seminorm (Fin n)) k (le_max_left 1 L)
  obtain ⟨C, hC, h⟩ := Seminorm.words_evolution_le (κ := Fin n ⊕ Fin n) (V := 𝓢ₙ) (𝕜 := ℂ) B K
  refine ⟨C, hC, fun {c m ħ} hc hm hħ hL t f => ?_⟩
  have h1 := h (l2Seminorm (Fin n)) (particleLetter n ħ)
    (Sum.elim (fun _ => 0) (speedOp n c m)) (evolutionCLM n c m ħ t).toLinearMap (c * t)
    (fun f => (norm_evolutionCLM hc hm t f).le) (fun k j f => ?_) (fun j f => ?_) f
  · rwa [abs_mul, abs_of_pos hc] at h1
  · rcases j with j | j
    · change (l2Seminorm (Fin n)).words _ k 0 ≤ _
      rw [map_zero]
      exact mul_nonneg (zero_le_one.trans (hB1 k)) (apply_nonneg _ _)
    · refine (hB k (particleLetter n ħ) (speedOp n c m) (waveOp n c m ħ) I (by simp)
        (fun i f => (l2Seminorm_speedOp_le hc hm i f).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (apply_nonneg _ _)))
        (fun f => (l2Seminorm_waveOp_le hc hm hħ f).trans (mul_le_mul_of_nonneg_right
          (hL.trans (le_max_right _ _)) (apply_nonneg _ _)))
        (fun i j f => ?_) (fun j f => ?_) (fun i j f => positionOp_speedOp hc hm hħ i j f)
        (fun j f => positionOp_waveOp hc hm hħ j f)).1 j f
      · change (ħ : ℂ)⁻¹ • posOpN n j _ = speedOp n c m i ((ħ : ℂ)⁻¹ • posOpN n j f)
        rw [map_smul]
        congr 1
        ext p
        rw [posOpN_apply, speedOp_apply hc hm, speedOp_apply hc hm, posOpN_apply]
        ring
      · change (ħ : ℂ)⁻¹ • posOpN n j _ = waveOp n c m ħ ((ħ : ℂ)⁻¹ • posOpN n j f)
        rw [map_smul]
        congr 1
        ext p
        rw [posOpN_apply, waveOp_apply hc hm hħ, waveOp_apply hc hm hħ, posOpN_apply]
        ring
  · rcases j with j | j
    · change (ħ : ℂ)⁻¹ • posOpN n j (evolutionCLM n c m ħ t f) =
        evolutionCLM n c m ħ t ((ħ : ℂ)⁻¹ • posOpN n j f + ((c * t : ℝ) : ℂ) • 0)
      rw [smul_zero, add_zero, posOpN_evolution hc hm, map_smul]
    · change positionOp n ħ j (evolutionCLM n c m ħ t f) =
        evolutionCLM n c m ħ t (positionOp n ħ j f +
          ((c * t : ℝ) : ℂ) • (c : ℂ)⁻¹ • velocityOp n c m j f)
      have h2 : ((c * t : ℝ) : ℂ) * (c : ℂ)⁻¹ = t := by
        have h3 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
        push_cast
        field_simp
      rw [positionOp_evolution hc hm hħ.ne', smul_smul, h2]

/-! ### Functions of the position, and the modes -/

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the position, or of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- The multiplication by `xⱼ` is `iħ ∂/∂pⱼ` on the functions of the momentum. -/
lemma positionOp_toMomentum (hħ : 0 < ħ) (j : Fin 3) (g : 𝓢₃) :
    positionOp 3 ħ j (toMomentum hħ g) = toMomentum hħ (coordMulCLM j g) := by
  have ha : (2 * Real.pi * ħ) ≠ 0 := by positivity
  set a := 2 * Real.pi * ħ with ha'
  set s : ℂ := ((a ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) with hs
  have hin : (inner ℝ · (unitVec 3 j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (unitVec 3 j)).hasTemperateGrowth
  ext p
  set G : 𝓢₃ := 𝓕 g with hG
  have h1 : (toMomentum hħ g : EuclideanSpace ℝ (Fin 3) → ℂ) = fun p => s * G (a⁻¹ • p) :=
    funext (toMomentum_apply hħ g)
  have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => s * G (a⁻¹ • p))
      (s • (fderiv ℝ G (a⁻¹ • p)).comp
        (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) p :=
    (HasFDerivAt.comp p (G.hasFDerivAt (x := a⁻¹ • p))
      ((hasFDerivAt_id p).const_smul a⁻¹)).const_mul s
  have h3 : fderiv ℝ G (a⁻¹ • p) (unitVec 3 j) =
      -(2 * Real.pi * I) * 𝓕 (coordMulCLM j g) (a⁻¹ • p) := by
    have h4 : smulLeftCLM ℂ (inner ℝ · (unitVec 3 j)) g = coordMulCLM j g := by
      ext x
      rw [smulLeftCLM_apply_apply hin, coordMulCLM_apply]
      simp [unitVec, EuclideanSpace.inner_single_right]
    rw [← lineDerivOp_apply_eq_fderiv, hG, lineDerivOp_fourier_eq, h4,
      FourierTransform.fourier_smul]
    rfl
  rw [positionOp_apply, h1, toMomentum_apply]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => I * ħ * L (unitVec 3 j))
    h2.fderiv).trans ?_
  have h5 : (s • (fderiv ℝ G (a⁻¹ • p)).comp
      (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) (unitVec 3 j) =
        s * ((a : ℂ)⁻¹ * fderiv ℝ G (a⁻¹ • p) (unitVec 3 j)) := by
    change s * fderiv ℝ G (a⁻¹ • p) (a⁻¹ • unitVec 3 j) = _
    rw [map_smul, Complex.real_smul, ofReal_inv]
  simp only [h5, h3]
  have h6 : (a : ℂ) = 2 * Real.pi * ħ := by rw [ha']; push_cast; rfl
  have h7 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have h8 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize 𝓕 (coordMulCLM j g) (a⁻¹ • p) = x
  rw [h6]
  field_simp
  linear_combination (-(s * x)) * I_sq

/-- The momentum `pⱼ/ħ` is `-i ∂/∂xⱼ` on the functions of the position. -/
lemma momentum_toMomentum (hħ : 0 < ħ) (j : Fin 3) (g : 𝓢₃) :
    (ħ : ℂ)⁻¹ • posOpN 3 j (toMomentum hħ g) = -I • toMomentum hħ (coordDerivCLM j g) := by
  have hin : (inner ℝ · (unitVec 3 j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (unitVec 3 j)).hasTemperateGrowth
  ext p
  change (ħ : ℂ)⁻¹ * posOpN 3 j (toMomentum hħ g) p = -I * toMomentum hħ (coordDerivCLM j g) p
  have h1 : 𝓕 (coordDerivCLM j g) ((2 * Real.pi * ħ)⁻¹ • p) =
      (2 * Real.pi * I) * (((2 * Real.pi * ħ)⁻¹ * p j : ℝ) * 𝓕 g ((2 * Real.pi * ħ)⁻¹ • p)) := by
    have h2 : coordDerivCLM j g = ∂_{unitVec 3 j} g := rfl
    rw [h2, fourier_lineDerivOp_eq]
    change (2 * Real.pi * I) * smulLeftCLM ℂ (inner ℝ · (unitVec 3 j)) (𝓕 g) _ = _
    rw [smulLeftCLM_apply_apply hin]
    simp [unitVec, EuclideanSpace.inner_single_right]
  rw [posOpN_apply, toMomentum_apply, toMomentum_apply, h1]
  generalize 𝓕 g ((2 * Real.pi * ħ)⁻¹ • p) = x
  generalize (((2 * Real.pi * ħ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) = y
  have h7 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have h8 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (y * p j * x) * I_sq

/-- The products of `pᵢ/ħ` and `xᵢ` have the same norms on the functions of the momentum and on
those of the position. -/
lemma words_toMomentum (hħ : 0 < ħ) (K : ℕ) (g : 𝓢₃) :
    (l2Seminorm (Fin 3)).words (particleLetter 3 ħ) K (toMomentum hħ g) =
      (l2Seminorm (Fin 3)).words oscillatorLetter K g := by
  rw [← Seminorm.words_comp_equiv (Equiv.sumComm (Fin 3) (Fin 3))]
  refine Seminorm.words_transport (T := (toMomentum hħ).toLinearMap) (fun f => ?_)
    (z := Sum.elim (fun _ => 1) fun _ => -I) (fun j => ?_) (fun j f => ?_) K g
  · have h2 := inner_toMomentum hħ f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h2)
  · rcases j with j | j <;> simp
  · rcases j with j | j
    · exact (positionOp_toMomentum hħ j f).trans (one_smul _ _).symm
    · exact momentum_toMomentum hħ j f

/-- `‖hᵏ f‖ = 2ᵏ ‖Nᵏ g‖` for the amplitudes `f` of the function `g` in the modes, where `N = h/2` is
the count operator. -/
lemma norm_modeValue_pow (k : ℕ) (g : 𝓢₃) :
    ‖diagonalInclusion modeValue ((diagonalOp modeValue ^ k) (toOneParticle g))‖ =
      2 ^ k * oscillatorSeminorm (Fin 3) k g := by
  have h0 : 0 ≤ oscillatorSeminorm (Fin 3) k g := apply_nonneg _ _
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  refine (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 ?_
  rw [← enorm_sq_eq_ofReal, enorm_sq_diagonalOp_pow modeValue_nonneg, mul_pow,
    ENNReal.ofReal_mul (by positivity), ← tsum_eigenvalue_pow_mul_enorm_hermiteCoeff_sq,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun α => ?_
  rw [coeff_toOneParticle, modeValue_eq, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← pow_mul, mul_comm k 2]

/-- **Eq. (4) for one particle**: `‖hᵏ e^{-iωt} f‖ ≤ C_k (1 + c |t|)²ᵏ ‖hᵏ f‖`, where `C_k` depends
only on `k` and on `ħ/(|m| c)`, in units of the length `ℓ` in `h`. -/
theorem exists_oneParticleBound_evolution (k : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c m ħ : ℝ} (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ), ħ / (|m| * c) ≤ L →
      ∀ t : ℝ, OneParticleBound modeValue modeValue
        (groupEquiv (oneEvolution hc hm hħ) t).toLinearIsometry k k (C * (1 + c * |t|) ^ (2 * k)) :=
    by
  obtain ⟨C, hC, h⟩ := exists_words_evolution_le 3 (2 * k) L
  obtain ⟨D, hD, h'⟩ := exists_words_le_oscillatorSeminorm (Fin 3) k
  refine ⟨C * D, by positivity, fun {c m ħ} hc hm hħ hL t f f' hf' => ?_⟩
  obtain ⟨g, rfl⟩ := bijective_toOneParticle.surjective f
  obtain ⟨g', rfl⟩ := bijective_toOneParticle.surjective f'
  -- the functions of the momentum
  have h1 : toMomentum hħ g' = evolutionCLM 3 c m ħ t (toMomentum hħ g) := by
    refine SchwartzMap.injective_toLp two_ne_zero volume ?_
    have h2 : schwartzInclusion 3 (fromModes hħ (toOneParticle g')) =
        evolution 3 hc hm ħ t (schwartzInclusion 3 (fromModes hħ (toOneParticle g))) := by
      rw [schwartzInclusion_fromModes, hf', schwartzInclusion_fromModes]
      exact (modesIsometry hħ).apply_symm_apply _
    rw [fromModes_toOneParticle, fromModes_toOneParticle, ← toLp_evolutionCLM hc hm] at h2
    exact h2
  have h0 : 0 ≤ 1 + c * |t| := by positivity
  rw [norm_modeValue_pow, norm_modeValue_pow]
  calc 2 ^ k * oscillatorSeminorm (Fin 3) k g'
      ≤ 2 ^ k * (l2Seminorm (Fin 3)).words oscillatorLetter (2 * k) g' :=
        mul_le_mul_of_nonneg_left (oscillatorSeminorm_le_words k g') (by positivity)
    _ ≤ 2 ^ k * (C * (1 + c * |t|) ^ (2 * k) *
          (l2Seminorm (Fin 3)).words oscillatorLetter (2 * k) g) := by
        rw [← words_toMomentum hħ, ← words_toMomentum hħ, h1]
        exact mul_le_mul_of_nonneg_left (h hc hm hħ hL t _) (by positivity)
    _ ≤ 2 ^ k * (C * (1 + c * |t|) ^ (2 * k) * (D * oscillatorSeminorm (Fin 3) k g)) := by
        gcongr
        exact h' g
    _ = _ := by ring

/-! ### The field -/

/-- **Theorem 5 (1), Eq. (4) of the note**: `‖Dᵏ U(t) ψ‖ ≤ C_k (1 + c |t|)²ᵏ ‖Dᵏ ψ‖` for every
`ψ ∈ V` and every time `t`, where `C_k` depends only on `k` and on `ħ/(|m| c)`. Lengths are in units
of the length `ℓ` in `h`. The number of particles is not limited. -/
theorem exists_norm_fieldEvolution_le : ∃ C : ℕ → ℝ → ℝ, ∀ (k : ℕ) {c m ħ : ℝ} (hc : 0 < c)
    (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) (ψ φ : FockSpace modeValue),
      incl modeValue φ = fieldEvolution hc hm hħ t (incl modeValue ψ) →
        ‖incl modeValue ((fockOp modeValue ^ k) φ)‖ ≤ C k (ħ / (|m| * c)) *
          (1 + c * |t|) ^ (2 * k) * ‖incl modeValue ((fockOp modeValue ^ k) ψ)‖ := by
  choose C hC h using exists_oneParticleBound_evolution
  refine ⟨fun k L => if k = 0 then 1 else C k L, fun k {c m ħ} hc hm hħ t ψ φ hφ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · beta_reduce
    rw [ite_eq_left rfl, mul_zero, pow_zero, pow_zero, one_mul, one_mul, one_apply_eq_self,
      one_apply_eq_self, hφ]
    exact ((groupEquiv (fieldEvolution hc hm hħ) t).norm_map _).le
  · beta_reduce
    rw [ite_eq_right hk.ne']
    have h0 : 0 ≤ C k (ħ / (|m| * c)) := hC _ _
    refine norm_fockOp_pow_gamma_le hk le_rfl (by positivity)
      ((isControlledAction_oneEvolution hc hm hħ).exists_eq t) (h k _ hc hm hħ le_rfl t) hφ

end QuantumEnsembles.FreeField
