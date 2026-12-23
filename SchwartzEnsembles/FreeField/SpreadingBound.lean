/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.MasslessEvolution
public import SchwartzEnsembles.FreeField.ParticleMeans
public import SchwartzEnsembles.FreeField.SpacetimeField

/-!
# The mean of `D` grows at most with the speed of light

The second bound in Eq. (6) of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`, Proposition 6). For every ensemble `ρ` over `V`, with the average
number `N̄` of particles and `ρ_t = U(t) ρ U(t)†`,

`E[D|ρ_t]^{1/2} ≤ E[D|ρ]^{1/2} + c |t| N̄^{1/2}`,

where lengths are in units of the length `ℓ` in `h`. The mass can be zero, a part of Proposition 11
(3): for a massless field the mean of `D` stays finite, although `U(t)` does not map `V` to `V`.

**The proof.** For one particle it is the speed limit `sqrt_oscillatorMean_evolution_le`, and for
`m = 0` the limit of small masses. In the form

`⟨h⟩_t ≤ (1 + δ) ⟨h⟩ + (1 + 1/δ) (c t)² ‖f‖²` for all `δ > 0`

it is a bound by a sum over the modes, which holds for the field too (`sumPow_gamma_le`). The mean
over an ensemble is a sum with positive weights, and the best `δ` gives the bound above. The note
uses the triangle inequality for all particles together instead.

## Main definitions

* `numberMean ρ`: the average number of particles `N̄ ∈ [0, ∞]`.

## Main results

* `energy_gammaEquiv_conj_le`: the bound for `Γ(u)`, from a bound for one particle;
* `energy_fieldEvolution_le`: **Proposition 6, the bound for `D`**, for a mass `m ≠ 0`;
* `energy_masslessEvolution_le`: **the same for the mass `0`**.
-/

open Complex Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles Finsupp
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

/-! ### From one particle to the field -/

section General

variable {ι : Type u} [Countable ι] {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

/-- The average number of particles, `∑ₙ (∑ᵢ nᵢ) ⟨n|ρ|n⟩`. -/
def numberMean (ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)) : ℝ≥0∞ :=
  QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fun n => (n.degree : ℝ)) ρ

/-- The assumption for one particle: `⟨h⟩` in the state `u f` is at most
`(1 + δ) ⟨h⟩ + (1 + 1/δ) a² ‖f‖²` for all `δ > 0`. This says that its square root grows at most by
`a ‖f‖`. -/
def SpreadsAtMost (h : ι → ℝ) (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ)) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ f : ℓ²(ι, ℂ), ∑' j, ENNReal.ofReal (h j) * ‖u f j‖ₑ ^ 2 ≤
    ENNReal.ofReal (1 + δ) * ∑' j, ENNReal.ofReal (h j) * ‖f j‖ₑ ^ 2 +
      ENNReal.ofReal ((1 + δ⁻¹) * a ^ 2) * ‖f‖ₑ ^ 2

variable {u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ)} {a : ℝ}

omit [Countable ι] [IsBoundedBelow h] in
private lemma weight_shift (s t : ℝ) (n : ι →₀ ℕ) :
    weight (fun j => s * h j + t) n = s * weight h n + t * n.degree := by
  rw [weight_eq_sum_support, weight_eq_sum_support, degree_apply, Finset.mul_sum, Nat.cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The bound for the field, in a state of `V`. -/
lemma SpreadsAtMost.tsum_gamma_le (hu : SpreadsAtMost h u a) {δ : ℝ} (hδ : 0 < δ)
    (ψ : FockSpace h) :
    ∑' n, ENNReal.ofReal (fockValue h n) * ‖gamma u (incl h ψ) n‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 + δ) * ∑' n, ENNReal.ofReal (fockValue h n) * ‖incl h ψ n‖ₑ ^ 2 +
        ENNReal.ofReal ((1 + δ⁻¹) * a ^ 2) *
          ∑' n : ι →₀ ℕ, ENNReal.ofReal (n.degree : ℝ) * ‖incl h ψ n‖ₑ ^ 2 := by
  have h0 : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have hs : 0 ≤ 1 + δ := by linarith
  have ht : 0 ≤ (1 + δ⁻¹) * a ^ 2 := by positivity
  have h1 := sumPow_gamma_le u (w := fun j => (1 + δ) * h j + (1 + δ⁻¹) * a ^ 2) (w' := h)
    (fun j => add_nonneg (mul_nonneg hs (h0 j)) ht) h0 (c := 1) (K := 1) (fun s hs1 hs2 f => by
      obtain rfl : s = 1 := le_antisymm hs2 hs1
      simp only [pow_one, one_mul]
      refine (hu δ hδ f).trans (le_of_eq ?_)
      rw [enorm_sq_eq_tsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun j => ?_
      rw [ENNReal.ofReal_add (mul_nonneg hs (h0 j)) ht, ENNReal.ofReal_mul hs]
      ring) (toNumber h ψ)
  have h2 : inclN ι (toNumber h ψ) = incl h ψ := diagonalInclusion_diagonalMap _ ψ
  have h3 : coeff (toNumber h ψ) = incl h ψ := funext (coeff_diagonalMap _ ψ)
  rw [h2, h3, one_pow, one_mul, sumPow, sumPow] at h1
  simp only [pow_one] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun n => ?_
  rw [weight_shift, ENNReal.ofReal_add (mul_nonneg hs (fockValue_nonneg n))
    (mul_nonneg ht (Nat.cast_nonneg _)), ENNReal.ofReal_mul hs, ENNReal.ofReal_mul ht]
  ring

/-- If `x ≤ (1 + δ) y² + (1 + 1/δ) z²` for all `δ > 0`, then `x ≤ (y + z)²`. -/
lemma le_add_sq_of_forall {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx : ∀ δ : ℝ, 0 < δ → x ≤ (1 + δ) * y ^ 2 + (1 + δ⁻¹) * z ^ 2) : x ≤ (y + z) ^ 2 := by
  have h1 : ∀ ε : ℝ, 0 < ε → x ≤ (y + ε + (z + ε)) ^ 2 := fun ε hε => by
    have hy' : 0 < y + ε := by linarith
    have hz' : 0 < z + ε := by linarith
    refine (hx ((z + ε) / (y + ε)) (div_pos hz' hy')).trans ?_
    have h2 : (1 + (z + ε) / (y + ε)) * y ^ 2 + (1 + ((z + ε) / (y + ε))⁻¹) * z ^ 2 ≤
        (1 + (z + ε) / (y + ε)) * (y + ε) ^ 2 + (1 + ((z + ε) / (y + ε))⁻¹) * (z + ε) ^ 2 := by
      gcongr <;> linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : Tendsto (fun ε : ℝ => (y + ε + (z + ε)) ^ 2) (𝓝[>] 0) (𝓝 ((y + 0 + (z + 0)) ^ 2)) :=
    ((by fun_prop : Continuous fun ε : ℝ => (y + ε + (z + ε)) ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [add_zero, add_zero] at h2
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h1 ε hε)

variable {ρ : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ)}

lemma energy_fockValue_ne_top (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h) ρ ≠ ⊤ := by
  rw [(energy_one_eq_moment hρ).2]
  exact ENNReal.ofReal_ne_top

/-- The average number of particles is finite. -/
lemma numberMean_ne_top (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    numberMean ρ ≠ ⊤ := by
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c⁻¹))
    (energy_fockValue_ne_top hρ)) ?_
  rw [numberMean, QuantumMechanics.energy, QuantumMechanics.energy, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (p := c⁻¹) (q := fockValue h n) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [le_inv_mul_iff₀ hc]
  exact mul_degree_le_fockValue hj n

/-- **From one particle to the ensembles of the field.** If the root of the mean of `h` grows at
most by `a ‖f‖` under `u`, then `E[D|Γ(u) ρ Γ(u)†]^{1/2} ≤ E[D|ρ]^{1/2} + a N̄^{1/2}` for every ensemble
`ρ` over `V`. -/
theorem energy_gammaEquiv_conj_le {u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)} (ha : 0 ≤ a)
    (hu : SpreadsAtMost h u.toLinearIsometry a) (hρ : IsEnsemble (incl h) (fieldObs h ħ) ρ) :
    QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h)
        ((gammaEquiv u).conjStarAlgEquiv ρ) ≠ ⊤ ∧
      √(QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h)
        ((gammaEquiv u).conjStarAlgEquiv ρ)).toReal ≤
          √(QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h) ρ).toReal +
            a * √(numberMean ρ).toReal := by
  set E := QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h) ρ
  set E' := QuantumMechanics.energy (diagonalBasis (ι →₀ ℕ)) (fockValue h)
    ((gammaEquiv u).conjStarAlgEquiv ρ)
  have hE : E ≠ ⊤ := energy_fockValue_ne_top hρ
  have hN : numberMean ρ ≠ ⊤ := numberMean_ne_top hρ
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := isStateSpace_fock.exists_decomposition hρ
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  have hdec' : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (gammaEquiv u (incl h (v i))) x)
      ((gammaEquiv u).conjStarAlgEquiv ρ x) := fun x => by
    refine ((hdec ((gammaEquiv u).symm x)).mapL
      (gammaEquiv u).toContinuousLinearEquiv.toContinuousLinearMap).congr_fun fun i => ?_
    rw [map_smul, ← conjStarAlgEquiv_proj_apply]
    rfl
  have h1 : ∀ δ : ℝ, 0 < δ → E' ≤ ENNReal.ofReal (1 + δ) * E +
      ENNReal.ofReal ((1 + δ⁻¹) * a ^ 2) * numberMean ρ := fun δ hδ => by
    simp only [E, E', numberMean]
    rw [energy_eq_tsum hp0 hdec', energy_eq_tsum hp0 hdec, energy_eq_tsum hp0 hdec,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    simp only [inner_diagonalBasis]
    refine (mul_le_mul_right (hu.tsum_gamma_le hδ (v i)) _).trans (le_of_eq ?_)
    ring
  have hE' : E' ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN⟩)
      (h1 1 one_pos)
  refine ⟨hE', Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  refine le_add_sq_of_forall (Real.sqrt_nonneg _) (by positivity) fun δ hδ => ?_
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN⟩)
      (h1 δ hδ)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, ← mul_assoc]
  exact h2

end General

/-! ### One particle -/

variable {c m ħ : ℝ}

/-- It is enough to have the bound for the states in `𝒮`. -/
lemma spreadsAtMost_of_forall {u : ℓ²(Fin 3 → ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin 3 → ℕ, ℂ)} {a : ℝ}
    (hu : ∀ δ : ℝ, 0 < δ → ∀ f : OneParticle modeValue,
      modeMean 1 (u (diagonalInclusion modeValue f)) ≤
        ENNReal.ofReal (1 + δ) * modeMean 1 (coeff f) +
        ENNReal.ofReal ((1 + δ⁻¹) * a ^ 2) * ‖diagonalInclusion modeValue f‖ₑ ^ 2) :
    SpreadsAtMost modeValue u a := fun δ hδ f => by
  have e : ∀ x : (Fin 3 → ℕ) → ℂ, ∑' j, ENNReal.ofReal (modeValue j) * ‖x j‖ₑ ^ 2 = modeMean 1 x :=
    fun x => by simp only [modeMean, pow_one]
  rw [e, e]
  have h1 : Tendsto (fun s => diagonalInclusion modeValue (modeSum f s)) atTop (𝓝 f) := by
    refine ((diagonalBasis (Fin 3 → ℕ)).hasSum_repr f).congr fun s => ?_
    rw [modeSum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, diagonalInclusion_basisState]; rfl
  have h2 : ∀ j, Tendsto (fun s => u (diagonalInclusion modeValue (modeSum f s)) j) atTop
      (𝓝 (u f j)) := fun j => by
    have h3 := (innerSL ℂ (diagonalBasis (Fin 3 → ℕ) j)).continuous.tendsto (u f)
    have h4 := h3.comp ((u.continuous.tendsto f).comp h1)
    simp only [innerSL_apply_apply, inner_diagonalBasis] at h4
    refine h4.congr fun s => ?_
    exact inner_diagonalBasis j _
  have h3 : ∀ k s, modeMean k (coeff (modeSum f s)) ≤ modeMean k f := fun k s => by
    rw [modeMean_modeSum]
    exact sum_le_tsum s
  refine modeMean_le_of_tendsto (l := atTop) h2 (.of_forall fun s => (hu δ hδ _).trans ?_)
  have h4 := h3 0 s
  rw [modeMean_zero] at h4
  have h5 : modeMean 0 (coeff (modeSum f s)) = ‖diagonalInclusion modeValue (modeSum f s)‖ₑ ^ 2 :=
    modeMean_zero (diagonalInclusion modeValue (modeSum f s))
  rw [h5] at h4
  exact add_le_add (mul_le_mul_right (h3 1 s) _) (mul_le_mul_right h4 _)

/-- **The speed limit for one particle**, as a bound for the mean of `h`. -/
lemma modeMean_one_evolution_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (f : OneParticle modeValue) :
    modeMean 1 (coeff ((fromModes hħ).symm (evolutionCLM 3 c m ħ t (fromModes hħ f)))) ≤
      ENNReal.ofReal (1 + δ) * modeMean 1 (coeff f) +
        ENNReal.ofReal ((1 + δ⁻¹) * (c * |t|) ^ 2) * ‖diagonalInclusion modeValue f‖ₑ ^ 2 := by
  have e : ∀ f : OneParticle modeValue, 0 ≤ (⟪schwartzInclusion 3 (fromModes hħ f),
      schwartzInclusion 3 (oscillator 3 1 ħ (fromModes hħ f))⟫_ℂ).re ∧ modeMean 1 (coeff f) =
        ENNReal.ofReal (⟪schwartzInclusion 3 (fromModes hħ f),
          schwartzInclusion 3 (oscillator 3 1 ħ (fromModes hħ f))⟫_ℂ).re := fun f => by
    rw [modeMean_one_eq hħ, inner_oscillator hħ.ne', ofReal_re]
    simp only [one_div, inv_one, one_pow, one_mul]
    exact ⟨by positivity, trivial⟩
  have h1 := sqrt_oscillatorMean_evolution_le hc hm hħ.ne' one_pos t (fromModes hħ f)
  obtain ⟨h2, h3⟩ := e f
  obtain ⟨h4, h5⟩ := e ((fromModes hħ).symm (evolutionCLM 3 c m ħ t (fromModes hħ f)))
  rw [LinearEquiv.apply_symm_apply] at h4 h5
  rw [h5, h3, ← ofReal_norm (diagonalInclusion modeValue f), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_one, norm_fromModes] at h1
  set A := (⟪schwartzInclusion 3 (fromModes hħ f),
    schwartzInclusion 3 (oscillator 3 1 ħ (fromModes hħ f))⟫_ℂ).re
  set x := √A
  set y := c * |t| * ‖diagonalInclusion modeValue f‖
  have h6 := (Real.sqrt_le_left (by positivity)).1 h1
  have hA : A = x ^ 2 := (Real.sq_sqrt h2).symm
  rw [hA, mul_assoc, ← mul_pow]
  refine h6.trans ?_
  -- `(x + y)² ≤ (1 + δ) x² + (1 + 1/δ) y²`
  have h7 : (1 + δ) * x ^ 2 + (1 + δ⁻¹) * y ^ 2 - (x + y) ^ 2 = δ⁻¹ * (δ * x - y) ^ 2 := by
    field_simp
    ring
  have h8 : 0 ≤ δ⁻¹ * (δ * x - y) ^ 2 := by positivity
  linarith

/-- For a mass `m ≠ 0`. -/
lemma spreadsAtMost_oneEvolution (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ) :
    SpreadsAtMost modeValue (groupEquiv (oneEvolution hc hm hħ) t).toLinearIsometry (c * |t|) :=
  spreadsAtMost_of_forall fun δ hδ f => by
    have h1 := modeMean_one_evolution_le hc hm hħ t hδ f
    have h2 : (groupEquiv (oneEvolution hc hm hħ) t).toLinearIsometry
        (diagonalInclusion modeValue f) = diagonalInclusion modeValue (evolveOne c m hħ t f) :=
      (diagonalInclusion_evolveOne hc hm hħ t f).symm
    rw [h2]
    exact h1

/-- For the mass `0`, as the limit of small masses. -/
lemma spreadsAtMost_oneMasslessEvolution (hc : 0 < c) (hħ : 0 < ħ) (t : ℝ) :
    SpreadsAtMost modeValue (oneMasslessEvolution c hħ t).toLinearIsometry (c * |t|) :=
  spreadsAtMost_of_forall fun δ hδ f => by
    change modeMean 1 (oneMasslessEvolution c hħ t (diagonalInclusion modeValue f)) ≤ _
    rw [oneMasslessEvolution_apply]
    obtain ⟨A, hA, h0⟩ := exists_norm_le_inv_pow (fromModes hħ f) 0
    refine modeMean_le_of_tendsto (l := atTop) (tendsto_amplitude hħ
      (G := fun n => evolutionCLM 3 c (smallMass n) ħ t (fromModes hħ f)) (B := A) (fun n p => ?_)
      (tendsto_evolutionCLM_smallMass hc t _))
      (.of_forall fun n => modeMean_one_evolution_le hc (smallMass_pos n).ne' hħ t hδ f)
    rw [norm_evolutionCLM_apply hc (smallMass_pos n).ne']
    simpa using h0 p

/-! ### The field -/

variable {ρ : ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ) →L[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}

/-- **Proposition 6, the bound for `D`**:
`E[D|ρ_t]^{1/2} ≤ E[D|ρ]^{1/2} + c |t| N̄^{1/2}` for every ensemble `ρ` over `V`, in units of the
length `ℓ` in `h`. -/
theorem energy_fieldEvolution_le (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) (t : ℝ)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    √(QuantumMechanics.energy (diagonalBasis ((Fin 3 → ℕ) →₀ ℕ)) (fockValue modeValue)
      ((groupEquiv (fieldEvolution hc hm hħ) t).conjStarAlgEquiv ρ)).toReal ≤
        √(QuantumMechanics.energy (diagonalBasis ((Fin 3 → ℕ) →₀ ℕ)) (fockValue modeValue) ρ).toReal
          + c * |t| * √(numberMean ρ).toReal := by
  have h1 := (energy_gammaEquiv_conj_le (by positivity)
    (spreadsAtMost_oneEvolution hc hm hħ t) hρ).2
  have h2 : groupEquiv (fieldEvolution hc hm hħ) t =
      gammaEquiv (groupEquiv (oneEvolution hc hm hħ) t) := congrFun (groupEquiv_gammaGroup _) t
  rwa [h2]

/-- **Proposition 11 (3): the bound for `D` holds for the mass `0` too.** The mean of `D` stays
finite for every ensemble `ρ` over `V`. -/
theorem energy_masslessEvolution_le (hc : 0 < c) (hħ : 0 < ħ) (t : ℝ)
    (hρ : IsEnsemble (incl modeValue) (fieldObs modeValue ħ) ρ) :
    QuantumMechanics.energy (diagonalBasis ((Fin 3 → ℕ) →₀ ℕ)) (fockValue modeValue)
        ((gammaEquiv (oneMasslessEvolution c hħ t)).conjStarAlgEquiv ρ) ≠ ⊤ ∧
      √(QuantumMechanics.energy (diagonalBasis ((Fin 3 → ℕ) →₀ ℕ)) (fockValue modeValue)
        ((gammaEquiv (oneMasslessEvolution c hħ t)).conjStarAlgEquiv ρ)).toReal ≤
          √(QuantumMechanics.energy (diagonalBasis ((Fin 3 → ℕ) →₀ ℕ)) (fockValue modeValue)
            ρ).toReal + c * |t| * √(numberMean ρ).toReal :=
  energy_gammaEquiv_conj_le (by positivity) (spreadsAtMost_oneMasslessEvolution hc hħ t) hρ

end QuantumEnsembles.FreeField
