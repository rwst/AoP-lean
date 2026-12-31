/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.PSeries
public import QuantumEnsembles.CountCondition
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj

/-!
# Momentum as the only observable

Example 7 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`). Let
the momentum `P = -iħ d/dx` be the only defining observable, on `H = L²(ℝ)`. Then `V` consists of
the states for which `‖Pᵏ v‖` is finite for every `k`. The ensembles over `V` are the density
operators whose momentum distribution has finite moments of all orders.

For every interval of momenta of length `p₀` there are infinitely many orthonormal states in `V`
with momentum in the interval: the same wave packet at different places. This gives three examples.

* (i) *The range does not decide.* There is a density operator `ρ` with `ρ(H) ⊆ V` that is not an
  ensemble over `V`. So Proposition 6 (1) fails without the count condition.
* (ii) *The weights are arbitrary*, for orthonormal states with momenta in `[0, p₀)`. So
  Proposition 6 (2) fails as well.
* (iii) *The entropy can be infinite.*

The momentum operator is defined with the Fourier transform, on its maximal domain:
`𝓕 (P ψ)(ξ) = 2πħξ 𝓕 ψ (ξ)`. On Schwartz functions it is `-iħ d/dx` (`momentumOp_schwartz`).

## Main results

* `isStateSpace_momentum`: `V` is a quantum vector space;
* `isEnsemble_momentum_iff`: the ensembles over `V`;
* `momentumDistribution_apply`: the momentum distribution depends only on the density operator;
* `orthonormal_packet`: the wave packets;
* `exists_forall_exists_eq_and_not_isEnsemble_momentum`: example (i);
* `exists_isEnsemble_momentum_of_weights`: example (ii);
* `exists_isEnsemble_momentum_entropy_eq_top`: example (iii);
* `not_countCondition_momentum`: the count condition fails.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces MeasureTheory
open scoped InnerProductSpace ENNReal FourierTransform SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

/-- The Hilbert space `L²(ℝ)`. -/
abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

/-- `‖f‖² = ∫ |f|²`, in `[0, ∞]`. -/
lemma enorm_sq_eq_lintegral (f : L2R) : ‖f‖ₑ ^ 2 = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℝ)) (f := f) (p := 2)
    two_ne_zero
  rw [Lp.eNorm_def]
  simpa using h (Lp.aestronglyMeasurable f)

/-- The momentum `p = 2πħ ξ` that belongs to the frequency `ξ`. -/
def momentumOf (ħ ξ : ℝ) : ℝ := 2 * Real.pi * ħ * ξ

/-- **The momentum operator** `P = -iħ d/dx` on `L²(ℝ)`, with its maximal domain: `P ψ = φ` iff
`𝓕 φ (ξ) = 2πħξ 𝓕 ψ (ξ)` for almost every `ξ`. -/
def momentumOp (ħ : ℝ) : L2R →ₗ.[ℂ] L2R :=
  (Lp.maximalMultiplication 2 volume fun ξ => (momentumOf ħ ξ : ℂ)).conj
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toLinearEquiv

variable {ħ : ℝ}

lemma mem_graph_momentumOp {ψ φ : L2R} : (ψ, φ) ∈ (momentumOp ħ).graph ↔
    𝓕 φ =ᵐ[volume] fun ξ => (momentumOf ħ ξ : ℂ) * 𝓕 ψ ξ := by
  rw [momentumOp, LinearPMap.mem_graph_conj_iff, Lp.mem_graph_maximalMultiplication_iff]
  rfl

lemma isClosed_momentumOp : (momentumOp ħ).IsClosed :=
  LinearPMap.IsClosed.conj (e := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv)
    (Lp.isClosed_maximalMultiplication _)

/-- The momentum operator is symmetric. -/
lemma isFormalAdjoint_momentumOp : (momentumOp ħ).IsFormalAdjoint (momentumOp ħ) := fun x y => by
  have hx := mem_graph_momentumOp.1 ((momentumOp ħ).mem_graph x)
  have hy := mem_graph_momentumOp.1 ((momentumOp ħ).mem_graph y)
  rw [← Lp.inner_fourier_eq (momentumOp ħ x), ← Lp.inner_fourier_eq (x : L2R), L2.inner_def,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **`P f = -iħ f'`** for a Schwartz function `f`. -/
theorem momentumOp_schwartz (f : 𝓢(ℝ, ℂ)) :
    (f.toLp 2 (volume : Measure ℝ), (momOp ħ f).toLp 2 (volume : Measure ℝ)) ∈
      (momentumOp ħ).graph := by
  rw [mem_graph_momentumOp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 f).coeFn_toLp two_ne_zero (volume : Measure ℝ),
    (𝓕 (momOp ħ f)).coeFn_toLp two_ne_zero (volume : Measure ℝ)] with ξ h1 h2
  rw [h1, h2, momOp, LinearMap.smul_apply, FourierTransform.fourier_smul, _root_.smul_apply]
  have h3 : 𝓕 (SchwartzMap.derivCLM ℂ ℂ f) ξ = 2 * Real.pi * Complex.I * ξ * 𝓕 f ξ := by
    have h4 := congrFun (Real.fourier_deriv f.integrable f.differentiable
      (SchwartzMap.derivCLM ℂ ℂ f).integrable) ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact h4
  change _ * 𝓕 (SchwartzMap.derivCLM ℂ ℂ f) ξ = _
  rw [h3, momentumOf]
  push_cast
  linear_combination (-(2 * Real.pi * ħ * ξ * 𝓕 f ξ) : ℂ) * Complex.I_sq

/-- The space `V` of the states on which all powers of the momentum are finite, as an inclusion in
`L²(ℝ)`. -/
abbrev momentumSpace (ħ : ℝ) : powerSpace (momentumOp ħ) →ₗ[ℂ] L2R :=
  powerInclusion (momentumOp ħ)

/-- The momentum as an observable on `V`. -/
abbrev momentumObs (ħ : ℝ) : Unit → Module.End ℂ (powerSpace (momentumOp ħ)) :=
  fun _ => powerShift (momentumOp ħ)

/-- `V` contains the Schwartz functions, so it is dense. -/
lemma denseRange_momentumSpace : DenseRange (momentumSpace ħ) := by
  refine (SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) (E := ℝ) (F := ℂ)
    ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨fun k => ((momOp ħ ^ k) f).toLp 2, fun k => ?_⟩, rfl⟩
  change (_, ((momOp ħ ^ (k + 1)) f).toLp 2 volume) ∈ _
  rw [pow_succ', mul_apply_eq_comp]
  exact momentumOp_schwartz _

/-- **Example 7, the space.** The states on which all powers of the momentum are finite form a
quantum vector space, with the momentum as the only defining observable and the Hilbert completion
`L²(ℝ)`. -/
theorem isStateSpace_momentum : IsStateSpace (momentumSpace ħ) (momentumObs ħ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact isStateSpace_powerSpace isClosed_momentumOp isFormalAdjoint_momentumOp
    denseRange_momentumSpace

/-! ### The momentum distribution -/

lemma continuous_momentumOf : Continuous (momentumOf ħ) := by
  unfold momentumOf
  fun_prop

lemma measurable_momentumOf : Measurable (momentumOf ħ) := continuous_momentumOf.measurable

lemma aemeasurable_enorm_fourier (φ : L2R) : AEMeasurable fun ξ => ‖𝓕 φ ξ‖ₑ ^ 2 :=
  (Lp.aestronglyMeasurable _).eNorm.pow_const 2

/-- `𝓕 (Pᵏ ψ)(ξ) = pᵏ 𝓕 ψ (ξ)` with `p = 2πħξ`. -/
lemma fourier_power (x : powerSpace (momentumOp ħ)) (k : ℕ) :
    𝓕 (x.1 k) =ᵐ[volume] fun ξ => (momentumOf ħ ξ : ℂ) ^ k * 𝓕 (x.1 0) ξ := by
  induction k with
  | zero => exact .of_forall fun ξ => by simp
  | succ k ih =>
    filter_upwards [ih, mem_graph_momentumOp.1 (x.2 k)] with ξ h1 h2
    rw [h2, h1, pow_succ']
    ring

/-- `‖Pᵏ ψ‖² = ∫ p²ᵏ |𝓕 ψ|²`. -/
lemma enorm_sq_power (x : powerSpace (momentumOp ħ)) (k : ℕ) :
    ‖x.1 k‖ₑ ^ 2 = ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ ^ (2 * k) * ‖𝓕 (x.1 0) ξ‖ₑ ^ 2 := by
  have h1 : ‖x.1 k‖ₑ = ‖𝓕 (x.1 k)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [h1, enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_power x k] with ξ h2
  have h3 : ‖(momentumOf ħ ξ : ℂ)‖ₑ = ‖momentumOf ħ ξ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [h2, eNorm_mul, eNorm_pow, h3, mul_pow, ← pow_mul, mul_comm k 2]

/-- A vector with `∫ p²ᵏ |𝓕 φ|² < ∞` for every `k` is in `V`. -/
lemma exists_momentumSpace_eq {φ : L2R}
    (h : ∀ k : ℕ, ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ ^ (2 * k) * ‖𝓕 φ ξ‖ₑ ^ 2 ≠ ⊤) :
    ∃ x, momentumSpace ħ x = φ := by
  have hmem : ∀ k : ℕ, MemLp (fun ξ => (momentumOf ħ ξ : ℂ) ^ k * 𝓕 φ ξ) 2 volume := fun k => by
    have hm : AEStronglyMeasurable (fun ξ => (momentumOf ħ ξ : ℂ) ^ k * 𝓕 φ ξ) volume :=
      ((Complex.continuous_ofReal.comp continuous_momentumOf).pow k).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℝ))
      (f := fun ξ => (momentumOf ħ ξ : ℂ) ^ k * 𝓕 φ ξ) (p := 2) two_ne_zero hm
    have h2 : ∀ ξ, ‖(momentumOf ħ ξ : ℂ) ^ k * 𝓕 φ ξ‖ₑ ^ 2 =
        ‖momentumOf ħ ξ‖ₑ ^ (2 * k) * ‖𝓕 φ ξ‖ₑ ^ 2 := fun ξ => by
      have h3 : ‖(momentumOf ħ ξ : ℂ)‖ₑ = ‖momentumOf ħ ξ‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      rw [eNorm_mul, eNorm_pow, h3, mul_pow, ← pow_mul, mul_comm k 2]
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat, h2] at h1
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun htop => h k ?_)
    rw [← h1, htop]
    simp
  refine ⟨⟨fun k => 𝓕⁻ ((hmem k).toLp _), fun k => ?_⟩, ?_⟩
  · refine mem_graph_momentumOp.2 ?_
    simp only [FourierTransform.fourier_fourierInv_eq]
    filter_upwards [(hmem k).coeFn_toLp, (hmem (k + 1)).coeFn_toLp] with ξ h1 h2
    rw [h1, h2, pow_succ']
    ring
  · change 𝓕⁻ ((hmem 0).toLp _) = φ
    have h1 : (hmem 0).toLp _ = 𝓕 φ := Lp.ext ((hmem 0).coeFn_toLp.trans
      (.of_forall fun ξ => by simp))
    rw [h1, FourierTransform.fourierInv_fourier_eq]

variable {κ : Type*}

/-- **The momentum distribution** of the mixture `∑ᵢ pᵢ |φᵢ⟩⟨φᵢ|`: the sum of the distributions
`|𝓕 φᵢ|² dξ` of the momentum `2πħξ`, with the weights `pᵢ`. It depends only on the density operator
(`momentumDistribution_apply`). -/
def momentumDistribution (ħ : ℝ) (p : κ → ℝ) (φ : κ → L2R) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (p i) •
    (volume.withDensity fun ξ => ‖𝓕 (φ i) ξ‖ₑ ^ 2).map (momentumOf ħ)

lemma lintegral_momentumDistribution (p : κ → ℝ) (φ : κ → L2R) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ q, g q ∂momentumDistribution ħ p φ =
      ∑' i, ENNReal.ofReal (p i) * ∫⁻ ξ, g (momentumOf ħ ξ) * ‖𝓕 (φ i) ξ‖ₑ ^ 2 := by
  rw [momentumDistribution, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hg measurable_momentumOf,
    lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_enorm_fourier _)
      (g := fun ξ => g (momentumOf ħ ξ)) (hg.comp measurable_momentumOf).aemeasurable]
  simp only [Pi.mul_apply, mul_comm]

lemma memLp_indicator_one {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (S.indicator fun _ => (1 : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
    (.of_forall fun ξ => by by_cases h : ξ ∈ S <;> simp [h])

/-- Multiplication by the indicator function of a measurable set, on `L²(ℝ)`. -/
def indicatorMul (S : Set ℝ) (hS : MeasurableSet S) : L2R →L[ℂ] L2R :=
  Lp.multiplicationOperator ((memLp_indicator_one hS).toLp _)

lemma coeFn_indicatorMul {S : Set ℝ} (hS : MeasurableSet S) (f : L2R) :
    indicatorMul S hS f =ᵐ[volume] S.indicator f := by
  filter_upwards [Lp.multiplicationOperator_ae ((memLp_indicator_one hS).toLp _) f,
    (memLp_indicator_one hS).coeFn_toLp] with ξ h1 h2
  rw [indicatorMul, h1, h2]
  by_cases h : ξ ∈ S <;> simp [h]

/-- The projector on the states with momentum in the measurable set `B`. -/
def momentumCutoff (ħ : ℝ) (B : Set ℝ) (hB : MeasurableSet B) : L2R →L[ℂ] L2R :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    indicatorMul (momentumOf ħ ⁻¹' B) (measurable_momentumOf hB) ∘L
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma enorm_momentumCutoff_sq {B : Set ℝ} (hB : MeasurableSet B) (φ : L2R) :
    ‖momentumCutoff ħ B hB φ‖ₑ ^ 2 = ∫⁻ ξ in momentumOf ħ ⁻¹' B, ‖𝓕 φ ξ‖ₑ ^ 2 := by
  have hS := measurable_momentumOf (ħ := ħ) hB
  have h1 : ‖momentumCutoff ħ B hB φ‖ₑ = ‖indicatorMul _ hS (𝓕 φ)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _)
  rw [h1, enorm_sq_eq_lintegral, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_indicatorMul hS (𝓕 φ)] with ξ h2
  rw [h2]
  by_cases h : ξ ∈ momentumOf ħ ⁻¹' B <;> simp [h]

variable {p : κ → ℝ} {φ : κ → L2R} {ρ : L2R →L[ℂ] L2R}

/-- **The momentum distribution depends only on the density operator**: the probability of a
momentum in `B` is `tr (C ρ C†)` with the projector `C` on the states with momentum in `B`. -/
theorem momentumDistribution_apply (hp : ∀ i, 0 ≤ p i)
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (φ i) x) (ρ x)) {B : Set ℝ}
    (hB : MeasurableSet B) : momentumDistribution ħ p φ B = ContinuousLinearMap.posTrace
      (momentumCutoff ħ B hB * ρ * star (momentumCutoff ħ B hB)) := by
  rw [posTrace_conj_eq_tsum hp hdec, momentumDistribution, Measure.sum_apply _ hB]
  refine tsum_congr fun i => ?_
  rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply measurable_momentumOf hB,
    withDensity_apply _ (measurable_momentumOf hB), enorm_momentumCutoff_sq]

/-- **Example 7, the ensembles.** The ensembles over the space `V` with the momentum as the only
observable are the density operators whose momentum distribution has finite moments of all orders.
The position enters nowhere. -/
theorem isEnsemble_momentum_iff (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 < p i)
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (φ i) x) (ρ x)) :
    IsEnsemble (momentumSpace ħ) (momentumObs ħ) ρ ↔
      ∀ k : ℕ, ∫⁻ q, ‖q‖ₑ ^ k ∂momentumDistribution ħ p φ ≠ ⊤ := by
  have hmeas : ∀ k : ℕ, Measurable fun q : ℝ => ‖q‖ₑ ^ k := fun k => by fun_prop
  have hp0 := fun i => (hp i).le
  constructor
  · intro hE
    choose v hv using fun i =>
      isStateSpace_momentum.exists_eq_of_meanSq_ne_top hE.2 hp0 hdec (hp i)
    obtain rfl : (fun i => momentumSpace ħ (v i)) = φ := funext hv
    have h1 := (isEnsemble_singleton_iff (N := powerShift (momentumOp ħ)) isStateSpace_momentum hρ
      hp0 hdec).1 hE
    have heven : ∀ k : ℕ, ∫⁻ q, ‖q‖ₑ ^ (2 * k) ∂momentumDistribution ħ p
        (fun i => momentumSpace ħ (v i)) ≠ ⊤ := fun k => by
      rw [lintegral_momentumDistribution _ _ (hmeas _)]
      refine ne_of_eq_of_ne (tsum_congr fun i => ?_) (h1 k)
      rw [powerInclusion_pow, enorm_sq_power]
      rfl
    intro k
    -- `|q|ᵏ ≤ 1 + |q|²ᵏ`
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨heven 0, heven k⟩) ?_
    rw [← lintegral_add_left (hmeas _)]
    refine lintegral_mono fun q => ?_
    simp only [mul_zero, pow_zero]
    rcases le_total ‖q‖ₑ 1 with h2 | h2
    · exact (pow_le_one' h2 k).trans le_self_add
    · exact (pow_le_pow_right₀ h2 (by omega)).trans le_add_self
  · intro h1
    have h2 : ∀ k : ℕ, ∑' i, ENNReal.ofReal (p i) *
        ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ ^ (2 * k) * ‖𝓕 (φ i) ξ‖ₑ ^ 2 ≠ ⊤ := fun k => by
      have h3 := h1 (2 * k)
      rwa [lintegral_momentumDistribution _ _ (hmeas _)] at h3
    choose v hv using fun i => exists_momentumSpace_eq (ħ := ħ) (φ := φ i) fun k htop => h2 k <|
      tsum_eq_top_of_eq_top ⟨i, by
        rw [htop, ENNReal.mul_top (by simpa using hp i)]⟩
    obtain rfl : (fun i => momentumSpace ħ (v i)) = φ := funext hv
    refine (isEnsemble_singleton_iff (N := powerShift (momentumOp ħ)) isStateSpace_momentum hρ
      hp0 hdec).2 fun k => ?_
    refine ne_of_eq_of_ne (tsum_congr fun i => ?_) (h2 k)
    rw [powerInclusion_pow, enorm_sq_power]
    rfl

/-! ### Wave packets -/

/-- The set of the frequencies `ξ` whose momentum `2πħξ` is in `[a + n p₀, a + (n + 1) p₀)`. -/
def momentumCell (ħ a p₀ : ℝ) (n : ℤ) : Set ℝ :=
  {ξ | momentumOf ħ ξ ∈ Set.Ico (a + n * p₀) (a + (n + 1) * p₀)}

/-- The wave packet in momentum space: the plane wave `e^{2πi s p / p₀}` on the cell
`[a + n p₀, a + (n + 1) p₀)` of momenta, normalized. -/
def packetFun (ħ a p₀ : ℝ) (n s : ℤ) : ℝ → ℂ :=
  (momentumCell ħ a p₀ n).indicator fun ξ =>
    (√(2 * Real.pi * ħ / p₀) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * s * (momentumOf ħ ξ / p₀))

section Packets

variable {a p₀ : ℝ} (hħ : 0 < ħ) (hp₀ : 0 < p₀)

lemma measurableSet_momentumCell (n : ℤ) : MeasurableSet (momentumCell ħ a p₀ n) :=
  measurable_momentumOf measurableSet_Ico

include hħ in
lemma momentumCell_eq (n : ℤ) : momentumCell ħ a p₀ n =
    Set.Ico ((a + n * p₀) / (2 * Real.pi * ħ)) ((a + (n + 1) * p₀) / (2 * Real.pi * ħ)) := by
  have h : 0 < 2 * Real.pi * ħ := by positivity
  ext ξ
  simp only [momentumCell, Set.mem_ofPred_eq, Set.mem_Ico, momentumOf, div_le_iff₀ h, lt_div_iff₀ h,
    mul_comm ξ]

lemma measurable_packetFun (n s : ℤ) : Measurable (packetFun ħ a p₀ n s) := by
  refine Measurable.indicator ?_ (measurableSet_momentumCell n)
  have := (continuous_momentumOf (ħ := ħ)).measurable
  fun_prop

include hħ hp₀ in
/-- `|ĝ(ξ)|² = 2πħ / p₀` on the cell. -/
lemma enorm_packetFun_sq (n s : ℤ) (ξ : ℝ) : ‖packetFun ħ a p₀ n s ξ‖ₑ ^ 2 =
    (momentumCell ħ a p₀ n).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * ħ / p₀)) ξ := by
  by_cases h : ξ ∈ momentumCell ħ a p₀ n
  · rw [packetFun, Set.indicator_of_mem h, Set.indicator_of_mem h, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    have h1 : 2 * Real.pi * Complex.I * s * (momentumOf ħ ξ / p₀) =
        ((2 * Real.pi * s * (momentumOf ħ ξ / p₀) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  · rw [packetFun, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

include hħ hp₀ in
/-- `∫ |ĝ|² = 1`. -/
lemma lintegral_packetFun (n s : ℤ) : ∫⁻ ξ, ‖packetFun ħ a p₀ n s ξ‖ₑ ^ 2 = 1 := by
  have h : 0 < 2 * Real.pi * ħ := by positivity
  simp_rw [enorm_packetFun_sq hħ hp₀]
  rw [lintegral_indicator (measurableSet_momentumCell n), setLIntegral_const, momentumCell_eq hħ,
    Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

include hħ hp₀ in
lemma memLp_packetFun (n s : ℤ) : MemLp (packetFun ħ a p₀ n s) 2 volume := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℝ))
    (f := packetFun ħ a p₀ n s) (p := 2) two_ne_zero (measurable_packetFun n s).aestronglyMeasurable
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat,
    lintegral_packetFun hħ hp₀] at h1
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun htop => ?_)
  rw [htop] at h1
  simp at h1

/-- The wave packet `g_{n,s} ∈ L²(ℝ)` with momenta in the cell `[a + n p₀, a + (n + 1) p₀)`. The
index `s` is the place: multiplication by `e^{2πi s p / p₀}` in momentum space is the translation by
`-2πħ s / p₀`. -/
def packet (n s : ℤ) : L2R := 𝓕⁻ ((memLp_packetFun (a := a) hħ hp₀ n s).toLp _)

lemma fourier_packet (n s : ℤ) :
    (𝓕 (packet (a := a) hħ hp₀ n s) : L2R) =ᵐ[volume] packetFun ħ a p₀ n s := by
  rw [packet, FourierTransform.fourier_fourierInv_eq]
  exact (memLp_packetFun hħ hp₀ n s).coeFn_toLp

/-- **The wave packets are orthonormal.** For every cell of momenta of length `p₀` there are
infinitely many orthonormal states with momentum in the cell. -/
theorem orthonormal_packet :
    Orthonormal ℂ fun i : ℤ × ℤ => packet (a := a) hħ hp₀ i.1 i.2 := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, s⟩ ⟨n', s'⟩
  have h0 : 0 < 2 * Real.pi * ħ := by positivity
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  have h1 : (∫ ξ, ⟪𝓕 (packet (a := a) hħ hp₀ n s) ξ, 𝓕 (packet (a := a) hħ hp₀ n' s') ξ⟫_ℂ) =
      ∫ ξ, packetFun ħ a p₀ n' s' ξ * starRingEnd ℂ (packetFun ħ a p₀ n s ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [fourier_packet (a := a) hħ hp₀ n s, fourier_packet (a := a) hħ hp₀ n' s']
      with ξ h2 h3
    rw [h2, h3, RCLike.inner_apply]
  rw [h1]
  by_cases hn : n = n'
  · subst hn
    -- the integral of `e^{2πi (s' - s) p / p₀}` over a period
    set c : ℂ := 2 * Real.pi * Complex.I * ((s' : ℂ) - s) * (2 * Real.pi * ħ / p₀) with hc
    have h2 : ∀ ξ, packetFun ħ a p₀ n s' ξ * starRingEnd ℂ (packetFun ħ a p₀ n s ξ) =
        (momentumCell ħ a p₀ n).indicator
          (fun ξ => ((2 * Real.pi * ħ / p₀ : ℝ) : ℂ) * Complex.exp (c * ξ)) ξ := fun ξ => by
      by_cases h : ξ ∈ momentumCell ħ a p₀ n
      · simp only [packetFun, Set.indicator_of_mem h, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj]
        have h3 : (√(2 * Real.pi * ħ / p₀) : ℂ) * (√(2 * Real.pi * ħ / p₀) : ℂ) =
            ((2 * Real.pi * ħ / p₀ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        rw [mul_mul_mul_comm, h3, ← Complex.exp_add]
        congr 2
        simp only [map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hc,
          momentumOf]
        push_cast
        ring
      · simp [packetFun, Set.indicator_of_notMem h]
    simp_rw [h2]
    rw [integral_indicator (measurableSet_momentumCell n), momentumCell_eq hħ,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by gcongr; linarith),
      intervalIntegral.integral_const_mul]
    by_cases hs : s = s'
    · subst hs
      have hc0 : c = 0 := by rw [hc, sub_self]; ring
      simp only [hc0, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, ite_true,
        Complex.real_smul, mul_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      field_simp
      ring
    · have hc0 : c ≠ 0 := by
        have h3 : (s' : ℂ) - s ≠ 0 := sub_ne_zero.2 fun h => hs (by exact_mod_cast h.symm)
        have h4 : (p₀ : ℂ) ≠ 0 := by exact_mod_cast hp₀.ne'
        have h5 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
        have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hc]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h6) Complex.I_ne_zero)
          h3) (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h6) h5) h4)
      rw [integral_exp_mul_complex hc0, ite_eq_right (by simp [hs])]
      have h3 : c * (((a + (n + 1) * p₀) / (2 * Real.pi * ħ) : ℝ) : ℂ) =
          c * (((a + n * p₀) / (2 * Real.pi * ħ) : ℝ) : ℂ) +
            ((s' - s : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h4 : (p₀ : ℂ) ≠ 0 := by exact_mod_cast hp₀.ne'
        have h5 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
        have h6 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hc]
        push_cast
        field_simp
        ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div,
        mul_zero]
  · rw [ite_eq_right (by simp [hn])]
    have h2 : ∀ ξ, packetFun ħ a p₀ n' s' ξ * starRingEnd ℂ (packetFun ħ a p₀ n s ξ) = 0 :=
        fun ξ => by
      by_cases h : ξ ∈ momentumCell ħ a p₀ n
      · have h' : ξ ∉ momentumCell ħ a p₀ n' := fun h' => by
          obtain ⟨h3, h4⟩ := h
          obtain ⟨h5, h6⟩ := h'
          have h7 : (n : ℝ) < n' + 1 := by nlinarith
          have h8 : (n' : ℝ) < n + 1 := by nlinarith
          have h9 : n < n' + 1 := by exact_mod_cast h7
          have h10 : n' < n + 1 := by exact_mod_cast h8
          omega
        rw [packetFun, Set.indicator_of_notMem h', zero_mul]
      · rw [packetFun, packetFun, Set.indicator_of_notMem h, map_zero, mul_zero]
    simp [h2]

/-! ### The examples (i), (ii), (iii) -/

include hħ hp₀ in
/-- The moments of the momentum in a wave packet with momenta in `[0, ∞)`: for `n ≥ 0`,
`∫ |p|ᵏ |ĝ|² ≤ ((n + 1) p₀)ᵏ`. -/
lemma lintegral_momentum_packet_le (n : ℕ) (s : ℤ) (k : ℕ) :
    ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ ^ k * ‖(𝓕 (packet (a := 0) hħ hp₀ n s) : L2R) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (((n + 1) * p₀) ^ k) := by
  calc _ = ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ ^ k * ‖packetFun ħ 0 p₀ n s ξ‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [fourier_packet (a := 0) hħ hp₀ n s] with ξ h
        rw [h]
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (((n + 1) * p₀) ^ k) * ‖packetFun ħ 0 p₀ n s ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ => ?_
        by_cases h : ξ ∈ momentumCell ħ 0 p₀ n
        · refine mul_le_mul_left ?_ _
          obtain ⟨h1, h2⟩ := h
          rw [zero_add, Int.cast_natCast] at h1 h2
          have h0 : 0 ≤ momentumOf ħ ξ := le_trans (by positivity) h1
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_of_nonneg h0]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h2.le k)
        · simp [packetFun, Set.indicator_of_notMem h]
    _ = _ := by
        rw [lintegral_const_mul _ ((measurable_packetFun _ _).eNorm.pow_const 2),
          lintegral_packetFun hħ hp₀, mul_one]

include hħ hp₀ in
/-- For `n ≥ 0`, `∫ |p| |ĝ|² ≥ n p₀`. -/
lemma le_lintegral_momentum_packet (n : ℕ) (s : ℤ) : ENNReal.ofReal (n * p₀) ≤
    ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ * ‖(𝓕 (packet (a := 0) hħ hp₀ n s) : L2R) ξ‖ₑ ^ 2 := by
  calc _ = ∫⁻ ξ, ENNReal.ofReal (n * p₀) * ‖packetFun ħ 0 p₀ n s ξ‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ ((measurable_packetFun _ _).eNorm.pow_const 2),
          lintegral_packetFun hħ hp₀, mul_one]
    _ ≤ ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ * ‖packetFun ħ 0 p₀ n s ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ => ?_
        by_cases h : ξ ∈ momentumCell ħ 0 p₀ n
        · refine mul_le_mul_left ?_ _
          obtain ⟨h1, -⟩ := h
          rw [zero_add, Int.cast_natCast] at h1
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (h1.trans (Real.le_norm_self _))
        · simp [packetFun, Set.indicator_of_notMem h]
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [fourier_packet (a := 0) hħ hp₀ n s] with ξ h
        rw [h]

include hħ hp₀ in
/-- The wave packets are in `V`, with `‖Pᵏ g_{n,s}‖ ≤ ((n + 1) p₀)ᵏ` for `n ≥ 0`. -/
lemma exists_momentumSpace_eq_packet (n : ℕ) (s : ℤ) :
    ∃ x, momentumSpace ħ x = packet (a := 0) hħ hp₀ n s ∧
      ∀ k : ℕ, ‖x.1 k‖ ≤ ((n + 1) * p₀) ^ k := by
  obtain ⟨x, hx⟩ := exists_momentumSpace_eq (ħ := ħ) (φ := packet (a := 0) hħ hp₀ n s) fun k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_momentum_packet_le hħ hp₀ n s (2 * k))
  refine ⟨x, hx, fun k => ?_⟩
  have h1 := enorm_sq_power x k
  rw [show x.1 0 = _ from hx] at h1
  have h2 := h1.trans_le (lintegral_momentum_packet_le hħ hp₀ n s (2 * k))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm 2 k, pow_mul] at h2
  exact le_of_sq_le_sq h2 (by positivity)

include hħ hp₀ in
/-- **Example 7 (ii): the weights are arbitrary.** For all weights `qᵢ ≥ 0` with sum one there is an
ensemble `∑ᵢ qᵢ |gᵢ⟩⟨gᵢ|` over `V`, for orthonormal wave packets `gᵢ` with momenta in `[0, p₀)` at
different places `f i`. -/
theorem exists_isEnsemble_momentum_of_weights {κ : Type*} {f : κ → ℤ} (hf : Function.Injective f)
    {q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : HasSum q 1) :
    (Orthonormal ℂ fun i => packet (a := 0) hħ hp₀ (0 : ℕ) (f i)) ∧
      ∃ ρ, IsEnsemble (momentumSpace ħ) (momentumObs ħ) ρ ∧ ∀ x, HasSum (fun i =>
        (q i : ℂ) • Wigner.proj (packet (a := 0) hħ hp₀ (0 : ℕ) (f i)) x) (ρ x) := by
  have hon : Orthonormal ℂ fun i => packet (a := 0) hħ hp₀ (0 : ℕ) (f i) :=
    (orthonormal_packet (a := 0) hħ hp₀).comp (fun i : κ => (((0 : ℕ) : ℤ), f i))
      fun i l h => hf (Prod.ext_iff.1 h).2
  refine ⟨hon, ?_⟩
  obtain ⟨ρ, hρ, hdec⟩ := exists_isDensityOperator_hasSum hon.1 hq hq1
  choose x hx hxk using fun i : κ => exists_momentumSpace_eq_packet hħ hp₀ 0 (f i)
  refine ⟨ρ, ?_, hdec⟩
  simp only [← hx] at hdec
  refine (isEnsemble_singleton_iff (N := powerShift (momentumOp ħ)) isStateSpace_momentum hρ hq
    hdec).2 fun k => ?_
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((p₀ ^ k) ^ 2)) ENNReal.ofReal_ne_top ?_
  calc _ ≤ ∑' i, ENNReal.ofReal (q i) * ENNReal.ofReal ((p₀ ^ k) ^ 2) := by
        refine tsum_le_tsum fun i => ?_
        gcongr
        rw [powerInclusion_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        simpa using hxk i k
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq,
          ENNReal.ofReal_one, one_mul]

include hħ in
/-- **Example 7 (iii): the entropy can be infinite.** Some ensemble over `V`, with all momenta in an
interval, has infinite entropy: the weights of (ii) are chosen with infinite Shannon entropy. -/
theorem exists_isEnsemble_momentum_entropy_eq_top :
    ∃ ρ, IsEnsemble (momentumSpace ħ) (momentumObs ħ) ρ ∧ vonNeumannEntropy ρ = ⊤ := by
  obtain ⟨κ, _, q, hq, hq1, hent⟩ := Real.exists_hasSum_one_tsum_negMulLog_eq_top
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  obtain ⟨hon, ρ, hρ, hdec⟩ := exists_isEnsemble_momentum_of_weights hħ one_pos
    (f := fun i => (f i : ℤ)) (Nat.cast_injective.comp hf) hq hq1
  refine ⟨ρ, hρ, ?_⟩
  have h1 : ρ = ∑' i, (q i : ℂ) • Wigner.proj (packet (a := 0) hħ one_pos (0 : ℕ) (f i)) := by
    ext1 x
    exact (hdec x).unique ((summable_smul_proj hon hq1.summable).hasSum.mapL
      (ContinuousLinearMap.apply ℂ L2R x))
  rw [h1, vonNeumannEntropy_tsum_smul_proj hon hq hq1, hent]

/-- The numbers `m_n = ⌈2^{n+1} / (n+1)²⌉` of states in example (i). -/
def packetCount (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2⌉₊

lemma le_packetCount (n : ℕ) : (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ packetCount n :=
  Nat.le_ceil _

lemma packetCount_mul_le (n : ℕ) : (packetCount n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ ≤
    1 / ((n : ℝ) + 1) ^ 2 + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h1 : (packetCount n : ℝ) ≤ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

include hħ hp₀ in
/-- **Example 7 (i): the range does not decide.** There is a density operator `ρ` with `ρ(H) ⊆ V`
that is not an ensemble over `V`: even the mean of `|P|` is infinite. Here `ρ` is proportional to
`∑_{n ≥ 1} 2⁻ⁿ ∑_{s < m_n} |g_{n,s}⟩⟨g_{n,s}|`, where the wave packets `g_{n,s}` have momenta in
`[n p₀, (n + 1) p₀)`, and `m_n = ⌈2ⁿ / n²⌉`. -/
theorem exists_forall_exists_eq_and_not_isEnsemble_momentum :
    ∃ ρ, IsDensityOperator ρ ∧ (∀ ψ, ∃ x, momentumSpace ħ x = ρ ψ) ∧
      ¬ IsEnsemble (momentumSpace ħ) (momentumObs ħ) ρ ∧
        ∃ (κ : Type) (q : κ → ℝ) (φ : κ → L2R), (∀ i, 0 < q i) ∧
          (∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (φ i) x) (ρ x)) ∧
            ∫⁻ p, ‖p‖ₑ ∂momentumDistribution ħ q φ = ⊤ := by
  -- the weights `2^{-(n+1)} / Q`
  set w : ℕ → ℝ := fun n => ((2 : ℝ) ^ (n + 1))⁻¹ with hw
  have hw0 : ∀ n, 0 < w n := fun n => by positivity
  have hm0 : ∀ n, 0 < packetCount n := fun n => Nat.ceil_pos.2 (by positivity)
  have hgeo : Summable w := by
    refine ((summable_geometric_two.mul_left (1 / 2))).congr fun n => ?_
    change _ = ((2 : ℝ) ^ (n + 1))⁻¹
    rw [pow_succ, one_div, inv_pow]
    field_simp
  have hsq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hmw : Summable fun n => (packetCount n : ℝ) * w n :=
    (hsq.add hgeo).of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hw0 n).le)
      packetCount_mul_le
  set Q := ∑' n, (packetCount n : ℝ) * w n with hQ
  have hQ0 : 0 < Q := hmw.tsum_pos (fun n => mul_nonneg (Nat.cast_nonneg _) (hw0 n).le) 0
    (mul_pos (by exact_mod_cast hm0 0) (hw0 0))
  set q : (Σ n, Fin (packetCount n)) → ℝ := fun i => w i.1 / Q with hq
  have hq0 : ∀ i, 0 < q i := fun i => div_pos (hw0 _) hQ0
  have hfib : ∀ n, HasSum (fun s : Fin (packetCount n) => q ⟨n, s⟩) (packetCount n * w n / Q) :=
    fun n => by
      have h1 := hasSum_fintype fun _ : Fin (packetCount n) => w n / Q
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at h1
      exact h1
  have htot : HasSum (fun n => (packetCount n : ℝ) * w n / Q) 1 := by
    rw [← div_self hQ0.ne']
    exact hmw.hasSum.div_const Q
  have hq1 : HasSum q 1 := by
    have h3 : Summable q := (summable_sigma_of_nonneg fun i => (hq0 i).le).2
      ⟨fun n => (hfib n).summable, htot.summable.congr fun n => (hfib n).tsum_eq.symm⟩
    exact (h3.hasSum.sigma hfib).unique htot ▸ h3.hasSum
  -- the wave packets
  set g : (Σ n, Fin (packetCount n)) → L2R :=
    fun i => packet (a := 0) hħ hp₀ ((i.1 + 1 : ℕ) : ℤ) ((i.2 : ℕ) : ℤ)
  have hon : Orthonormal ℂ g := by
    refine (orthonormal_packet (a := 0) hħ hp₀).comp
      (fun i : Σ n, Fin (packetCount n) => (((i.1 + 1 : ℕ) : ℤ), ((i.2 : ℕ) : ℤ))) ?_
    rintro ⟨n, s⟩ ⟨n', s'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [Nat.cast_inj, add_left_inj] at h1 h2
    subst h1
    rw [Fin.ext h2]
  obtain ⟨ρ, hρ, hdec⟩ := exists_isDensityOperator_hasSum hon.1 (fun i => (hq0 i).le) hq1
  -- the mean of `|P|`
  have hmean : ∫⁻ p, ‖p‖ₑ ∂momentumDistribution ħ q g = ⊤ := by
    rw [lintegral_momentumDistribution _ _ (by fun_prop), tsum_sigma']
    by_contra hne
    have h1 : ∀ n : ℕ, ENNReal.ofReal (p₀ / Q * (1 / ((n : ℝ) + 1))) ≤
        ∑' s : Fin (packetCount n), ENNReal.ofReal (q ⟨n, s⟩) *
          ∫⁻ ξ, ‖momentumOf ħ ξ‖ₑ * ‖(𝓕 (g ⟨n, s⟩) : L2R) ξ‖ₑ ^ 2 := fun n => by
      calc _ ≤ ∑' _ : Fin (packetCount n), ENNReal.ofReal (w n / Q) *
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * p₀) := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_mul (div_pos (hw0 n) hQ0).le, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 := mul_le_mul_of_nonneg_right (le_packetCount n)
              (show 0 ≤ w n / Q * (((n : ℝ) + 1) * p₀) by have := (hw0 n).le; positivity)
            push_cast
            refine le_trans (le_of_eq ?_) h2
            rw [hw]
            field_simp
        _ ≤ _ := tsum_le_tsum fun s => by
            gcongr
            exact le_lintegral_momentum_packet hħ hp₀ (n + 1) _
    have h2 := ne_top_of_le_ne_top hne (tsum_le_tsum h1)
    have h3 := (summable_iff_tsum_ofReal_ne_top fun n => by positivity).2 h2
    have h4 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      refine (h3.mul_left (Q / p₀)).congr fun n => ?_
      field_simp
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using h4
  refine ⟨ρ, hρ, ?_, fun hE => ?_, _, q, g, hq0, hdec, hmean⟩
  · -- `ρ(H) ⊆ V`
    choose x hx hxk using fun i : Σ n, Fin (packetCount n) =>
      exists_momentumSpace_eq_packet hħ hp₀ (i.1 + 1) ((i.2 : ℕ) : ℤ)
    have hxg : (fun i => momentumSpace ħ (x i)) = g := funext hx
    refine exists_powerInclusion_eq_apply isClosed_momentumOp (v := x) (p := q)
      (hxg ▸ hon) (fun y => (hdec y).congr_fun fun i => by rw [← congrFun hxg i]) fun k => ?_
    have hterm : ∀ i : Σ n, Fin (packetCount n),
        q i ^ 2 * ‖powerInclusion (momentumOp ħ) ((powerShift (momentumOp ħ) ^ k) (x i))‖ ^ 2 ≤
          (w i.1 / Q) ^ 2 * ((((i.1 : ℝ) + 2) * p₀) ^ k) ^ 2 := fun i => by
      rw [powerInclusion_pow]
      have h1 := hxk i k
      have h2 : ((i.1 + 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) + 2 := by push_cast; ring
      rw [h2] at h1
      gcongr
    refine Summable.of_nonneg_of_le (fun i => by positivity) hterm ?_
    refine (summable_sigma_of_nonneg fun i => by positivity).2
      ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    -- `m_n w_n ≤ 2`, and `w_n (n + 2)^{2k}` is summable
    have hpoly : Summable fun n : ℕ => w n * ((n : ℝ) + 2) ^ (2 * k) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * k)
        (r := 1 / 2) (by norm_num)
      refine (((summable_nat_add_iff 2).2 h1).mul_left 2).congr fun n => ?_
      rw [hw]
      push_cast
      rw [pow_add, pow_succ, one_div, inv_pow]
      field_simp
      ring
    refine (hpoly.mul_left (2 * p₀ ^ (2 * k) / Q ^ 2)).of_nonneg_of_le
      (fun n => tsum_nonneg fun s => by positivity) fun n => ?_
    rw [tsum_fintype]
    change ∑ _ : Fin (packetCount n), (w n / Q) ^ 2 * ((((n : ℝ) + 2) * p₀) ^ k) ^ 2 ≤ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (packetCount n : ℝ) * w n ≤ 2 := by
      refine (packetCount_mul_le n).trans ?_
      have h2 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one₀ (by positivity)]
        exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have h3 : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      linarith
    calc _ = (packetCount n : ℝ) * w n *
          (p₀ ^ (2 * k) / Q ^ 2 * (w n * ((n : ℝ) + 2) ^ (2 * k))) := by
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
            ring
      _ ≤ 2 * (p₀ ^ (2 * k) / Q ^ 2 * (w n * ((n : ℝ) + 2) ^ (2 * k))) := by
            have := (hw0 n).le
            gcongr
      _ = _ := by ring
  · -- `ρ` is not an ensemble over `V`
    have h1 := (isEnsemble_momentum_iff hρ hq0 hdec).1 hE 1
    simp only [pow_one] at h1
    exact h1 hmean

include hħ in
/-- For the momentum alone the count condition fails. -/
theorem not_countCondition_momentum : ¬ CountCondition (momentumSpace ħ) (momentumObs ħ) := by
  rintro ⟨N, κ, b, ν, p, hN⟩
  obtain ⟨ρ, hρ, hV, hnot, -⟩ := exists_forall_exists_eq_and_not_isEnsemble_momentum hħ one_pos
  exact hnot ((hN.isEnsemble_iff isStateSpace_momentum hρ).2 hV)

end Packets

end QuantumEnsembles
