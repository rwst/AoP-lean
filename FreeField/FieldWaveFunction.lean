/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralMultiplication
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import FreeField.FieldEigenstatesWhiteNoise
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# The free scalar field: the wave function over the field configurations

Theorem 21 (6) of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`).

Let `μ` be the probability distribution on the configurations `y = (yⱼ)` for which the `yⱼ` are
independent and normally distributed with mean `0` and variance `ħ/2`. For `μ`-almost all `y` the
eigenstate `ev_y` of all fields `Φⱼ` exists on the white noise space `V_G`, and

`⟨ψ, ψ'⟩ = ∫ conj (ev_y(ψ)) ev_y(ψ') μ(dy)`   for `ψ, ψ' ∈ V_G`   (Eq. (25)).

So `ψ ↦ (y ↦ ev_y(ψ))` extends to an isometry `U` of the Hilbert space into `L²(μ)`. It turns the
closure of `Φⱼ` into the multiplication by `yⱼ`, and the spectral projections `Pⱼ(B)` of the closure
into the multiplication by the indicator function of `yⱼ ∈ B`. So the probability that the values of
finitely many fields `Φⱼ` in the state `ψ` are in given Borel sets is the integral of `|ev_y(ψ)|²`
for `μ` over the configurations `y` with these values. For the vacuum this is the measure `μ`
itself.

## Main definitions

* `vacuumMeasure ι ħ`: the measure `μ`;
* `waveFunction`: the isometry `U`.

## Main results

* `ae_isTempered`: `ev_y` exists for `μ`-almost all `y`;
* `orthonormal_hermiteLp`: the functions `y ↦ ev_y(|n⟩)` are orthonormal;
* `waveFunction_inclG`: `U ψ` is the function `y ↦ ev_y(ψ)`;
* `inner_eq_integral_fieldEigenstate`: **Eq. (25)**;
* `waveFunction_mem_graph`: `U` turns the closure of `Φⱼ` into the multiplication by `yⱼ`;
* `enorm_sq_projections_eq`: **the probability distribution of the values of the fields**;
* `diagonalMeasure_field_eq`: the distribution of the values of one field;
* `enorm_sq_projections_vacuum`: the distribution in the vacuum is `μ`.
-/

open Filter Topology MeasureTheory ProbabilityTheory QuantumMechanics QuantumVectorSpaces Finsupp
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace ENNReal NNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace
open Polynomial hiding mem_support_iff

universe u

variable {ι : Type u} {ħ : ℝ}

/-! ### The distribution of the values in the vacuum -/

variable (ι ħ) in
/-- **The measure `μ`** on the configurations: the `yⱼ` are independent and normally distributed
with mean `0` and variance `ħ/2`. -/
def vacuumMeasure : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 (ħ / 2).toNNReal

instance : IsProbabilityMeasure (vacuumMeasure ι ħ) := by
  unfold vacuumMeasure
  infer_instance

lemma map_unitless (hħ : 0 < ħ) :
    (gaussianReal 0 (ħ / 2).toNNReal).map (√(2 / ħ) * ·) = gaussianReal 0 1 := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.eq ?_
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
    Real.sq_sqrt (by positivity), NNReal.coe_one]
  field_simp

@[fun_prop]
lemma continuous_normHermite (n : ℕ) : Continuous fun x : ℝ => normHermite n x := by
  unfold normHermite
  fun_prop

/-- `∫ χₘ χₙ` for the normal distribution with variance `1`. -/
lemma integral_normHermite_mul (m n : ℕ) :
    ∫ x, normHermite m x * normHermite n x ∂gaussianReal 0 1 = if m = n then 1 else 0 := by
  have h1 : ∀ x : ℝ, normHermite m x * normHermite n x =
      (√(m.factorial : ℝ) * √(n.factorial : ℝ))⁻¹ *
        (aeval x (hermite m) * aeval x (hermite n)) := fun x => by
    simp only [normHermite, RCLike.ofReal_real_eq_id, id]
    rw [div_mul_div_comm, div_eq_inv_mul]
  simp only [h1]
  rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  · rw [mul_zero]

/-- The function `χₙ(√(2/ħ) y)` of a value `y`. -/
def modeHermite (ħ : ℝ) (n : ℕ) (y : ℝ) : ℂ := normHermite n ((√(2 / ħ) * y : ℝ) : ℂ)

lemma modeHermite_eq (n : ℕ) (y : ℝ) :
    modeHermite ħ n y = ((normHermite n (√(2 / ħ) * y) : ℝ) : ℂ) :=
  normHermite_ofReal (𝕜 := ℂ) n _

@[fun_prop]
lemma continuous_modeHermite (n : ℕ) : Continuous (modeHermite ħ n) := by
  rw [funext (modeHermite_eq n)]
  fun_prop

/-- The `χₙ(uⱼ)` are orthonormal for the distribution of `yⱼ`. -/
lemma integral_modeHermite_mul (hħ : 0 < ħ) (m n : ℕ) :
    ∫ y, conj (modeHermite ħ m y) * modeHermite ħ n y ∂gaussianReal 0 (ħ / 2).toNNReal =
      if m = n then 1 else 0 := by
  have h1 : ∀ y, conj (modeHermite ħ m y) * modeHermite ħ n y =
      ((normHermite m (√(2 / ħ) * y) * normHermite n (√(2 / ħ) * y) : ℝ) : ℂ) := fun y => by
    rw [modeHermite_eq, modeHermite_eq, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [h1]
  rw [integral_complex_ofReal, ← integral_map (φ := (√(2 / ħ) * ·))
    (f := fun x => normHermite m x * normHermite n x) (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop)), map_unitless hħ, integral_normHermite_mul]
  split_ifs <;> simp

lemma lintegral_modeHermite_sq (hħ : 0 < ħ) (n : ℕ) :
    ∫⁻ y, ‖modeHermite ħ n y‖ₑ ^ 2 ∂gaussianReal 0 (ħ / 2).toNNReal = 1 := by
  have h1 := integral_modeHermite_mul hħ n n
  rw [ite_eq_left rfl] at h1
  have h2 : ∀ y, conj (modeHermite ħ n y) * modeHermite ħ n y =
      ((‖modeHermite ħ n y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp only [h2] at h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_one] at h1
  have h3 : Integrable (fun y => ‖modeHermite ħ n y‖ ^ 2) (gaussianReal 0 (ħ / 2).toNNReal) := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  rw [← ENNReal.ofReal_one, ← h1, ofReal_integral_eq_lintegral_ofReal h3
    (.of_forall fun y => by positivity)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma iIndepFun_eval : iIndepFun (fun (j : ι) (y : ι → ℝ) => y j) (vacuumMeasure ι ħ) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma lintegral_eval (j : ι) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (y j) ∂vacuumMeasure ι ħ = ∫⁻ x, f x ∂gaussianReal 0 (ħ / 2).toNNReal := by
  have h := lintegral_map (μ := vacuumMeasure ι ħ) hf (measurable_pi_apply j)
  rw [vacuumMeasure, Measure.infinitePi_map_eval] at h
  exact h.symm

/-- **Almost all configurations are tempered**: `ev_y` exists for `μ`-almost all `y`. -/
theorem ae_isTempered [Countable ι] {h : ι → ℝ} [IsBoundedBelowOne h] [hh : IsPowerSummable h]
    (hħ : 0 < ħ) : ∀ᵐ y ∂vacuumMeasure ι ħ, IsTempered h y := by
  obtain ⟨p, hp⟩ := hh.out
  have hp' : Summable fun j => (h j ^ (2 * p))⁻¹ := by
    simpa using summable_mul_inv_pow_mono (h := h) (z := fun _ => 1) (fun _ => zero_le_one)
      (by omega : p ≤ 2 * p) (by simpa using hp)
  have h0 : ∀ j, 0 ≤ (h j ^ (2 * p))⁻¹ := fun j => inv_nonneg.2 (pow_nonneg (pos h j).le _)
  -- the mean of the sum is finite
  have h1 : ∀ j, ∫⁻ y, ENNReal.ofReal (y j ^ 2 * (h j ^ (2 * p))⁻¹) ∂vacuumMeasure ι ħ =
      ENNReal.ofReal (ħ / 2 * (h j ^ (2 * p))⁻¹) := fun j => by
    have h2 : ∀ x : ℝ, ENNReal.ofReal (x ^ 2 * (h j ^ (2 * p))⁻¹) =
        ENNReal.ofReal (ħ / 2 * (h j ^ (2 * p))⁻¹) * ‖modeHermite ħ 1 x‖ₑ ^ 2 := fun x => by
      rw [modeHermite, normHermite_one, ← ofReal_norm, Complex.norm_real,
        ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (h0 j)), unitless_sq hħ]
      congr 1
      field_simp
    rw [lintegral_eval j (f := fun x => ENNReal.ofReal (x ^ 2 * (h j ^ (2 * p))⁻¹))
      (by fun_prop)]
    simp only [h2]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_modeHermite_sq hħ, mul_one]
  have hm : ∀ j, Measurable fun y : ι → ℝ => ENNReal.ofReal (y j ^ 2 * (h j ^ (2 * p))⁻¹) :=
    fun j => (((measurable_pi_apply j).pow_const 2).mul_const _).ennreal_ofReal
  have h3 : ∫⁻ y, ∑' j, ENNReal.ofReal (y j ^ 2 * (h j ^ (2 * p))⁻¹) ∂vacuumMeasure ι ħ ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hm j).aemeasurable]
    simp only [h1]
    exact (summable_iff_tsum_ofReal_ne_top fun j => mul_nonneg (by positivity) (h0 j)).1
      (hp'.mul_left _)
  filter_upwards [ae_lt_top (Measurable.tsum hm) h3] with y hy
  exact ⟨p, (summable_iff_tsum_ofReal_ne_top fun j => mul_nonneg (sq_nonneg _) (h0 j)).2 hy.ne⟩

/-! ### The amplitudes of the occupation number states are orthonormal -/

/-- `ev_y(|n⟩)` as a function of `y`. -/
def hermiteFun (ħ : ℝ) (n : ι →₀ ℕ) (y : ι → ℝ) : ℂ :=
  hermiteProd (unitless ħ fun j => (y j : ℂ)) n

lemma hermiteFun_eq_prod (n : ι →₀ ℕ) {s : Finset ι} (hs : n.support ⊆ s) (y : ι → ℝ) :
    hermiteFun ħ n y = ∏ j ∈ s, modeHermite ħ (n j) (y j) := by
  rw [hermiteFun, unitless_ofReal, hermiteProd, Finsupp.prod_of_support_subset _ hs _ fun j _ =>
    normHermite_zero _]
  rfl

@[fun_prop]
lemma measurable_hermiteFun (n : ι →₀ ℕ) : Measurable (hermiteFun ħ n) := by
  rw [funext (hermiteFun_eq_prod n subset_rfl)]
  fun_prop

lemma memLp_hermiteFun (hħ : 0 < ħ) (n : ι →₀ ℕ) :
    MemLp (hermiteFun ħ n) 2 (vacuumMeasure ι ħ) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (measurable_hermiteFun n).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  have h1 : ∀ y : ι → ℝ, ‖hermiteFun ħ n y‖ₑ ^ 2 =
      ∏ j ∈ n.support, ‖modeHermite ħ (n j) (y j)‖ₑ ^ 2 := fun y => by
    rw [hermiteFun_eq_prod n subset_rfl, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [ofReal_norm]
  simp only [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun n.support
    (fun j (y : ι → ℝ) => ‖modeHermite ħ (n j) (y j)‖ₑ ^ 2)
    ((iIndepFun_eval (ħ := ħ)).comp (fun j x => ‖modeHermite ħ (n j) x‖ₑ ^ 2)
      fun j => (continuous_modeHermite _).measurable.eNorm.pow_const 2)
    fun j => ((continuous_modeHermite _).measurable.comp (measurable_pi_apply j)).eNorm.pow_const 2]
  refine ENNReal.prod_lt_top fun j _ => ?_
  rw [lintegral_eval j (f := fun x => ‖modeHermite ħ (n j) x‖ₑ ^ 2) (by fun_prop),
    lintegral_modeHermite_sq hħ]
  exact ENNReal.one_lt_top

/-- `y ↦ ev_y(|n⟩)` as an element of `L²(μ)`. -/
def hermiteLp (hħ : 0 < ħ) (n : ι →₀ ℕ) : Lp ℂ 2 (vacuumMeasure ι ħ) :=
  (memLp_hermiteFun hħ n).toLp

/-- **The functions `y ↦ ev_y(|n⟩)` are orthonormal** for `μ`. -/
theorem orthonormal_hermiteLp (hħ : 0 < ħ) :
    Orthonormal ℂ (hermiteLp hħ : (ι →₀ ℕ) → Lp ℂ 2 (vacuumMeasure ι ħ)) := by
  classical
  refine orthonormal_iff_ite.2 fun m n => ?_
  set s := m.support ∪ n.support with hs
  have h1 : ⟪hermiteLp hħ m, hermiteLp hħ n⟫_ℂ =
      ∫ y, ∏ j : s, conj (modeHermite ħ (m j) (y j)) * modeHermite ħ (n j) (y j)
        ∂vacuumMeasure ι ħ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_hermiteFun hħ m).coeFn_toLp, (memLp_hermiteFun hħ n).coeFn_toLp]
      with y h2 h3
    rw [hermiteLp, hermiteLp, h2, h3, RCLike.inner_apply, mul_comm,
      hermiteFun_eq_prod m Finset.subset_union_left,
      hermiteFun_eq_prod n (Finset.subset_union_right (s₁ := m.support)), map_prod,
      ← Finset.prod_mul_distrib]
    exact (Finset.prod_coe_sort s fun j =>
      conj (modeHermite ħ (m j) (y j)) * modeHermite ħ (n j) (y j)).symm
  have h2 := iIndepFun.integral_fun_prod_comp (ι := s) (𝓧 := fun _ => ℝ)
    (X := fun j (y : ι → ℝ) => y j) (μ := vacuumMeasure ι ħ)
    (f := fun j x => conj (modeHermite ħ (m j) x) * modeHermite ħ (n j) x)
    ((iIndepFun_eval (ι := ι) (ħ := ħ)).precomp (g := ((↑) : s → ι)) Subtype.val_injective)
    (fun j => (measurable_pi_apply (j : ι)).aemeasurable)
    (fun j => Continuous.aestronglyMeasurable (by fun_prop))
  have h3 : ∀ j : s, ∫ y : ι → ℝ, conj (modeHermite ħ (m j) (y j)) * modeHermite ħ (n j) (y j)
      ∂vacuumMeasure ι ħ = if m j = n j then 1 else 0 := fun j => by
    have h4 := integral_map (μ := vacuumMeasure ι ħ) (measurable_pi_apply (j : ι)).aemeasurable
      (f := fun x => conj (modeHermite ħ (m j) x) * modeHermite ħ (n j) x)
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [vacuumMeasure, Measure.infinitePi_map_eval, integral_modeHermite_mul hħ] at h4
    exact h4.symm
  rw [h1, h2]
  simp only [h3]
  rw [Finset.prod_coe_sort s fun j => if m j = n j then (1 : ℂ) else 0, Finset.prod_ite_zero,
    Finset.prod_const_one]
  refine if_congr ⟨fun h => Finsupp.ext fun j => ?_, fun h j _ => by rw [h]⟩ rfl rfl
  by_cases hj : j ∈ s
  · exact h j hj
  · rw [hs, Finset.mem_union, not_or, Finsupp.notMem_support_iff,
      Finsupp.notMem_support_iff] at hj
    rw [hj.1, hj.2]

/-! ### The wave function -/

/-- **The wave function over the configurations**, relative to the vacuum: the isometry `U` of the
Hilbert space into `L²(μ)` that maps `|n⟩` to `y ↦ ev_y(|n⟩)`. -/
def waveFunction (hħ : 0 < ħ) : ℓ²(ι →₀ ℕ, ℂ) →ₗᵢ[ℂ] Lp ℂ 2 (vacuumMeasure ι ħ) :=
  (orthonormal_hermiteLp hħ).orthogonalFamily.linearIsometry

lemma hasSum_waveFunction (hħ : 0 < ħ) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    HasSum (fun n => x n • hermiteLp hħ n) (waveFunction hħ x) :=
  (orthonormal_hermiteLp hħ).orthogonalFamily.hasSum_linearIsometry x

section WhiteNoise

variable [Countable ι] {h : ι → ℝ} [IsBoundedBelowOne h] [IsPowerSummable h] (hħ : 0 < ħ)

/-- **`U ψ` is the function `y ↦ ev_y(ψ)`** for `ψ ∈ V_G`: the series
`∑ₙ ψₙ ev_y(|n⟩)` converges for almost all `y` and in the mean square, to the same limit. -/
theorem waveFunction_inclG (ψ : WhiteNoiseSpace h) :
    waveFunction hħ (inclG h ψ) =ᵐ[vacuumMeasure ι ħ] fun y => fieldEigenstate h ħ y ψ := by
  obtain ⟨s, hs, hs'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasSum_waveFunction hħ (inclG h ψ))).exists_seq_tendsto_ae'
  have h1 : ∀ᵐ y ∂vacuumMeasure ι ħ, ∀ n, hermiteLp hħ n y = hermiteFun ħ n y :=
    ae_all_iff.2 fun n => (memLp_hermiteFun hħ n).coeFn_toLp
  have h2 : ∀ᵐ y ∂vacuumMeasure ι ħ, ∀ t : Finset (ι →₀ ℕ),
      (∑ n ∈ t, inclG h ψ n • hermiteLp hħ n : Lp ℂ 2 (vacuumMeasure ι ħ)) y =
        ∑ n ∈ t, inclG h ψ n * hermiteLp hħ n y := by
    refine ae_all_iff.2 fun t => ?_
    have h3 : ∀ᵐ y ∂vacuumMeasure ι ħ, ∀ n, (inclG h ψ n • hermiteLp hħ n :
        Lp ℂ 2 (vacuumMeasure ι ħ)) y = inclG h ψ n * hermiteLp hħ n y :=
      ae_all_iff.2 fun n => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_finsetSum t fun n => inclG h ψ n • hermiteLp hħ n, h3] with y h4 h5
    rw [h4]
    simp only [Finset.sum_apply, h5]
  filter_upwards [hs', h1, h2, ae_isTempered (h := h) hħ] with y h3 h4 h5 hy
  have h6 := hasSum_apply_basisState prodValue_nonneg
    (isJointEigenstate_fieldEigenstate hħ hy).continuous ψ
  simp only [fieldEigenstate_basisState hy] at h6
  refine tendsto_nhds_unique h3 ((h6.comp hs).congr fun k => ?_)
  rw [h5]
  exact Finset.sum_congr rfl fun n _ => by rw [h4, mul_comm]; rfl

/-- **Eq. (25)**: `⟨ψ, ψ'⟩ = ∫ conj (ev_y(ψ)) ev_y(ψ') μ(dy)`. -/
theorem inner_eq_integral_fieldEigenstate (hħ : 0 < ħ) (ψ φ : WhiteNoiseSpace h) :
    ⟪inclG h ψ, inclG h φ⟫_ℂ =
      ∫ y, conj (fieldEigenstate h ħ y ψ) * fieldEigenstate h ħ y φ ∂vacuumMeasure ι ħ := by
  rw [← (waveFunction hħ).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [waveFunction_inclG hħ ψ, waveFunction_inclG hħ φ] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- **`U` turns the closure of `Φⱼ` into the multiplication by `yⱼ`.** -/
theorem waveFunction_mem_graph (j : ι) (x z : ℓ²(ι →₀ ℕ, ℂ))
    (hxz : (x, z) ∈ (closureOp (inclG h) (inclG h ∘ₗ fieldG ħ (mode h j))).graph) :
    (waveFunction hħ x, waveFunction hħ z) ∈
      (L2.mulOp (fun y : ι → ℝ => y j) : Lp ℂ 2 (vacuumMeasure ι ħ) →ₗ.[ℂ] _).graph := by
  rw [graph_closureOp (B' := inclG h ∘ₗ fieldG ħ (mode h j)) denseRange_diagonalInclusion
    fun v w => inner_fieldG _ v w] at hxz
  obtain ⟨v, h1, h2⟩ := mem_topologicalClosure_iff.1 hxz
  have hcl := (L2.isSelfAdjoint_mulOp (μ := vacuumMeasure ι ħ) (measurable_pi_apply j)).isClosed
  refine hcl.mem_of_tendsto (((waveFunction hħ).continuous.tendsto _).comp h1 |>.prodMk_nhds
    (((waveFunction hħ).continuous.tendsto _).comp h2)) (.of_forall fun k => ?_)
  -- on `V_G`
  have h3 : waveFunction hħ (inclG h (fieldG ħ (mode h j) (v k))) =ᵐ[vacuumMeasure ι ħ]
      fun y => (y j : ℂ) * waveFunction hħ (inclG h (v k)) y := by
    filter_upwards [waveFunction_inclG hħ (v k),
      waveFunction_inclG hħ (fieldG ħ (mode h j) (v k)), ae_isTempered (h := h) hħ] with y h4 h5 hy
    rw [h4, h5]
    exact (isJointEigenstate_fieldEigenstate hħ hy).apply_eq j (v k)
  have h4 : waveFunction hħ (inclG h (v k)) ∈ L2.mulDomain fun y : ι → ℝ => y j :=
    (L2.mem_mulDomain _).2 ((Lp.memLp _).ae_eq h3)
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, h4⟩, rfl, Lp.ext ?_⟩
  exact (L2.coeFn_mulOp _ ⟨_, h4⟩).trans h3.symm

/-! ### The probability distribution of the values of the fields -/

variable (h) in
/-- The spectral projection `Pⱼ(B)` of the closure of `Φⱼ`: the probability that the value of `Φⱼ`
is in `B` is `‖Pⱼ(B) ψ‖²`. -/
def fieldProjection (ħ : ℝ) (j : ι) (B : Set ℝ) (x : ℓ²(ι →₀ ℕ, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) :=
  cayleyRealSpectralMeasure _ (isSelfAdjoint_fieldG (h := h) (ħ := ħ) (mode h j)) B x

/-- `U Pⱼ(B) x = 1_{yⱼ ∈ B} U x`. -/
theorem waveFunction_fieldProjection (j : ι) {B : Set ℝ} (hB : MeasurableSet B)
    (x : ℓ²(ι →₀ ℕ, ℂ)) : waveFunction hħ (fieldProjection h ħ j B x) =ᵐ[vacuumMeasure ι ħ]
      {y | y j ∈ B}.indicator (waveFunction hħ x) :=
  coeFn_spectralProjection (measurable_pi_apply j) (isSelfAdjoint_fieldG _) (waveFunction hħ)
    (waveFunction_mem_graph hħ j) x hB

variable (h) in
/-- The product `P_{j₁}(B₁) ⋯ P_{jₖ}(Bₖ)` of the projections for a list of modes and sets. -/
def fieldProjections (ħ : ℝ) (l : List (ι × Set ℝ)) (x : ℓ²(ι →₀ ℕ, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) :=
  l.foldr (fun p => fieldProjection h ħ p.1 p.2) x

/-- `U P_{j₁}(B₁) ⋯ P_{jₖ}(Bₖ) x` is `U x` on the configurations with values in the sets, and `0`
otherwise. -/
theorem waveFunction_fieldProjections {l : List (ι × Set ℝ)} (hl : ∀ p ∈ l, MeasurableSet p.2)
    (x : ℓ²(ι →₀ ℕ, ℂ)) : waveFunction hħ (fieldProjections h ħ l x) =ᵐ[vacuumMeasure ι ħ]
      {y | ∀ p ∈ l, y p.1 ∈ p.2}.indicator (waveFunction hħ x) := by
  induction l with
  | nil => simp [fieldProjections]
  | cons p l ih =>
    have h1 := waveFunction_fieldProjection (h := h) hħ p.1 (hl p (by simp))
      (fieldProjections h ħ l x)
    filter_upwards [h1, ih fun q hq => hl q (by simp [hq])] with y h2 h3
    change waveFunction hħ (fieldProjection h ħ p.1 p.2 (fieldProjections h ħ l x)) y = _
    rw [h2]
    by_cases hp : y p.1 ∈ p.2
    · rw [Set.indicator_of_mem (s := {y : ι → ℝ | y p.1 ∈ p.2}) hp, h3]
      by_cases hq : ∀ q ∈ l, y q.1 ∈ q.2
      · rw [Set.indicator_of_mem (s := {y : ι → ℝ | ∀ q ∈ l, y q.1 ∈ q.2}) hq, Set.indicator_of_mem]
        simpa [hp] using hq
      · rw [Set.indicator_of_notMem (s := {y : ι → ℝ | ∀ q ∈ l, y q.1 ∈ q.2}) hq,
          Set.indicator_of_notMem]
        simpa [hp] using hq
    · rw [Set.indicator_of_notMem (s := {y : ι → ℝ | y p.1 ∈ p.2}) hp, Set.indicator_of_notMem]
      simp [hp]

omit [Countable ι] in
lemma measurableSet_values {l : List (ι × Set ℝ)} (hl : ∀ p ∈ l, MeasurableSet p.2) :
    MeasurableSet {y : ι → ℝ | ∀ p ∈ l, y p.1 ∈ p.2} := by
  have h1 : {y : ι → ℝ | ∀ p ∈ l, y p.1 ∈ p.2} = ⋂ p ∈ {p | p ∈ l}, {y | y p.1 ∈ p.2} := by
    ext y
    simp
  rw [h1]
  exact MeasurableSet.biInter l.finite_toSet.countable fun p hp => measurable_pi_apply p.1 (hl p hp)

/-- The distribution of the values of the fields for a general state vector `x`. -/
theorem enorm_sq_projections_eq_waveFunction {l : List (ι × Set ℝ)}
    (hl : ∀ p ∈ l, MeasurableSet p.2) (x : ℓ²(ι →₀ ℕ, ℂ)) : ‖fieldProjections h ħ l x‖ₑ ^ 2 =
      ∫⁻ y in {y | ∀ p ∈ l, y p.1 ∈ p.2}, ‖waveFunction hħ x y‖ₑ ^ 2 ∂vacuumMeasure ι ħ := by
  rw [← (waveFunction hħ).eNorm_map, ← lintegral_eNorm_sq,
    ← lintegral_indicator (measurableSet_values hl)]
  refine lintegral_congr_ae ?_
  filter_upwards [waveFunction_fieldProjections (h := h) hħ hl x] with y h1
  rw [h1]
  by_cases hy : y ∈ {y : ι → ℝ | ∀ p ∈ l, y p.1 ∈ p.2}
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, eNorm_zero, zero_pow two_ne_zero]

/-- **Theorem 21 (6): the probability distribution of the values of the fields** in the state
`ψ ∈ V_G` is `|ev_y(ψ)|² μ(dy)`: the probability that the values of `Φ_{j₁}, …, Φ_{jₖ}` are in the
Borel sets `B₁, …, Bₖ` is the integral of `|ev_y(ψ)|²` over the `y` with
`y_{j₁} ∈ B₁, …, y_{jₖ} ∈ Bₖ`. -/
theorem enorm_sq_projections_eq (hħ : 0 < ħ) {l : List (ι × Set ℝ)}
    (hl : ∀ p ∈ l, MeasurableSet p.2) (ψ : WhiteNoiseSpace h) :
    ‖fieldProjections h ħ l (inclG h ψ)‖ₑ ^ 2 =
      ∫⁻ y in {y | ∀ p ∈ l, y p.1 ∈ p.2}, ‖fieldEigenstate h ħ y ψ‖ₑ ^ 2 ∂vacuumMeasure ι ħ := by
  rw [enorm_sq_projections_eq_waveFunction hħ hl]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [waveFunction_inclG hħ ψ] with y h1
  rw [h1]

/-- **In the vacuum the values have the distribution `μ`**: the field values `yⱼ` are independent
and normally distributed with mean `0` and variance `ħ/2`. -/
theorem enorm_sq_projections_vacuum (hħ : 0 < ħ) {l : List (ι × Set ℝ)}
    (hl : ∀ p ∈ l, MeasurableSet p.2) :
    ‖fieldProjections h ħ l (inclG h (basisState _ 0))‖ₑ ^ 2 =
      vacuumMeasure ι ħ {y | ∀ p ∈ l, y p.1 ∈ p.2} := by
  rw [enorm_sq_projections_eq hħ hl, ← setLIntegral_one]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_isTempered (h := h) hħ] with y hy
  rw [fieldEigenstate_vacuum hy, eNorm_one, one_pow]

/-- **The distribution of the values of one field** `Φⱼ` in the state `ψ ∈ V_G`. -/
theorem diagonalMeasure_field_eq (hħ : 0 < ħ) (j : ι) (ψ : WhiteNoiseSpace h) :
    (cayleyRealSpectralMeasure _
        (isSelfAdjoint_fieldG (h := h) (ħ := ħ) (mode h j))).diagonalMeasure (inclG h ψ) =
      ((vacuumMeasure ι ħ).withDensity fun y => ‖fieldEigenstate h ħ y ψ‖ₑ ^ 2).map
        fun y => y j := by
  rw [diagonalMeasure_eq_map (measurable_pi_apply j) (isSelfAdjoint_fieldG _) (waveFunction hħ)
    (waveFunction_mem_graph hħ j)]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [waveFunction_inclG hħ ψ] with y h1
  rw [h1]

end WhiteNoise

end QuantumEnsembles.FreeField
