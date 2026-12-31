/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteProd
public import ForMathlib.MeasureTheory.Integral.MeanInequalities
public import QuantumEnsembles.SchwartzSpace.Decomposition

/-!
# The density matrix of a Schwartz ensemble

Theorem 4 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`), the equivalence
of (a) and (e). Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator on `L²(ℝᵈ)`, with countably many
`ψᵢ`. Its density matrix is the function `ρ(x, y) = ∑ᵢ pᵢ ψᵢ(x) ψᵢ(y)*` on `ℝᵈ × ℝᵈ`. All moments of
the count operator are finite in `ρ` if and only if

* (e) the density matrix is a Schwartz function.

A density matrix is a function up to changes on a null set, so (e) says that it is almost everywhere
equal to a Schwartz function. The note takes the spectral decomposition. The `ψᵢ` need not be
orthogonal here, and the density matrix does not depend on the decomposition.

**The proof.** The Hermite coefficients of the density matrix are the matrix elements
`ρ_αβ = ⟨h_α, ρ h_β⟩`, and (e) says that they decrease faster than every power of `ν_α + ν_β`.
(a) ⇒ (e) follows from `|ρ_αβ|² ≤ ρ_αα ρ_ββ`, and (e) ⇒ (a) from the diagonal.

## Main definitions

* `densityMatrix p ψ`: the density matrix of the mixture `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`;
* `positionDensity p ψ`: the density of positions `ρ(x, x) ∈ [0, ∞]`.

## Main results

* `enorm_densityMatrix_sq_le`: `|ρ(x, y)|² ≤ ρ(x, x) ρ(y, y)`;
* `memLp_densityMatrix`: the density matrix is square integrable;
* `integral_densityMatrix`: it is the integral kernel of `ρ`;
* `densityMatrix_ae_eq`: it does not depend on the decomposition;
* `isSchwartzDensity_iff_densityMatrix`: (a) ⇔ (e).
-/

open MeasureTheory QuantumMechanics SchwartzMap ContinuousLinearMap InnerProductSpace
open Filter Topology
open scoped ENNReal NNReal SchwartzMap ComplexConjugate

@[expose] public noncomputable section

namespace SchwartzEnsembles

universe u

variable {ι : Type u} [Fintype ι] {κ : Type*} {ρ : L2 ι →L[ℂ] L2 ι} {p : κ → ℝ} {ψ : κ → L2 ι}

/-- **The density matrix** `ρ(x, y) = ∑ᵢ pᵢ ψᵢ(x) ψᵢ(y)*` of the mixture `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`. The
series converges absolutely for almost all `(x, y)`; where it does not, the value is `0`. -/
def densityMatrix (p : κ → ℝ) (ψ : κ → L2 ι) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℂ :=
  ∑' i, (p i : ℂ) * (ψ i z.1 * conj (ψ i z.2))

/-- The density of positions `ρ(x, x) = ∑ᵢ pᵢ |ψᵢ(x)|² ∈ [0, ∞]`. -/
def positionDensity (p : κ → ℝ) (ψ : κ → L2 ι) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (p i) * ‖ψ i x‖ₑ ^ 2

/-- `‖φ‖² = ∫ |φ|²`. -/
lemma lintegral_enorm_sq (φ : L2 ι) : ∫⁻ x, ‖φ x‖ₑ ^ 2 = ‖φ‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := volume) two_ne_zero
    (Lp.stronglyMeasurable φ).aestronglyMeasurable
  rw [Lp.eNorm_def]
  simpa using h.symm

lemma measurable_apply (φ : L2 ι) : Measurable φ := (Lp.stronglyMeasurable φ).measurable

lemma measurable_positionDensity [Countable κ] : Measurable (positionDensity p ψ) :=
  Measurable.tsum fun i => ((measurable_apply (ψ i)).eNorm.pow_const 2).const_mul _

/-- The total probability is `∑ᵢ pᵢ ‖ψᵢ‖²`. -/
lemma lintegral_positionDensity [Countable κ] :
    ∫⁻ x, positionDensity p ψ x = ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 := by
  simp only [positionDensity]
  rw [lintegral_tsum fun i =>
    (((measurable_apply (ψ i)).eNorm.pow_const 2).const_mul _).aemeasurable]
  refine tsum_congr fun i => ?_
  rw [lintegral_const_mul _ ((measurable_apply (ψ i)).eNorm.pow_const 2), lintegral_enorm_sq]

/-! ### The series of the density matrix -/

lemma enorm_term (hp : ∀ i, 0 ≤ p i) (i : κ) (x y : EuclideanSpace ℝ ι) :
    ‖(p i : ℂ) * (ψ i x * conj (ψ i y))‖ₑ = ENNReal.ofReal (p i) * (‖ψ i x‖ₑ * ‖ψ i y‖ₑ) := by
  rw [eNorm_mul, eNorm_mul, ← ofReal_norm (p i : ℂ), Complex.norm_of_nonneg (hp i),
    ← ofReal_norm (conj _), RCLike.norm_conj, ofReal_norm]

/-- `(∑ᵢ pᵢ |ψᵢ(x) ψᵢ(y)|)² ≤ ρ(x, x) ρ(y, y)`. -/
lemma sq_tsum_enorm_term_le (hp : ∀ i, 0 ≤ p i) (x y : EuclideanSpace ℝ ι) :
    (∑' i, ‖(p i : ℂ) * (ψ i x * conj (ψ i y))‖ₑ) ^ 2 ≤
      positionDensity p ψ x * positionDensity p ψ y := by
  simp_rw [enorm_term hp]
  exact ENNReal.sq_tsum_mul_le _ _ _

/-- **`|ρ(x, y)|² ≤ ρ(x, x) ρ(y, y)`**. -/
lemma enorm_densityMatrix_sq_le (hp : ∀ i, 0 ≤ p i)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖densityMatrix p ψ z‖ₑ ^ 2 ≤ positionDensity p ψ z.1 * positionDensity p ψ z.2 :=
  (pow_le_pow_left₀ zero_le (eNorm_tsum_le_tsum_eNorm (f := fun i => (p i : ℂ) *
    (ψ i z.1 * conj (ψ i z.2)))) 2).trans (sq_tsum_enorm_term_le hp z.1 z.2)

/-- The density matrix is a measurable function. -/
lemma measurable_densityMatrix [Countable κ] : Measurable (densityMatrix p ψ) := by
  set F : κ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℂ := fun i z =>
    (p i : ℂ) * (ψ i z.1 * conj (ψ i z.2))
  have hF : ∀ i, Measurable (F i) := fun i => ((measurable_apply (ψ i)).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((measurable_apply (ψ i)).comp measurable_snd))
    |>.const_mul _
  set S := {z | ∑' i, ‖F i z‖ₑ ≠ ⊤}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (Measurable.tsum fun i => (hF i).eNorm) measurable_const).compl
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset κ))
    (f := fun s => S.indicator fun z => ∑ i ∈ s, F i z)
    (fun s => (Finset.measurable_fun_sum s fun i _ => hF i).indicator hS) ?_
  refine tendsto_pi_nhds.2 fun z => ?_
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz]
    exact (tsum_eNorm_ne_top_iff_summable_norm.1 hz).of_norm.hasSum
  · simp only [Set.indicator_of_notMem hz]
    have h0 : densityMatrix p ψ z = 0 := tsum_eq_zero_of_not_summable fun h =>
      hz (tsum_eNorm_ne_top_iff_summable_norm.2 h.norm)
    rw [h0]
    exact tendsto_const_nhds

/-- The density matrix is square integrable. -/
theorem memLp_densityMatrix [Countable κ] (hp : ∀ i, 0 ≤ p i)
    (hfin : ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 ≠ ⊤) : MemLp (densityMatrix p ψ) 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := volume) two_ne_zero
    (measurable_densityMatrix (p := p) (ψ := ψ)).aestronglyMeasurable
  have h1 : ∫⁻ z, ‖densityMatrix p ψ z‖ₑ ^ 2 ≤
      (∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2) * ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 := by
    refine (lintegral_mono fun z => enorm_densityMatrix_sq_le hp z).trans_eq ?_
    rw [Measure.volume_eq_prod, lintegral_prod_mul measurable_positionDensity.aemeasurable
      measurable_positionDensity.aemeasurable, lintegral_positionDensity]
  have h2 : eLpNorm (densityMatrix p ψ) 2 ^ 2 < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) (h1.trans_lt (ENNReal.mul_ne_top hfin hfin).lt_top)
    simpa using h
  simpa [memLp_iff_eLpNorm_of_ne_zero] using h2

/-! ### The density matrix is the integral kernel of `ρ` -/

/-- The Cauchy–Schwarz inequality `∫ |φ χ| ≤ ‖φ‖ ‖χ‖`. -/
lemma integral_norm_mul_norm_le (φ χ : L2 ι) : ∫ x, ‖φ x‖ * ‖χ x‖ ≤ ‖φ‖ * ‖χ‖ := by
  have h := ENNReal.sq_lintegral_mul_le (ν := volume) (measurable_apply φ).eNorm.aemeasurable
    (measurable_apply χ).eNorm.aemeasurable
  rw [lintegral_enorm_sq, lintegral_enorm_sq, ← mul_pow] at h
  have h1 : ∫⁻ x, ‖φ x‖ₑ * ‖χ x‖ₑ ≤ ‖φ‖ₑ * ‖χ‖ₑ := ENNReal.le_of_sq_le_sq h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
    (Measurable.aestronglyMeasurable (by
      exact (measurable_apply φ).norm.mul (measurable_apply χ).norm))]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using h1

lemma integrable_conj_mul (φ χ : L2 ι) : Integrable fun x => conj (φ x) * χ x := by
  simpa [mul_comm] using L2.integrable_inner (𝕜 := ℂ) φ χ

lemma integral_conj_mul (φ χ : L2 ι) : ∫ x, conj (φ x) * χ x = ⟪φ, χ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

/-- **The density matrix is the integral kernel of `ρ`**:
`⟨φ, ρ χ⟩ = ∫∫ φ(x)* ρ(x, y) χ(y) dx dy` for all `φ`, `χ`. -/
theorem integral_densityMatrix [Countable κ] (hp : ∀ i, 0 ≤ p i)
    (hfin : ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 ≠ ⊤)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) (φ χ : L2 ι) :
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      conj (φ z.1) * χ z.2 * densityMatrix p ψ z = ⟪φ, ρ χ⟫_ℂ := by
  set F : κ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℂ := fun i z =>
    (p i : ℂ) * ((conj (φ z.1) * ψ i z.1) * (conj (ψ i z.2) * χ z.2)) with hF
  have hFi : ∀ i, Integrable (F i) := fun i =>
    ((integrable_conj_mul φ (ψ i)).mul_prod (integrable_conj_mul (ψ i) χ)).const_mul _
  have hs : Summable fun i => p i * ‖ψ i‖ ^ 2 := by
    refine (summable_iff_tsum_ofReal_ne_top fun i => mul_nonneg (hp i) (by positivity)).2 ?_
    simpa only [ENNReal.ofReal_mul (hp _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      using hfin
  have hn : Summable fun i => ∫ z, ‖F i z‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _) (fun i => ?_)
      (hs.mul_left (‖φ‖ * ‖χ‖))
    have h1 : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖F i z‖ = p i * ((‖φ z.1‖ * ‖ψ i z.1‖) * (‖ψ i z.2‖ * ‖χ z.2‖)) := fun z => by
      simp only [hF, norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (hp i)]
    simp_rw [h1]
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul (L := ℝ)
      (fun x => ‖φ x‖ * ‖ψ i x‖) fun y => ‖ψ i y‖ * ‖χ y‖]
    calc p i * ((∫ x, ‖φ x‖ * ‖ψ i x‖) * ∫ y, ‖ψ i y‖ * ‖χ y‖)
        ≤ p i * ((‖φ‖ * ‖ψ i‖) * (‖ψ i‖ * ‖χ‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hp i)
          exact mul_le_mul (integral_norm_mul_norm_le _ _) (integral_norm_mul_norm_le _ _)
            (integral_nonneg fun x => by positivity) (by positivity)
      _ = ‖φ‖ * ‖χ‖ * (p i * ‖ψ i‖ ^ 2) := by ring
  have h2 := hasSum_integral_of_summable_integral_norm hFi hn
  have h3 : HasSum (fun i => ∫ z, F i z) ⟪φ, ρ χ⟫_ℂ := by
    refine ((h χ).mapL (innerSL ℂ φ)).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, Wigner.proj, rankOne_apply, inner_smul_right]
    simp only [hF]
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
      (fun x => conj (φ x) * ψ i x) fun y => conj (ψ i y) * χ y, integral_conj_mul,
      integral_conj_mul, mul_comm ⟪ψ i, χ⟫_ℂ]
  rw [← h2.unique h3]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change conj (φ z.1) * χ z.2 * densityMatrix p ψ z = ∑' i, F i z
  rw [densityMatrix, ← tsum_mul_left]
  exact tsum_congr fun i => by simp only [hF]; ring

/-- The Hermite coefficients of the density matrix are the matrix elements `⟨h_α, ρ h_β⟩`. -/
theorem integral_hermitePi_mul_densityMatrix [Countable κ] (hp : ∀ i, 0 ≤ p i)
    (hfin : ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 ≠ ⊤)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) (α β : ι → ℕ) :
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      hermitePi α z.1 * hermitePi β z.2 * densityMatrix p ψ z =
        ⟪hermitePiBasis α, ρ (hermitePiBasis β)⟫_ℂ := by
  rw [← integral_densityMatrix hp hfin h]
  have hc : ∀ α : ι → ℕ, hermitePiBasis α =ᵐ[volume] hermitePi α := fun α => by
    rw [← toLp_hermitePi]
    exact coeFn_toLp (hermitePi α) two_ne_zero
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hc α),
    Measure.quasiMeasurePreserving_snd.ae (hc β)] with z h1 h2
  rw [h1, h2]
  congr 2
  simp [hermitePi_apply, hermitePiFun, map_prod, Complex.conj_ofReal]

/-- **The density matrix depends only on `ρ`**, not on the decomposition (almost everywhere). -/
theorem densityMatrix_ae_eq [Countable κ] {κ' : Type*} [Countable κ'] {p' : κ' → ℝ}
    {ψ' : κ' → L2 ι} (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    (h' : ∀ x, HasSum (fun i => (p' i : ℂ) • Wigner.proj (ψ' i) x) (ρ x)) :
    densityMatrix p ψ =ᵐ[volume] densityMatrix p' ψ' := by
  have hf := (tsum_weight_mul_enorm_sq hρ hp h).trans_ne ENNReal.one_ne_top
  have hf' := (tsum_weight_mul_enorm_sq hρ hp' h').trans_ne ENNReal.one_ne_top
  refine ae_eq_of_integral_hermitePi_eq (memLp_densityMatrix hp hf) (memLp_densityMatrix hp' hf')
    fun α β => ?_
  rw [integral_hermitePi_mul_densityMatrix hp hf h, integral_hermitePi_mul_densityMatrix hp' hf' h']

/-! ### Theorem 4, (a) ⇔ (e) -/

/-- **Theorem 4, (a) ⇔ (e).** Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator, for instance in its
spectral decomposition. Then `ρ` is a Schwartz ensemble iff its density matrix `ρ(x, y)` is a
Schwartz function on `ℝᵈ × ℝᵈ` (almost everywhere equal to one). -/
theorem isSchwartzDensity_iff_densityMatrix [Countable κ] [Nonempty ι] (hρ : IsDensityOperator ρ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) :
    IsSchwartzDensity ρ ↔ ∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ℂ),
      f =ᵐ[volume] densityMatrix p ψ := by
  have hfin := (tsum_weight_mul_enorm_sq hρ hp h).trans_ne ENNReal.one_ne_top
  rw [exists_ae_eq_prod_iff (memLp_densityMatrix hp hfin)]
  simp_rw [integral_hermitePi_mul_densityMatrix hp hfin h]
  have hν := fun α => oscillatorEigenvalue_nonneg (ι := ι) α
  set w : (ι → ℕ) → ℝ := fun α => (⟪hermitePiBasis α, ρ (hermitePiBasis α)⟫_ℂ).re
  have hw0 : ∀ α, 0 ≤ w α := fun α => ContinuousLinearMap.re_inner_apply_nonneg hρ.nonneg _
  have hw1 : ∀ α, w α ≤ 1 := fun α => by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hermitePiBasis.orthonormal.1 α, one_mul]
    refine (ρ.le_opNorm _).trans ?_
    rw [hermitePiBasis.orthonormal.1 α, mul_one]
    exact hρ.norm_le_one
  constructor
  · -- `|ρ_αβ|² ≤ w_α w_β`
    intro hS k
    set M := (countMoment (2 * k) ρ).toReal
    have hM : ∀ α, oscillatorEigenvalue ι α ^ (2 * k) * w α ≤ M := fun α =>
      eigenvalue_pow_mul_re_inner_le (hS.2 _) α
    refine ⟨√(2 ^ (2 * k) * (M + M)), fun α β => Real.le_sqrt_of_sq_le ?_⟩
    have h1 : (oscillatorEigenvalue ι α + oscillatorEigenvalue ι β) ^ (2 * k) ≤
        2 ^ (2 * k) *
          (oscillatorEigenvalue ι α ^ (2 * k) + oscillatorEigenvalue ι β ^ (2 * k)) := by
      have ha := pow_nonneg (hν α) (2 * k)
      have hb := pow_nonneg (hν β) (2 * k)
      rcases le_total (oscillatorEigenvalue ι α) (oscillatorEigenvalue ι β) with hab | hab
      · refine (pow_le_pow_left₀ (add_nonneg (hν α) (hν β)) (b := 2 * oscillatorEigenvalue ι β)
          (by linarith) _).trans ?_
        rw [mul_pow]
        gcongr
        linarith
      · refine (pow_le_pow_left₀ (add_nonneg (hν α) (hν β)) (b := 2 * oscillatorEigenvalue ι α)
          (by linarith) _).trans ?_
        rw [mul_pow]
        gcongr
        linarith
    rw [mul_pow, ← pow_mul']
    calc (oscillatorEigenvalue ι α + oscillatorEigenvalue ι β) ^ (2 * k) *
          ‖⟪hermitePiBasis α, ρ (hermitePiBasis β)⟫_ℂ‖ ^ 2
        ≤ 2 ^ (2 * k) * (oscillatorEigenvalue ι α ^ (2 * k) +
            oscillatorEigenvalue ι β ^ (2 * k)) * (w α * w β) :=
          mul_le_mul h1 (norm_inner_apply_sq_le hρ.nonneg _ _) (by positivity)
            (mul_nonneg (by positivity) (add_nonneg (pow_nonneg (hν α) _) (pow_nonneg (hν β) _)))
      _ = 2 ^ (2 * k) * (oscillatorEigenvalue ι α ^ (2 * k) * w α * w β +
            oscillatorEigenvalue ι β ^ (2 * k) * w β * w α) := by ring
      _ ≤ 2 ^ (2 * k) * (M + M) := by
          have hc : ∀ α β, oscillatorEigenvalue ι α ^ (2 * k) * w α * w β ≤ M := fun α β =>
            (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (hν α) _) (hw0 α)) (hw1 β)).trans (hM α)
          gcongr
          · exact hc α β
          · exact hc β α
  · -- the diagonal
    refine fun hS => ⟨hρ, fun k => ?_⟩
    obtain ⟨C, hC⟩ := hS (2 * Fintype.card ι + k)
    have h0 : ∀ α, 0 ≤ oscillatorEigenvalue ι α ^ k * w α := fun α =>
      mul_nonneg (pow_nonneg (hν α) k) (hw0 α)
    have hs : Summable fun α => oscillatorEigenvalue ι α ^ k * w α := by
      refine summable_of_eigenvalue_pow_mul_le h0 (C := C) fun α => ?_
      refine le_trans ?_ (hC α α)
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (hν α) (le_add_of_nonneg_left (hν α)) _)
        (Complex.re_le_norm _) (hw0 α)
        (pow_nonneg (add_nonneg (hν α) (hν α)) _)
    have h1 := (summable_iff_tsum_ofReal_ne_top h0).1 hs
    simp only [ENNReal.ofReal_mul (pow_nonneg (hν _) k)] at h1
    exact h1

end SchwartzEnsembles
