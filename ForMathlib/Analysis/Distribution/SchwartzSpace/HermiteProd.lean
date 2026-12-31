/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.OscillatorSeminorm

/-!
# Hermite functions on a product

The Hermite functions on `ℝ^(ι ⊕ κ)` are the products `h_α(x) h_β(y)` of Hermite functions on `ℝ^ι`
and `ℝ^κ`, and their eigenvalue of the harmonic oscillator is `λ_α + λ_β`. So a square integrable
function `K` on `ℝ^ι × ℝ^κ` is (almost everywhere equal to) a Schwartz function if and only if its
coefficients `∫ h_α(x) h_β(y) K(x, y)` decrease faster than every power of `λ_α + λ_β`.

## Main definitions

* `SchwartzMap.euclideanSumEquiv`: the linear equivalence `ℝ^(ι ⊕ κ) ≃ ℝ^ι × ℝ^κ`.

## Main results

* `SchwartzMap.hermitePi_euclideanSumEquiv_symm`: `h_γ(x, y) = h_α(x) h_β(y)`;
* `SchwartzMap.ae_eq_of_integral_hermitePi_eq`: the coefficients determine the function;
* `SchwartzMap.exists_ae_eq_prod_iff`: the criterion.
-/

open MeasureTheory TauCeti
open scoped SchwartzMap InnerProductSpace

@[expose] public noncomputable section

namespace SchwartzMap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable (ι κ) in
/-- The linear equivalence `ℝ^(ι ⊕ κ) ≃ ℝ^ι × ℝ^κ`. -/
def euclideanSumEquiv :
    EuclideanSpace ℝ (ι ⊕ κ) ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ : ι ⊕ κ => ℝ).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))

@[simp]
lemma euclideanSumEquiv_symm_inl (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (i : ι) :
    (euclideanSumEquiv ι κ).symm z (.inl i) = z.1 i := rfl

@[simp]
lemma euclideanSumEquiv_symm_inr (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (j : κ) :
    (euclideanSumEquiv ι κ).symm z (.inr j) = z.2 j := rfl

/-- The equivalence preserves the Lebesgue measure. -/
lemma measurePreserving_euclideanSumEquiv : MeasurePreserving (euclideanSumEquiv ι κ) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ : ι ⊕ κ => ℝ).measurePreserving

/-- **The Hermite functions on `ℝ^(ι ⊕ κ)`** are products of Hermite functions. -/
lemma hermitePi_euclideanSumEquiv_symm (γ : ι ⊕ κ → ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    hermitePi γ ((euclideanSumEquiv ι κ).symm z) =
      hermitePi (fun i => γ (.inl i)) z.1 * hermitePi (fun j => γ (.inr j)) z.2 := by
  simp only [hermitePi_apply, hermitePiFun, Fintype.prod_sum_type, euclideanSumEquiv_symm_inl,
    euclideanSumEquiv_symm_inr]

/-- The eigenvalues add. -/
lemma oscillatorEigenvalue_sum (γ : ι ⊕ κ → ℕ) :
    oscillatorEigenvalue (ι ⊕ κ) γ = oscillatorEigenvalue ι (fun i => γ (.inl i)) +
      oscillatorEigenvalue κ (fun j => γ (.inr j)) := by
  simp only [oscillatorEigenvalue, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
  ring

/-- The coefficients of `K`, as a function on `ℝ^(ι ⊕ κ)`. -/
lemma inner_hermitePiBasis_comp_euclideanSumEquiv
    {K : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℂ} (hK : MemLp K 2) (γ : ι ⊕ κ → ℕ) :
    ⟪hermitePiBasis γ,
        (hK.comp_measurePreserving
          (measurePreserving_euclideanSumEquiv (ι := ι) (κ := κ))).toLp⟫_ℂ =
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
        hermitePi (fun i => γ (.inl i)) z.1 * hermitePi (fun j => γ (.inr j)) z.2 * K z := by
  have he := measurePreserving_euclideanSumEquiv (ι := ι) (κ := κ)
  rw [← he.integral_comp (euclideanSumEquiv ι κ).toHomeomorph.measurableEmbedding,
    ← toLp_hermitePi, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp (hermitePi γ) two_ne_zero,
    (hK.comp_measurePreserving he).coeFn_toLp] with x h1 h2
  rw [h1, h2, ← hermitePi_euclideanSumEquiv_symm, ContinuousLinearEquiv.symm_apply_apply,
    hermitePi_apply]
  simp [hermitePiFun, map_prod, Complex.conj_ofReal, mul_comm]

/-- The equivalence in the other direction preserves the Lebesgue measure. -/
lemma measurePreserving_euclideanSumEquiv_symm : MeasurePreserving (euclideanSumEquiv ι κ).symm :=
  measurePreserving_euclideanSumEquiv.symm (euclideanSumEquiv ι κ).toHomeomorph.toMeasurableEquiv

/-- From an almost everywhere equality on `ℝ^(ι ⊕ κ)` to one on `ℝ^ι × ℝ^κ`. -/
lemma ae_eq_of_comp_euclideanSumEquiv {K K' : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℂ}
    (h : K ∘ euclideanSumEquiv ι κ =ᵐ[volume] K' ∘ euclideanSumEquiv ι κ) : K =ᵐ[volume] K' := by
  filter_upwards [measurePreserving_euclideanSumEquiv_symm.quasiMeasurePreserving.ae h] with z hz
  simpa using hz

/-- A square integrable function on `ℝ^ι × ℝ^κ` is determined by its Hermite coefficients. -/
theorem ae_eq_of_integral_hermitePi_eq {K K' : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℂ}
    (hK : MemLp K 2) (hK' : MemLp K' 2)
    (h : ∀ (α : ι → ℕ) (β : κ → ℕ),
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, hermitePi α z.1 * hermitePi β z.2 * K z =
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, hermitePi α z.1 * hermitePi β z.2 * K' z) :
    K =ᵐ[volume] K' := by
  have he := measurePreserving_euclideanSumEquiv (ι := ι) (κ := κ)
  refine ae_eq_of_comp_euclideanSumEquiv (((hK.comp_measurePreserving he).toLp_eq_toLp_iff
    (hK'.comp_measurePreserving he)).1 (eq_of_inner_hermitePiBasis_eq fun γ => ?_))
  rw [inner_hermitePiBasis_comp_euclideanSumEquiv hK,
    inner_hermitePiBasis_comp_euclideanSumEquiv hK']
  exact h _ _

/-- **Schwartz functions on a product.** A square integrable function `K` on `ℝ^ι × ℝ^κ` is almost
everywhere equal to a Schwartz function iff its Hermite coefficients `∫ h_α(x) h_β(y) K(x, y)`
decrease faster than every power of `λ_α + λ_β`. -/
theorem exists_ae_eq_prod_iff [Nonempty ι] {K : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℂ}
    (hK : MemLp K 2) :
    (∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, ℂ), f =ᵐ[volume] K) ↔
      ∀ k : ℕ, ∃ C : ℝ, ∀ (α : ι → ℕ) (β : κ → ℕ),
        (oscillatorEigenvalue ι α + oscillatorEigenvalue κ β) ^ k *
          ‖∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
            hermitePi α z.1 * hermitePi β z.2 * K z‖ ≤ C := by
  classical
  have he := measurePreserving_euclideanSumEquiv (ι := ι) (κ := κ)
  have hg : MemLp (K ∘ euclideanSumEquiv ι κ) 2 := hK.comp_measurePreserving he
  set g := hg.toLp with hgdef
  have h2 := inner_hermitePiBasis_comp_euclideanSumEquiv hK
  -- Schwartz functions on both spaces
  have h1 : (∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, ℂ), f =ᵐ[volume] K) ↔
      ∃ f : 𝓢(EuclideanSpace ℝ (ι ⊕ κ), ℂ), f.toLp 2 = g := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨compCLMOfContinuousLinearEquiv ℂ (euclideanSumEquiv ι κ) f, Lp.ext ?_⟩
      filter_upwards [coeFn_toLp (compCLMOfContinuousLinearEquiv ℂ (euclideanSumEquiv ι κ) f)
          two_ne_zero,
        hg.coeFn_toLp, he.quasiMeasurePreserving.ae hf] with x h1 h2 h3
      rw [h1, h2]
      exact h3
    · rintro ⟨f, hf⟩
      refine ⟨compCLMOfContinuousLinearEquiv ℂ (euclideanSumEquiv ι κ).symm f, ?_⟩
      refine ae_eq_of_comp_euclideanSumEquiv ?_
      filter_upwards [coeFn_toLp f two_ne_zero, hg.coeFn_toLp] with x h1 h2
      rw [← h2, ← hgdef, ← hf, h1]
      exact congrArg f ((euclideanSumEquiv ι κ).symm_apply_apply x)
  rw [h1, exists_toLp_eq_iff_pow_mul_le]
  refine forall_congr' fun k => exists_congr fun C => ⟨fun h α β => ?_, fun h γ => ?_⟩
  · have := h (Sum.elim α β)
    rwa [h2, oscillatorEigenvalue_sum] at this
  · rw [h2, oscillatorEigenvalue_sum]
    exact h _ _

end SchwartzMap
