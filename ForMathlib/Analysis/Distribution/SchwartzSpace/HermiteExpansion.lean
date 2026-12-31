/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Hermite
import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteEquiv
import ForMathlib.Analysis.InnerProductSpace.PositiveTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Hermite expansions in `𝓢(ℝ^ι)`, and the second moments of a function in `L²(ℝ^ι)`

The Hermite expansion `∑_α ⟪h_α, f⟫ h_α` of a Schwartz function `f` on `ℝ^ι` converges to `f` in the
Schwartz topology. So the span of the Hermite functions `h_α` is a core for the multiplication by a
coordinate `xᵢ`: for every `f ∈ L²`

`∑_α |⟪(xᵢ - a) h_α, f⟫|² = ∫ |xᵢ - a|² |f(x)|² dx`,

where both sides can be infinite.

## Main results

* `SchwartzMap.hasSum_hermitePi`: the Hermite expansion converges in `𝓢(ℝ^ι)`;
* `SchwartzMap.tsum_enorm_inner_coord_sub_mul`: the second moments in terms of the Hermite
  functions.

## References

* B. Simon, Distributions and their Hermite expansions, J. Math. Phys. 12 (1971) 140–148.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate ContDiff

@[expose] public noncomputable section

namespace SchwartzMap

variable {ι : Type*} [Fintype ι]

/-- **The Hermite expansion of a Schwartz function converges in `𝓢(ℝ^ι)`.** -/
theorem hasSum_hermitePi [Nonempty ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    HasSum (fun α => hermiteCoeff α f • hermitePi α) f := by
  classical
  set c : (ι → ℕ) → ℂ := fun α => hermiteCoeff α f
  have hc : ∀ K, coeffNorm K c ≠ ⊤ := fun K => hermiteNorm_ne_top K f
  -- the coefficients outside of a finite set
  let r : Finset (ι → ℕ) → (ι → ℕ) → ℂ := fun S α => if α ∈ S then 0 else c α
  have hr : ∀ S K, coeffNorm K (r S) ≤ coeffNorm K c := fun S K => iSup_mono fun α => by
    simp only [r]
    split_ifs <;> simp
  have hr' : ∀ S K, coeffNorm K (r S) ≠ ⊤ := fun S K => ne_top_of_le_ne_top (hc K) (hr S K)
  have h1 : ∀ S, f - ∑ α ∈ S, c α • hermitePi α = hermiteSeries (r S) (hr' S) := fun S =>
    eq_of_hermiteCoeff_eq fun β => by
      rw [hermiteCoeff_hermiteSeries, map_sub, map_sum]
      simp only [map_smul, hermiteCoeff_hermitePi, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, r]
      split_ifs <;> simp [c]
  rw [HasSum, SummationFilter.unconditional_filter,
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι) ℂ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  obtain ⟨C, hC, L, hL⟩ := exists_seminorm_hermiteSeries_le (ι := ι) k m
  -- the tail of the sum of the weighted coefficients
  set w : (ι → ℕ) → ℝ≥0∞ := fun α => (hermiteWeight α : ℝ≥0∞) ^ L * ‖c α‖ₑ
  have hw : ∑' α, w α ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top tsum_invSq_ne_top) (hc _)) (tsum_weight_mul_le L c)
  have h2 : ∀ S : Finset (ι → ℕ), coeffNorm L (r S) ≤ ∑' α : {α // α ∉ S}, w α := fun S =>
    iSup_le fun α => by
      by_cases hα : α ∈ S
      · simp [r, hα]
      · simp only [r, ite_eq_right hα]
        exact le_tsum (fun α : {α // α ∉ S} => w α) ⟨α, hα⟩
  have h3 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_tsum_compl_atTop_zero hw)
    (.inr hC)
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with S hS
  have h4 := (hL (r S) (hr' S)).trans_lt ((mul_le_mul_right (h2 S) C).trans_lt hS)
  rw [← h1, ENNReal.ofReal_lt_ofReal_iff hε] at h4
  change SchwartzMap.seminorm ℂ k m _ < ε
  rwa [map_sub_rev]

/-! ### The second moments -/

/-- The function `(xᵢ - a) φ` of a Schwartz function `φ`, in `L²`. -/
def coordSubLp (i : ι) (a : ℝ) :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (toLpCLM ℂ ℂ 2 volume).comp (coordMulCLM i - (a : ℂ) • ContinuousLinearMap.id ℂ _)

lemma coeFn_coordSubLp (i : ι) (a : ℝ) (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    coordSubLp i a φ =ᵐ[volume] fun x => ((x i - a : ℝ) : ℂ) * φ x := by
  filter_upwards [(coordMulCLM i φ - (a : ℂ) • φ).coeFn_toLp two_ne_zero volume] with x hx
  refine hx.trans ?_
  rw [sub_apply, smul_apply, coordMulCLM_apply, smul_eq_mul]
  push_cast
  ring

variable {i : ι} {a : ℝ} {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))}

private lemma eLpNorm_two_sq {u : EuclideanSpace ℝ ι → ℂ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := u) (p := 2) two_ne_zero hu
  simpa using h1

private lemma eLpNorm_coord_sub_mul_sq (i : ι) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    eLpNorm (fun x => ((x i - a : ℝ) : ℂ) * f x) 2 volume ^ 2 =
      ∫⁻ x, ‖((x i - a : ℝ) : ℂ) * f x‖ₑ ^ 2 := by
  have h1 : Continuous fun x : EuclideanSpace ℝ ι => ((x i - a : ℝ) : ℂ) := by fun_prop
  exact eLpNorm_two_sq (h1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))

private lemma tsum_enorm_inner_basis_sq (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ∑' α, ‖⟪hermitePiBasis α, g⟫_ℂ‖ₑ ^ 2 = ‖g‖ₑ ^ 2 := by
  have h1 := hermitePiBasis.tsum_ofReal_norm_inner_sq g
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h1

private lemma tsum_of_memLp (h : MemLp (fun x => ((x i - a : ℝ) : ℂ) * f x) 2 volume) :
    ∑' α, ‖⟪coordSubLp i a (hermitePi α), f⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ x, ‖((x i - a : ℝ) : ℂ) * f x‖ₑ ^ 2 := by
  have h1 : ∀ α, ⟪coordSubLp i a (hermitePi α), f⟫_ℂ = ⟪hermitePiBasis α, h.toLp⟫_ℂ := fun α => by
    rw [← toLp_hermitePi, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coordSubLp i a (hermitePi α), (hermitePi α).coeFn_toLp two_ne_zero volume,
      h.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    rw [show (starRingEnd ℂ) ((x i - a : ℝ) : ℂ) = ((x i - a : ℝ) : ℂ) from Complex.conj_ofReal _]
    ring
  simp only [h1]
  rw [tsum_enorm_inner_basis_sq, Lp.eNorm_toLp, eLpNorm_coord_sub_mul_sq]

private lemma memLp_of_tsum_ne_top (h : ∑' α, ‖⟪coordSubLp i a (hermitePi α), f⟫_ℂ‖ₑ ^ 2 ≠ ⊤) :
    MemLp (fun x => ((x i - a : ℝ) : ℂ) * f x) 2 volume := by
  have : Nonempty ι := ⟨i⟩
  -- the function `g` with the amplitudes `⟪(xᵢ - a) h_α, f⟫`
  let y : lp (fun _ : ι → ℕ => ℂ) 2 :=
    ⟨fun α => ⟪coordSubLp i a (hermitePi α), f⟫_ℂ, memℓp_gen (by
      have h1 := ENNReal.summable_toReal h
      simpa using h1)⟩
  set g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) := hermitePiBasis.repr.symm y
  have hg : ∀ α, ⟪hermitePiBasis α, g⟫_ℂ = ⟪coordSubLp i a (hermitePi α), f⟫_ℂ := fun α => by
    rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  -- it is `(xᵢ - a) f` on the Schwartz functions
  have h1 : ∀ φ : 𝓢(EuclideanSpace ℝ ι, ℂ), ⟪coordSubLp i a φ, f⟫_ℂ = ⟪φ.toLp 2, g⟫_ℂ := fun φ => by
    have h2 := ((hasSum_hermitePi φ).mapL (coordSubLp i a)).mapL (innerSL ℂ f)
    have h3 := ((hasSum_hermitePi φ).mapL (toLpCLM ℂ ℂ 2 volume)).mapL (innerSL ℂ g)
    have h4 : ⟪f, coordSubLp i a φ⟫_ℂ = ⟪g, φ.toLp 2⟫_ℂ := by
      refine h2.unique (h3.congr_fun fun α => ?_)
      simp only [map_smul, innerSL_apply_apply, toLpCLM_apply, toLp_hermitePi]
      rw [← inner_conj_symm f, ← inner_conj_symm g, hg]
    rw [← inner_conj_symm, h4, inner_conj_symm]
  have h2 : (fun x => ((x i - a : ℝ) : ℂ) * f x) =ᵐ[volume] g := by
    have hloc : LocallyIntegrable f (volume : Measure (EuclideanSpace ℝ ι)) :=
      (Lp.memLp f).locallyIntegrable one_le_two
    refine ae_eq_of_integral_contDiff_smul_eq ?_ ((Lp.memLp g).locallyIntegrable one_le_two)
      fun k hk hk' => ?_
    · have h3 : Continuous fun x : EuclideanSpace ℝ ι => ((x i - a : ℝ) : ℂ) := by fun_prop
      exact hloc.continuous_mul h3
    · let φ : 𝓢(EuclideanSpace ℝ ι, ℂ) := (hk'.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hk)
      have hφ : ∀ x, φ x = (k x : ℂ) := fun x => rfl
      have h3 := h1 φ
      rw [L2.inner_def, L2.inner_def] at h3
      refine Eq.trans (integral_congr_ae ?_) (h3.trans (integral_congr_ae ?_))
      · filter_upwards [coeFn_coordSubLp i a φ] with x hx
        rw [hx, hφ, RCLike.inner_apply, ← Complex.ofReal_mul,
          show (starRingEnd ℂ) ((((x i - a) * k x : ℝ)) : ℂ) = _ from Complex.conj_ofReal _,
          Complex.real_smul]
        push_cast
        ring
      · filter_upwards [φ.coeFn_toLp two_ne_zero volume] with x hx
        rw [hx, hφ, RCLike.inner_apply,
          show (starRingEnd ℂ) ((k x : ℝ) : ℂ) = _ from Complex.conj_ofReal _, Complex.real_smul,
          mul_comm]
  exact (memLp_congr_ae h2).2 (Lp.memLp g)

/-- **The second moments of a function in `L²`**: `∑_α |⟪(xᵢ - a) h_α, f⟫|² = ∫ |xᵢ - a|² |f|²`,
where both sides can be infinite. -/
theorem tsum_enorm_inner_coord_sub_mul (i : ι) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ∑' α, ‖⟪coordSubLp i a (hermitePi α), f⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ x, ‖((x i - a : ℝ) : ℂ) * f x‖ₑ ^ 2 := by
  by_cases h : MemLp (fun x => ((x i - a : ℝ) : ℂ) * f x) 2 volume
  · exact tsum_of_memLp h
  · have h1 : ∑' α, ‖⟪coordSubLp i a (hermitePi α), f⟫_ℂ‖ₑ ^ 2 = ⊤ :=
      not_not.1 fun h1 => h (memLp_of_tsum_ne_top h1)
    have h2 : ∫⁻ x, ‖((x i - a : ℝ) : ℂ) * f x‖ₑ ^ 2 = ⊤ := by
      rw [← eLpNorm_coord_sub_mul_sq,
        not_lt_top_iff.1 ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).not.1 h)]
      rfl
    rw [h1, h2]

end SchwartzMap
