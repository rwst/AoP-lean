/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.WignerTransform
public import QuantumEnsembles.SchwartzSpace.DensityMatrix

/-!
# The Wigner function of a Schwartz ensemble

Theorem 4 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`), the equivalence
of (e) and (f), and the full theorem. Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator on `L²(ℝᵈ)`,
with density matrix `ρ(x, y)`. With `ħ = 1` its Wigner function is
`W(x, p) = (2π)⁻ᵈ ∫ ρ(x + s/2, x - s/2) e^{-i⟨p, s⟩} ds`. All moments of the count operator are
finite in `ρ` if and only if

* (f) the Wigner function is a Schwartz function on phase space (almost everywhere equal to one).

**The proof.** The Wigner transform is a bijection of the Schwartz space of `ℝᵈ × ℝᵈ`
(`SchwartzMap.wignerTransformCLM_bijective`). To go back from (f) to (e) one needs that the Wigner
function determines the density matrix, which the note leaves implicit. It holds because
`|ρ(x, y)| ≤ ρ(x, x) + ρ(y, y)`, so `s ↦ ρ(x + s/2, x - s/2)` is integrable for every `x`, and an
integrable function is determined by its Fourier transform.

## Main definitions

* `wignerFunction p ψ`: the Wigner function of the mixture `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`.

## Main results

* `integrable_densityMatrix_shear`: the integral in `W(x, p)` converges for all `x`, `p`;
* `wignerFunction_ae_eq`: the Wigner function does not depend on the decomposition;
* `isSchwartzDensity_iff_wignerFunction`: (a) ⇔ (f);
* `schwartz_ensembles_tfae`: **Theorem 4**, the equivalence of (a)–(f).
-/

open MeasureTheory QuantumMechanics SchwartzMap ContinuousLinearMap InnerProductSpace Module
open PhyslibAlpha.ProbabilisticTheory
open scoped ENNReal NNReal SchwartzMap

@[expose] public noncomputable section

namespace SchwartzEnsembles

universe u

variable {ι : Type u} [Fintype ι] {κ : Type*} {ρ : L2 ι →L[ℂ] L2 ι} {p : κ → ℝ} {ψ : κ → L2 ι}

/-- **The Wigner function** `W(x, p) = (2π)⁻ᵈ ∫ ρ(x + s/2, x - s/2) e^{-i⟨p, s⟩} ds` of the mixture
`∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|`, with `ħ = 1`. -/
def wignerFunction (p : κ → ℝ) (ψ : κ → L2 ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℂ :=
  wignerTransform (densityMatrix p ψ)

/-- The definition written out. -/
lemma wignerFunction_apply (x k : EuclideanSpace ℝ ι) :
    wignerFunction p ψ (x, k) = ((2 * Real.pi) ^ Fintype.card ι : ℂ)⁻¹ *
      ∫ s : EuclideanSpace ℝ ι, densityMatrix p ψ (x + (2⁻¹ : ℝ) • s, x - (2⁻¹ : ℝ) • s) *
        Complex.exp (-(Complex.I * ⟪k, s⟫_ℝ)) := by
  rw [wignerFunction, wignerTransform, finrank_euclideanSpace]

/-- `|ρ(x, y)| ≤ ρ(x, x) + ρ(y, y)`. -/
lemma enorm_densityMatrix_le (hp : ∀ i, 0 ≤ p i) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖densityMatrix p ψ z‖ₑ ≤ positionDensity p ψ z.1 + positionDensity p ψ z.2 := by
  refine ENNReal.le_of_sq_le_sq ((enorm_densityMatrix_sq_le hp z).trans ?_)
  rw [sq]
  exact mul_le_mul' le_self_add le_add_self

/-- The integral of `x ↦ F (a + c x)`. -/
lemma lintegral_comp_add_smul_ne_top {F : EuclideanSpace ℝ ι → ℝ≥0∞} (hF : Measurable F)
    (h : ∫⁻ x, F x ≠ ⊤) (a : EuclideanSpace ℝ ι) {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ s, F (a + c • s) ≠ ⊤ := by
  have h1 := lintegral_map (μ := volume) (hF.comp (measurable_const_add a))
    (measurable_const_smul (α := EuclideanSpace ℝ ι) c)
  rw [Measure.map_addHaar_smul _ hc, lintegral_smul_measure] at h1
  simp only [Function.comp_apply] at h1
  rw [← h1, lintegral_add_left_eq_self]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

/-- **The integral in the Wigner function converges**: for every `x` the function
`s ↦ ρ(x + s/2, x - s/2)` is integrable. -/
theorem integrable_densityMatrix_shear [Countable κ] (hp : ∀ i, 0 ≤ p i)
    (hfin : ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 ≠ ⊤) (x : EuclideanSpace ℝ ι) :
    Integrable fun s => densityMatrix p ψ (wignerShear (EuclideanSpace ℝ ι) (x, s)) := by
  have hm : Measurable fun s => densityMatrix p ψ (wignerShear (EuclideanSpace ℝ ι) (x, s)) :=
    measurable_densityMatrix.comp ((wignerShear (EuclideanSpace ℝ ι)).continuous.measurable.comp
      measurable_prodMk_left)
  have hn : Measurable (positionDensity p ψ) := measurable_positionDensity
  have hn1 : ∫⁻ x, positionDensity p ψ x ≠ ⊤ := by rwa [lintegral_positionDensity]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun s => enorm_densityMatrix_le hp _) ?_
  have h1 := lintegral_comp_add_smul_ne_top hn hn1 x (c := 2⁻¹) (by norm_num)
  have h2 := lintegral_comp_add_smul_ne_top hn hn1 x (c := -2⁻¹) (by norm_num)
  simp only [neg_smul, ← sub_eq_add_neg] at h2
  rw [lintegral_add_left (by
    exact hn.comp ((measurable_const_smul (2⁻¹ : ℝ)).const_add x))]
  exact (ENNReal.add_ne_top.2 ⟨h1, h2⟩).lt_top

/-- **The Wigner function depends only on `ρ`**, not on the decomposition (almost everywhere). -/
theorem wignerFunction_ae_eq [Countable κ] {κ' : Type*} [Countable κ'] {p' : κ' → ℝ}
    {ψ' : κ' → L2 ι} (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    (h' : ∀ x, HasSum (fun i => (p' i : ℂ) • Wigner.proj (ψ' i) x) (ρ x)) :
    wignerFunction p ψ =ᵐ[volume] wignerFunction p' ψ' :=
  wignerTransform_ae_eq (densityMatrix_ae_eq hρ hp hp' h h')

/-- **Theorem 4, (a) ⇔ (f).** Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator, for instance in its
spectral decomposition. Then `ρ` is a Schwartz ensemble iff its Wigner function is a Schwartz
function on phase space (almost everywhere equal to one). -/
theorem isSchwartzDensity_iff_wignerFunction [Countable κ] [Nonempty ι] (hρ : IsDensityOperator ρ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) :
    IsSchwartzDensity ρ ↔ ∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ℂ),
      f =ᵐ[volume] wignerFunction p ψ := by
  rw [isSchwartzDensity_iff_densityMatrix hρ hp h, wignerFunction,
    exists_schwartz_ae_eq_wignerTransform_iff measurable_densityMatrix (.of_forall fun x =>
      integrable_densityMatrix_shear hp
        ((tsum_weight_mul_enorm_sq hρ hp h).trans_ne ENNReal.one_ne_top) x)]

/-- **Theorem 4.** Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator on `L²(ℝᵈ)`, a countable
mixture with `pᵢ > 0`. By `exists_spectral_decomposition` every density operator has such a decomposition, with
orthonormal `ψᵢ`. The following are equivalent:
1. (a) all moments `M_k(ρ)` are finite;
2. (b) `ρ` maps `L²(ℝᵈ)` into the Schwartz space;
3. (c), strong reading: every `Xⁿ Pᵐ ρ` is defined, with `ρ φ` a Schwartz function for every `φ`,
  and is trace class;
4. (c), weak reading: every `Xⁿ Pᵐ ρ` is defined, with the largest domain of `Xⁿ Pᵐ`, and is trace
  class;
5. (d) every `ψᵢ` is a Schwartz function, and `∑ᵢ pᵢ |⟨ψᵢ, Xⁿ Pᵐ ψᵢ⟩| < ∞` for all `n`, `m`;
6. (e) the density matrix `ρ(x, y)` is a Schwartz function on `ℝᵈ × ℝᵈ`;
7. (f) the Wigner function `W(x, p)` is a Schwartz function on phase space. -/
theorem schwartz_ensembles_tfae [Countable κ] [Nonempty ι] [DecidableEq ι]
    (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 < p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) :
    [∀ k, countMoment k ρ ≠ ⊤,
      ∀ φ, ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = ρ φ,
      ∀ n m : ι → ℕ, ∃ T, IsTraceClass T ∧ IsStrongMonomialMul n m ρ T,
      ∀ n m : ι → ℕ, ∃ T, IsTraceClass T ∧ IsWeakMonomialMul n m ρ T,
      ∃ f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ), (∀ i, (f i).toLp 2 = ψ i) ∧
        ∀ n m : ι → ℕ, Summable fun i =>
          p i * ‖⟪(f i).toLp 2, ((posMonomial n * momMonomial m) (f i)).toLp 2⟫_ℂ‖,
      ∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ℂ), f =ᵐ[volume] densityMatrix p ψ,
      ∃ f : 𝓢(EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ℂ),
        f =ᵐ[volume] wignerFunction p ψ].TFAE := by
  have ha : (∀ k, countMoment k ρ ≠ ⊤) ↔ IsSchwartzDensity ρ := ⟨fun h => ⟨hρ, h⟩, fun h => h.2⟩
  have hp0 := fun i => (hp i).le
  have h0 := isSchwartzDensity_tfae hρ
  tfae_have 1 ↔ 2 := h0.out 1 2
  tfae_have 1 ↔ 3 := h0.out 1 3
  tfae_have 1 ↔ 4 := h0.out 1 4
  tfae_have 1 ↔ 5 := ha.trans (isSchwartzDensity_iff_summable_inner hρ hp h)
  tfae_have 1 ↔ 6 := ha.trans (isSchwartzDensity_iff_densityMatrix hρ hp0 h)
  tfae_have 1 ↔ 7 := ha.trans (isSchwartzDensity_iff_wignerFunction hρ hp0 h)
  tfae_finish

end SchwartzEnsembles
