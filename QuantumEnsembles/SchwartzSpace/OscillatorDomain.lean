/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import QuantumVectorSpaces
public import ForMathlib.Analysis.Distribution.SchwartzSpace.Monomial

/-!
# The count operator and the defining observables of `𝓢(ℝⁿ)`

The brief "Physical vector spaces for quantum mechanics" (`briefs/QuantumVectorSpaces`) defines the
quantum vector space `V = 𝓢(ℝⁿ)`, its Example 3, by the defining observables `Xⁱ`, `Pᵢ`, `I`. This
file connects them with the operators that describe the ensembles of `V` in this directory.

At `ħ = 1` the brief's `Xⁱ`, `Pᵢ` are the `SchwartzMap.coordMulCLM i`, `SchwartzMap.coordMomentumCLM
i` of the monomials `Xⁿ Pᵐ`. The count operator `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²)` lies in the algebra of the
defining observables, and `V` is given by it alone: with `N` also the closure of this operator in
`L²(ℝⁿ)`, `𝓢(ℝⁿ) = ⋂_k D(Nᵏ)` (B. Simon 1971; the general result is
`SchwartzMap.forall_mem_powDomain_iff`). The results on `N` are Theorem 6.1 (1), (4) of
`briefs/QuantumVectorSpaces/further-results.tex`.

## Main results

* `coordMulCLM_eq_posOpN`, `coordMomentumCLM_eq_momOpN`: the two definitions of `Xⁱ`, `Pᵢ` agree;
* `oscillatorCLM_eq`: on `𝓢(ℝⁿ)` the oscillator is `½ ∑ᵢ (Xᵢ² + Pᵢ²)` with `ħ = 1`;
* `oscillatorCLM_mem_algebra`: it lies in the algebra of the defining observables, for `ħ ≠ 0`;
* `forall_mem_powDomain_iff_schwartzN`: for `n ≥ 1`, `g ∈ L²(ℝⁿ)` lies in every `D(Nᵏ)` iff it
  is in `V`.
-/

open SchwartzMap MeasureTheory Complex QuantumVectorSpaces

@[expose] public noncomputable section

namespace SchwartzEnsembles

variable (n : ℕ)

set_option hygiene false in
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-- The position `Xⁱ` of the brief is multiplication by `xᵢ`. -/
lemma coordMulCLM_eq_posOpN (i : Fin n) :
    ((coordMulCLM i : 𝓢ₙ →L[ℂ] 𝓢ₙ) : Module.End ℂ 𝓢ₙ) = posOpN n i :=
  rfl

/-- The momentum `Pᵢ` of the brief at `ħ = 1` is `-i ∂ᵢ`. -/
lemma coordMomentumCLM_eq_momOpN (i : Fin n) :
    ((coordMomentumCLM i : 𝓢ₙ →L[ℂ] 𝓢ₙ) : Module.End ℂ 𝓢ₙ) = momOpN n 1 i := by
  rw [momOpN_eq, ofReal_one, mul_one]
  rfl

/-- On `𝓢(ℝⁿ)` the oscillator is `½ ∑ᵢ (Xᵢ² + Pᵢ²)`, with the momenta of Example 3 at `ħ = 1`. -/
theorem oscillatorCLM_eq :
    ((oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ) : Module.End ℂ 𝓢ₙ) =
      (2⁻¹ : ℂ) • ∑ i, (posOpN n i * posOpN n i + momOpN n 1 i * momOpN n 1 i) := by
  simp only [← coordMulCLM_eq_posOpN, ← coordMomentumCLM_eq_momOpN, oscillatorCLM_eq_sum]
  ext f : 1
  simp

/-- The oscillator lies in the algebra of the defining observables of Example 3. -/
theorem oscillatorCLM_mem_algebra {ħ : ℝ} (hħ : ħ ≠ 0) :
    ((oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ) : Module.End ℂ 𝓢ₙ) ∈ algebra (obsN n ħ) := by
  have hx : ∀ i, posOpN n i ∈ algebra (obsN n ħ) := fun i =>
    Algebra.subset_adjoin ⟨ObsN.pos i, rfl⟩
  rw [oscillatorCLM_eq]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => ?_) _
  have hd := derivN_mem n hħ i
  have hp : momOpN n 1 i ∈ algebra (obsN n ħ) := by
    rw [momOpN_eq]
    exact Subalgebra.smul_mem _ hd _
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hx i) (hx i)) (Subalgebra.mul_mem _ hp hp)

/-- **Example 3 as the joint domain of the powers of the oscillator.** For `n ≥ 1`, a vector
`g ∈ L²(ℝⁿ)` lies in `D(Nᵏ)` for every `k`, where `N` is the closure of the oscillator on `V`, iff
`g ∈ V = 𝓢(ℝⁿ)`. -/
theorem forall_mem_powDomain_iff_schwartzN (hn : n ≠ 0)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∀ k, g ∈ (oscillator (Fin n)).closure.powDomain k) ↔ ∃ f : 𝓢ₙ, f.toLp 2 = g := by
  have : NeZero n := ⟨hn⟩
  exact forall_mem_powDomain_iff g

end SchwartzEnsembles
