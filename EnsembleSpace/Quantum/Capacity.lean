/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FractionCapacity
public import EnsembleSpace.Quantum.EntropicTopology
public import EnsembleSpace.Quantum.MixingDistance
public import EnsembleSpace.StateCapacity
public import ForPhyslib.QuantumMechanics.PurePointSpectralMeasure
import EnsembleSpace.DiscreteClassical.Capacity
import EnsembleSpace.Quantum.OrthonormalStates
import EnsembleSpace.Quantum.Separate
import ForPhyslib.QuantumMechanics.EntropyOfMixing
import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture

/-!
# State capacity and fraction capacity in the quantum ensemble spaces

A subspace `K` of the Hilbert space corresponds to the set of the density operators with range in
`K`. The state capacity of this set is the dimension of `K`. Let `P` be the projector onto a closed
subspace. The fraction capacity of the subspace with respect to a density operator `ρ` that commutes
with `P` is the probability `tr(P ρ)`. This is the case for a state after a measurement of an
observable `X`, and the spectral projections `P` of `X`.

**Proofs.** The projectors onto the elements of an orthonormal family are pairwise orthogonal, and
each has one state. So the capacity of `K` is at least the number of the elements of every finite
orthonormal family in `K`. In the other direction, a density operator with range in `K` is a mixture
of orthonormal pure states in `K`, and its entropy is that of a distribution on them. So the
discrete classical case gives the bound. For the fraction capacity,
`ρ = P ρ P + (1 - P) ρ (1 - P)` if `ρ` commutes with `P`. The probability `tr(P ρ)` is an upper
bound for every `ρ`: it is nonnegative, it respects mixing, and it is one on the density operators
with range in the subspace.

## Main definitions

* `EnsembleSpace.Quantum.supportedIn K`: the density operators with range in `K`.

## Main results

* `EnsembleSpace.Quantum.stateCapacity_supportedIn`;
* `EnsembleSpace.Quantum.fractionCapacity_le_prob`,
  `EnsembleSpace.Quantum.fractionCapacity_eq_prob`;
* `EnsembleSpace.Quantum.fractionCapacity_spectralMeasureProj`: for an observable;
* `EnsembleSpace.Quantum.fractionCapacity_pureState_eq_zero`: `ρ` must commute with `P`.
-/

@[expose] public section

open Convexity QuantumMechanics QuantumMechanics.Wigner Set TopologicalSpace unitInterval
open ContinuousLinearMap (posTrace posTrace_add posTrace_smul posTrace_eq_zero_iff)
open EnsembleSpace.DiscreteClassical (Distribution weightedEntropy)
open scoped ComplexOrder ENNReal InnerProductSpace Function

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The density operators whose range is contained in the subspace `K`. -/
def supportedIn (K : Submodule ℂ E) : Set (DensityOperator E) := {ρ | ∀ x, ρ.1 x ∈ K}

lemma isConvexSet_supportedIn (K : Submodule ℂ E) : IsConvexSet ℝ (supportedIn K) :=
  isConvexSet_iff_mix_mem.2 fun p ρ hρ τ hτ x ↦ by
    rw [val_mix']
    exact K.add_mem (K.smul_mem _ (hρ x)) (K.smul_mem _ (hτ x))

/-! ### State capacity -/

section StateCapacity

variable [SeparableSpace E] [Nontrivial E]

lemma orthogonal_pureState {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, y⟫_ℂ = 0) :
    Orthogonal (pureState x hx) (pureState y hy) := by
  rw [orthogonal_iff]
  ext v
  simp [pureState, proj, InnerProductSpace.rankOne_apply, h]

/-- A finite orthonormal family in `K` gives a lower bound for the state capacity. -/
lemma card_le_stateCapacity {K : Submodule ℂ E} {n : ℕ} {ψ : Fin n → E} (hψ : Orthonormal ℂ ψ)
    (hK : ∀ i, ψ i ∈ K) : (n : ℝ≥0∞) ≤ stateCapacity (supportedIn K) := by
  have h := stateCapacity_biUnion_finset Finset.univ
    (A := fun i ↦ {pureState (ψ i) (hψ.1 i)}) (by
      rintro i - k - hik _ rfl _ rfl
      exact orthogonal_pureState _ _ (hψ.2 hik))
  have h' : ∑ i : Fin n, stateCapacity {pureState (ψ i) (hψ.1 i)} = n := by simp [stateCount]
  rw [← h', ← h]
  refine monotone_stateCapacity (iUnion₂_subset fun i _ ↦ singleton_subset_iff.2 fun x ↦ ?_)
  simpa [pureState, proj, InnerProductSpace.rankOne_apply] using K.smul_mem _ (hK i)

/-- The entropy of a density operator with range in `K` is at most `log (dim K)`. -/
lemma stateCount_le_rank {K : Submodule ℂ E} {ρ : DensityOperator E} (h : ρ ∈ supportedIn K) :
    stateCount ρ ≤ ((Module.rank ℂ K).toENat : ℝ≥0∞) := by
  obtain ⟨ι, _, ψ, f, hψ, hf₀, hf₁, hρ⟩ := ρ.isDensityOperator.exists_tsum_smul_proj
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact zero_ne_one (hasSum_empty.unique hf₁)
  -- the probabilities have finite Shannon entropy
  have hS : Summable fun i ↦ ((1 : ι → Ioc (0 : ℝ) 1) i : ℝ) * Real.negMulLog (f i) := by
    have h₁ := ρ.vonNeumannEntropy_ne_top
    rw [← hρ, vonNeumannEntropy_tsum_smul_proj hψ hf₀ hf₁,
      ← summable_iff_tsum_ofReal_ne_top fun i ↦ Real.negMulLog_nonneg (hf₀ i)
        (le_hasSum hf₁ i fun j _ ↦ hf₀ j)] at h₁
    simpa using h₁
  set a : Distribution (1 : ι → Ioc (0 : ℝ) 1) := .ofFun f hf₀ hf₁ hS
  obtain rfl : ρ = mixOrthonormal hψ a := DensityOperator.ext hρ.symm
  -- the vectors of positive probability are in `K`
  set U : Set ι := {i | f i ≠ 0}
  have hU (i : U) : ψ i ∈ K := by
    have h₁ : (f i : ℂ) • ψ i ∈ K := tsum_smul_proj_apply_self hψ hf₁.summable (i : ι) ▸ h (ψ i)
    exact (K.smul_mem_iff (Complex.ofReal_ne_zero.2 i.2)).1 h₁
  have hli : LinearIndependent ℂ fun i : U ↦ (⟨ψ i, hU i⟩ : K) :=
    .of_comp K.subtype (hψ.linearIndependent.comp _ Subtype.val_injective)
  have h₁ : stateCount (mixOrthonormal hψ a) = stateCount a := by
    rw [stateCount, stateCount, entropy_eq_vnEntropy, vnEntropy_mixOrthonormal,
      DiscreteClassical.entropy_eq_weightedEntropy]
  have h₂ : a ∈ DiscreteClassical.supportedOn (1 : ι → Ioc (0 : ℝ) 1) U := fun i hi ↦ not_not.1 hi
  rw [h₁]
  refine (stateCount_le_stateCapacity (subset_convexHull_self h₂)).trans ?_
  rw [DiscreteClassical.stateCapacity_supportedOn, ENat.toENNReal_le]
  simpa using OrderHom.mono (β := ℕ∞) Cardinal.toENat hli.cardinal_lift_le_rank

/-- **The state capacity of a subspace is its dimension.** -/
theorem stateCapacity_supportedIn (K : Submodule ℂ E) :
    stateCapacity (supportedIn K) = ((Module.rank ℂ K).toENat : ℝ≥0∞) := by
  refine le_antisymm (stateCapacity_le_iff.2 fun ρ hρ ↦ stateCount_le_rank
    ((isConvexSet_supportedIn K).convexHull_eq_self ▸ hρ)) ?_
  -- orthonormal families of every size up to the dimension
  have h (n : ℕ) (hn : (n : Cardinal) ≤ Module.rank ℂ K) :
      (n : ℝ≥0∞) ≤ stateCapacity (supportedIn K) := by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 hn
    have hW : Module.finrank ℂ (Submodule.span ℂ (range v)) = n := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    have : FiniteDimensional ℂ (Submodule.span ℂ (range v)) := .span_of_finite ℂ (finite_range v)
    let b := (stdOrthonormalBasis ℂ (Submodule.span ℂ (range v))).reindex (finCongr hW)
    refine card_le_stateCapacity (ψ := fun i ↦ ((b i : K) : E)) ?_ fun i ↦ (b i : K).2
    exact (b.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)).comp_linearIsometry
      K.subtypeₗᵢ
  rcases le_or_gt Cardinal.aleph0 (Module.rank ℂ K) with hK | hK
  · rw [Cardinal.toENat_eq_top.2 hK, ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (by exact_mod_cast hn : (r : ℝ≥0∞) ≤ n).trans
      (h n ((Cardinal.natCast_lt_aleph0).le.trans hK))
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hK
    rw [hn, map_natCast, ENat.toENNReal_coe]
    exact h n hn.ge

end StateCapacity

/-! ### Fraction capacity -/

section FractionCapacity

variable {P : E →L[ℂ] E} (hP : IsStarProjection P)
include hP

lemma mem_supportedIn_range_iff {ρ : DensityOperator E} :
    ρ ∈ supportedIn P.range ↔ P * ρ.1 = ρ.1 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h x ↦ ⟨ρ.1 x, congrArg (· x) h⟩⟩
  obtain ⟨y, hy⟩ := h x
  change P (ρ.1 x) = ρ.1 x
  rw [← hy]
  exact congrArg (· y) hP.isIdempotentElem.eq

lemma conj_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) : 0 ≤ P * A * P := by
  simpa [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hA P

/-- The probability `tr(P ρ)` is the trace of `P ρ P`. -/
lemma ofReal_prob (ρ : DensityOperator E) :
    ENNReal.ofReal (prob P ρ) = posTrace (P * ρ.1 * P) := by
  rw [prob, re_trace_mul_of_isStarProjection hP ρ.isDensityOperator, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  have := posTrace_conj_le (K := P) hP.norm_le ρ.isDensityOperator.nonneg
  rwa [hP.isSelfAdjoint.star_eq, ρ.isDensityOperator.posTrace_eq_one] at this

lemma prob_nonneg (ρ : DensityOperator E) : 0 ≤ prob P ρ := by
  rw [prob, re_trace_mul_of_isStarProjection hP ρ.isDensityOperator]
  exact ENNReal.toReal_nonneg

/-- The probability respects mixing. -/
lemma prob_mix (p : I) (ρ τ : DensityOperator E) :
    prob P (mix p ρ τ) = p * prob P ρ + σ p * prob P τ := by
  have h₀ := add_nonneg (mul_nonneg p.2.1 (prob_nonneg hP ρ))
    (mul_nonneg (σ p).2.1 (prob_nonneg hP τ))
  rw [← ENNReal.ofReal_eq_ofReal_iff (prob_nonneg hP _) h₀, ofReal_prob hP,
    ENNReal.ofReal_add (mul_nonneg p.2.1 (prob_nonneg hP ρ))
      (mul_nonneg (σ p).2.1 (prob_nonneg hP τ)), ENNReal.ofReal_mul p.2.1,
    ENNReal.ofReal_mul (σ p).2.1, ofReal_prob hP, ofReal_prob hP, val_mix', ← coe_symm_eq,
    ← posTrace_smul p.2.1, ← posTrace_smul (σ p).2.1, ← posTrace_add]
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · exact smul_nonneg (by exact_mod_cast p.2.1) (conj_nonneg hP ρ.isDensityOperator.nonneg)
  · exact smul_nonneg (by exact_mod_cast (σ p).2.1) (conj_nonneg hP τ.isDensityOperator.nonneg)

lemma prob_eq_one {ρ : DensityOperator E} (h : ρ ∈ supportedIn P.range) : prob P ρ = 1 := by
  rw [mem_supportedIn_range_iff hP] at h
  have h' : ρ.1 * P = ρ.1 := by
    simpa [ρ.isDensityOperator.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] using
      congrArg star h
  rw [← ENNReal.ofReal_eq_one, ofReal_prob hP, h, h', ρ.isDensityOperator.posTrace_eq_one]

/-- The fraction capacity of a subspace is at most the probability `tr(P ρ)`, for every `ρ`. -/
theorem fractionCapacity_le_prob (ρ : DensityOperator E) :
    fractionCapacity ρ (supportedIn P.range) ≤ ENNReal.ofReal (prob P ρ) :=
  fractionCapacity_le_of_affine (prob_mix hP) (prob_nonneg hP) (fun _ h ↦ prob_eq_one hP h) ρ

/-- **The fraction capacity of a subspace is the probability `tr(P ρ)`** if `ρ` commutes with the
projector `P` onto the subspace. -/
theorem fractionCapacity_eq_prob {ρ : DensityOperator E} (h : Commute P ρ.1) :
    fractionCapacity ρ (supportedIn P.range) = ENNReal.ofReal (prob P ρ) := by
  refine le_antisymm (fractionCapacity_le_prob hP ρ) ?_
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQ : IsStarProjection (1 - P) := hP.one_sub
  have hρ := ρ.isDensityOperator
  set A := P * ρ.1 * P with hA
  set B := (1 - P) * ρ.1 * (1 - P) with hB
  have hA₀ : 0 ≤ A := conj_nonneg hP hρ.nonneg
  have hB₀ : 0 ≤ B := conj_nonneg hQ hρ.nonneg
  have hAB : ρ.1 = A + B := by
    have h₁ : A = P * ρ.1 := by rw [hA, mul_assoc, ← h.eq, ← mul_assoc, hPP]
    have h₂ : B = ρ.1 - P * ρ.1 := by
      have h₃ : P * ρ.1 * P = P * ρ.1 := h₁
      rw [hB, sub_mul, one_mul, mul_sub, mul_one, sub_mul, h₃, ← h.eq, sub_self, sub_zero]
    rw [h₁, h₂, add_sub_cancel]
  have hsum : prob P ρ + prob (1 - P) ρ = 1 := by
    rw [← ENNReal.ofReal_eq_one, ENNReal.ofReal_add (prob_nonneg hP ρ) (prob_nonneg hQ ρ),
      ofReal_prob hP, ofReal_prob hQ, ← posTrace_add hA₀ hB₀, ← hAB, hρ.posTrace_eq_one]
  rcases (prob_nonneg hP ρ).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rcases (prob_nonneg hQ ρ).eq_or_lt with h₁ | h₁
  · have h₂ : B = 0 := (posTrace_eq_zero_iff hB₀).1 (by rw [hB, ← ofReal_prob hQ, ← h₁]; simp)
    rw [fractionCapacity_eq_one (subset_convexHull_self ((mem_supportedIn_range_iff hP).2 ?_))]
    · exact ENNReal.ofReal_le_one.2 (by linarith)
    · rw [hAB, h₂, add_zero, hA, ← mul_assoc, ← mul_assoc, hPP]
  -- the two parts, normalized
  have hd {C : E →L[ℂ] E} {t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (h : posTrace C = ENNReal.ofReal t) :
      IsDensityOperator (((t⁻¹ : ℝ) : ℂ) • C) := by
    refine isDensityOperator_iff.2 ⟨smul_nonneg (by exact_mod_cast (inv_pos.2 ht).le) hC, ?_⟩
    rw [posTrace_smul (inv_pos.2 ht).le, h, ← ENNReal.ofReal_mul (inv_pos.2 ht).le,
      inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  have hdA := hd hA₀ h₀ (ofReal_prob hP ρ).symm
  have hdB := hd hB₀ h₁ (ofReal_prob hQ ρ).symm
  have hq : 1 - prob P ρ = prob (1 - P) ρ := by linarith
  have hmix : ρ.1 = (prob P ρ : ℂ) • ((((prob P ρ)⁻¹ : ℝ) : ℂ) • A) +
      ((1 - prob P ρ : ℝ) : ℂ) • ((((prob (1 - P) ρ)⁻¹ : ℝ) : ℂ) • B) := by
    rw [hq, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h₀.ne', mul_inv_cancel₀ h₁.ne', Complex.ofReal_one, one_smul, one_smul, hAB]
  have hS := (vonNeumannEntropy_smul_add_smul_ne_top_iff hdA hdB h₀ (by linarith)).1
    (hmix ▸ ρ.vonNeumannEntropy_ne_top)
  let c : DensityOperator E := ⟨_, hdA, hS.1⟩
  let d : DensityOperator E := ⟨_, hdB, hS.2⟩
  refine le_fractionCapacity (a := c) (b := d) (subset_convexHull_self
    ((mem_supportedIn_range_iff hP).2 ?_)) ⟨prob P ρ, h₀.le, by linarith⟩
    (DensityOperator.ext (hmix.trans (val_mix' ⟨prob P ρ, h₀.le, by linarith⟩ c d).symm))
  change P * ((((prob P ρ)⁻¹ : ℝ) : ℂ) • A) = (((prob P ρ)⁻¹ : ℝ) : ℂ) • A
  rw [mul_smul_comm, hA, ← mul_assoc, ← mul_assoc, hPP]

omit hP in
/-- **The fraction capacity and the probability of a measurement.** Let `X` be a bounded observable
and `ρ` a density operator that commutes with it, as after a measurement of `X`. For a set `S` of
values let `P` be the spectral projection of `X`. Then the fraction capacity of the corresponding
subspace is the probability `tr(P ρ)` of finding a value in `S`. -/
theorem fractionCapacity_spectralMeasureProj {X : E →L[ℂ] E} (hX : IsSelfAdjoint X)
    {ρ : DensityOperator E} (h : Commute X ρ.1) (S : Set ℝ) :
    fractionCapacity ρ (supportedIn (spectralMeasureProj hX S).range) =
      ENNReal.ofReal (prob (spectralMeasureProj hX S) ρ) :=
  fractionCapacity_eq_prob (isStarProjection_spectralMeasureProj hX S)
    (commute_spectralMeasureProj hX h S)

omit hP in
/-- Without the assumption that `ρ` commutes with the projector the fraction capacity can be smaller
than the probability: for a pure state `ψ` that is not in `K` it is zero, also if the probability
of `K` in the state `ψ` is positive. -/
theorem fractionCapacity_pureState_eq_zero [SeparableSpace E] [Nontrivial E] {ψ : E}
    (hψ : ‖ψ‖ = 1) {K : Submodule ℂ E} (h : ψ ∉ K) :
    fractionCapacity (pureState ψ hψ) (supportedIn K) = 0 := by
  refine fractionCapacity_eq_zero_iff.2 fun ρ hρ hc ↦ h ?_
  rw [(isConvexSet_supportedIn K).convexHull_eq_self] at hρ
  have := isExtremePoint_iff_pureState.2 ⟨ψ, hψ, rfl⟩ ρ hc ▸ hρ ψ
  simpa [pureState, proj, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ]
    using this

end FractionCapacity

end EnsembleSpace.Quantum
