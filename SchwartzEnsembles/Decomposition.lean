/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.Eigenstates
public import SchwartzEnsembles.Expectation

/-!
# Schwartz ensembles as mixtures

Theorem 4 of the note "Ensembles for Schwartz spaces" (`book-problems/QM3/QM3.tex`), the equivalence
of (a) and (d). Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator on `L²(ℝᵈ)` with `pᵢ > 0`. All
moments of the count operator are finite in `ρ` if and only if

* (d) every `ψᵢ` is a Schwartz function and `∑ᵢ pᵢ |⟨ψᵢ, Xⁿ Pᵐ ψᵢ⟩| < ∞` for all multi-indices
  `n`, `m`.

The note states this for the spectral decomposition. Here the `ψᵢ` need not be orthogonal, and need
not be unit vectors, so (d) holds for one decomposition iff it holds for every one.

**The proof.** (a) ⇒ (d): each `ψᵢ` has finite moments by Lemma 1, and
`|⟨ψ, Xⁿ Pᵐ ψ⟩| ≤ C ⟨ψ, N^{2k} ψ⟩`. (d) ⇒ (a): `N^{2k}` is a linear combination of the `Pᵐ Xⁿ`,
whose expectations are the conjugates of those of the `Xⁿ Pᵐ`.

## Main results

* `isSchwartzDensity_iff_summable_inner`: (a) ⇔ (d);
* `exists_spectral_decomposition`: every density operator has a decomposition of the kind in the
  note, with countably many orthonormal eigenvectors `ψᵢ` and `pᵢ > 0`;
* `tsum_weight_mul_enorm_sq`: `∑ᵢ pᵢ ‖ψᵢ‖² = 1` for every decomposition;
* `IsObservable.hasSum_expectation`: `∑ᵢ pᵢ ⟨ψᵢ, A ψᵢ⟩ = E[A | ρ]` for every Schwartz ensemble.
-/

open MeasureTheory QuantumMechanics SchwartzMap ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal SchwartzMap

public section

namespace SchwartzEnsembles

universe u

variable {ι : Type u} [Fintype ι] {κ : Type*} {ρ : L2 ι →L[ℂ] L2 ι} {p : κ → ℝ} {ψ : κ → L2 ι}

/-! ### Decompositions of a density operator -/

/-- The moment of order zero is the square of the norm. -/
lemma stateMoment_zero (φ : L2 ι) : stateMoment 0 φ = ‖φ‖ₑ ^ 2 := by
  have h' := hasSum_norm_inner_hermitePiBasis_sq φ
  rw [stateMoment, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← h'.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h'.summable]
  refine tsum_congr fun α => ?_
  rw [pow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `∑ᵢ qᵢ ‖ψᵢ‖² = 1` if `∑ᵢ qᵢ |ψᵢ⟩⟨ψᵢ|` is a density operator. -/
lemma tsum_weight_mul_enorm_sq (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) :
    ∑' i, ENNReal.ofReal (p i) * ‖ψ i‖ₑ ^ 2 = 1 := by
  have h1 := countMoment_eq_tsum hp h 0
  simp_rw [stateMoment_zero] at h1
  rw [← h1, ← hρ.posTrace_eq_one, posTrace_eq_tsum hρ.nonneg hermitePiBasis, countMoment, energy]
  simp

/-- **The spectral decomposition.** Every density operator `ρ` is a mixture
`∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` of countably many orthonormal eigenvectors `ψᵢ`, with weights `pᵢ > 0`. -/
theorem exists_spectral_decomposition (hρ : IsDensityOperator ρ) :
    ∃ (κ : Type u) (_ : Countable κ) (p : κ → ℝ) (ψ : κ → L2 ι), Orthonormal ℂ ψ ∧
      (∀ i, 0 < p i) ∧ (∀ i, ρ (ψ i) = (p i : ℂ) • ψ i) ∧
        ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x) := by
  obtain ⟨κ, _, ψ, p, hψ, hp0, hp, rfl⟩ := hρ.exists_tsum_smul_proj
  have hS := (summable_smul_proj hψ hp.summable).hasSum
  refine ⟨{i // p i ≠ 0}, inferInstance, fun i => p i, fun i => ψ i,
    hψ.comp _ Subtype.val_injective, fun i => (hp0 i).lt_of_ne' i.2,
    fun i => tsum_smul_proj_apply_self hψ hp.summable _, fun x => ?_⟩
  have hx := hS.mapL (ContinuousLinearMap.apply ℂ (L2 ι) x)
  refine (hasSum_subtype_iff_of_support_subset (s := {i | p i ≠ 0})
    (f := fun i => (p i : ℂ) • Wigner.proj (ψ i) x) fun i hi => ?_).2 hx
  rintro h0
  exact hi (by simp [h0])

/-! ### Theorem 4, (a) ⇔ (d) -/

/-- A vector with finite moments is a Schwartz function. -/
lemma exists_toLp_eq_of_stateMoment_ne_top [Nonempty ι] [DecidableEq ι] {φ : L2 ι}
    (h : ∀ k, stateMoment k φ ≠ ⊤) : ∃ f : 𝓢(EuclideanSpace ℝ ι, ℂ), f.toLp 2 = φ := by
  refine (exists_toLp_eq_iff_pow_mul_le φ).2 fun k =>
    ⟨√(stateMoment (2 * k) φ).toReal, fun α => Real.le_sqrt_of_sq_le ?_⟩
  have h0 := oscillatorEigenvalue_nonneg (ι := ι) α
  refine (ENNReal.ofReal_le_iff_le_toReal (h _)).1 ?_
  rw [mul_pow, ← pow_mul', ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact le_tsum (fun α => ENNReal.ofReal (oscillatorEigenvalue ι α ^ (2 * k)) *
    ‖⟪hermitePiBasis α, φ⟫_ℂ‖ₑ ^ 2) α

/-- If `wᵢ ≥ 0` is bounded by a moment of `ψᵢ`, then `∑ᵢ pᵢ wᵢ < ∞`. -/
lemma summable_weight_mul_of_le {j : ℕ} {B : ℝ≥0∞} (hB : B ≠ ⊤) (hρ : countMoment j ρ ≠ ⊤)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    {w : κ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, ENNReal.ofReal (w i) ≤ B * stateMoment j (ψ i)) :
    Summable fun i => p i * w i := by
  refine (summable_iff_tsum_ofReal_ne_top fun i => mul_nonneg (hp i) (hw0 i)).2 ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hρ) ?_
  rw [countMoment_eq_tsum hp h, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [ENNReal.ofReal_mul (hp i), mul_left_comm]
  gcongr
  exact hw i

variable [Nonempty ι] [DecidableEq ι]

/-- **(a) ⇒ (d).** If `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` with `pᵢ ≥ 0` and Schwartz functions `ψᵢ` has finite
moments, the expectations of every operator `A` that is continuous on the Schwartz space converge
absolutely: `∑ᵢ pᵢ |⟨ψᵢ, A ψᵢ⟩| < ∞`. -/
theorem summable_weight_mul_norm_inner (hρ : ∀ k, countMoment k ρ ≠ ⊤) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    {f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)} (hf : ∀ i, (f i).toLp 2 = ψ i)
    {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι} (hA : Continuous A) :
    Summable fun i => p i * ‖⟪(f i).toLp 2, A (f i)⟫_ℂ‖ := by
  obtain ⟨k, C, hC, hk⟩ := exists_norm_le_oscillatorSeminorm A hA
  refine summable_weight_mul_of_le
    (ENNReal.ofReal_ne_top (r := C * (2 / Fintype.card ι) ^ k)) (hρ (2 * k)) hp h
    (fun i => norm_nonneg _) fun i => ?_
  rw [ofReal_norm, ← hf i]
  exact enorm_inner_le_stateMoment hC (hk (f i))

/-- **The expectation in a mixture.** If `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` with `pᵢ ≥ 0` and Schwartz functions
`ψᵢ` has finite moments, then `∑ᵢ pᵢ ⟨ψᵢ, A ψᵢ⟩` converges to the expectation `E[A | ρ]` for every
observable `A`. -/
theorem IsObservable.hasSum_expectation {A : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] L2 ι}
    (hA : IsObservable A) (hρ : ∀ k, countMoment k ρ ≠ ⊤) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    {f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)} (hf : ∀ i, (f i).toLp 2 = ψ i) :
    HasSum (fun i => (p i : ℂ) * ⟪(f i).toLp 2, A (f i)⟫_ℂ) (expectation A ρ) := by
  -- the double series over `i` and `α`
  set F : κ × (ι → ℕ) → ℂ := fun q =>
    (p q.1 : ℂ) * ⟪A (hermitePi q.2), Wigner.proj (ψ q.1) (hermitePiBasis q.2)⟫_ℂ
  set c : κ → (ι → ℕ) → ℝ := fun i α => p i *
    ((‖⟪hermitePiBasis α, ψ i⟫_ℂ‖ ^ 2 + ‖⟪hermitePiBasis α, A (f i)⟫_ℂ‖ ^ 2) / 2) with hc
  have hc0 : ∀ i α, 0 ≤ c i α := fun i α => by have := hp i; positivity
  have hcs : ∀ i, HasSum (c i) (p i * ((‖ψ i‖ ^ 2 + ‖A (f i)‖ ^ 2) / 2)) := fun i =>
    (((hasSum_norm_inner_hermitePiBasis_sq (ψ i)).add
      (hasSum_norm_inner_hermitePiBasis_sq (A (f i)))).div_const 2).mul_left (p i)
  have hFc : ∀ q : κ × (ι → ℕ), ‖F q‖ ≤ c q.1 q.2 := fun q => by
    simp only [F, hc]
    rw [norm_mul, Complex.norm_of_nonneg (hp q.1), Wigner.proj, rankOne_apply, inner_smul_right,
      ← hf, ← hA, toLp_hermitePi, norm_mul, norm_inner_symm]
    refine mul_le_mul_of_nonneg_left ?_ (hp q.1)
    nlinarith [sq_nonneg (‖⟪hermitePiBasis q.2, (f q.1).toLp 2⟫_ℂ‖ -
      ‖⟪hermitePiBasis q.2, A (f q.1)⟫_ℂ‖)]
  have hs : Summable F := by
    refine Summable.of_norm_bounded (g := fun q : κ × (ι → ℕ) => c q.1 q.2) ?_ hFc
    refine (summable_prod_of_nonneg fun q => hc0 q.1 q.2).2 ⟨fun i => (hcs i).summable, ?_⟩
    simp_rw [(hcs _).tsum_eq]
    obtain ⟨k, C, hC, hk⟩ := exists_norm_le_oscillatorSeminorm A (continuous_of_inner_map_eq A hA)
    have s1 := summable_weight_mul_of_le ENNReal.one_ne_top (hρ 0) hp h (w := fun i => ‖ψ i‖ ^ 2)
      (fun i => by positivity) fun i => by
        rw [one_mul, stateMoment_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have s2 := summable_weight_mul_of_le (ENNReal.ofReal_ne_top (r := C ^ 2)) (hρ (2 * k)) hp h
      (w := fun i => ‖A (f i)‖ ^ 2) (fun i => by positivity) fun i => by
        rw [← hf, stateMoment_toLp, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hk _) 2)
    exact ((s1.add s2).div_const 2).congr fun i => by ring
  have h1 : ∀ i, HasSum (fun α => F (i, α)) ((p i : ℂ) * ⟪(f i).toLp 2, A (f i)⟫_ℂ) := fun i => by
    have := (hA.hasSum_proj (f i)).mul_left (p i : ℂ)
    rw [hf] at this ⊢
    exact this
  have h2 : ∀ α, HasSum (fun i => F (i, α)) ⟪A (hermitePi α), ρ (hermitePiBasis α)⟫_ℂ := fun α =>
    ((h (hermitePiBasis α)).mapL (innerSL ℂ (A (hermitePi α)))).congr_fun fun i => by
      rw [innerSL_apply_apply, inner_smul_right]
  have h3 := hs.hasSum.prod_fiberwise h1
  have h4 := ((Equiv.prodComm (ι → ℕ) κ).hasSum_iff.2 hs.hasSum).prod_fiberwise h2
  rwa [← h4.tsum_eq] at h3

/-- **(d) ⇒ (a).** If `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` with `pᵢ ≥ 0` and Schwartz functions `ψᵢ`, and all sums
`∑ᵢ pᵢ |⟨ψᵢ, Xⁿ Pᵐ ψᵢ⟩|` are finite, then all moments of `ρ` are finite. -/
theorem countMoment_ne_top_of_summable_inner (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x))
    {f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)} (hf : ∀ i, (f i).toLp 2 = ψ i)
    (hs : ∀ n m : ι → ℕ, Summable fun i =>
      p i * ‖⟪(f i).toLp 2, ((posMonomial n * momMonomial m) (f i)).toLp 2⟫_ℂ‖) (k : ℕ) :
    countMoment k ρ ≠ ⊤ := by
  -- the sums are finite for all linear combinations of the `Pᵐ Xⁿ`
  have key : ∀ A ∈ orderedSpan ι, Summable fun i =>
      p i * ‖⟪(f i).toLp 2, (A (f i)).toLp 2⟫_ℂ‖ := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨⟨m, n⟩, rfl⟩ := hA
      refine (hs n m).congr fun i => ?_
      change _ = p i * ‖⟪(f i).toLp 2, ((momMonomial m * posMonomial n) (f i)).toLp 2⟫_ℂ‖
      rw [← inner_posMonomial_mul_momMonomial, norm_inner_symm]
    | zero =>
      refine summable_zero.congr fun i => ?_
      have h0 : (0 : 𝓢(EuclideanSpace ℝ ι, ℂ)).toLp 2 (volume : Measure (EuclideanSpace ℝ ι)) = 0 :=
        map_zero (toLpCLM ℂ ℂ 2 volume)
      rw [_root_.zero_apply, h0, inner_zero_right, norm_zero, mul_zero]
    | add A B _ _ hA hB =>
      refine (hA.add hB).of_nonneg_of_le (fun i => mul_nonneg (hp i) (norm_nonneg _)) fun i => ?_
      rw [← mul_add, _root_.add_apply]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      rw [← inner_add_right]
      rfl
    | smul c A _ hA =>
      refine (hA.mul_left ‖c‖).congr fun i => ?_
      rw [mul_left_comm, ← norm_mul, ← inner_smul_right, _root_.smul_apply]
      rfl
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    (countMoment_le (Nat.le_mul_of_pos_left k two_pos) _)
  -- `⟨f, N^{2k} f⟩ = ‖N^k f‖²`
  rw [countMoment_eq_tsum hp h]
  have h2 := (summable_iff_tsum_ofReal_ne_top fun i => mul_nonneg (hp i) (norm_nonneg _)).1
    (key _ (oscillatorCLM_pow_mem_span (ι := ι) (2 * k)))
  convert h2 using 3 with i
  rw [ENNReal.ofReal_mul (hp i), ← hf i, stateMoment_toLp]
  have hN : ((oscillatorCLM ^ (2 * k)) (f i)).toLp 2 =
      countPow ι k ((oscillatorCLM ^ k) (f i)) := by
    rw [two_mul, pow_add]
    rfl
  rw [hN, isObservable_countPow k, countPow_apply, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, oscillatorSeminorm_apply]

/-- **Theorem 4, (a) ⇔ (d).** Let `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` be a density operator with `pᵢ > 0`, for
instance its spectral decomposition. Then `ρ` is a Schwartz ensemble iff every `ψᵢ` is a Schwartz
function and `∑ᵢ pᵢ |⟨ψᵢ, Xⁿ Pᵐ ψᵢ⟩| < ∞` for all `n`, `m`. -/
theorem isSchwartzDensity_iff_summable_inner (hρ : IsDensityOperator ρ) (hp : ∀ i, 0 < p i)
    (h : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (ψ i) x) (ρ x)) :
    IsSchwartzDensity ρ ↔ ∃ f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ), (∀ i, (f i).toLp 2 = ψ i) ∧
      ∀ n m : ι → ℕ, Summable fun i =>
        p i * ‖⟪(f i).toLp 2, ((posMonomial n * momMonomial m) (f i)).toLp 2⟫_ℂ‖ := by
  have hp0 := fun i => (hp i).le
  refine ⟨fun hS => ?_, fun ⟨f, hf, hs⟩ =>
    ⟨hρ, countMoment_ne_top_of_summable_inner hp0 h hf hs⟩⟩
  have hm : ∀ i k, stateMoment k (ψ i) ≠ ⊤ := fun i k h0 => by
    have h1 := le_tsum (fun i => ENNReal.ofReal (p i) * stateMoment k (ψ i)) i
    rw [← countMoment_eq_tsum hp0 h, h0, ENNReal.mul_top (by simpa using hp i), top_le_iff] at h1
    exact hS.2 k h1
  choose f hf using fun i => exists_toLp_eq_of_stateMoment_ne_top (hm i)
  exact ⟨f, hf, fun n m => summable_weight_mul_norm_inner
    (A := ((toLpCLM ℂ ℂ 2 volume).comp (posMonomial n * momMonomial m)).toLinearMap) hS.2 hp0 h hf
    ((toLpCLM ℂ ℂ 2 volume).comp (posMonomial n * momMonomial m)).continuous⟩

end SchwartzEnsembles
