/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.HermiteOrigin
public import SchwartzEnsembles.OscillatorDomain
public import SchwartzEnsembles.QuantumVectorSpace.CountCondition
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz
public import SchwartzEnsembles.QuantumVectorSpace.Subspace

/-!
# The generators of the Schwartz space

On the quantum vector space `𝓢(ℝⁿ)` the positions `Xᵢ`, the momenta `Pᵢ = -iħ ∂ᵢ` and the count
operator `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²/ħ²)` are *generators*: their closures in `L²(ℝⁿ)` are self-adjoint.
The closure of `N` has the Hermite functions as a Hilbert basis of eigenvectors, with the
eigenvalues `ν_α = |α| + n/2`, and `tr N̄^{-p} < ∞` for `p > n`.

For `Xᵢ` the criterion `isSelfAdjoint_closureOp` asks that `(xᵢ ± i) g`, `g ∈ 𝓢(ℝⁿ)`, is dense in
`L²(ℝⁿ)`. For `Pᵢ` the Fourier transform leads to the functions `(2πħ ξᵢ ± i) g`.

## Main results

* `isSelfAdjoint_position`, `isSelfAdjoint_momentum`: `Xᵢ` and `Pᵢ` are generators on `𝓢(ℝⁿ)`;
* `isEigenbasis_oscillator`, `isSelfAdjoint_oscillator`: so is `N`, with the Hermite functions as
  eigenvectors;
* `powersGenerate_schwartz`: the powers of `N` generate the topology;
* `isCountOperator_schwartz`: `𝓢(ℝⁿ)` satisfies the count condition with `N` and every `p > n`.
-/

open Complex FourierTransform MeasureTheory SchwartzMap QuantumVectorSpaces SchwartzEnsembles
open Filter Topology
open scoped ContDiff InnerProductSpace LineDeriv SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable (n : ℕ)

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

variable {n}

/-- The functions `(c xᵢ - z) g`, for Schwartz functions `g`, are dense in `L²(ℝⁿ)` if `c` is real
and `z` is not. -/
lemma denseRange_mul_sub (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) (i : Fin n) :
    DenseRange fun g : 𝓢ₙ => (c : ℂ) • schwartzInclusion n (posOpN n i g) -
      z • schwartzInclusion n g := by
  let T : 𝓢ₙ →ₗ[ℂ] L2 (Fin n) :=
    (c : ℂ) • (schwartzInclusion n ∘ₗ posOpN n i) - z • schwartzInclusion n
  change Dense (LinearMap.range T : Set (L2 (Fin n)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  -- `(c xᵢ - z) conj(w)` vanishes as a distribution
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ((c * x i : ℝ) : ℂ) - z := by
    fun_prop
  have hloc : LocallyIntegrable (fun x => (((c * x i : ℝ) : ℂ) - z) * starRingEnd ℂ (w x))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h1 : LocallyIntegrable (fun x => starRingEnd ℂ (w x))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      ((Lp.memLp w).star).locallyIntegrable (by norm_num)
    rw [locallyIntegrable_iff] at h1 ⊢
    exact fun K hK => (h1 K hK).continuousOn_mul hcont.continuousOn hK
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc => by
    have hc1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hc2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    let g : 𝓢ₙ := hc1.toSchwartzMap hc2
    have h1 : ⟪w, T g⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 hw _ ⟨g, rfl⟩
    have h2 : T g = ((c : ℂ) • posOpN n i g - z • g).toLp 2 := by
      change (c : ℂ) • schwartzInclusion n _ - z • schwartzInclusion n g =
        schwartzInclusion n ((c : ℂ) • posOpN n i g - z • g)
      rw [map_sub, map_smul, map_smul]
    rw [h2, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [((c : ℂ) • posOpN n i g - z • g).coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply, sub_apply, smul_apply, smul_apply, posOpN_apply]
    have hg : g x = (φ x : ℂ) := rfl
    rw [hg, Complex.real_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h0] with x hx
  have hne : ((c * x i : ℝ) : ℂ) - z ≠ 0 := fun h => hz (by
    have := congrArg Complex.im h
    simpa using this)
  simpa using (mul_eq_zero.1 hx).resolve_left hne

/-- The count operator is symmetric on `𝓢(ℝⁿ)`. -/
lemma inner_oscillator (f g : 𝓢ₙ) :
    ⟪schwartzInclusion n (oscillatorCLM f), schwartzInclusion n g⟫_ℂ =
      ⟪schwartzInclusion n f, schwartzInclusion n (oscillatorCLM g)⟫_ℂ := by
  have h := (isStateSpace_schwartz n one_ne_zero).inner_obs
  have hx : ∀ i (f g : 𝓢ₙ), ⟪schwartzInclusion n (posOpN n i f), schwartzInclusion n g⟫_ℂ =
      ⟪schwartzInclusion n f, schwartzInclusion n (posOpN n i g)⟫_ℂ := fun i => h (.pos i)
  have hp : ∀ i (f g : 𝓢ₙ), ⟪schwartzInclusion n (momOpN n 1 i f), schwartzInclusion n g⟫_ℂ =
      ⟪schwartzInclusion n f, schwartzInclusion n (momOpN n 1 i g)⟫_ℂ := fun i => h (.mom i)
  have hN : ∀ f : 𝓢ₙ, oscillatorCLM f = (2⁻¹ : ℂ) • ∑ i, (posOpN n i (posOpN n i f) +
      momOpN n 1 i (momOpN n 1 i f)) := fun f => by
    have h1 := LinearMap.congr_fun (oscillatorCLM_eq n) f
    rw [LinearMap.smul_apply, LinearMap.sum_apply] at h1
    exact h1
  rw [hN, hN]
  simp only [map_smul, map_sum, map_add, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    inner_add_left, inner_add_right, hx, hp]
  rw [map_inv₀, Complex.conj_ofNat]

/-- **The position `Xᵢ` is a generator on `𝓢(ℝⁿ)`.** -/
theorem isSelfAdjoint_position (i : Fin n) :
    IsSelfAdjoint (closureOp (schwartzInclusion n) (schwartzInclusion n ∘ₗ posOpN n i)) := by
  have h := isStateSpace_schwartz n one_ne_zero
  refine isSelfAdjoint_closureOp h.denseRange (h.inner_obs (.pos i)) ?_ ?_
  · simpa using denseRange_mul_sub 1 (z := -I) (by simp) i
  · simpa using denseRange_mul_sub 1 (z := I) (by simp) i

/-- **The momentum `Pᵢ = -iħ ∂ᵢ` is a generator on `𝓢(ℝⁿ)`.** -/
theorem isSelfAdjoint_momentum {ħ : ℝ} (hħ : ħ ≠ 0) (i : Fin n) :
    IsSelfAdjoint (closureOp (schwartzInclusion n) (schwartzInclusion n ∘ₗ momOpN n ħ i)) := by
  have h := isStateSpace_schwartz n hħ
  -- `𝓕 (Pᵢ f) = 2πħ ξᵢ 𝓕 f`
  have hF : ∀ f : 𝓢ₙ, 𝓕 (momOpN n ħ i f) = ((2 * Real.pi * ħ : ℝ) : ℂ) • posOpN n i (𝓕 f) := by
    intro f
    have h1 : momOpN n ħ i f = (-I * ħ) • ∂_{unitVec n i} f := rfl
    have hg : (inner ℝ · (unitVec n i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (unitVec n i)).hasTemperateGrowth
    rw [h1, FourierTransform.fourier_smul, fourier_lineDerivOp_eq, smul_smul]
    ext x
    rw [smul_apply, smul_apply, smulLeftCLM_apply_apply hg, posOpN_apply,
      EuclideanSpace.inner_single_right]
    simp only [Complex.real_smul, smul_eq_mul, conj_trivial, one_mul]
    push_cast
    linear_combination (-(2 * Real.pi * ħ * x i * 𝓕 f x) : ℂ) * I_sq
  have hr : ∀ z : ℂ, z.im ≠ 0 → DenseRange fun f : 𝓢ₙ =>
      (schwartzInclusion n ∘ₗ momOpN n ħ i) f - z • schwartzInclusion n f := by
    intro z hz
    let e := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
    have h1 : DenseRange fun f : 𝓢ₙ =>
        ((2 * Real.pi * ħ : ℝ) : ℂ) • schwartzInclusion n (posOpN n i (𝓕 f)) -
          z • schwartzInclusion n (𝓕 f) := by
      have h2 := denseRange_mul_sub (2 * Real.pi * ħ) hz i
      rw [DenseRange, ← (fourierCLE ℂ 𝓢ₙ).surjective.range_comp] at h2
      exact h2
    refine (e.symm.surjective.denseRange.comp h1 e.symm.continuous).mono ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨f, ?_⟩
    have he : ∀ f : 𝓢ₙ, e.symm (schwartzInclusion n (𝓕 f)) = schwartzInclusion n f := fun f => by
      rw [LinearIsometryEquiv.symm_apply_eq]
      exact (SchwartzMap.toLp_fourier_eq f).symm
    change _ = e.symm _
    rw [map_sub, map_smul e.symm z, he, ← map_smul (schwartzInclusion n), ← hF, he]
    rfl
  refine isSelfAdjoint_closureOp h.denseRange (h.inner_obs (.mom i)) ?_ (hr I (by simp))
  simpa using hr (-I) (by simp)

/-- **The count operator has the Hermite functions as eigenvectors**, with the eigenvalues
`ν_α = |α| + n/2`. -/
theorem isEigenbasis_oscillator :
    (closureOp (schwartzInclusion n)
      (schwartzInclusion n ∘ₗ (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap)).IsEigenbasis
        hermitePiBasis (oscillatorEigenvalue (Fin n)) := fun α => by
  rw [graph_closureOp (isStateSpace_schwartz n one_ne_zero).denseRange
    (B' := schwartzInclusion n ∘ₗ (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap) inner_oscillator]
  refine Submodule.le_topologicalClosure _ ⟨hermitePi α, ?_⟩
  exact Prod.ext (toLp_hermitePi α) (toLp_oscillatorCLM_hermitePi α)

/-- **The count operator is a generator on `𝓢(ℝⁿ)`.** -/
theorem isSelfAdjoint_oscillator : IsSelfAdjoint (closureOp (schwartzInclusion n)
    (schwartzInclusion n ∘ₗ (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap)) :=
  isSelfAdjoint_closureOp_of_isEigenbasis (isStateSpace_schwartz n one_ne_zero).denseRange
    inner_oscillator isEigenbasis_oscillator

/-- **`𝓢(ℝⁿ)` satisfies the count condition** with the count operator `N`: `tr N̄^{-p} < ∞` for
every `p > n`, if `n ≥ 1`. -/
theorem isCountOperator_schwartz [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) {p : ℕ} (hp : n < p) :
    IsCountOperator (schwartzInclusion n) (obsN n ħ) (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap
      hermitePiBasis (oscillatorEigenvalue (Fin n)) p where
  mem_algebra := oscillatorCLM_mem_algebra n hħ
  symm := inner_oscillator
  pos := oscillatorEigenvalue_pos
  isEigenbasis := isEigenbasis_oscillator
  summable := summable_inv_oscillatorEigenvalue_pow (by simpa using hp)

/-- Let `T` be an element of the algebra, as a continuous operator on `𝓢(ℝⁿ)`. If every norm
`‖Nᵏ f‖` is bounded by some `C ‖Tᵐ f‖`, then the powers of `T` generate the topology. -/
theorem powersGenerate_of_forall_exists_le [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) {T : 𝓢ₙ →L[ℂ] 𝓢ₙ}
    (hT : T.toLinearMap ∈ algebra (obsN n ħ)) (h : ∀ k, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f, oscillatorSeminorm (Fin n) k f ≤ C * ‖schwartzInclusion n ((T ^ m) f)‖) :
    PowersGenerate (schwartzInclusion n) (obsN n ħ) T.toLinearMap := by
  have h0 : topology (core (schwartzInclusion n)) (obsN n ħ) =
      (inferInstance : TopologicalSpace 𝓢ₙ) := topology_schwartzN n hħ
  rw [PowersGenerate, h0]
  set N : Module.End ℂ 𝓢ₙ := T.toLinearMap
  have hpow : ∀ (k : ℕ) (f : 𝓢ₙ), (N ^ k) f = (T ^ k) f := fun k f => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have hc : ∀ A ∈ algebra fun _ : Unit => N, Continuous A := fun A hA =>
    (isAdmissible_schwartzN n ħ).continuous_algebra _ _ ⟨A, by
      refine Algebra.adjoin_le ?_ hA
      rintro _ ⟨-, rfl⟩
      exact hT⟩
  have hw : WithSeminorms (seminormFamily (core (schwartzInclusion n)) fun _ : Unit => N) := by
    refine withSeminorms_oscillatorSeminorm.congr (fun A => ?_) fun k => ?_
    · let q : Seminorm ℂ 𝓢ₙ := (normSeminorm ℂ (L2 (Fin n))).comp (schwartzInclusion n ∘ₗ A.1)
      obtain ⟨k, C, hC, hk⟩ := exists_le_oscillatorSeminorm q
        ((toLpCLM ℂ ℂ 2 volume).continuous.comp (hc A.1 A.2)).norm
      refine ⟨{k}, ⟨C, hC⟩, fun f => ?_⟩
      rw [Finset.sup_singleton]
      exact (seminormFamily_core_apply A f).trans_le (hk f)
    · obtain ⟨m, C, hC, hm⟩ := h k
      let A : algebra fun _ : Unit => N :=
        ⟨N ^ m, pow_mem (Algebra.subset_adjoin (Set.mem_range_self ())) m⟩
      refine ⟨{A}, ⟨C, hC⟩, fun f => ?_⟩
      rw [Finset.sup_singleton]
      refine (hm f).trans (le_of_eq ?_)
      change _ = C * seminormFamily (core (schwartzInclusion n)) (fun _ : Unit => N) A f
      rw [seminormFamily_core_apply]
      exact congrArg (fun g => C * ‖schwartzInclusion n g‖) (hpow m f).symm
  exact hw.topology_eq_withSeminorms.trans rfl

/-- On the Schwartz space the powers of `N` generate the topology, for `n ≥ 1`. -/
theorem powersGenerate_schwartz (hn : 0 < n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    PowersGenerate (schwartzInclusion n) (obsN n ħ)
      (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap := by
  have : NeZero n := ⟨by omega⟩
  exact powersGenerate_of_forall_exists_le hħ (oscillatorCLM_mem_algebra n hħ) fun k =>
    ⟨k, 1, zero_le_one, fun f => by rw [one_mul]; exact le_rfl⟩

end QuantumEnsembles
