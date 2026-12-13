/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.Flat
public import ForMathlib.Analysis.Distribution.SchwartzSpace.SchrodingerRep
public import SchwartzEnsembles.QuantumVectorSpace.SchwartzGenerators

/-!
# States that the observables do not see

Proposition 13 of the note "Ensembles for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`).
Let `V₀` be the space of the Schwartz functions on `ℝⁿ` that vanish at `x = 0` with all their
derivatives, and let `N = ½ ∑ᵢ (Xᵢ² + Pᵢ²/ħ²)` be the count operator, in units with `ℓ = 1`.

1. `V₀` with the defining observables `Xᵢ`, `Pᵢ`, `I` is a quantum vector space with Hilbert
  completion `L²(ℝⁿ)`, and all `Xᵢ` and `Pᵢ` are generators.
2. `N` is a positive generator on `V₀`, `tr N̄^{-p} < ∞` for `p > n`, and the powers of `N` generate
  the topology.
3. The ground state `h₀` of `N` has the finite moments `⟨h₀, N̄ᵏ h₀⟩ = (n/2)ᵏ`, but it is not in
  `V₀`, and `|h₀⟩⟨h₀|` is not an ensemble over `V₀`: `M_{Nᵏ} = ∞` for `2 k > n`.

So finite moments of `N̄` do not characterize the ensembles over a quantum vector space, even if the
powers of the positive generator `N` generate the topology. What is missing is that `V₀` contains
all the states on which the powers of `N̄` are finite.

**The proofs.** The note uses different dense sets of functions for the different operators. Here
one approximation does everything: for a Schwartz function `f` and a cut-off `φ` with `φ = 1` near
`0`, the functions `f - φ(c x) f`, `c = 1, 2, 3, …`, are in `V₀`, and their images under an operator
of order `m` converge in `L²` if `2 m < n`. This gives the density for `n ≥ 1`, and the closures of
`Xᵢ` for `n ≥ 1`, of `Pᵢ` for `n ≥ 3` and of `N` for `n ≥ 5`. Item 3 holds for `n ≥ 1`.

## Main results

* `isStateSpace_flat`, `isSelfAdjoint_position_flat`, `isSelfAdjoint_momentum_flat`: item 1;
* `isCountOperator_flat`, `isSelfAdjoint_oscillator_flat`, `powersGenerate_flat`: item 2;
* `stateMoment_groundState`, `forall_flatInclusion_ne_groundState`,
  `not_isEnsemble_groundState`, `meanSq_groundState_eq_top`: item 3;
* `not_isSelfAdjoint_oscillator_pow_flat`: `Nᵏ` is not a generator on `V₀` for `2 k > n`;
* `exists_translation_notMem_flat`: the translations do not map `V₀` to itself.
-/

open Complex Heisenberg MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces SchwartzEnsembles
open Filter Topology
open scoped ENNReal InnerProductSpace LineDeriv SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable (n : ℕ) (ħ : ℝ)

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-! ### The space -/

/-- The space `V₀` of the Schwartz functions that vanish at `0` with all their derivatives. -/
abbrev flatSpace : Submodule ℂ 𝓢ₙ := flatAt 0

/-- The inclusion of `V₀` into `L²(ℝⁿ)`. -/
abbrev flatInclusion : flatSpace n →ₗ[ℂ] L2 (Fin n) := restrictIncl (schwartzInclusion n) _

variable {n}

lemma posOpN_mem_flatSpace (i : Fin n) {f : 𝓢ₙ} (hf : f ∈ flatSpace n) :
    posOpN n i f ∈ flatSpace n :=
  smulLeftCLM_mem_flatAt (QuantumVectorSpaces.hasTemperateGrowth_coord n i) hf

lemma momOpN_mem_flatSpace (i : Fin n) {f : 𝓢ₙ} (hf : f ∈ flatSpace n) :
    momOpN n ħ i f ∈ flatSpace n :=
  Submodule.smul_mem _ _ (lineDerivOp_mem_flatAt _ hf)

/-- The defining observables map `V₀` to itself. -/
lemma obsN_mem_flatSpace : ∀ a, ∀ f ∈ flatSpace n, obsN n ħ a f ∈ flatSpace n
  | .pos i, _, hf => posOpN_mem_flatSpace i hf
  | .mom i, _, hf => momOpN_mem_flatSpace ħ i hf
  | .one, _, hf => hf

lemma oscillatorCLM_mem_flatSpace {f : 𝓢ₙ} (hf : f ∈ flatSpace n) :
    oscillatorCLM f ∈ flatSpace n := by
  obtain ⟨A', -, h⟩ := exists_restrict_mem_algebra (obsN_mem_flatSpace 1)
    (oscillatorCLM_mem_algebra n one_ne_zero)
  exact h ⟨f, hf⟩ ▸ (A' ⟨f, hf⟩).2

variable (n)

/-- The defining observables `Xᵢ`, `Pᵢ`, `I` of `V₀`. -/
abbrev flatObs : ObsN n → Module.End ℂ (flatSpace n) :=
  restrictObs (obsN n ħ) (obsN_mem_flatSpace ħ)

/-- The count operator `N` on `V₀`. -/
abbrev flatOscillator : Module.End ℂ (flatSpace n) :=
  (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap.restrict fun _ => oscillatorCLM_mem_flatSpace

variable {n}

/-! ### The approximation -/

/-- A cut-off: a Schwartz function that is `1` near `0`. -/
lemma exists_cutoff : ∃ φ : 𝓢ₙ, φ =ᶠ[𝓝 0] 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨h1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  filter_upwards [b.eventuallyEq_one] with x hx
  change ((b x : ℝ) : ℂ) = 1
  rw [hx]
  simp

/-- **The approximation.** For every Schwartz function `f` there are `wₖ ∈ V₀` with `wₖ → f`,
`Xᵢ wₖ → Xᵢ f`, for `n ≥ 3` also `∂ᵢ wₖ → ∂ᵢ f`, and for `n ≥ 5` also `N wₖ → N f`, in `L²(ℝⁿ)`. -/
theorem exists_seq_flat (hn : 0 < n) (f : 𝓢ₙ) : ∃ w : ℕ → flatSpace n,
    Tendsto (fun k => schwartzInclusion n (w k)) atTop (𝓝 (schwartzInclusion n f)) ∧
    (∀ i, Tendsto (fun k => schwartzInclusion n (posOpN n i (w k))) atTop
      (𝓝 (schwartzInclusion n (posOpN n i f)))) ∧
    (2 < n → ∀ i, Tendsto (fun k => schwartzInclusion n (derivN n i (w k))) atTop
      (𝓝 (schwartzInclusion n (derivN n i f)))) ∧
    (4 < n → Tendsto (fun k => schwartzInclusion n (oscillatorCLM (w k : 𝓢ₙ))) atTop
      (𝓝 (schwartzInclusion n (oscillatorCLM f)))) := by
  obtain ⟨φ, hφ⟩ := exists_cutoff (n := n)
  have hc : ∀ k : ℕ, (k : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero
  -- the basic limits
  have hsmall : ∀ (m : ℕ), 2 * m < n → ∀ ψ g : 𝓢ₙ, Tendsto (fun k : ℕ => schwartzInclusion n
      ((((k + 1 : ℝ) : ℂ) ^ m) • smulLeftCLM ℂ (ψ.dilate (hc k)) g)) atTop (𝓝 0) :=
    fun m hm ψ g => tendsto_pow_smul_toLp_dilate volume (by simpa using hm) ψ g
  -- the terms that are cut off
  let u : ℕ → 𝓢ₙ := fun k => smulLeftCLM ℂ (φ.dilate (hc k)) f
  have hlim : ∀ B : Module.End ℂ 𝓢ₙ, Tendsto (fun k => schwartzInclusion n (B (u k))) atTop (𝓝 0) →
      Tendsto (fun k => schwartzInclusion n (B (f - u k))) atTop (𝓝 (schwartzInclusion n (B f))) :=
    fun B hB => by
      simpa only [map_sub, sub_zero] using
        (tendsto_const_nhds (x := schwartzInclusion n (B f))).sub hB
  have hX : ∀ i (ψ g : 𝓢ₙ), posOpN n i (smulLeftCLM ℂ ψ g) = smulLeftCLM ℂ ψ (posOpN n i g) :=
    fun i ψ g => by
      ext x
      rw [posOpN_apply, smulLeftCLM_apply_apply (by fun_prop),
        smulLeftCLM_apply_apply (by fun_prop), posOpN_apply, smul_eq_mul, smul_eq_mul]
      ring
  have hD : ∀ i (k : ℕ) (ψ g : 𝓢ₙ), derivN n i (smulLeftCLM ℂ (ψ.dilate (hc k)) g) =
      ((k + 1 : ℝ) : ℂ) • smulLeftCLM ℂ ((derivN n i ψ).dilate (hc k)) g +
        smulLeftCLM ℂ (ψ.dilate (hc k)) (derivN n i g) := fun i k ψ g => by
    rw [derivN_apply, lineDerivOp_smulLeftCLM, lineDerivOp_dilate]
    congr 1
    ext x
    rw [smulLeftCLM_apply_apply (by fun_prop), smul_apply, smul_apply,
      smulLeftCLM_apply_apply (by fun_prop), smul_assoc]
    rfl
  refine ⟨fun k => ⟨f - u k, sub_smulLeftCLM_mem_flatAt hφ (hc k) f⟩, ?_, fun i => ?_,
    fun h3 i => ?_, fun h5 => ?_⟩
  · refine hlim 1 ?_
    simpa using hsmall 0 (by omega) φ f
  · refine hlim (posOpN n i) ?_
    simp only [u, hX]
    simpa using hsmall 0 (by omega) φ (posOpN n i f)
  · refine hlim (derivN n i) ?_
    simp only [u, hD, map_add]
    simpa using (hsmall 1 (by omega) (derivN n i φ) f).add (hsmall 0 (by omega) φ (derivN n i f))
  · refine hlim (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap ?_
    have hN : ∀ g : 𝓢ₙ, (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap g =
        (2⁻¹ : ℂ) • ∑ i, (posOpN n i (posOpN n i g) - derivN n i (derivN n i g)) := fun g => by
      have h1 := LinearMap.congr_fun (oscillatorCLM_eq n) g
      rw [h1, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, momOpN_eq,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, sub_eq_add_neg]
      congr 1
      simp
    have hterm : ∀ i, Tendsto (fun k => schwartzInclusion n (posOpN n i (posOpN n i (u k)) -
        derivN n i (derivN n i (u k)))) atTop (𝓝 0) := fun i => by
      simp only [u, hX, hD, map_add, map_smul, map_sub]
      have h1 := hsmall 0 (by omega) φ (posOpN n i (posOpN n i f))
      have h2 := hsmall 2 (by omega) (derivN n i (derivN n i φ)) f
      have h3 := hsmall 1 (by omega) (derivN n i φ) (derivN n i f)
      have h4 := hsmall 0 (by omega) φ (derivN n i (derivN n i f))
      have h5 := h1.sub ((h2.add (h3.add h3)).add h4)
      simp only [add_zero, sub_zero] at h5
      refine h5.congr fun k => ?_
      simp only [map_smul, pow_zero, one_smul, pow_one, smul_add, smul_smul, sq]
      abel
    simp only [hN, map_smul, map_sum]
    simpa using (tendsto_finsetSum Finset.univ fun i _ => hterm i).const_smul (2⁻¹ : ℂ)

/-! ### Item 1 -/

/-- `V₀` is dense in `L²(ℝⁿ)`. -/
lemma denseRange_flatInclusion (hn : 0 < n) : DenseRange (flatInclusion n) :=
  denseRange_restrictIncl (isStateSpace_schwartz n one_ne_zero).denseRange fun f =>
    (exists_seq_flat hn f).imp fun _ h => h.1

/-- **Proposition 13 (1), the space.** For `n ≥ 1`, `V₀` with the defining observables `Xᵢ`, `Pᵢ`,
`I` is a quantum vector space with Hilbert completion `L²(ℝⁿ)`. -/
theorem isStateSpace_flat (hn : 0 < n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsStateSpace (flatInclusion n) (flatObs n ħ) := by
  refine (isStateSpace_schwartz n hħ).restrict (obsN_mem_flatSpace ħ) ?_
    (denseRange_flatInclusion hn)
  have h : topology (core (schwartzInclusion n)) (obsN n ħ) =
      (inferInstance : TopologicalSpace 𝓢ₙ) := topology_schwartzN n hħ
  rw [h]
  exact isClosed_flatAt 0

/-- **Proposition 13 (1), the positions** are generators on `V₀`, for `n ≥ 1`. -/
theorem isSelfAdjoint_position_flat (hn : 0 < n) (i : Fin n) :
    IsSelfAdjoint (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatObs n ħ (.pos i))) := by
  have h := closureOp_restrict_eq (W := flatSpace n) (j := schwartzInclusion n)
    (B := schwartzInclusion n ∘ₗ posOpN n i) fun f =>
      (exists_seq_flat hn f).imp fun _ h => ⟨h.1, h.2.1 i⟩
  change IsSelfAdjoint (closureOp _ ((schwartzInclusion n ∘ₗ posOpN n i) ∘ₗ Submodule.subtype _))
  rw [h]
  exact isSelfAdjoint_position i

/-- **Proposition 13 (1), the momenta** are generators on `V₀`, for `n ≥ 3`. -/
theorem isSelfAdjoint_momentum_flat (hn : 2 < n) {ħ : ℝ} (hħ : ħ ≠ 0) (i : Fin n) :
    IsSelfAdjoint (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatObs n ħ (.mom i))) := by
  have h := closureOp_restrict_eq (W := flatSpace n) (j := schwartzInclusion n)
    (B := schwartzInclusion n ∘ₗ momOpN n ħ i) fun f =>
      (exists_seq_flat (by omega) f).imp fun w h => ⟨h.1, by
        simpa only [LinearMap.comp_apply, momOpN_eq, LinearMap.smul_apply, map_smul] using
          (h.2.2.1 hn i).const_smul (-I * (ħ : ℂ))⟩
  change IsSelfAdjoint (closureOp _ ((schwartzInclusion n ∘ₗ momOpN n ħ i) ∘ₗ Submodule.subtype _))
  rw [h]
  exact isSelfAdjoint_momentum hħ i

/-! ### Item 2 -/

/-- For `n ≥ 5` the count operator on `V₀` has the same closure as on the Schwartz space. -/
theorem closureOp_flatOscillator (hn : 4 < n) :
    closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n) =
      closureOp (schwartzInclusion n)
        (schwartzInclusion n ∘ₗ (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap) :=
  closureOp_restrict_eq (W := flatSpace n) (j := schwartzInclusion n)
    (B := schwartzInclusion n ∘ₗ (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap) fun f =>
      (exists_seq_flat (by omega) f).imp fun _ h => ⟨h.1, h.2.2.2 hn⟩

lemma flatOscillator_mem_algebra {ħ : ℝ} (hħ : ħ ≠ 0) :
    flatOscillator n ∈ algebra (flatObs n ħ) := by
  obtain ⟨A', hA', h⟩ := exists_restrict_mem_algebra (obsN_mem_flatSpace ħ)
    (oscillatorCLM_mem_algebra n hħ)
  obtain rfl : A' = flatOscillator n := LinearMap.ext fun w => Subtype.ext (h w)
  exact hA'

/-- **Proposition 13 (2), the generator.** For `n ≥ 5` the count operator `N` is a generator on
`V₀`. -/
theorem isSelfAdjoint_oscillator_flat (hn : 4 < n) :
    IsSelfAdjoint (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n)) := by
  rw [closureOp_flatOscillator hn]
  exact isSelfAdjoint_oscillator

/-- **Proposition 13 (2), the count.** For `n ≥ 5` and `p > n`, `N` is a positive generator on `V₀`
with `tr N̄^{-p} < ∞`: its closure has the Hermite functions as eigenvectors, with the eigenvalues
`ν_α = |α| + n/2 > 0`, and `∑_α ν_α^{-p} < ∞`. -/
theorem isCountOperator_flat (hn : 4 < n) {ħ : ℝ} (hħ : ħ ≠ 0) {p : ℕ} (hp : n < p) :
    IsCountOperator (flatInclusion n) (flatObs n ħ) (flatOscillator n) hermitePiBasis
      (oscillatorEigenvalue (Fin n)) p := by
  have : NeZero n := ⟨by omega⟩
  have h := isCountOperator_schwartz (n := n) hħ hp
  exact ⟨flatOscillator_mem_algebra hħ, fun v w => h.symm v w, h.pos,
    closureOp_flatOscillator hn ▸ h.isEigenbasis, h.summable⟩

/-- On the Schwartz space the powers of `N` generate the topology, for `n ≥ 1`. -/
theorem powersGenerate_schwartz (hn : 0 < n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    PowersGenerate (schwartzInclusion n) (obsN n ħ)
      (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap := by
  have : NeZero n := ⟨by omega⟩
  have h : topology (core (schwartzInclusion n)) (obsN n ħ) =
      (inferInstance : TopologicalSpace 𝓢ₙ) := topology_schwartzN n hħ
  rw [PowersGenerate, h]
  set N : Module.End ℂ 𝓢ₙ := (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap
  have hpow : ∀ (k : ℕ) (f : 𝓢ₙ), (N ^ k) f = (oscillatorCLM ^ k : 𝓢ₙ →L[ℂ] 𝓢ₙ) f :=
    fun k f => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have hc : ∀ A ∈ algebra fun _ : Unit => N, Continuous A := fun A hA =>
    (isAdmissible_schwartzN n ħ).continuous_algebra _ _ ⟨A, by
      refine Algebra.adjoin_le ?_ hA
      rintro _ ⟨-, rfl⟩
      exact oscillatorCLM_mem_algebra n hħ⟩
  have hw : WithSeminorms (seminormFamily (core (schwartzInclusion n)) fun _ : Unit => N) := by
    refine withSeminorms_oscillatorSeminorm.congr (fun A => ?_) fun k => ?_
    · let q : Seminorm ℂ 𝓢ₙ := (normSeminorm ℂ (L2 (Fin n))).comp (schwartzInclusion n ∘ₗ A.1)
      obtain ⟨k, C, hC, hk⟩ := exists_le_oscillatorSeminorm q
        ((toLpCLM ℂ ℂ 2 volume).continuous.comp (hc A.1 A.2)).norm
      refine ⟨{k}, ⟨C, hC⟩, fun f => ?_⟩
      rw [Finset.sup_singleton]
      exact (seminormFamily_core_apply A f).trans_le (hk f)
    · let A : algebra fun _ : Unit => N :=
        ⟨N ^ k, pow_mem (Algebra.subset_adjoin (Set.mem_range_self ())) k⟩
      refine ⟨{A}, 1, fun f => ?_⟩
      rw [Finset.sup_singleton, one_smul]
      refine le_of_eq (Eq.trans ?_ (seminormFamily_core_apply A f).symm)
      exact congrArg (fun g => ‖schwartzInclusion n g‖) (hpow k f).symm
  exact hw.topology_eq_withSeminorms.trans rfl

/-- **Proposition 13 (2), the topology.** The powers of `N` generate the topology of `V₀`, for
`n ≥ 1`. -/
theorem powersGenerate_flat (hn : 0 < n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    PowersGenerate (flatInclusion n) (flatObs n ħ) (flatOscillator n) := by
  have h := powersGenerate_schwartz hn hħ
  rw [PowersGenerate] at h ⊢
  have h1 : (fun _ : Unit => flatOscillator n) =
      restrictObs (fun _ : Unit => (oscillatorCLM : 𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap)
        fun _ _ => oscillatorCLM_mem_flatSpace := rfl
  rw [h1, topology_restrict, topology_restrict, h]

/-! ### Item 3 -/

variable (n) in
/-- The ground state `h₀ ∝ e^{-x²/2}` of the count operator, in `L²(ℝⁿ)`. -/
abbrev groundState : L2 (Fin n) := hermitePiBasis 0

/-- `h₀(0) ≠ 0`. -/
lemma hermitePi_zero_apply_zero_ne_zero : (hermitePi 0 : 𝓢ₙ) 0 ≠ 0 := by
  rw [hermitePi_apply, hermitePiFun_zero]
  have : (√√Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (Real.sqrt_pos.2 Real.pi_pos)).ne'
  simp [this]

/-- **Proposition 13 (3), the moments.** `⟨h₀, N̄ᵏ h₀⟩ = (n/2)ᵏ`, so all moments of `h₀` are
finite. -/
theorem stateMoment_groundState (k : ℕ) :
    stateMoment k (groundState n) = ENNReal.ofReal ((n / 2 : ℝ) ^ k) := by
  rw [stateMoment, tsum_eq_single 0 fun α hα => by rw [hermitePiBasis.orthonormal.2 hα]; simp]
  rw [inner_self_eq_norm_sq_to_K, hermitePiBasis.orthonormal.1]
  simp [oscillatorEigenvalue]

/-- The moments of the density operator `|h₀⟩⟨h₀|` are `(n/2)ᵏ`. -/
theorem countMoment_groundState (k : ℕ) :
    countMoment k (Wigner.proj (groundState n)) = ENNReal.ofReal ((n / 2 : ℝ) ^ k) := by
  rw [countMoment_proj, stateMoment_groundState]

/-- **Proposition 13 (3), the state.** `h₀` is not in `V₀`. -/
theorem forall_flatInclusion_ne_groundState (v : flatSpace n) :
    flatInclusion n v ≠ groundState n := fun h => by
  have h1 : (v : 𝓢ₙ) = hermitePi 0 := by
    refine injective_toLp (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume ?_
    exact h.trans (toLp_hermitePi 0).symm
  exact hermitePi_zero_apply_zero_ne_zero (h1 ▸ apply_eq_zero_of_mem_flatAt v.2)

/-- **Proposition 13 (3), the ensemble.** `|h₀⟩⟨h₀|` is not an ensemble over `V₀`, although all
its moments of `N̄` are finite. -/
theorem not_isEnsemble_groundState (hn : 0 < n) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ IsEnsemble (flatInclusion n) (flatObs n ħ) (Wigner.proj (groundState n)) := by
  rw [isEnsemble_proj_iff (isStateSpace_flat hn hħ) (hermitePiBasis.orthonormal.1 0)]
  rintro ⟨v, hv⟩
  exact forall_flatInclusion_ne_groundState v hv

/-- The powers of `N` on `V₀` are the restrictions of the powers of `N` on the Schwartz space. -/
lemma flatOscillator_pow_apply (k : ℕ) (v : flatSpace n) :
    (((flatOscillator n ^ k) v : flatSpace n) : 𝓢ₙ) = (oscillatorCLM ^ k : 𝓢ₙ →L[ℂ] 𝓢ₙ) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

/-- The powers of `N` are symmetric on `𝓢(ℝⁿ)`. -/
lemma inner_oscillator_pow (k : ℕ) (f g : 𝓢ₙ) :
    ⟪schwartzInclusion n ((oscillatorCLM ^ k) f), schwartzInclusion n g⟫_ℂ =
      ⟪schwartzInclusion n f, schwartzInclusion n ((oscillatorCLM ^ k) g)⟫_ℂ := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, inner_oscillator, ih, ← mul_apply_eq_comp, ← pow_succ,
      pow_succ']

/-- The powers of `N` are symmetric on `V₀`. -/
lemma inner_flatOscillator_pow (k : ℕ) (v w : flatSpace n) :
    ⟪(flatInclusion n ∘ₗ flatOscillator n ^ k) v, flatInclusion n w⟫_ℂ =
      ⟪flatInclusion n v, (flatInclusion n ∘ₗ flatOscillator n ^ k) w⟫_ℂ := by
  have h := inner_oscillator_pow k (v : 𝓢ₙ) w
  rw [← flatOscillator_pow_apply, ← flatOscillator_pow_apply] at h
  exact h

/-- For `2 k > n` the ground state is not in the domain of the closure of `Nᵏ` from `V₀`: the value
at `0` is continuous for the norm `‖Nᵏ f‖`, and it vanishes on `V₀`. -/
theorem groundState_notMem_domain {k : ℕ} (hn : 0 < n) (hk : n < 2 * k) : groundState n ∉
    (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n ^ k)).domain := by
  have : NeZero n := ⟨hn.ne'⟩
  intro hdom
  obtain ⟨v, hv, hv'⟩ := (closureOp_eq_iff (denseRange_flatInclusion hn)
    (inner_flatOscillator_pow k)).1 ⟨hdom, rfl⟩
  generalize closureOp _ _ ⟨groundState n, hdom⟩ = φ at hv'
  have hNv : ∀ m, (flatInclusion n ∘ₗ flatOscillator n ^ k) (v m) =
      schwartzInclusion n ((oscillatorCLM ^ k) (v m : 𝓢ₙ)) := fun m =>
    congrArg (schwartzInclusion n) (flatOscillator_pow_apply k (v m))
  -- `Nᵏ vₘ → Nᵏ h₀`
  have hφ : φ = schwartzInclusion n ((oscillatorCLM ^ k) (hermitePi 0)) := by
    refine (isStateSpace_schwartz n one_ne_zero).denseRange.eq_of_inner_left ℂ fun g => ?_
    have h1 := hv'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := schwartzInclusion n g))
    have h2 := hv.inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := schwartzInclusion n ((oscillatorCLM ^ k) g)))
    rw [inner_oscillator_pow, show schwartzInclusion n (hermitePi 0) = _ from toLp_hermitePi 0]
    exact tendsto_nhds_unique h1 (h2.congr fun m => by
      rw [hNv, inner_oscillator_pow]
      rfl)
  -- `|h₀(0)| = |h₀(0) - vₘ(0)| ≤ G ‖Nᵏ (h₀ - vₘ)‖ → 0`
  obtain ⟨G, hG⟩ := exists_norm_apply_zero_le (ι := Fin n) (k := k) (by simpa using hk)
  have hle : ∀ m, ‖(hermitePi 0 : 𝓢ₙ) 0‖ ≤
      G * ‖φ - (flatInclusion n ∘ₗ flatOscillator n ^ k) (v m)‖ := fun m => by
    have h1 := hG (hermitePi 0 - (v m : 𝓢ₙ))
    rwa [sub_apply, apply_eq_zero_of_mem_flatAt (v m).2, sub_zero, oscillatorSeminorm_apply,
      map_sub, ← toLpCLM_apply (𝕜 := ℂ), map_sub, ← show _ = toLpCLM ℂ ℂ 2 volume _ from hφ,
      ← show _ = toLpCLM ℂ ℂ 2 volume _ from hNv m] at h1
  have hlim : Tendsto (fun m => G * ‖φ - (flatInclusion n ∘ₗ flatOscillator n ^ k) (v m)‖) atTop
      (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := φ)).sub hv').norm.const_mul G
  exact hermitePi_zero_apply_zero_ne_zero
    (norm_le_zero_iff.1 (ge_of_tendsto' hlim hle))

/-- **Proposition 13 (3), the infinite mean square.** `M_{Nᵏ}(|h₀⟩⟨h₀|) = ∞` over `V₀` for
`2 k > n`, although `⟨h₀, N̄^{2k} h₀⟩ = (n/2)^{2k}`. -/
theorem meanSq_groundState_eq_top {k : ℕ} (hn : 0 < n) (hk : n < 2 * k) :
    meanSq (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n ^ k)
      (Wigner.proj (groundState n)) = ⊤ := by
  rw [meanSq_proj (denseRange_flatInclusion hn) (inner_flatOscillator_pow k)]
  by_contra h
  exact groundState_notMem_domain hn hk (LinearPMap.enormSq_ne_top_iff.1 h)

/-! ### The meaning -/

/-- **The higher powers of `N` are not generators on `V₀`**: the closure of `Nᵏ` is not self-adjoint
for `2 k > n`. -/
theorem not_isSelfAdjoint_oscillator_pow_flat {k : ℕ} (hn : 0 < n) (hk : n < 2 * k) :
    ¬ IsSelfAdjoint (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n ^ k)) := by
  intro hS
  have h : (groundState n, schwartzInclusion n ((oscillatorCLM ^ k) (hermitePi 0))) ∈
      (closureOp (flatInclusion n) (flatInclusion n ∘ₗ flatOscillator n ^ k)).graph := by
    refine hS.mem_graph_of_inner_eq fun y => ?_
    obtain ⟨v, hv, hv'⟩ := (closureOp_eq_iff (denseRange_flatInclusion hn)
      (inner_flatOscillator_pow k)).1 ⟨y.2, rfl⟩
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := groundState n)).inner (𝕜 := ℂ) hv') ?_
    refine (tendsto_const_nhds.inner (𝕜 := ℂ) hv).congr fun m => ?_
    have h1 := inner_oscillator_pow k (hermitePi 0 : 𝓢ₙ) (v m)
    rw [← flatOscillator_pow_apply, show schwartzInclusion n (hermitePi 0) = _ from
      toLp_hermitePi 0] at h1
    exact h1
  obtain ⟨⟨x, hx⟩, h1, -⟩ := (LinearPMap.mem_graph_iff _).1 h
  obtain rfl : x = groundState n := h1
  exact groundState_notMem_domain hn hk hx

/-- **The translations do not map `V₀` to itself.** For every `a ≠ 0` there is a `v ∈ V₀` such that
the translated function `x ↦ v(x + a)` is not in `V₀`. -/
theorem exists_translation_notMem_flat {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    ∃ v : flatSpace n, ∀ w : flatSpace n,
      flatInclusion n w ≠ schrodinger (a, 0, 0) (flatInclusion n v) := by
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  let b : ContDiffBump a := ⟨‖a‖ / 4, ‖a‖ / 2, by positivity, by linarith⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  let f : 𝓢ₙ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hfa : ∀ x, f x = ((b x : ℝ) : ℂ) := fun _ => rfl
  have hf : f ∈ flatSpace n := by
    refine mem_flatAt_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds 0 (half_pos hr)] with x hx
    rw [hfa, b.zero_of_le_dist]
    · simp
    · rw [mem_ball_zero_iff] at hx
      rw [dist_comm, dist_eq_norm]
      have := norm_sub_norm_le a x
      change ‖a‖ / 2 ≤ _
      linarith
  refine ⟨⟨f, hf⟩, fun w hw => ?_⟩
  have h1 : ⇑(w : 𝓢ₙ) =ᵐ[volume] fun x => f (x + a) := by
    have h2 : (w : 𝓢ₙ).toLp 2 = schrodinger (a, 0, 0) (f.toLp 2) := hw
    filter_upwards [(w : 𝓢ₙ).coeFn_toLp 2 volume, coeFn_schrodinger_toLp f (a, 0, 0)] with x h3 h4
    rw [← h3, h2, h4, orbitFun, phase, phaseForm_apply]
    simp
  have h2 := congrFun ((Continuous.ae_eq_iff_eq volume (w : 𝓢ₙ).continuous
    (f.continuous.comp (continuous_id.add continuous_const))).1 h1) 0
  rw [apply_eq_zero_of_mem_flatAt w.2] at h2
  have h3 : b a = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [hfa, h3] at h2

end QuantumEnsembles
