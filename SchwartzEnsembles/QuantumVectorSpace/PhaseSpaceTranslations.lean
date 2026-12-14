/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.AnisotropicOscillator
public import ForMathlib.Analysis.Distribution.SchwartzSpace.PhaseSpaceInvariant
public import ForMathlib.Analysis.Distribution.SchwartzSpace.SmoothVectors
public import SchwartzEnsembles.QuantumVectorSpace.FullGenerator
public import SchwartzEnsembles.QuantumVectorSpace.Intertwiner
public import SchwartzEnsembles.QuantumVectorSpace.SchwartzGenerators

/-!
# Quantum vector spaces that are invariant under phase-space translations

**Proposition 14** of the note "Ensembles for quantum vector spaces"
(`book-problems/QM3/QM3-op1.tex`), for the group of the translations in position and momentum
together with the phases. It acts on `L²(ℝⁿ)` by the Schrödinger representation
`(U(a, b, t) ψ)(x) = e^{i(t + ⟨x, b⟩)} ψ(x + a)` (`Heisenberg.schrodinger`).

Let `V` be a quantum vector space with Hilbert completion `L²(ℝⁿ)`, `n ≥ 1`, such that
* every state of `V` is a smooth vector of `U`,
* the defining observables are the generators of `U`: the derivatives of `U` in the directions of a
  basis of the Lie algebra, times `-i`. These are the positions, the momenta and the identity;
* `U` maps `V` to itself.

Then `V` is the space of all smooth vectors of `U`, which is the Schwartz space `𝓢(ℝⁿ)`. For any
constants `c_a ≠ 0` that carry the units, the observable `Δ = 1 + ∑_a X_a²/c_a²` is a positive
generator, its powers generate the topology of `V`, and `V` contains every state in the domain of
all powers of `Δ̄`. So **Remark 15** applies (`IsFullGenerator`).

The note proves `V = V^∞` with the operators `U(φ) = ∫ φ(g) U(g) dg` and an approximate identity.
Here the irreducibility of the representation on `𝓢(ℝⁿ)` gives it directly
(`SchwartzMap.eq_top_of_forall_phase_mem`), and only `V ≠ 0` is used. For `Δ` the note refers to
Nelson. Here `Δ` is an anisotropic oscillator with explicit eigenfunctions.

## Main definitions

* `groupLaplacian X c`: the observable `1 + ∑_a X_a²/c_a²`;
* `IsPhaseSpaceInvariant ħ j X`: the assumptions on `V`.

## Main results

* `IsPhaseSpaceInvariant.exists_eq_iff_contDiff`, `IsPhaseSpaceInvariant.exists_eq_iff_schwartz`:
  **Proposition 14**, `V` is the space of all smooth vectors;
* `IsPhaseSpaceInvariant.exists_intertwiner`: `V` is `𝓢(ℝⁿ)` as a quantum vector space;
* `IsPhaseSpaceInvariant.isFullGenerator`: **Proposition 14**, the observable `Δ`;
* `IsPhaseSpaceInvariant.exists_isCountOperator`: `tr Δ̄^{-p} < ∞` for `p > n`;
* `IsPhaseSpaceInvariant.isEnsemble_iff`: the ensembles over `V` are those of the note QM3;
* `isPhaseSpaceInvariant_schwartz`: the Schwartz space satisfies the assumptions.
-/

open Complex Heisenberg MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles
open scoped ContDiff InnerProductSpace LineDeriv SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

/-! ### The observable `Δ` -/

section Laplacian

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} [Fintype ι] {c : ι → ℝ}

/-- The observable `Δ = 1 + ∑_a X_a²/c_a²`, where the constants `c_a` carry the units of the
`X_a`. -/
def groupLaplacian (X : ι → Module.End ℂ V) (c : ι → ℝ) : Module.End ℂ V :=
  1 + ∑ a, (((c a ^ 2)⁻¹ : ℝ) : ℂ) • (X a * X a)

lemma groupLaplacian_apply (v : V) :
    groupLaplacian X c v = v + ∑ a, (((c a ^ 2)⁻¹ : ℝ) : ℂ) • X a (X a v) := by
  rw [groupLaplacian, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

lemma groupLaplacian_mem_algebra : groupLaplacian X c ∈ algebra X :=
  add_mem (one_mem _) (sum_mem fun a _ => Subalgebra.smul_mem _
    (mul_mem (Algebra.subset_adjoin (Set.mem_range_self a))
      (Algebra.subset_adjoin (Set.mem_range_self a))) _)

lemma inner_groupLaplacian (hX : ∀ a v w, ⟪j (X a v), j w⟫_ℂ = ⟪j v, j (X a w)⟫_ℂ) (v w : V) :
    ⟪j (groupLaplacian X c v), j w⟫_ℂ = ⟪j v, j (groupLaplacian X c w)⟫_ℂ := by
  rw [groupLaplacian_apply, groupLaplacian_apply, map_add, map_add, map_sum, map_sum,
    inner_add_left, inner_add_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_ofReal, hX, hX]

/-- `Δ ≥ 1`. -/
lemma sq_norm_le_inner_groupLaplacian (hX : ∀ a v w, ⟪j (X a v), j w⟫_ℂ = ⟪j v, j (X a w)⟫_ℂ)
    (v : V) : ‖j v‖ ^ 2 ≤ (⟪j v, j (groupLaplacian X c v)⟫_ℂ).re := by
  have h1 : ∀ a, (⟪j v, j ((((c a ^ 2)⁻¹ : ℝ) : ℂ) • X a (X a v))⟫_ℂ).re =
      (c a ^ 2)⁻¹ * ‖j (X a v)‖ ^ 2 := fun a => by
    rw [map_smul, inner_smul_right, ← hX, inner_self_eq_norm_sq_to_K, re_ofReal_mul]
    norm_cast
  have h2 : (⟪j v, j v⟫_ℂ).re = ‖j v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [groupLaplacian_apply, map_add, map_sum, inner_add_right, inner_sum, add_re, re_sum, h2]
  simp only [h1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => by positivity)

omit [Fintype ι] in
/-- A full generator of `V'` gives one of `V`, if `V` and `V'` are the same space of states. -/
theorem IsFullGenerator.of_intertwines [CompleteSpace H] {V' : Type*} [AddCommGroup V']
    [Module ℂ V'] {j' : V' →ₗ[ℂ] H} {X' : ι → Module.End ℂ V'} {L : V →ₗ[ℂ] V'}
    (hj : ∀ v, j' (L v) = j v) (hX : ∀ i v, L (X i v) = X' i (L v)) (hL : Function.Surjective L)
    {Δ : Module.End ℂ V} {Δ' : Module.End ℂ V'} (hΔ : ∀ v, L (Δ v) = Δ' (L v))
    (hmem : Δ ∈ algebra X) (h : IsFullGenerator j' X' Δ') : IsFullGenerator j X Δ := by
  have hcl := closureOp_eq_of_intertwines hj hL hΔ
  refine ⟨hmem, fun v w => ?_, fun v => ?_, hcl ▸ h.isSelfAdjoint,
    powersGenerate_of_intertwines hj hX hΔ h.powersGenerate, ?_⟩
  · rw [← hj, ← hj, ← hj, ← hj, hΔ, hΔ, h.symm]
  · rw [← hj, ← hj, hΔ]
    exact h.sq_norm_le _
  · rw [hcl]
    intro x
    obtain ⟨v', hv'⟩ := h.exists_eq x
    obtain ⟨v, rfl⟩ := hL v'
    exact ⟨v, (hj v).symm.trans hv'⟩

end Laplacian

/-! ### `Δ` on the Schwartz space -/

variable {n : ℕ}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

lemma sum_obsN {M : Type*} [AddCommMonoid M] (f : ObsN n → M) :
    ∑ a, f a = ∑ i, f (.pos i) + ∑ i, f (.mom i) + f .one := by
  let e : (Fin n ⊕ Fin n) ⊕ Unit ≃ ObsN n :=
    { toFun := Sum.elim (Sum.elim .pos .mom) fun _ => .one
      invFun := fun a => match a with
        | .pos i => .inl (.inl i)
        | .mom i => .inl (.inr i)
        | .one => .inr ()
      left_inv := by rintro ((i | i) | _) <;> rfl
      right_inv := by rintro (i | i | _) <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [e]

/-- On `𝓢(ℝⁿ)`, `Δ` is an anisotropic oscillator. -/
lemma groupLaplacian_schwartz (ħ : ℝ) (c : ObsN n → ℝ) :
    groupLaplacian (obsN n ħ) c = (anisoOscillatorCLM (1 + (c .one ^ 2)⁻¹)
      (fun i => (c (.pos i) ^ 2)⁻¹) (fun i => ħ ^ 2 * (c (.mom i) ^ 2)⁻¹) :
        𝓢ₙ →L[ℂ] 𝓢ₙ).toLinearMap := by
  refine LinearMap.ext fun f => ?_
  have hx : ∀ i, obsN n ħ (.pos i) (obsN n ħ (.pos i) f) = coordMulCLM i (coordMulCLM i f) :=
    fun i => rfl
  have hp : ∀ i, obsN n ħ (.mom i) (obsN n ħ (.mom i) f) =
      -((ħ : ℂ) ^ 2) • coordDerivCLM i (coordDerivCLM i f) := fun i => by
    have h1 : ∀ g : 𝓢ₙ, obsN n ħ (.mom i) g = (-I * ħ) • coordDerivCLM i g := fun g => rfl
    rw [h1, h1, map_smul, smul_smul]
    congr 1
    linear_combination (ħ : ℂ) ^ 2 * I_mul_I
  have h1 : obsN n ħ .one (obsN n ħ .one f) = f := rfl
  rw [groupLaplacian_apply, sum_obsN, h1]
  refine Eq.trans ?_ (anisoOscillatorCLM_apply _ _ _ f).symm
  simp only [hx, hp, Finset.sum_sub_distrib, smul_smul]
  push_cast
  rw [add_smul, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have h2 : ∀ i, ((c (.mom i) : ℂ) ^ 2)⁻¹ * -(ħ : ℂ) ^ 2 =
      -((ħ : ℂ) ^ 2 * ((c (.mom i) : ℂ) ^ 2)⁻¹) := fun i => by ring
  simp only [h2, neg_smul]
  abel

/-- **`Δ` on the Schwartz space.** For `n ≥ 1` and constants `c_a ≠ 0` the observable
`Δ = 1 + ∑_a X_a²/c_a²` is a full generator of `𝓢(ℝⁿ)`. Its closure has a Hilbert basis of
eigenvectors with eigenvalues `λ_α ≥ δ (|α| + n/2)` for some `δ > 0`. -/
theorem isFullGenerator_schwartz [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) {c : ObsN n → ℝ}
    (hc : ∀ a, c a ≠ 0) :
    IsFullGenerator (schwartzInclusion n) (obsN n ħ) (groupLaplacian (obsN n ħ) c) ∧
      ∃ (b : HilbertBasis (Fin n → ℕ) ℂ (L2 (Fin n))) (ν : (Fin n → ℕ) → ℝ) (δ : ℝ), 0 < δ ∧
        (closureOp (schwartzInclusion n)
          (schwartzInclusion n ∘ₗ groupLaplacian (obsN n ħ) c)).IsEigenbasis b ν ∧
            ∀ α, δ * oscillatorEigenvalue (Fin n) α ≤ ν α := by
  have hV := isStateSpace_schwartz n hħ
  have hsymm := inner_groupLaplacian (c := c) hV.inner_obs
  have hmem := groupLaplacian_mem_algebra (X := obsN n ħ) (c := c)
  set γ := 1 + (c .one ^ 2)⁻¹
  set a : Fin n → ℝ := fun i => (c (.pos i) ^ 2)⁻¹
  set b : Fin n → ℝ := fun i => ħ ^ 2 * (c (.mom i) ^ 2)⁻¹
  have ha : ∀ i, 0 < a i := fun i => inv_pos.2 (sq_pos_of_ne_zero (hc _))
  have hb : ∀ i, 0 < b i := fun i =>
    mul_pos (sq_pos_of_ne_zero hħ) (inv_pos.2 (sq_pos_of_ne_zero (hc _)))
  have hγ : 0 ≤ γ := by positivity
  have hΔ : ∀ f, groupLaplacian (obsN n ħ) c f = anisoOscillatorCLM γ a b f := fun f => by
    rw [groupLaplacian_schwartz]
    rfl
  obtain ⟨β, φ, hβ⟩ := exists_hilbertBasis_anisoOscillatorCLM ha hb γ
  set ν := anisoEigenvalue γ fun i => √(a i * b i)
  have heig : (closureOp (schwartzInclusion n)
      (schwartzInclusion n ∘ₗ groupLaplacian (obsN n ħ) c)).IsEigenbasis β ν := fun α => by
    obtain ⟨y, hy⟩ := exists_mem_closureOp
      (B := schwartzInclusion n ∘ₗ groupLaplacian (obsN n ħ) c)
      (B' := schwartzInclusion n ∘ₗ groupLaplacian (obsN n ħ) c) hV.denseRange hsymm (φ α)
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, y⟩, (hβ α).1, hy.trans ?_⟩
    rw [LinearMap.comp_apply, hΔ, (hβ α).2, map_smul]
    exact congrArg _ (hβ α).1
  have hgen : PowersGenerate (schwartzInclusion n) (obsN n ħ) (groupLaplacian (obsN n ħ) c) := by
    rw [groupLaplacian_schwartz] at hmem ⊢
    exact powersGenerate_of_forall_exists_le hħ hmem
      (exists_oscillatorSeminorm_le_anisoOscillatorCLM_pow ha hb hγ)
  refine ⟨⟨hmem, hsymm, sq_norm_le_inner_groupLaplacian hV.inner_obs,
    isSelfAdjoint_closureOp_of_isEigenbasis hV.denseRange hsymm heig, hgen,
    exists_eq_of_powerSpace hV hmem hsymm hgen heig fun α => ⟨φ α, (hβ α).1⟩⟩, β, ν, ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => √(a i * b i)
  refine ⟨2 * √(a i₀ * b i₀), ?_, heig, mul_oscillatorEigenvalue_le hγ hi₀⟩
  exact mul_pos two_pos (Real.sqrt_pos.2 (mul_pos (ha i₀) (hb i₀)))

/-! ### The invariant quantum vector spaces -/

/-- A basis of the Lie algebra of the group of phase-space translations and phases: the shifts of
the momentum, the translations in space (times `ħ`), and the phase. -/
def lieBasis (ħ : ℝ) : ObsN n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
  | .pos i => (0, unitVec n i, 0)
  | .mom i => (ħ • unitVec n i, 0, 0)
  | .one => (0, 0, 1)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The assumptions of Proposition 14**, for the group of phase-space translations and phases:
every state of `V` is a smooth vector of the representation `U`, the observables `X_a` are `-i`
times the derivatives of `U` along a basis of the Lie algebra, and `U` maps `V` to itself. -/
structure IsPhaseSpaceInvariant (ħ : ℝ) (j : V →ₗ[ℂ] L2 (Fin n)) (X : ObsN n → Module.End ℂ V) :
    Prop where
  contDiff (v : V) : ContDiff ℝ ∞ fun p => schrodinger p (j v)
  obs_eq (a : ObsN n) (v : V) :
    j (X a v) = -I • fderiv ℝ (fun p => schrodinger p (j v)) 0 (lieBasis ħ a)
  exists_eq (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (v : V) :
    ∃ w, j w = schrodinger p (j v)

/-- On the Schwartz space the derivatives of `U` are the defining observables. -/
lemma obsN_eq_fderiv (ħ : ℝ) (a : ObsN n) (f : 𝓢ₙ) : schwartzInclusion n (obsN n ħ a f) =
    -I • fderiv ℝ (fun p => schrodinger p (schwartzInclusion n f)) 0 (lieBasis ħ a) := by
  have h := fderiv_schrodinger_toLp_zero f (lieBasis ħ a)
  refine Eq.trans ?_ (congrArg (fun y => -I • y) h).symm
  change _ = -I • schwartzInclusion n _
  rw [← map_smul]
  congr 1
  ext x
  cases a with
  | pos i =>
    have h1 : ⟪unitVec n i, x⟫_ℝ = x i := by simp [unitVec, EuclideanSpace.inner_single_left]
    simp [lieBasis, obsN, posOpN_apply, innerMul_apply, ← mul_assoc, h1]
  | mom i =>
    have h1 : (∂_{ħ • unitVec n i} f : 𝓢ₙ) = ħ • ∂_{unitVec n i} f :=
      LineDeriv.lineDerivOp_left_smul _ _ _
    simp [lieBasis, obsN, momOpN_eq, derivN_apply, h1, mul_assoc]
  | one =>
    simp [lieBasis, obsN, ← mul_assoc]

variable {j : V →ₗ[ℂ] L2 (Fin n)} {X : ObsN n → Module.End ℂ V} {ħ : ℝ}

/-- The Schwartz space satisfies the assumptions of Proposition 14. -/
theorem isPhaseSpaceInvariant_schwartz [NeZero n] (ħ : ℝ) :
    IsPhaseSpaceInvariant ħ (schwartzInclusion n) (obsN n ħ) where
  contDiff f := contDiff_schrodinger_toLp f
  obs_eq := obsN_eq_fderiv ħ
  exists_eq p f := by
    refine (contDiff_schrodinger_iff (ι := Fin n) _).1 ?_
    simp only [schrodinger_schrodinger]
    exact (contDiff_schrodinger_toLp f).comp
      (contDiff_mul.comp (contDiff_id.prodMk contDiff_const))

namespace IsPhaseSpaceInvariant

variable [NeZero n] (hU : IsPhaseSpaceInvariant ħ j X)

include hU

/-- **Proposition 14, `V` is the Schwartz space.** There is a linear map `L` of `V` onto `𝓢(ℝⁿ)`
that does not change the state in `L²(ℝⁿ)` and takes the defining observables of `V` to the
positions, the momenta and the identity. -/
theorem exists_intertwiner (h : IsStateSpace j X) (hħ : ħ ≠ 0) :
    ∃ L : V →ₗ[ℂ] 𝓢ₙ, (∀ v, schwartzInclusion n (L v) = j v) ∧
      (∀ a v, L (X a v) = obsN n ħ a (L v)) ∧ Function.Surjective L := by
  have hinj : Function.Injective (schwartzInclusion n) :=
    injective_toLp (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume
  choose L₀ hL₀ using fun v => (contDiff_schrodinger_iff (ι := Fin n) (j v)).1 (hU.contDiff v)
  have hL₀' : ∀ v, schwartzInclusion n (L₀ v) = j v := hL₀
  let L : V →ₗ[ℂ] 𝓢ₙ :=
    { toFun := L₀
      map_add' := fun v w => hinj (by rw [map_add, hL₀', hL₀', hL₀', map_add])
      map_smul' := fun z v => hinj (by
        rw [RingHom.id_apply, map_smul, hL₀', hL₀', map_smul]) }
  have hj : ∀ v, schwartzInclusion n (L v) = j v := hL₀
  have hX : ∀ a v, L (X a v) = obsN n ħ a (L v) := fun a v => hinj (by
    rw [hj, hU.obs_eq, obsN_eq_fderiv]
    simp only [hj])
  refine ⟨L, hj, hX, ?_⟩
  -- the range of `L` is a closed invariant subspace
  have hT : topology (core (schwartzInclusion n)) (obsN n ħ) =
      (inferInstance : TopologicalSpace 𝓢ₙ) := topology_schwartzN n hħ
  have hcl := isClosed_range_of_intertwines hj hX h (by rw [hT]; infer_instance)
  rw [hT] at hcl
  rw [← LinearMap.range_eq_top]
  refine (eq_bot_or_eq_top_of_forall_schrodinger_mem hcl ?_).resolve_left fun h0 => ?_
  · rintro _ ⟨v, rfl⟩ p
    obtain ⟨w, hw⟩ := hU.exists_eq p v
    refine ⟨L w, ⟨w, rfl⟩, ((hj w).trans hw).trans ?_⟩
    rw [← hj v]
    rfl
  · -- `V = 0` is excluded, because `V` is dense in `L²(ℝⁿ)`
    have hj0 : ∀ v, j v = 0 := fun v => by
      rw [← hj v, (LinearMap.range_eq_bot.1 h0 : L = 0)]
      exact map_zero _
    have h1 : hermitePiBasis (0 : Fin n → ℕ) = 0 :=
      h.denseRange.eq_zero_of_inner_left ℂ fun v => by rw [hj0, inner_zero_right]
    exact hermitePiBasis.orthonormal.ne_zero _ h1

/-- **Proposition 14.** `V` is the space of all smooth vectors of `U`. -/
theorem exists_eq_iff_contDiff (h : IsStateSpace j X) (hħ : ħ ≠ 0) (ψ : L2 (Fin n)) :
    (∃ v, j v = ψ) ↔ ContDiff ℝ ∞ fun p => schrodinger p ψ := by
  refine ⟨?_, fun hψ => ?_⟩
  · rintro ⟨v, rfl⟩
    exact hU.contDiff v
  · obtain ⟨L, hj, -, hL⟩ := hU.exists_intertwiner h hħ
    obtain ⟨f, hf⟩ := (contDiff_schrodinger_iff (ι := Fin n) ψ).1 hψ
    obtain ⟨v, rfl⟩ := hL f
    exact ⟨v, (hj v).symm.trans hf⟩

/-- **Proposition 14.** The states of `V` are the Schwartz functions. -/
theorem exists_eq_iff_schwartz (h : IsStateSpace j X) (hħ : ħ ≠ 0) (ψ : L2 (Fin n)) :
    (∃ v, j v = ψ) ↔ ∃ f : 𝓢ₙ, schwartzInclusion n f = ψ :=
  (hU.exists_eq_iff_contDiff h hħ ψ).trans (contDiff_schrodinger_iff (ι := Fin n) ψ)

/-- **Proposition 14, the observable `Δ`.** For all constants `c_a ≠ 0`, `Δ = 1 + ∑_a X_a²/c_a²` is
a positive generator, its powers generate the topology of `V`, and `V` contains every state that is
in the domain of all powers of `Δ̄`. -/
theorem isFullGenerator (h : IsStateSpace j X) (hħ : ħ ≠ 0) {c : ObsN n → ℝ} (hc : ∀ a, c a ≠ 0) :
    IsFullGenerator j X (groupLaplacian X c) := by
  obtain ⟨L, hj, hX, hL⟩ := hU.exists_intertwiner h hħ
  refine (isFullGenerator_schwartz hħ hc).1.of_intertwines hj hX hL (fun v => ?_)
    groupLaplacian_mem_algebra
  rw [groupLaplacian_apply, groupLaplacian_apply, map_add, map_sum]
  simp only [map_smul, hX]

/-- **The count condition** holds for `Δ` with every power `p > n`: `tr Δ̄^{-p} < ∞`. So the results
of Remark 15 apply to `V`. -/
theorem exists_isCountOperator (h : IsStateSpace j X) (hħ : ħ ≠ 0) {c : ObsN n → ℝ}
    (hc : ∀ a, c a ≠ 0) {p : ℕ} (hp : n < p) :
    ∃ (b : HilbertBasis (Fin n → ℕ) ℂ (L2 (Fin n))) (ν : (Fin n → ℕ) → ℝ),
      IsCountOperator j X (groupLaplacian X c) b ν p := by
  obtain ⟨L, hj, hX, hL⟩ := hU.exists_intertwiner h hħ
  obtain ⟨-, b, ν, δ, hδ, hb, hν⟩ := isFullGenerator_schwartz hħ hc
  have hΔ := hU.isFullGenerator h hħ hc
  have hcl : closureOp j (j ∘ₗ groupLaplacian X c) = _ :=
    closureOp_eq_of_intertwines hj hL fun v => by
      rw [groupLaplacian_apply, map_add, map_sum]
      simp only [map_smul, hX]
      rw [← groupLaplacian_apply]
  rw [← hcl] at hb
  have hpos : ∀ α, 0 < δ * oscillatorEigenvalue (Fin n) α := fun α =>
    mul_pos hδ (oscillatorEigenvalue_pos α)
  refine ⟨b, ν, hΔ.mem_algebra, hΔ.symm, fun α => (hpos α).trans_le (hν α), hb, ?_⟩
  have h1 : Summable fun α : Fin n → ℕ => (oscillatorEigenvalue (Fin n) α ^ p)⁻¹ :=
    (isCountOperator_schwartz (n := n) one_ne_zero hp).summable
  refine (h1.mul_left (δ ^ p)⁻¹).of_nonneg_of_le
    (fun α => (inv_pos.2 (pow_pos ((hpos α).trans_le (hν α)) p)).le) fun α => ?_
  rw [← _root_.mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos (hpos α) p) (pow_le_pow_left₀ (hpos α).le (hν α) p)

/-- The ensembles over `V` are the ensembles over the Schwartz space of the note QM3. -/
theorem isEnsemble_iff (h : IsStateSpace j X) (hħ : ħ ≠ 0) {ρ : L2 (Fin n) →L[ℂ] L2 (Fin n)} :
    IsEnsemble j X ρ ↔ IsSchwartzDensity ρ := by
  obtain ⟨L, hj, hX, hL⟩ := hU.exists_intertwiner h hħ
  exact (isEnsemble_iff_of_intertwines hj hX hL).trans (isEnsemble_schwartz_iff n hħ)

end IsPhaseSpaceInvariant

end QuantumEnsembles
