/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.Averages
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz

/-!
# A phase that the polynomials do not see

Example 2 of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`). Let `φ₁, φ₂ ∈ 𝓢(ℝⁿ)` be wave packets of norm one that vanish
outside two disjoint balls, and `ψ_θ = (φ₁ + e^{iθ} φ₂)/√2`.

* A polynomial `A` of the positions and momenta maps a function that vanishes on an open set to a
  function that vanishes there, so `⟨φ₁, A φ₂⟩ = 0` and
  `⟨ψ_θ, A ψ_θ⟩ = ½ ⟨φ₁, A φ₁⟩ + ½ ⟨φ₂, A φ₂⟩` does not depend on `θ`.
* The bounded observable `|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|` has the average `cos θ`.
* In the topology of the averages of the polynomials alone the pure ensembles of `ψ₀` and `ψ_π`
  cannot be separated: this topology is not `T₀`, as the axiom of ensemble requires.

The note takes `n = 1`; here `n ≥ 1` is arbitrary.

## Main definitions

* `vanishingOn U`: the Schwartz functions that vanish on `U`;
* `phaseState φ₁ φ₂ θ`: the state `ψ_θ`;
* `polyTopology j X`: the coarsest topology on `D(V)` in which the averages of the elements of `𝒜`
  are continuous.

## Main results

* `apply_mem_vanishingOn`: the polynomials preserve `vanishingOn U` for open `U`;
* `exists_separated_pair`: the wave packets `φ₁, φ₂`;
* `inner_phaseState_apply`: the averages of the polynomials do not depend on `θ`;
* `inner_phaseState_flip`: the average of `|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|` is `cos θ`;
* `not_t0Space_polyTopology`: **Example 2**.
-/

open MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces Metric SchwartzEnsembles
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {n : ℕ}

/-- The Schwartz functions that vanish on `U`. -/
def vanishingOn (U : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
    where
  carrier := {f | ∀ x ∈ U, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' x _ := rfl
  smul_mem' c f hf x hx := by simp [hf x hx]

lemma mem_vanishingOn {U : Set (EuclideanSpace ℝ (Fin n))} {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} :
    f ∈ vanishingOn U ↔ ∀ x ∈ U, f x = 0 := Iff.rfl

/-- **The polynomials of the positions and momenta preserve supports**: if `f` vanishes on an open
set `U`, so does `A f`. -/
theorem apply_mem_vanishingOn {ħ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hA : A ∈ algebra (obsN n ħ))
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hf : f ∈ vanishingOn U) : A f ∈ vanishingOn U := by
  induction hA using Algebra.adjoin_induction generalizing f with
  | mem B hB =>
    obtain ⟨a, rfl⟩ := hB
    intro x hx
    cases a with
    | pos i => simp [obsN, posOpN_apply, hf x hx]
    | mom i =>
      have hz : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hx) hf
      simp [obsN, momOpN_eq, derivN_apply, lineDerivOp_apply_eq_fderiv, hz.fderiv_eq]
    | one => exact hf x hx
  | algebraMap r => exact (vanishingOn U).smul_mem r hf
  | add B C _ _ hB hC => exact (vanishingOn U).add_mem (hB hf) (hC hf)
  | mul B C _ _ hB hC => exact hB (hC hf)

/-- If `f` vanishes on `U₁` and `g` on the open set `U₂`, and `U₁ ∪ U₂` is everything, then
`⟨f, A g⟩ = 0` for every polynomial `A`. -/
theorem inner_apply_eq_zero {ħ : ℝ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hU₂ : IsOpen U₂)
    (hU : U₁ ∪ U₂ = Set.univ) {f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hf : f ∈ vanishingOn U₁)
    (hg : g ∈ vanishingOn U₂) {A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hA : A ∈ algebra (obsN n ħ)) :
    ⟪schwartzInclusion n f, schwartzInclusion n (A g)⟫_ℂ = 0 := by
  have hAg := apply_mem_vanishingOn hU₂ hA hg
  change ⟪f.toLp 2, (A g).toLp 2⟫_ℂ = 0
  rw [inner_toLp_eq_integral]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
    (integral_zero (EuclideanSpace ℝ (Fin n)) ℂ)
  have hx : x ∈ U₁ ∪ U₂ := hU ▸ Set.mem_univ x
  rcases hx with hx | hx
  · simp [hf x hx]
  · simp [hAg x hx]

/-- A smooth bump of height one at `c` that vanishes outside the ball of radius one. -/
def bump (c : EuclideanSpace ℝ (Fin n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

lemma bump_mem_vanishingOn (c : EuclideanSpace ℝ (Fin n)) :
    bump c ∈ vanishingOn (closedBall c 1)ᶜ := fun x hx => by
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have : b x = 0 := Function.notMem_support.1 fun h => hx (by
    rw [b.support_eq] at h; exact ball_subset_closedBall h)
  change ((b x : ℝ) : ℂ) = 0
  rw [this, Complex.ofReal_zero]

lemma bump_self (c : EuclideanSpace ℝ (Fin n)) : bump c c = 1 := by
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change ((b c : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), Complex.ofReal_one]

/-- A Schwartz function that vanishes on `U` and is not zero, normalized. -/
lemma exists_normalized {U : Set (EuclideanSpace ℝ (Fin n))} {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : f ∈ vanishingOn U) (hf0 : f ≠ 0) :
    ∃ g ∈ vanishingOn U, ‖schwartzInclusion n g‖ = 1 := by
  have hj : schwartzInclusion n f ≠ 0 := fun h => hf0 (injective_toLp
    (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume
      (h.trans (map_zero (schwartzInclusion n)).symm))
  refine ⟨((‖schwartzInclusion n f‖ : ℂ))⁻¹ • f, (vanishingOn U).smul_mem _ hf, ?_⟩
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hj)]

/-- **Two wave packets with disjoint supports**, of norm one, such that `⟨φ₁, A φ₂⟩ = 0` and
`⟨φ₂, A φ₁⟩ = 0` for every polynomial `A` of the positions and momenta. -/
theorem exists_separated_pair [NeZero n] (ħ : ℝ) :
    ∃ φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖schwartzInclusion n φ₁‖ = 1 ∧ ‖schwartzInclusion n φ₂‖ = 1 ∧
      ∀ A ∈ algebra (obsN n ħ),
        ⟪schwartzInclusion n φ₁, schwartzInclusion n (A φ₂)⟫_ℂ = 0 ∧
        ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₁)⟫_ℂ = 0 := by
  set c₁ : EuclideanSpace ℝ (Fin n) := 0
  set c₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 3
  have hne : ∀ c : EuclideanSpace ℝ (Fin n), bump c ≠ 0 := fun c h => by
    have := bump_self c
    rw [h] at this
    exact zero_ne_one this
  obtain ⟨φ₁, h₁, n₁⟩ := exists_normalized (bump_mem_vanishingOn c₁) (hne c₁)
  obtain ⟨φ₂, h₂, n₂⟩ := exists_normalized (bump_mem_vanishingOn c₂) (hne c₂)
  have hdist : (1 : ℝ) + 1 < dist c₁ c₂ := by
    simp [c₁, c₂, dist_eq_norm, PiLp.norm_single]
    norm_num
  have hU : (closedBall c₁ 1)ᶜ ∪ (closedBall c₂ 1)ᶜ = Set.univ := by
    rw [← Set.compl_inter, (closedBall_disjoint_closedBall hdist).inter_eq, Set.compl_empty]
  refine ⟨φ₁, φ₂, n₁, n₂, fun A hA => ⟨?_, ?_⟩⟩
  · exact inner_apply_eq_zero isClosed_closedBall.isOpen_compl hU h₁ h₂ hA
  · exact inner_apply_eq_zero isClosed_closedBall.isOpen_compl
      ((Set.union_comm _ _).trans hU) h₂ h₁ hA

/-! ### The states `ψ_θ` -/

/-- The state `ψ_θ = (φ₁ + e^{iθ} φ₂)/√2`. -/
def phaseState (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (θ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((√2 : ℝ) : ℂ)⁻¹ • (φ₁ + Complex.exp (θ * Complex.I) • φ₂)

/-- The bounded observable `|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|`. -/
def flipOp (φ₁ φ₂ : L2 (Fin n)) : L2 (Fin n) →L[ℂ] L2 (Fin n) :=
  InnerProductSpace.rankOne ℂ φ₁ φ₂ + InnerProductSpace.rankOne ℂ φ₂ φ₁

lemma flipOp_apply (φ₁ φ₂ x : L2 (Fin n)) :
    flipOp φ₁ φ₂ x = ⟪φ₂, x⟫_ℂ • φ₁ + ⟪φ₁, x⟫_ℂ • φ₂ := rfl

/-- `|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|` is an observable on `𝓢(ℝⁿ)`. -/
theorem isObservable_flipOp (φ₁ φ₂ : L2 (Fin n)) :
    IsObservable (schwartzInclusion n) ((flipOp φ₁ φ₂ : L2 (Fin n) →L[ℂ] L2 (Fin n)).toLinearMap ∘ₗ
      schwartzInclusion n) := fun v w => by
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, flipOp_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma conj_sqrt_two_inv : conj (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

private lemma sqrt_two_inv_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma conj_exp_mul_exp (θ : ℝ) :
    conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

section Pair

variable {ħ : ℝ} {φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
  (hsep : ∀ A ∈ algebra (obsN n ħ),
    ⟪schwartzInclusion n φ₁, schwartzInclusion n (A φ₂)⟫_ℂ = 0 ∧
    ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₁)⟫_ℂ = 0)
include hsep

/-- **The averages of the polynomials do not see the phase**:
`⟨ψ_θ, A ψ_θ⟩ = ½ ⟨φ₁, A φ₁⟩ + ½ ⟨φ₂, A φ₂⟩`. -/
theorem inner_phaseState_apply (θ : ℝ) {A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hA : A ∈ algebra (obsN n ħ)) :
    ⟪schwartzInclusion n (phaseState φ₁ φ₂ θ), schwartzInclusion n (A (phaseState φ₁ φ₂ θ))⟫_ℂ =
      (⟪schwartzInclusion n φ₁, schwartzInclusion n (A φ₁)⟫_ℂ +
        ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₂)⟫_ℂ) / 2 := by
  obtain ⟨h12, h21⟩ := hsep A hA
  simp only [phaseState, map_smul, map_add, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h12, h21, conj_sqrt_two_inv]
  have hs := sqrt_two_inv_mul
  have he := conj_exp_mul_exp θ
  linear_combination (⟪schwartzInclusion n φ₁, schwartzInclusion n (A φ₁)⟫_ℂ +
      conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) *
        ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₂)⟫_ℂ) * hs +
    (1 / 2 : ℂ) * ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₂)⟫_ℂ * he

variable (hn₁ : ‖schwartzInclusion n φ₁‖ = 1) (hn₂ : ‖schwartzInclusion n φ₂‖ = 1)
include hn₁ hn₂

/-- `ψ_θ` has norm one. -/
theorem norm_phaseState (θ : ℝ) : ‖schwartzInclusion n (phaseState φ₁ φ₂ θ)‖ = 1 := by
  have h := inner_phaseState_apply hsep θ (one_mem _)
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hn₁, hn₂] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · have h' : ‖(phaseState φ₁ φ₂ θ).toLp 2 volume‖ = -1 := by exact_mod_cast h
    have := norm_nonneg ((phaseState φ₁ φ₂ θ).toLp 2 volume)
    linarith

/-- **The bounded observable sees the phase**: `⟨ψ_θ, (|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|) ψ_θ⟩ = cos θ`. -/
theorem inner_phaseState_flip (θ : ℝ) :
    ⟪schwartzInclusion n (phaseState φ₁ φ₂ θ),
      flipOp (schwartzInclusion n φ₁) (schwartzInclusion n φ₂)
        (schwartzInclusion n (phaseState φ₁ φ₂ θ))⟫_ℂ = Real.cos θ := by
  have h12 := (hsep 1 (one_mem _)).1
  have h21 := (hsep 1 (one_mem _)).2
  simp only [one_apply_eq_self] at h12 h21
  have h11 : ⟪schwartzInclusion n φ₁, schwartzInclusion n φ₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn₁]; norm_num
  have h22 : ⟪schwartzInclusion n φ₂, schwartzInclusion n φ₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn₂]; norm_num
  have he : Complex.exp (θ * Complex.I) + conj (Complex.exp (θ * Complex.I)) = 2 * Real.cos θ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [phaseState, flipOp_apply, map_smul, map_add, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, h12, h21, h11, h22, conj_sqrt_two_inv]
  have hs := sqrt_two_inv_mul
  linear_combination (Complex.exp (θ * Complex.I) + conj (Complex.exp (θ * Complex.I))) * hs +
    (1 / 2 : ℂ) * he

end Pair

/-! ### The topology of the averages of the polynomials -/

section General

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- The coarsest topology on `D(V)` in which the average of every element of `𝒜` is continuous. -/
@[instance_reducible]
def polyTopology (j : V →ₗ[ℂ] H) (X : ι → Module.End ℂ V) : TopologicalSpace (Ensembles j X) :=
  ⨅ A : algebra X, .induced (fun ρ : Ensembles j X => expectation j (j ∘ₗ A.1) ρ.1) inferInstance

/-- **The average in a pure ensemble**: `E[B | |v⟩⟨v|] = ⟨v, B v⟩`. -/
theorem IsStateSpace.expectation_proj_apply (h : IsStateSpace j X) {v : V} (hv : ‖j v‖ = 1)
    {A : Module.End ℂ V} (hA : A ∈ algebra X) {B : V →ₗ[ℂ] H} (hB : ∀ w, ‖B w‖ ≤ ‖j (A w)‖) :
    expectation j B (Wigner.proj (j v)) = ⟪j v, B v⟫_ℂ := by
  have hE : IsEnsemble j X (Wigner.proj (j v)) := (isEnsemble_proj_iff h hv).2 ⟨v, rfl⟩
  have hs := h.hasSum_expectation hE hA hB (p := fun _ : Unit => 1) (v := fun _ => v)
    (fun _ => zero_le_one) fun x => by simp
  rw [hs.unique (hasSum_fintype _)]
  simp

/-- Ensembles on which every element of `𝒜` has the same average cannot be separated in
`polyTopology`. -/
theorem inseparable_polyTopology {ρ σ : Ensembles j X}
    (h : ∀ A : algebra X, expectation j (j ∘ₗ A.1) ρ.1 = expectation j (j ∘ₗ A.1) σ.1) :
    @Inseparable _ (polyTopology j X) ρ σ := by
  let := polyTopology j X
  rw [inseparable_def]
  simp only [nhds_iInf, nhds_induced, h]

end General

lemma norm_flipOp_le {φ₁ φ₂ : L2 (Fin n)} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) (x : L2 (Fin n)) :
    ‖flipOp φ₁ φ₂ x‖ ≤ 2 * ‖x‖ := by
  rw [flipOp_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h₁, h₂, mul_one, mul_one]
  have a := norm_inner_le_norm (𝕜 := ℂ) φ₂ x
  have b := norm_inner_le_norm (𝕜 := ℂ) φ₁ x
  rw [h₂] at a; rw [h₁] at b
  linarith

/-- **Example 2.** In the coarsest topology on the ensembles over `𝓢(ℝⁿ)` in which the averages of
the polynomials of the positions and momenta are continuous, the pure ensembles of `ψ₀` and `ψ_π`
have the same neighbourhoods. So this topology is not `T₀`. The two ensembles are different: the
bounded observable `|φ₁⟩⟨φ₂| + |φ₂⟩⟨φ₁|` has the averages `1` and `-1` in them. -/
theorem not_t0Space_polyTopology [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ @T0Space (Ensembles (schwartzInclusion n) (obsN n ħ)) (polyTopology _ _) := by
  intro hT
  have h := isStateSpace_schwartz n hħ
  obtain ⟨φ₁, φ₂, hn₁, hn₂, hsep⟩ := exists_separated_pair (n := n) ħ
  have hnorm := norm_phaseState hsep hn₁ hn₂
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → Ensembles (schwartzInclusion n) (obsN n ħ),
      ∀ θ, (ρ θ).1 = Wigner.proj (schwartzInclusion n (phaseState φ₁ φ₂ θ)) :=
    ⟨fun θ => ⟨_, (isEnsemble_proj_iff h (hnorm θ)).2 ⟨_, rfl⟩⟩, fun _ => rfl⟩
  have hexp : ∀ θ, ∀ A : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ), A ∈ algebra (obsN n ħ) →
      expectation (schwartzInclusion n) (schwartzInclusion n ∘ₗ A) (ρ θ).1 =
        (⟪schwartzInclusion n φ₁, schwartzInclusion n (A φ₁)⟫_ℂ +
          ⟪schwartzInclusion n φ₂, schwartzInclusion n (A φ₂)⟫_ℂ) / 2 := fun θ A hA => by
    rw [hρ, h.expectation_proj_apply (hnorm θ) hA fun w => by rw [LinearMap.comp_apply],
      LinearMap.comp_apply]
    exact inner_phaseState_apply hsep θ hA
  have heq := @Inseparable.eq _ (polyTopology _ _) hT _ _
    (inseparable_polyTopology fun A => (hexp 0 A.1 A.2).trans (hexp Real.pi A.1 A.2).symm)
  have hK : ∀ θ, expectation (schwartzInclusion n)
      ((flipOp (schwartzInclusion n φ₁) (schwartzInclusion n φ₂) :
        L2 (Fin n) →L[ℂ] L2 (Fin n)).toLinearMap ∘ₗ schwartzInclusion n) (ρ θ).1 =
        Real.cos θ := fun θ => by
    have hA : ((2 : ℝ) : ℂ) • (1 : Module.End ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ∈
        algebra (obsN n ħ) := Subalgebra.smul_mem _ (one_mem _) _
    rw [hρ, h.expectation_proj_apply (hnorm θ) hA fun w => by
      simpa [norm_smul] using norm_flipOp_le hn₁ hn₂ (schwartzInclusion n w)]
    exact inner_phaseState_flip hsep hn₁ hn₂ θ
  have h1 := hK 0
  rw [heq, hK Real.pi, Real.cos_zero, Real.cos_pi] at h1
  norm_num at h1

end QuantumEnsembles
