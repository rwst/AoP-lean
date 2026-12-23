/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2OccupationRecursion
public import SchwartzEnsembles.FreeField.Fields

/-!
# The free scalar field: from one particle to the field

The second quantization `Γ(u)` of an isometry `u` of the one-particle states, in the mode model of
`SchwartzEnsembles.FreeField.Basic`. It applies `u` to every particle. In the notes `QF1` and
`QF1-op1` (`book-problems/QF1`) a state with `n` particles is a symmetric function of `n` momenta
and `Γ(u) = u ⊗ ⋯ ⊗ u`. The mode model does not use these functions, but it has the product states
`a†(f₁) ⋯ a†(fₙ) Ω`, and `Γ(u)` is determined by

`Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`.

The commutation relations give the inner products of these states in terms of the numbers
`⟨fᵢ, gₖ⟩`. So the map preserves the inner products, and it extends to Fock space, because the
combinations of these states are dense.

The one-particle states `f` are arbitrary elements of `ℓ²(ι)`. They are the one-particle states of
the mode model for the observable `h = 1`, for which `D` is the number `N` of particles, and `V` is
the space `NumberSpace ι` of the states on which all powers of `N` are finite.

## Main definitions

* `prodState h l`: the state `a†(f₁) ⋯ a†(fₙ) Ω`, for the list `l = [f₁, …, fₙ]`;
* `NumberSpace ι`: the states on which all powers of the number of particles are finite;
* `gamma u`: the second quantization `Γ(u) : ℓ²(ι →₀ ℕ) → ℓ²(κ →₀ ℕ)` of `u : ℓ²(ι) → ℓ²(κ)`;
* `gammaEquiv u`: the unitary operator `Γ(u)` for a unitary operator `u`.

## Main results

* `annihilation_prodState`: `a(f)` on a product state;
* `inner_prodState_map`: the inner products of product states;
* `gamma_prodState`: `Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`;
* `gamma_vacuum`, `gamma_id`, `gamma_comp`: `Γ(u) Ω = Ω`, `Γ(1) = 1`, `Γ(u v) = Γ(u) Γ(v)`;
* `lower_gamma`: `aⱼ Γ(u) ψ = Γ(u) a(u† eⱼ) ψ`;
* `continuous_gamma`: `g ↦ Γ(u(g)) ψ` is continuous if `g ↦ u(g) f` is continuous for every `f`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u v

variable {ι : Type u} {κ : Type v} {h : ι → ℝ} [IsBoundedBelow h] {h' : κ → ℝ} [IsBoundedBelow h']

/-! ### Product states -/

/-- The state `a†(f₁) ⋯ a†(fₙ) Ω`. -/
def prodState (h : ι → ℝ) [IsBoundedBelow h] : List (OneParticle h) → FockSpace h
  | [] => occ h 0
  | f :: l => creation f (prodState h l)

/-- The terms of `a(f) a†(g₁) ⋯ a†(gₙ) Ω`: the numbers `⟨f, gᵢ⟩`, and the lists without `gᵢ`. -/
def contract (f : OneParticle h) : List (OneParticle h) → List (ℂ × List (OneParticle h))
  | [] => []
  | g :: l => (⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ, l) ::
      (contract f l).map fun p => (p.1, g :: p.2)

/-- `a(f) a†(g₁) ⋯ a†(gₙ) Ω = ∑ᵢ ⟨f, gᵢ⟩ a†(g₁) ⋯ a†(gₙ) Ω`, without `a†(gᵢ)` in the `i`-th term. -/
theorem annihilation_prodState (f : OneParticle h) (l : List (OneParticle h)) :
    annihilation f (prodState h l) =
      ((contract f l).map fun p => p.1 • prodState h p.2).sum := by
  induction l with
  | nil => simp [prodState, contract, annihilation_occ_zero]
  | cons g l ih =>
    have h1 := LinearMap.congr_fun (annihilation_mul_creation f g) (prodState h l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    rw [prodState, eq_add_of_sub_eq h1, ih, contract, List.map_cons, List.sum_cons, map_list_sum,
      List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp [prodState]

omit [IsBoundedBelow h] [IsBoundedBelow h'] in
lemma contract_map {u : OneParticle h → OneParticle h'} {g : OneParticle h'} {f : OneParticle h}
    (hu : ∀ f', ⟪diagonalInclusion h' g, diagonalInclusion h' (u f')⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h f'⟫_ℂ) (l : List (OneParticle h)) :
    contract g (l.map u) = (contract f l).map fun p => (p.1, p.2.map u) := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [contract, ih, hu, Function.comp_def]

omit [IsBoundedBelow h] in
lemma inner_vacuum : ⟪incl h (occ h 0), incl h (occ h 0)⟫_ℂ = 1 := by
  rw [diagonalInclusion_basisState, inner_self_eq_norm_sq_to_K, (diagonalBasis _).orthonormal.1]
  simp

lemma inner_vacuum_prodState_cons (f : OneParticle h) (l : List (OneParticle h)) :
    ⟪incl h (occ h 0), incl h (prodState h (f :: l))⟫_ℂ = 0 := by
  rw [prodState, ← inner_annihilation, annihilation_occ_zero, map_zero, inner_zero_left]

/-- **The inner products of product states** depend only on the inner products of the one-particle
states. -/
theorem inner_prodState_map (u : OneParticle h → OneParticle h')
    (hu : ∀ f g, ⟪diagonalInclusion h' (u f), diagonalInclusion h' (u g)⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h g⟫_ℂ) (l l' : List (OneParticle h)) :
    ⟪incl h' (prodState h' (l.map u)), incl h' (prodState h' (l'.map u))⟫_ℂ =
      ⟪incl h (prodState h l), incl h (prodState h l')⟫_ℂ := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact inner_vacuum.trans inner_vacuum.symm
    | cons g l =>
      exact (inner_vacuum_prodState_cons _ _).trans (inner_vacuum_prodState_cons _ _).symm
  | cons f l ih =>
    simp only [List.map_cons, prodState]
    rw [inner_creation, inner_creation, annihilation_prodState, annihilation_prodState,
      contract_map (hu f), map_list_sum, map_list_sum]
    generalize contract f l' = c
    induction c with
    | nil => simp
    | cons p c ihc =>
      simp only [List.map_cons, List.sum_cons, inner_add_right, ihc, map_smul, inner_smul_right, ih]

/-- The basis state `|n⟩` is a multiple of a product state of modes. -/
lemma exists_occ_eq_smul_prodState (h : ι → ℝ) [IsBoundedBelow h] (n : ι →₀ ℕ) :
    ∃ (c : ℂ) (l : List (OneParticle h)), occ h n = c • prodState h l := by
  refine induction_add_single_one (P := fun n => ∃ (c : ℂ) (l : List (OneParticle h)),
    occ h n = c • prodState h l) n ⟨1, [], (one_smul _ _).symm⟩ fun n j ⟨c, l, hc⟩ => ?_
  have h1 := creation_mode_occ (h := h) j n
  have h2 : ((√((n j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨((√((n j : ℝ) + 1) : ℝ) : ℂ)⁻¹ * c, mode h j :: l, ?_⟩
  rw [mul_smul, prodState, ← map_smul, ← hc, h1, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- The finite combinations of the product states. -/
def prodComb (h : ι → ℝ) [IsBoundedBelow h] :
    (List (OneParticle h) →₀ ℂ) →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  Finsupp.linearCombination ℂ fun l => incl h (prodState h l)

lemma prodComb_single (l : List (OneParticle h)) (c : ℂ) :
    prodComb h (Finsupp.single l c) = c • incl h (prodState h l) :=
  Finsupp.linearCombination_single _ _ _

/-- The combinations of the product states are dense in Fock space. -/
theorem denseRange_prodComb (h : ι → ℝ) [IsBoundedBelow h] : DenseRange (prodComb h) := by
  have h1 : (Submodule.span ℂ (Set.range (diagonalBasis (ι →₀ ℕ)))).topologicalClosure ≤
      (LinearMap.range (prodComb h)).topologicalClosure := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
    refine ⟨Finsupp.single l c, ?_⟩
    rw [prodComb_single, ← map_smul, ← hc, diagonalInclusion_basisState]
  rw [(diagonalBasis (ι →₀ ℕ)).dense_span, top_le_iff] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h1

/-! ### The states on which the powers of the number of particles are finite -/

instance : IsBoundedBelow fun _ : ι => (1 : ℝ) := ⟨1, one_pos, fun _ => le_rfl⟩

/-- The states of the field on which all powers of the number `N` of particles are finite. This is
the space `V` for the one-particle observable `1`. -/
abbrev NumberSpace (ι : Type u) : Type u := FockSpace fun _ : ι => (1 : ℝ)

/-- The one-particle states on which `h = 1` is finite: all of `ℓ²(ι)`. -/
abbrev OneState (ι : Type u) : Type u := OneParticle fun _ : ι => (1 : ℝ)

/-- The inclusion of `NumberSpace ι` into Fock space. -/
abbrev inclN (ι : Type u) : NumberSpace ι →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) := incl fun _ : ι => (1 : ℝ)

/-- An element of `ℓ²(ι)` as a one-particle state for the observable `1`. -/
def toOne (f : ℓ²(ι, ℂ)) : OneState ι :=
  mk (fun _ => zero_le_one) f fun k => by
    have h1 : ∑' j, ‖f j‖ₑ ^ 2 ≠ ⊤ := memℓp_two_iff.1 (lp.memℓp f)
    rw [powerSum, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1

@[simp] lemma coeff_toOne (f : ℓ²(ι, ℂ)) (j : ι) : coeff (toOne f) j = f j := by
  rw [toOne, coeff_mk]

@[simp] lemma diagonalInclusion_toOne (f : ℓ²(ι, ℂ)) : diagonalInclusion _ (toOne f) = f :=
  lp.ext (funext fun j => coeff_toOne f j)

@[simp] lemma toOne_diagonalInclusion (f : OneState ι) : toOne (diagonalInclusion _ f) = f := by
  ext j
  rw [coeff_toOne]
  rfl

/-- The product states do not depend on the observable `h`. -/
lemma inclN_prodState (l : List (OneParticle h)) :
    inclN ι (prodState _ (l.map fun f => toOne (diagonalInclusion h f))) =
      incl h (prodState h l) := by
  classical
  have key : ∀ n, coeff (prodState (fun _ : ι => (1 : ℝ))
      (l.map fun f => toOne (diagonalInclusion h f))) n = coeff (prodState h l) n := by
    induction l with
    | nil =>
      intro n
      rw [List.map_nil, prodState, prodState, coeff_basisState, coeff_basisState]
    | cons f l ih =>
      intro n
      rw [List.map_cons, prodState, prodState, coeff_creation_eq, coeff_creation_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih, coeff_toOne]
      rfl
  exact lp.ext (funext key)

/-! ### Second quantization -/

/-- The map of the one-particle states for `h = 1` given by an isometry of `ℓ²(ι)`. -/
def liftOne (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : OneState ι) : OneState κ :=
  toOne (u (diagonalInclusion _ f))

lemma inner_liftOne (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f g : OneState ι) :
    ⟪diagonalInclusion _ (liftOne u f), diagonalInclusion _ (liftOne u g)⟫_ℂ =
      ⟪diagonalInclusion _ f, diagonalInclusion _ g⟫_ℂ := by
  rw [liftOne, liftOne, diagonalInclusion_toOne, diagonalInclusion_toOne, u.inner_map_map]

/-- The combinations of the product states, with `u` applied to every particle. -/
def prodCombMap (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    (List (OneState ι) →₀ ℂ) →ₗ[ℂ] ℓ²(κ →₀ ℕ, ℂ) :=
  Finsupp.linearCombination ℂ fun l => inclN κ (prodState _ (l.map (liftOne u)))

lemma norm_prodCombMap (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (x : List (OneState ι) →₀ ℂ) :
    ‖prodCombMap u x‖ = ‖prodComb _ x‖ := by
  have h1 : ⟪prodCombMap u x, prodCombMap u x⟫_ℂ = ⟪prodComb _ x, prodComb _ x⟫_ℂ := by
    simp only [prodCombMap, prodComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right,
      inner_prodState_map (liftOne u) (inner_liftOne u)]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- **The second quantization `Γ(u)`** of an isometry `u` of the one-particle states: `u` is applied
to every particle. -/
def gamma (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(κ →₀ ℕ, ℂ) :=
  (prodCombMap u).extendOfIsometry (denseRange_prodComb _) (norm_prodCombMap u)

lemma gamma_prodState_one (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (l : List (OneState ι)) :
    gamma u (inclN ι (prodState _ l)) = inclN κ (prodState _ (l.map (liftOne u))) := by
  have h1 : gamma u (prodComb _ (Finsupp.single l 1)) = prodCombMap u (Finsupp.single l 1) :=
    LinearMap.extendOfIsometry_eq _ _ _ _
  rw [prodComb_single, one_smul] at h1
  rw [h1, prodCombMap, Finsupp.linearCombination_single, one_smul]

/-- **`Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`.** Here `v` is the operator `u` as a map
between the one-particle states on which the powers of `h` and of `h'` are finite. -/
theorem gamma_prodState {u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)} {v : OneParticle h → OneParticle h'}
    (hv : ∀ f, diagonalInclusion h' (v f) = u (diagonalInclusion h f)) (l : List (OneParticle h)) :
    gamma u (incl h (prodState h l)) = incl h' (prodState h' (l.map v)) := by
  have h1 : liftOne u ∘ (fun f => toOne (diagonalInclusion h f)) =
      (fun f => toOne (diagonalInclusion h' f)) ∘ v := funext fun f => by
    rw [Function.comp_apply, Function.comp_apply, liftOne, diagonalInclusion_toOne, hv]
  rw [← inclN_prodState, gamma_prodState_one, ← inclN_prodState (h := h'), List.map_map,
    List.map_map, h1]

/-- `Γ(u) Ω = Ω`. -/
theorem gamma_vacuum (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    gamma u (diagonalBasis (ι →₀ ℕ) 0) = diagonalBasis (κ →₀ ℕ) 0 := by
  have h1 := gamma_prodState_one u []
  rwa [List.map_nil, prodState, prodState, diagonalInclusion_basisState,
    diagonalInclusion_basisState] at h1

/-- Two continuous linear maps are equal if they agree on the product states. -/
lemma eq_of_prodState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] E} (h : ι → ℝ) [IsBoundedBelow h]
    (hST : ∀ l, S (incl h (prodState h l)) = T (incl h (prodState h l))) : S = T := by
  refine ContinuousLinearMap.ext fun x => congrFun
    ((denseRange_prodComb h).equalizer S.continuous T.continuous
      (funext fun y => ?_)) x
  have h1 : S.toLinearMap ∘ₗ prodComb h = T.toLinearMap ∘ₗ prodComb h :=
    Finsupp.lhom_ext fun l c => by simp [prodComb_single, hST]
  exact LinearMap.congr_fun h1 y

/-- `Γ(1) = 1`. -/
@[simp] theorem gamma_id : gamma (LinearIsometry.id : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ)) =
    LinearIsometry.id := by
  refine LinearIsometry.toContinuousLinearMap_injective
    (eq_of_prodState (fun _ => (1 : ℝ)) fun l => ?_)
  have h1 : liftOne (LinearIsometry.id : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ)) = id :=
    funext fun f => toOne_diagonalInclusion f
  exact (gamma_prodState_one _ l).trans (by rw [h1, List.map_id]; rfl)

variable {μ : Type*}

/-- **`Γ(u v) = Γ(u) Γ(v)`.** -/
theorem gamma_comp (u : ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(μ, ℂ)) (v : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    gamma (u.comp v) = (gamma u).comp (gamma v) := by
  refine LinearIsometry.toContinuousLinearMap_injective
    (eq_of_prodState (fun _ => (1 : ℝ)) fun l => ?_)
  refine (gamma_prodState_one _ l).trans ?_
  change _ = gamma u (gamma v _)
  rw [gamma_prodState_one, gamma_prodState_one, List.map_map]
  congr 3
  exact funext fun f => by
    rw [Function.comp_apply, liftOne, liftOne, liftOne, diagonalInclusion_toOne]
    rfl

/-- **The unitary operator `Γ(u)`** for a unitary operator `u`. -/
def gammaEquiv (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ →₀ ℕ, ℂ) where
  toLinearEquiv := LinearEquiv.ofLinearMap (gamma u.toLinearIsometry).toLinearMap
    (gamma u.symm.toLinearIsometry).toLinearMap
    (by
      have h1 := gamma_comp u.toLinearIsometry u.symm.toLinearIsometry
      have h2 : u.toLinearIsometry.comp u.symm.toLinearIsometry = LinearIsometry.id :=
        LinearIsometry.ext fun x => u.apply_symm_apply x
      rw [h2, gamma_id] at h1
      exact LinearMap.ext fun x => (DFunLike.congr_fun h1 x).symm)
    (by
      have h1 := gamma_comp u.symm.toLinearIsometry u.toLinearIsometry
      have h2 : u.symm.toLinearIsometry.comp u.toLinearIsometry = LinearIsometry.id :=
        LinearIsometry.ext fun x => u.symm_apply_apply x
      rw [h2, gamma_id] at h1
      exact LinearMap.ext fun x => (DFunLike.congr_fun h1 x).symm)
  norm_map' := (gamma u.toLinearIsometry).norm_map

lemma gammaEquiv_apply (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    gammaEquiv u x = gamma u.toLinearIsometry x := rfl

lemma gammaEquiv_symm (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    (gammaEquiv u).symm = gammaEquiv u.symm := rfl

lemma gammaEquiv_trans (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (v : ℓ²(κ, ℂ) ≃ₗᵢ[ℂ] ℓ²(μ, ℂ)) :
    gammaEquiv (u.trans v) = (gammaEquiv u).trans (gammaEquiv v) :=
  LinearIsometryEquiv.ext fun x =>
    DFunLike.congr_fun (gamma_comp v.toLinearIsometry u.toLinearIsometry) x

/-! ### The dependence on the one-particle states -/

/-- A product state of `N` one-particle states has `N` particles. -/
lemma coeff_prodState_eq_zero (l : List (OneParticle h)) {n : ι →₀ ℕ} (hn : n.degree ≠ l.length) :
    coeff (prodState h l) n = 0 := by
  classical
  induction l generalizing n with
  | nil =>
    rw [prodState, coeff_basisState, ite_eq_right]
    rintro rfl
    exact hn (by simp)
  | cons f l ih =>
    rw [prodState, coeff_creation_eq]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ih, mul_zero, mul_zero]
    intro h1
    have h2 := congrArg degree (sub_single_add (mem_support_iff.1 hj))
    rw [map_add, degree_single, h1] at h2
    exact hn (by rw [← h2, List.length_cons])

/-- The amplitudes of the part of a state with `N` particles. -/
def sector (N : ℕ) (φ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) : ℂ := if n.degree = N then φ n else 0

lemma tsum_create_sector_le (N : ℕ) (f : ι → ℂ) (φ : (ι →₀ ℕ) → ℂ) :
    ∑' n, ‖create f (sector N φ) n‖ₑ ^ 2 ≤
      (∑' j, ‖f j‖ₑ ^ 2) * (((N : ℝ≥0∞) + 1) * ∑' n, ‖φ n‖ₑ ^ 2) := by
  have h1 := tsum_create_le (fun _ => 1) (fun _ => 1) (fun _ _ => by simp) f (sector N φ)
  simp only [one_mul] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [sector]
  split_ifs with hn
  · rw [hn]
  · simp

lemma enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `a†(f)` on the states with `N` particles, as a bounded operator that is linear and continuous
in `f` too. -/
def createL (N : ℕ) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ
    (fun (f : ℓ²(ι, ℂ)) (φ : ℓ²(ι →₀ ℕ, ℂ)) => (⟨create f (sector N φ), memℓp_two_iff.2
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (memℓp_two_iff.1 (lp.memℓp f)) (ENNReal.mul_ne_top
        (by finiteness) (memℓp_two_iff.1 (lp.memℓp φ)))) (tsum_create_sector_le N f φ))⟩ :
          ℓ²(ι →₀ ℕ, ℂ)))
    (fun f g φ => lp.ext (funext fun n => by
      change create _ _ n = create _ _ n + create _ _ n
      rw [create, create, create, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [lp.coeFn_add, Pi.add_apply]; ring))
    (fun c f φ => lp.ext (funext fun n => by
      change create _ _ n = c * create _ _ n
      rw [create, create, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring))
    (fun f φ χ => lp.ext (funext fun n => by
      change create _ _ n = create _ _ n + create _ _ n
      rw [create, create, create, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sector, lp.coeFn_add, Pi.add_apply]
      split_ifs <;> ring))
    (fun c f φ => lp.ext (funext fun n => by
      change create _ _ n = c * create _ _ n
      rw [create, create, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sector, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring)))
    √((N : ℝ) + 1) fun f φ => by
      have h1 := tsum_create_sector_le N f φ
      rw [← enorm_sq_eq_tsum, ← enorm_sq_eq_tsum] at h1
      refine le_of_sq_le_sq ?_ (by positivity)
      have h2 : ((N : ℝ≥0∞) + 1) = ENNReal.ofReal ((N : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, h2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)] at h1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (congrArg _ (by ring))))
      rw [← enorm_sq_eq_ofReal, enorm_sq_eq_tsum]
      rfl

lemma createL_apply (N : ℕ) (f : ℓ²(ι, ℂ)) (φ : ℓ²(ι →₀ ℕ, ℂ)) (n : ι →₀ ℕ) :
    createL N f φ n = create f (sector N φ) n := rfl

/-- A product state in terms of the bounded operators `createL`. -/
lemma incl_prodState_cons (f : OneParticle h) (l : List (OneParticle h)) :
    incl h (prodState h (f :: l)) =
      createL l.length (diagonalInclusion h f) (incl h (prodState h l)) := by
  refine lp.ext (funext fun n => ?_)
  rw [createL_apply, prodState]
  refine (coeff_creation f _ n).trans ?_
  congr 1
  refine funext fun m => ?_
  rw [sector]
  split_ifs with hm
  · rfl
  · exact coeff_prodState_eq_zero l hm

omit [IsBoundedBelow h] in
/-- Product states depend continuously on the one-particle states, in the norms. -/
lemma continuous_prodState {G : Type*} [TopologicalSpace G] {v : G → OneParticle h → OneParticle h'}
    (hv : ∀ f, Continuous fun g => diagonalInclusion h' (v g f)) (l : List (OneParticle h)) :
    Continuous fun g => incl h' (prodState h' (l.map (v g))) := by
  induction l with
  | nil =>
    simp only [List.map_nil]
    exact continuous_const
  | cons f l ih =>
    simp only [List.map_cons, incl_prodState_cons, List.length_map]
    have h1 : Continuous fun g => createL l.length (diagonalInclusion h' (v g f)) :=
      (createL l.length).continuous.comp (hv f)
    exact h1.clm_apply ih

/-- **`g ↦ Γ(u(g)) ψ` is continuous** for every state `ψ` of the field, if `g ↦ u(g) f` is
continuous for every one-particle state `f`. -/
theorem continuous_gamma {G : Type*} [TopologicalSpace G] {u : G → ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)}
    (hu : ∀ f, Continuous fun g => u g f) (ψ : ℓ²(ι →₀ ℕ, ℂ)) :
    Continuous fun g => gamma (u g) ψ := by
  -- the vectors for which this holds are a closed subspace
  let S : Submodule ℂ ℓ²(ι →₀ ℕ, ℂ) :=
    { carrier := {x | Continuous fun g => gamma (u g) x}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact hx.add hy
      zero_mem' := by simpa using continuous_const
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
        exact hx.const_smul c }
  have hS : IsClosed (S : Set ℓ²(ι →₀ ℕ, ℂ)) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine TendstoUniformly.continuous (F := fun n g => gamma (u g) (y n)) (p := atTop) ?_
      (Frequently.of_forall hy)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn g
    rwa [(gamma (u g)).dist_map, dist_comm]
  have h1 : LinearMap.range (prodComb fun _ : ι => (1 : ℝ)) ≤ S := by
    rintro _ ⟨x, rfl⟩
    rw [prodComb, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun l _ => S.smul_mem _ ?_
    change Continuous fun g => gamma (u g) (inclN ι (prodState _ l))
    simp only [gamma_prodState_one]
    refine continuous_prodState (fun f => ?_) l
    simp only [liftOne, diagonalInclusion_toOne]
    exact hu _
  exact (closure_minimal h1 hS) (denseRange_prodComb _ ψ)

/-! ### Removing a particle after `Γ(u)` -/

/-- **`aⱼ Γ(u) ψ = Γ(u) a(u† eⱼ) ψ`**, for the annihilation operator `aⱼ` of the mode `j`. -/
theorem lower_gamma [Countable ι] (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (j : κ) (ψ : NumberSpace ι) :
    lower j (gamma u (inclN ι ψ)) = gamma u (inclN ι (annihilation (toOne
      (ContinuousLinearMap.adjoint u.toContinuousLinearMap (diagonalBasis κ j))) ψ)) := by
  classical
  refine funext fun n => ?_
  set f := toOne (ContinuousLinearMap.adjoint u.toContinuousLinearMap (diagonalBasis κ j))
  -- product states
  have h1 : ∀ l, lower j (gamma u (inclN ι (prodState _ l))) n =
      gamma u (inclN ι (annihilation f (prodState _ l))) n := fun l => by
    have h2 : ∀ f', ⟪diagonalInclusion _ (mode (fun _ : κ => (1 : ℝ)) j),
        diagonalInclusion _ (liftOne u f')⟫_ℂ = ⟪diagonalInclusion _ f, diagonalInclusion _ f'⟫_ℂ :=
      fun f' => by
        rw [diagonalInclusion_basisState, liftOne, diagonalInclusion_toOne,
          diagonalInclusion_toOne, ContinuousLinearMap.adjoint_inner_left]
        rfl
    have h3 : gamma u (inclN ι (annihilation f (prodState _ l))) =
        inclN κ (annihilation (mode _ j) (prodState _ (l.map (liftOne u)))) := by
      rw [annihilation_prodState, annihilation_prodState, contract_map h2, map_list_sum,
        map_list_sum, map_list_sum]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, map_smul, gamma_prodState_one]
    rw [h3, gamma_prodState_one]
    exact (coeff_annihilation_mode j _ n).symm
  -- basis states
  have h2 : ∀ m, lower j (gamma u (inclN ι (occ _ m))) n =
      gamma u (inclN ι (annihilation f (occ _ m))) n := fun m => by
    obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState (fun _ : ι => (1 : ℝ)) m
    rw [hc]
    simp only [map_smul, lower, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    ring
  -- finite combinations
  let y : Finset (ι →₀ ℕ) → NumberSpace ι := fun s => ∑ m ∈ s, coeff ψ m • occ _ m
  have h3 : ∀ s, lower j (gamma u (inclN ι (y s))) n =
      gamma u (inclN ι (annihilation f (y s))) n := fun s => by
    simp only [y, map_sum, map_smul, lower, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h2 ⊢
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← h2]
    ring
  -- the limit
  have hev : ∀ (m : κ →₀ ℕ), Continuous fun x : ℓ²(κ →₀ ℕ, ℂ) => x m := fun m => by
    simp only [← inner_diagonalBasis]
    fun_prop
  have h4 := tendsto_sum_basisState (a := fockValue fun _ : ι => (1 : ℝ)) fockValue_nonneg ψ
  have h5 : Tendsto (fun s => annihilation f (y s)) atTop
      (@nhds _ (fockTopology fun _ : ι => (1 : ℝ)) (annihilation f ψ)) :=
    (@Continuous.tendsto _ _ (_) (_) _ (continuous_annihilation f) ψ).comp h4
  have h6 := tendsto_topology_iff.1 h4 1 (one_mem _)
  have h7 := tendsto_topology_iff.1 h5 1 (one_mem _)
  have h8 := (((hev (n + single j 1)).comp (gamma u).continuous).tendsto _).comp h6
  have h9 := (((hev n).comp (gamma u).continuous).tendsto _).comp h7
  exact tendsto_nhds_unique (h8.const_mul _) (h9.congr fun s => (h3 s).symm)

end QuantumEnsembles.FreeField
