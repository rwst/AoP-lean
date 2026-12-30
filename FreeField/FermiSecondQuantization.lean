/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.FermiFock

/-!
# Fermi statistics: from one particle to the field

The second quantization `Γ(u)` of an isometry `u` of the one-particle states, on the Fock space
`ℓ²(Finset ι)` of `FreeField.FermiModes`. It is the counterpart of `FreeField.SecondQuantization`
and follows the same route. `Γ(u)` applies `u` to every particle:

`Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`.

The anticommutation relations give the inner products of the product states `a†(f₁) ⋯ a†(fₙ) Ω` in
terms of the numbers `⟨fᵢ, gₖ⟩`. So the map preserves the inner products, and it extends to Fock
space, because the combinations of the product states are dense.

So a unitary representation `g ↦ u(g)` of a group on the one-particle states gives the unitary
representation `g ↦ Γ(u(g))` on Fock space. It leaves the vacuum unchanged, it is continuous if `u`
is, and the creation and annihilation operators transform with `u`.

## Main definitions

* `prodState l`: the state `a†(f₁) ⋯ a†(fₙ) Ω`, for the list `l = [f₁, …, fₙ]`;
* `prodSpan ι`: the finite combinations of the product states. It is the counterpart of Wightman's
  domain of `FreeField.WightmanDomain`, with arbitrary one-particle states in `ℓ²(ι)`;
* `gamma u`: the second quantization `Γ(u) : ℓ²(Finset ι) → ℓ²(Finset κ)` of `u : ℓ²(ι) → ℓ²(κ)`;
* `gammaEquiv u`: the unitary operator `Γ(u)` for a unitary operator `u`.

## Main results

* `prodState_swap`, `prodState_cons_cons_self`: the product states are antisymmetric;
* `prodState_apply_eq_zero`: a product state of `n` one-particle states has `n` particles;
* `annihilation_prodState`: `a(f)` on a product state;
* `inner_prodState_map`: the inner products of product states;
* `dense_prodSpan`, `creation_mem_prodSpan`, `annihilation_mem_prodSpan`, `gamma_mem_prodSpan`:
  the combinations of the product states are dense, and the operators map them to such;
* `gamma_prodState`: `Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`;
* `gamma_vacuum`, `gamma_id`, `gamma_comp`: `Γ(u) Ω = Ω`, `Γ(1) = 1`, `Γ(u v) = Γ(u) Γ(v)`;
* `gamma_creation`, `gamma_annihilation`: `Γ(u) a†(f) = a†(u f) Γ(u)` and
  `Γ(u) a(f) = a(u f) Γ(u)`;
* `continuous_gamma`: `g ↦ Γ(u(g)) ψ` is continuous if `g ↦ u(g) f` is continuous for every `f`;
* `exists_unitary_of_orders`: the Fock space and its operators do not depend on the order of the
  modes, up to a unitary operator.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal lp ComplexConjugate
open ContinuousLinearMap (adjoint)

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField.Fermi

universe u v w

variable {ι : Type u} {κ : Type v} {μ : Type w} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]

/-! ### Product states -/

/-- The state `a†(f₁) ⋯ a†(fₙ) Ω`. -/
def prodState : List ℓ²(ι, ℂ) → ℓ²(Finset ι, ℂ)
  | [] => vacuum ι
  | f :: l => creation f (prodState l)

/-- **The product states are antisymmetric.** -/
theorem prodState_swap (f g : ℓ²(ι, ℂ)) (l : List ℓ²(ι, ℂ)) :
    prodState (f :: g :: l) = -prodState (g :: f :: l) := by
  have h1 := DFunLike.congr_fun (creation_mul_creation f g) (prodState l)
  simp only [add_apply, mul_apply_eq_comp, zero_apply] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- **The exclusion principle**: a product state with the same one-particle state twice is zero. -/
theorem prodState_cons_cons_self (f : ℓ²(ι, ℂ)) (l : List ℓ²(ι, ℂ)) :
    prodState (f :: f :: l) = 0 := by
  have h1 := DFunLike.congr_fun (creation_mul_self f) (prodState l)
  simp only [mul_apply_eq_comp, zero_apply] at h1
  exact h1

/-- A product state of `n` one-particle states has `n` particles. -/
theorem prodState_apply_eq_zero (l : List ℓ²(ι, ℂ)) {S : Finset ι} (hS : S.card ≠ l.length) :
    prodState l S = 0 := by
  induction l generalizing S with
  | nil => rw [prodState, vacuum, basis_apply, ite_eq_right fun h => hS (by simp [h])]
  | cons f l ih =>
    rw [prodState, creation_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ih, mul_zero, mul_zero]
    intro h1
    rw [Finset.card_erase_of_mem hj] at h1
    have h2 := Finset.card_pos.2 ⟨j, hj⟩
    exact hS (by rw [List.length_cons]; omega)

/-- The terms of `a(f) a†(g₁) ⋯ a†(gₙ) Ω`: the numbers `(-1)ⁱ⁻¹ ⟨f, gᵢ⟩`, and the lists without
`gᵢ`. -/
def contract (f : ℓ²(ι, ℂ)) : List ℓ²(ι, ℂ) → List (ℂ × List ℓ²(ι, ℂ))
  | [] => []
  | g :: l => (⟪f, g⟫_ℂ, l) :: (contract f l).map fun p => (-p.1, g :: p.2)

lemma sum_map_neg_cons (g : ℓ²(ι, ℂ)) (c : List (ℂ × List ℓ²(ι, ℂ))) :
    ((c.map fun p => (-p.1, g :: p.2)).map fun p => p.1 • prodState p.2).sum =
      -creation g ((c.map fun p => p.1 • prodState p.2).sum) := by
  induction c with
  | nil => simp
  | cons p c ih =>
    simp only [List.map_cons, List.sum_cons, ih, map_add, map_smul, prodState, neg_smul, neg_add]

/-- `a(f) a†(g₁) ⋯ a†(gₙ) Ω = ∑ᵢ (-1)ⁱ⁻¹ ⟨f, gᵢ⟩ a†(g₁) ⋯ a†(gₙ) Ω`, without `a†(gᵢ)` in the `i`-th
term. -/
theorem annihilation_prodState (f : ℓ²(ι, ℂ)) (l : List ℓ²(ι, ℂ)) :
    annihilation f (prodState l) = ((contract f l).map fun p => p.1 • prodState p.2).sum := by
  induction l with
  | nil => simp [prodState, contract, annihilation_vacuum]
  | cons g l ih =>
    have h1 := DFunLike.congr_fun (annihilation_mul_creation f g) (prodState l)
    simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self] at h1
    rw [prodState, eq_sub_of_add_eq h1, ih, contract, List.map_cons, List.sum_cons,
      sum_map_neg_cons, sub_eq_add_neg]

omit [LinearOrder ι] [LinearOrder κ] in
lemma contract_map {u : ℓ²(ι, ℂ) → ℓ²(κ, ℂ)} {g : ℓ²(κ, ℂ)} {f : ℓ²(ι, ℂ)}
    (hu : ∀ f', ⟪g, u f'⟫_ℂ = ⟪f, f'⟫_ℂ) (l : List ℓ²(ι, ℂ)) :
    contract g (l.map u) = (contract f l).map fun p => (p.1, p.2.map u) := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [contract, ih, hu, Function.comp_def]

omit [LinearOrder ι] in
lemma inner_vacuum : ⟪vacuum ι, vacuum ι⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_vacuum]
  simp

lemma inner_vacuum_prodState_cons (f : ℓ²(ι, ℂ)) (l : List ℓ²(ι, ℂ)) :
    ⟪vacuum ι, prodState (f :: l)⟫_ℂ = 0 := by
  rw [prodState, ← inner_annihilation, annihilation_vacuum, inner_zero_left]

/-- **The inner products of product states** depend only on the inner products of the one-particle
states. -/
theorem inner_prodState_map (u : ℓ²(ι, ℂ) → ℓ²(κ, ℂ))
    (hu : ∀ f g, ⟪u f, u g⟫_ℂ = ⟪f, g⟫_ℂ) (l l' : List ℓ²(ι, ℂ)) :
    ⟪prodState (l.map u), prodState (l'.map u)⟫_ℂ = ⟪prodState l, prodState l'⟫_ℂ := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact inner_vacuum.trans inner_vacuum.symm
    | cons g l =>
      exact (inner_vacuum_prodState_cons _ _).trans (inner_vacuum_prodState_cons _ _).symm
  | cons f l ih =>
    simp only [List.map_cons, prodState]
    rw [inner_creation, inner_creation, annihilation_prodState, annihilation_prodState,
      contract_map (hu f)]
    generalize contract f l' = c
    induction c with
    | nil => simp
    | cons p c ihc =>
      simp only [List.map_cons, List.sum_cons, inner_add_right, ihc, inner_smul_right, ih]

/-- The basis state `|S⟩` is a multiple of a product state of modes. -/
lemma exists_basis_eq_smul_prodState (S : Finset ι) :
    ∃ (c : ℂ) (l : List ℓ²(ι, ℂ)), diagonalBasis (Finset ι) S = c • prodState l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, [], (one_smul _ _).symm⟩
  | insert j S hj ih =>
    obtain ⟨c, l, hc⟩ := ih
    refine ⟨sign j S * c, diagonalBasis ι j :: l, ?_⟩
    have h1 := raise_basis j S
    rw [ite_eq_right hj] at h1
    rw [mul_smul, prodState, creation_mode, ← map_smul, ← hc, h1, smul_smul, sign_mul_self,
      one_smul]

/-- The finite combinations of the product states. -/
def prodComb : (List ℓ²(ι, ℂ) →₀ ℂ) →ₗ[ℂ] ℓ²(Finset ι, ℂ) :=
  Finsupp.linearCombination ℂ fun l => prodState l

lemma prodComb_single (l : List ℓ²(ι, ℂ)) (c : ℂ) :
    prodComb (Finsupp.single l c) = c • prodState l :=
  Finsupp.linearCombination_single _ _ _

/-- The combinations of the product states are dense in Fock space. -/
theorem denseRange_prodComb : DenseRange (prodComb (ι := ι)) := by
  have h1 : (Submodule.span ℂ (Set.range (diagonalBasis (Finset ι)))).topologicalClosure ≤
      (LinearMap.range (prodComb (ι := ι))).topologicalClosure := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨S, rfl⟩
    obtain ⟨c, l, hc⟩ := exists_basis_eq_smul_prodState S
    exact ⟨Finsupp.single l c, by rw [prodComb_single, ← hc]⟩
  rw [(diagonalBasis (Finset ι)).dense_span, top_le_iff] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h1

/-! ### The combinations of the product states -/

variable (ι) in
/-- The finite combinations of the product states `a†(f₁) ⋯ a†(fₙ) Ω`, with `fᵢ ∈ ℓ²(ι)`. The
operators are bounded, so this subspace is not needed to define them, unlike Wightman's domain for
Bose statistics. -/
def prodSpan : Submodule ℂ ℓ²(Finset ι, ℂ) := Submodule.span ℂ (Set.range prodState)

lemma prodState_mem_prodSpan (l : List ℓ²(ι, ℂ)) : prodState l ∈ prodSpan ι :=
  Submodule.subset_span ⟨l, rfl⟩

lemma range_prodComb : LinearMap.range (prodComb (ι := ι)) = prodSpan ι :=
  Finsupp.range_linearCombination _

/-- The combinations of the product states are dense in Fock space. -/
theorem dense_prodSpan : Dense (prodSpan ι : Set ℓ²(Finset ι, ℂ)) := by
  rw [← range_prodComb, LinearMap.coe_range]
  exact denseRange_prodComb

/-- `a†(f)` maps the combinations of the product states to such. -/
theorem creation_mem_prodSpan (f : ℓ²(ι, ℂ)) {ψ : ℓ²(Finset ι, ℂ)}
    (hψ : ψ ∈ prodSpan ι) : creation f ψ ∈ prodSpan ι := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact prodState_mem_prodSpan (f :: l)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- `a(f)` maps the combinations of the product states to such. -/
theorem annihilation_mem_prodSpan (f : ℓ²(ι, ℂ)) {ψ : ℓ²(Finset ι, ℂ)}
    (hψ : ψ ∈ prodSpan ι) : annihilation f ψ ∈ prodSpan ι := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [annihilation_prodState]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact Submodule.smul_mem _ _ (prodState_mem_prodSpan p.2)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-! ### Second quantization -/

/-- The combinations of the product states, with `u` applied to every particle. -/
def prodCombMap (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    (List ℓ²(ι, ℂ) →₀ ℂ) →ₗ[ℂ] ℓ²(Finset κ, ℂ) :=
  Finsupp.linearCombination ℂ fun l => prodState (l.map u)

lemma norm_prodCombMap (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (x : List ℓ²(ι, ℂ) →₀ ℂ) :
    ‖prodCombMap u x‖ = ‖prodComb x‖ := by
  have h1 : ⟪prodCombMap u x, prodCombMap u x⟫_ℂ = ⟪prodComb x, prodComb x⟫_ℂ := by
    simp only [prodCombMap, prodComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, inner_prodState_map u u.inner_map_map]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- **The second quantization `Γ(u)`** of an isometry `u` of the one-particle states: `u` is applied
to every particle. -/
def gamma (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) : ℓ²(Finset ι, ℂ) →ₗᵢ[ℂ] ℓ²(Finset κ, ℂ) :=
  (prodCombMap u).extendOfIsometry denseRange_prodComb (norm_prodCombMap u)

/-- **`Γ(u) a†(f₁) ⋯ a†(fₙ) Ω = a†(u f₁) ⋯ a†(u fₙ) Ω`.** -/
theorem gamma_prodState (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (l : List ℓ²(ι, ℂ)) :
    gamma u (prodState l) = prodState (l.map u) := by
  have h1 : gamma u (prodComb (Finsupp.single l 1)) = prodCombMap u (Finsupp.single l 1) :=
    LinearMap.extendOfIsometry_eq _ _ _ _
  rw [prodComb_single, one_smul] at h1
  rw [h1, prodCombMap, Finsupp.linearCombination_single, one_smul]

/-- **`Γ(u) Ω = Ω`.** -/
theorem gamma_vacuum (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) : gamma u (vacuum ι) = vacuum κ :=
  gamma_prodState u []

/-- Two continuous linear maps are equal if they agree on the product states. -/
lemma eq_of_prodState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : ℓ²(Finset ι, ℂ) →L[ℂ] E} (hST : ∀ l, S (prodState l) = T (prodState l)) : S = T := by
  refine ContinuousLinearMap.ext fun x => congrFun
    (denseRange_prodComb.equalizer S.continuous T.continuous (funext fun y => ?_)) x
  have h1 : S.toLinearMap ∘ₗ prodComb = T.toLinearMap ∘ₗ prodComb :=
    Finsupp.lhom_ext fun l c => by simp [prodComb_single, hST]
  exact LinearMap.congr_fun h1 y

/-- **`Γ(1) = 1`.** -/
@[simp] theorem gamma_id : gamma (LinearIsometry.id : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ)) =
    LinearIsometry.id := by
  refine LinearIsometry.toContinuousLinearMap_injective (eq_of_prodState fun l => ?_)
  refine (gamma_prodState _ l).trans ?_
  have h1 : (⇑(LinearIsometry.id : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(ι, ℂ))) = id := rfl
  rw [h1, List.map_id]
  rfl

/-- **`Γ(u v) = Γ(u) Γ(v)`.** -/
theorem gamma_comp (u : ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(μ, ℂ)) (v : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    gamma (u.comp v) = (gamma u).comp (gamma v) := by
  refine LinearIsometry.toContinuousLinearMap_injective (eq_of_prodState fun l => ?_)
  refine (gamma_prodState _ l).trans ?_
  change _ = gamma u (gamma v _)
  rw [gamma_prodState, gamma_prodState, List.map_map]
  rfl

/-- **`Γ(u) a†(f) = a†(u f) Γ(u)`.** -/
theorem gamma_creation (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ)) (ψ : ℓ²(Finset ι, ℂ)) :
    gamma u (creation f ψ) = creation (u f) (gamma u ψ) := by
  have h1 : (gamma u).toContinuousLinearMap ∘L creation f =
      creation (u f) ∘L (gamma u).toContinuousLinearMap := eq_of_prodState fun l => by
    change gamma u (prodState (f :: l)) = creation (u f) (gamma u (prodState l))
    rw [gamma_prodState, gamma_prodState]
    rfl
  exact DFunLike.congr_fun h1 ψ

/-- **`Γ(u) a(f) = a(u f) Γ(u)`**, for an isometry `u`. -/
theorem gamma_annihilation (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ))
    (ψ : ℓ²(Finset ι, ℂ)) : gamma u (annihilation f ψ) = annihilation (u f) (gamma u ψ) := by
  have h1 : (gamma u).toContinuousLinearMap ∘L annihilation f =
      annihilation (u f) ∘L (gamma u).toContinuousLinearMap := eq_of_prodState fun l => by
    change gamma u (annihilation f (prodState l)) = annihilation (u f) (gamma u (prodState l))
    rw [gamma_prodState, annihilation_prodState, annihilation_prodState,
      contract_map (u.inner_map_map f), map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, map_smul, gamma_prodState]
  exact DFunLike.congr_fun h1 ψ

/-- `Γ(u)` maps the combinations of the product states to such. -/
theorem gamma_mem_prodSpan (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) {ψ : ℓ²(Finset ι, ℂ)}
    (hψ : ψ ∈ prodSpan ι) : gamma u ψ ∈ prodSpan κ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [gamma_prodState]
    exact prodState_mem_prodSpan _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- **The unitary operator `Γ(u)`** for a unitary operator `u`. -/
def gammaEquiv (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) : ℓ²(Finset ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(Finset κ, ℂ) where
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

lemma gammaEquiv_apply (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (x : ℓ²(Finset ι, ℂ)) :
    gammaEquiv u x = gamma u.toLinearIsometry x := rfl

lemma gammaEquiv_symm (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    (gammaEquiv u).symm = gammaEquiv u.symm := rfl

/-- `Γ(u v) = Γ(u) Γ(v)` for unitary operators. -/
lemma gammaEquiv_trans (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (v : ℓ²(κ, ℂ) ≃ₗᵢ[ℂ] ℓ²(μ, ℂ)) :
    gammaEquiv (u.trans v) = (gammaEquiv u).trans (gammaEquiv v) :=
  LinearIsometryEquiv.ext fun x =>
    DFunLike.congr_fun (gamma_comp v.toLinearIsometry u.toLinearIsometry) x

@[simp] lemma gammaEquiv_refl :
    gammaEquiv (LinearIsometryEquiv.refl ℂ ℓ²(ι, ℂ)) = LinearIsometryEquiv.refl ℂ _ :=
  LinearIsometryEquiv.ext fun x => DFunLike.congr_fun (gamma_id (ι := ι)) x

/-- `Γ(u)` leaves the vacuum unchanged. -/
theorem gammaEquiv_vacuum (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) :
    gammaEquiv u (vacuum ι) = vacuum κ := gamma_vacuum _

/-- **`Γ(u) a†(f) Γ(u)⁻¹ = a†(u f)`.** -/
theorem gammaEquiv_creation (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ))
    (ψ : ℓ²(Finset κ, ℂ)) :
    gammaEquiv u (creation f ((gammaEquiv u).symm ψ)) = creation (u f) ψ := by
  rw [gammaEquiv_apply, gamma_creation, ← gammaEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **`Γ(u) a(f) Γ(u)⁻¹ = a(u f)`.** -/
theorem gammaEquiv_annihilation (u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ))
    (ψ : ℓ²(Finset κ, ℂ)) :
    gammaEquiv u (annihilation f ((gammaEquiv u).symm ψ)) = annihilation (u f) ψ := by
  rw [gammaEquiv_apply, gamma_annihilation, ← gammaEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-! ### The order of the modes -/

omit [LinearOrder ι] in
/-- **The order of the modes is a convention.** The signs of the operators `aⱼ`, `a†ⱼ` depend on the
linear order of the modes. For two orders there is a unitary operator on Fock space that leaves the
vacuum unchanged and maps the operators `a†(f)`, `a(f)` of the first order to those of the second.
It is `Γ(1)`, taken from the Fock space of the first order to that of the second. -/
theorem exists_unitary_of_orders (o o' : LinearOrder ι) :
    ∃ U : ℓ²(Finset ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(Finset ι, ℂ), U (vacuum ι) = vacuum ι ∧
      (∀ f ψ, U (@creation ι o f ψ) = @creation ι o' f (U ψ)) ∧
      ∀ f ψ, U (@annihilation ι o f ψ) = @annihilation ι o' f (U ψ) :=
  ⟨@gammaEquiv ι ι o o' (LinearIsometryEquiv.refl ℂ _), @gamma_vacuum ι ι o o' _,
    fun f ψ => @gamma_creation ι ι o o' _ f ψ, fun f ψ => @gamma_annihilation ι ι o o' _ f ψ⟩

/-! ### The dependence on the one-particle states -/

omit [LinearOrder ι] in
/-- Product states depend continuously on the one-particle states. -/
lemma continuous_prodState {G : Type*} [TopologicalSpace G] {v : G → ℓ²(ι, ℂ) → ℓ²(κ, ℂ)}
    (hv : ∀ f, Continuous fun g => v g f) (l : List ℓ²(ι, ℂ)) :
    Continuous fun g => prodState (l.map (v g)) := by
  induction l with
  | nil =>
    simp only [List.map_nil]
    exact continuous_const
  | cons f l ih =>
    simp only [List.map_cons, prodState]
    exact (continuous_creation.comp (hv f)).clm_apply ih

/-- **`g ↦ Γ(u(g)) ψ` is continuous** for every state `ψ` of the field, if `g ↦ u(g) f` is
continuous for every one-particle state `f`. -/
theorem continuous_gamma {G : Type*} [TopologicalSpace G] {u : G → ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)}
    (hu : ∀ f, Continuous fun g => u g f) (ψ : ℓ²(Finset ι, ℂ)) :
    Continuous fun g => gamma (u g) ψ := by
  -- the vectors for which this holds are a closed subspace
  let S : Submodule ℂ ℓ²(Finset ι, ℂ) :=
    { carrier := {x | Continuous fun g => gamma (u g) x}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact hx.add hy
      zero_mem' := by simpa using continuous_const
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
        exact hx.const_smul c }
  have hS : IsClosed (S : Set ℓ²(Finset ι, ℂ)) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine TendstoUniformly.continuous (F := fun n g => gamma (u g) (y n)) (p := atTop) ?_
      (Frequently.of_forall hy)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn g
    rwa [(gamma (u g)).dist_map, dist_comm]
  have h1 : prodSpan ι ≤ S := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    change Continuous fun g => gamma (u g) (prodState l)
    simp only [gamma_prodState]
    exact continuous_prodState hu l)
  exact (closure_minimal h1 hS) (dense_prodSpan ψ)

end QuantumEnsembles.FreeField.Fermi
