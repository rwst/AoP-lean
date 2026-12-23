/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldActions
public import SchwartzEnsembles.FreeField.Intrinsic

/-!
# The free scalar field: sums over the particles after a unitary operator

Let a unitary operator `u` map `𝒮` onto `𝒮`, with `b u = u b'` on `𝒮`. Then
`dΓ(b) Γ(u) = Γ(u) dΓ(b')` on `V`. So the average of `dΓ(b)` in the ensemble `Γ(u) ρ Γ(u)†` is that
of `dΓ(b')` in `ρ`. This is used in `SchwartzEnsembles.FreeField.PhaseSpaceEntropy` for Theorem 9 (4)
of the note "The free massive scalar field as a quantum vector space" (`book-problems/QF1/QF1.tex`),
where `u` is a change of the length scale and of the origins of position and momentum.

## Main results

* `dGamma_smul_add_smul`: `dΓ(b)` is linear in `b`;
* `dGamma_gammaEquiv`: `dΓ(b) Γ(u) = Γ(u) dΓ(b')`;
* `IsStateSpace.expectation_conj`: averages after a unitary operator;
* `isControlledAction_const`: a single unitary operator that maps `V` to `V` is continuous.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

section General

universe u

variable {V : Type*} {H : Type u} {ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- **The averages after a unitary operator** `e` that maps `V` to `V`: if `B e = e B'` on `V`, then
the average of `B` in `e ρ e†` is that of `B'` in `ρ`. -/
theorem IsStateSpace.expectation_conj (h : IsStateSpace j X) {ρ : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) {e : H ≃ₗᵢ[ℂ] H} (he : IsEnsemble j X (e.conjStarAlgEquiv ρ))
    (hS : ∀ v, ∃ w, j w = e (j v)) {B B' : V →ₗ[ℂ] H} (hB : IsObservable j B)
    (hB' : IsObservable j B') (hBB' : ∀ v w, j w = e (j v) → B w = e (B' v)) :
    expectation j B (e.conjStarAlgEquiv ρ) = expectation j B' ρ := by
  obtain ⟨A, hA, hBA⟩ := hB.exists_norm_le h
  obtain ⟨A', hA', hBA'⟩ := hB'.exists_norm_le h
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hρ
  choose S hS using hS
  have h1 : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (S (v i))) x)
      (e.conjStarAlgEquiv ρ x) := fun x => by
    refine ((hdec (e.symm x)).mapL (e : H →L[ℂ] H)).congr_fun fun i => ?_
    rw [hS, ← conjStarAlgEquiv_proj_apply]
    exact (map_smul e _ _).symm
  refine (h.hasSum_expectation he hA hBA (fun i => (hp i).le) h1).unique
    ((h.hasSum_expectation hρ hA' hBA' (fun i => (hp i).le) hdec).congr_fun fun i => ?_)
  rw [hBB' _ _ (hS _), hS, e.inner_map_map]

omit [CompleteSpace H] in
/-- A single unitary operator that maps `V` to `V`, as a constant family. -/
theorem isControlledAction_const (h : IsStateSpace j X) {G : Type*} [TopologicalSpace G]
    {e : H ≃ₗᵢ[ℂ] H} (hS : ∀ v, ∃ w, j w = e (j v)) (hj : Function.Injective j) :
    IsControlledAction j X fun _ : G => e where
  continuous_apply _ := continuous_const
  exists_eq _ := hS
  exists_norm_le A hA _ := by
    choose S hS using hS
    let F : V →ₗ[ℂ] V :=
      { toFun := S
        map_add' := fun a b => hj (by simp only [hS, map_add])
        map_smul' := fun c a => hj (by simp only [hS, map_smul, RingHom.id_apply]) }
    obtain ⟨C, hC, hle⟩ := h.exists_norm_le_of_intertwine h (e : H →L[ℂ] H) (S := F) hS hA
    refine ⟨C, hC, 1, zero_le_one, .of_forall fun _ v w hw => ?_⟩
    rw [one_mul, show w = F v from hj (hw.trans (hS v).symm)]
    exact hle v

/-- The averages of the observables are linear. -/
theorem IsStateSpace.expectation_smul_add_smul (h : IsStateSpace j X) {ρ : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) {B B' C : V →ₗ[ℂ] H} (hB : IsObservable j B) (hB' : IsObservable j B')
    (hC : IsObservable j C) {s t : ℂ} (hCB : C = s • B + t • B') :
    expectation j C ρ = s * expectation j B ρ + t * expectation j B' ρ := by
  obtain ⟨A, hA, hBA⟩ := hB.exists_norm_le h
  obtain ⟨A', hA', hBA'⟩ := hB'.exists_norm_le h
  obtain ⟨A'', hA'', hCA⟩ := hC.exists_norm_le h
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition hρ
  refine (h.hasSum_expectation hρ hA'' hCA (fun i => (hp i).le) hdec).unique
    ((((h.hasSum_expectation hρ hA hBA (fun i => (hp i).le) hdec).mul_left s).add
      ((h.hasSum_expectation hρ hA' hBA' (fun i => (hp i).le) hdec).mul_left t)).congr_fun
        fun i => ?_)
  rw [hCB, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, inner_smul_right]
  ring

end General

namespace FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] [IsPowerSummable h]
  {b b' b'' : Module.End ℂ (OneParticle h)}

/-- **`dΓ(b)` is linear in `b`.** -/
theorem dGamma_smul_add_smul (hb : IsBoundedOneBody b) (hb' : IsBoundedOneBody b')
    (hb'' : IsBoundedOneBody b'') {s t : ℂ} (h1 : b'' = s • b + t • b') :
    dGamma b'' hb'' = s • dGamma b hb + t • dGamma b' hb' := by
  subst h1
  refine LinearMap.ext fun ψ => ?_
  ext n
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, coeff_add, coeff_smul,
    coeff_smul, coeff_dGamma, coeff_dGamma, coeff_dGamma, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_oneBodyTerm hb ψ n).mul_left s).tsum_add
      ((summable_oneBodyTerm hb' ψ n).mul_left t)]
  refine tsum_congr fun j => ?_
  rw [oneBodyTerm, oneBodyTerm, oneBodyTerm, create, create, create, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, coeff_add, coeff_smul,
    coeff_smul]
  ring

variable [Countable ι]

omit [IsBoundedBelow h] [IsPowerSummable h] [Countable ι] in
lemma derivList_map {A : OneParticle h → OneParticle h} (hA : ∀ f, b (A f) = A (b' f))
    (l : List (OneParticle h)) : derivList b (l.map A) = (derivList b' l).map (List.map A) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.map_cons, derivList, derivList, ih, hA, List.map_cons, List.map_cons, List.map_map,
      List.map_map]
    rfl

/-- **`dΓ(b) Γ(u) = Γ(u) dΓ(b')` on `V`**, if `u` maps `𝒮` onto `𝒮` and `b u = u b'` on `𝒮`. -/
theorem dGamma_gammaEquiv (hb : IsBoundedOneBody b) (hb' : IsBoundedOneBody b')
    {u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)} {A : OneParticle h ≃ₗ[ℂ] OneParticle h}
    (hA : ∀ f, diagonalInclusion h (A f) = u (diagonalInclusion h f))
    (hbA : ∀ f, b (A f) = A (b' f)) {ψ φ : FockSpace h}
    (hφ : incl h φ = gammaEquiv u (incl h ψ)) :
    incl h (dGamma b hb φ) = gammaEquiv u (incl h (dGamma b' hb' ψ)) := by
  have hu : MapsOneParticle h h u.toLinearIsometry := fun f => ⟨A f, hA f⟩
  have hu' : MapsOneParticle h h u.symm.toLinearIsometry := fun f =>
    ⟨A.symm f, (u.symm_apply_eq.2 (by rw [← hA, A.apply_symm_apply])).symm⟩
  obtain ⟨S, hS, hc, hc'⟩ := exists_fockEquiv hu hu'
  have hprod : ∀ l, S (prodState h l) = prodState h (l.map A) := fun l =>
    diagonalInclusion_injective ((hS _).trans (gamma_prodState (u := u.toLinearIsometry) hA l))
  have h1 : (S.symm.toLinearMap ∘ₗ dGamma b hb ∘ₗ S.toLinearMap : Module.End ℂ (FockSpace h)) =
      dGamma b' hb' := by
    let := fockTopology h
    refine end_eq_of_prodState (hc'.comp ((continuous_dGamma hb).comp hc)) (continuous_dGamma hb')
      fun l => ?_
    change S.symm (dGamma b hb (S (prodState h l))) = _
    rw [LinearEquiv.symm_apply_eq, hprod, dGamma_prodState, dGamma_prodState, map_list_sum,
      derivList_map hbA, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun l' _ => (hprod l').symm)
  have h2 : φ = S ψ := diagonalInclusion_injective (hφ.trans (hS ψ).symm)
  rw [h2, ← hS, ← h1]
  change _ = incl h (S (S.symm (dGamma b hb (S ψ))))
  rw [LinearEquiv.apply_symm_apply]

end FreeField

end QuantumEnsembles
