/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser
public import TauCeti.Geometry.Symplectic.Manifold.Surface
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Parametric
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Symplectomorphisms isotopic to the identity

Let `σ` be a symplectic form on a compact boundaryless manifold `M` with `H¹_dR(M) = 0`, and let
`f` be a diffeomorphism with `f^* σ = σ` which is the end `φ_1` of a smooth isotopy `φ_t` starting
at the identity. The isotopy itself need not preserve `σ`. Moser's argument with a parameter
replaces it by an isotopy `χ_t` from the identity to `f` all of whose maps preserve `σ`, provided
every form `σ + s (φ_t^* σ - σ)`, `s ∈ [0, 1]`, is symplectic. On a surface that proviso holds
automatically: `φ_t^* σ` is a positive multiple of `σ`, since it never vanishes and starts at `σ`.

The construction, for every `t`:

* The homotopy operator of the cylinder over `ℝ × M` gives a one-form `β` on `ℝ × M` whose slices
  are primitives `dβ_t = φ_t^* σ - σ`, jointly smooth in `t`, with `β_0 = 0`
  (`TauCeti.exists_mextDerivₗ_mpullback_prodMk_eq_sub`).
* At `t = 1` the primitive `β_1` is closed, since `f^* σ = σ`, hence exact, `β_1 = dg`. With the
  smooth step `c` from `0` to `1`, the corrected primitives `λ_t = β_t - c(t) dg` vanish at
  `t = 0` and at `t = 1`.
* Moser's field `Y_{t,s} = (σ_{t,s}♭)⁻¹ (-c'(s) λ_t)` for the family
  `σ_{t,s} = σ + c(s) (φ_t^* σ - σ)` depends smoothly on both parameters, so its flow `Θ_t` from
  time `0` to time `1` is jointly smooth in `t` (`TauCeti.contMDiff_timeDependentFlowOf_param`).
  Moser's lemma gives `Θ_t^* φ_t^* σ = σ`, and `Θ_0 = Θ_1 = id` because `λ_0 = λ_1 = 0`.

So `χ_t = φ_t ∘ Θ_t` preserves `σ`, starts at the identity and ends at `f`.

## Main results

* `TauCeti.exists_mextDerivₗ_mpullback_prodMk_eq_sub`: the primitives of `φ_t^* σ - σ` along an
  isotopy, jointly smooth in `t` and vanishing at `t = 0`.
* `TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq_of_isotopy`: a symplectomorphism at the end
  of a smooth isotopy from the identity is at the end of a symplectic isotopy, if the segments
  between `σ` and the pullbacks `φ_t^* σ` are symplectic.
* `TauCeti.SmoothTwoForm.isSymplectic_add_smul_mpullback_isotopy_sub`: on a surface they are.
* `TauCeti.SmoothTwoForm.mpullback_isotopy_ne_neg`: on a surface, the end of an isotopy from the
  identity does not reverse an area form.
* `TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq_of_isotopy_of_finrank_eq_two`: so on a
  compact surface with `H¹_dR = 0` every area-form-preserving diffeomorphism isotopic to the
  identity is isotopic to it through area-form-preserving diffeomorphisms.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press,
  2017, Section 3.2 (Moser isotopy) and Section 10.2 (the flux homomorphism).
* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **Primitives along an isotopy.** For a closed smooth `(k + 1)`-form `σ` and a smooth isotopy
`φ_t` with `φ_0 = id`, there is a smooth `k`-form `β` on `ℝ × M` whose slices are primitives of
the differences `φ_t^* σ - σ` and which vanishes at `t = 0`. It is the homotopy operator of the
pullback of `σ` along `((t, x), u) ↦ φ_{u t} x`. -/
theorem exists_mextDerivₗ_mpullback_prodMk_eq_sub {k : ℕ} {φ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2)) (hφ0 : ∀ x, φ 0 x = x)
    (σ : SmoothForm I M ℝ (k + 1)) (hσ : mextDeriv σ.val = 0) :
    ∃ β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ k,
      (∀ t, mextDerivₗ I k
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β) =
        SmoothForm.mpullback (φ t) (hφ.comp (contMDiff_const.prodMk contMDiff_id)) σ - σ) ∧
      SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) β = 0 := by
  -- The homotopy `((t, x), u) ↦ φ_{u t} x` from `(t, x) ↦ x` to `(t, x) ↦ φ_t x`.
  let Φ : (ℝ × M) × Icc (0 : ℝ) 1 → M := fun q ↦ φ ((q.2 : ℝ) * q.1.1) q.1.2
  have hmul : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ) * q.1.1) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).mul (contMDiff_fst.comp contMDiff_fst)
  have hΦ : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓡∂ 1)) I ∞ Φ :=
    hφ.comp (hmul.prodMk (contMDiff_snd.comp contMDiff_fst))
  have hβs : IsSmoothForm (𝓘(ℝ, ℝ).prod I) ∞
      (homotopyOperator (mpullback _ I Φ σ.val)) :=
    (σ.isSmoothForm.mpullback (hΦ.of_le (by simp))).homotopyOperator
  let β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ k := ⟨_, hβs.mem_smoothBundleForms⟩
  have hΦ1 : (fun p : ℝ × M ↦ Φ (p, 1)) = fun p ↦ φ p.1 p.2 := by
    funext p
    simp [Φ]
  have hΦ0 : (fun p : ℝ × M ↦ Φ (p, 0)) = Prod.snd := by
    funext p
    simp [Φ, hφ0]
  -- `dβ = Ψ^* σ - pr₂^* σ` for `Ψ (t, x) = φ_t x`.
  have hdβ : mextDerivₗ (𝓘(ℝ, ℝ).prod I) k β =
      SmoothForm.mpullback (fun p : ℝ × M ↦ φ p.1 p.2) hφ σ -
        SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
    apply Subtype.ext
    rw [mextDerivₗ_apply]
    change mextDeriv (homotopyOperator (mpullback _ I Φ σ.val)) = _
    rw [mextDeriv_homotopyOperator_mpullback (hΦ.of_le (by simp))
      (σ.isSmoothForm.of_le (by simp)) hσ, hΦ1, hΦ0, Submodule.coe_sub, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback]
  refine ⟨β, fun t ↦ ?_, ?_⟩
  · rw [SmoothForm.mextDerivₗ_mpullback, hdβ, map_sub, SmoothForm.mpullback_prodMk_mpullback_snd,
      SmoothForm.mpullback_mpullback]
    rfl
  · -- `Φ` is stationary in `u` over `t = 0`.
    apply Subtype.ext
    funext x
    have h0 : homotopyOperator (mpullback _ I Φ σ.val) (0, x) = 0 :=
      homotopyOperator_mpullback_apply_eq_zero (I := 𝓘(ℝ, ℝ).prod I) (I' := I) (f := Φ)
        (x := ((0 : ℝ), x)) (y := φ 0 x) (fun u ↦ by simp [Φ]) σ.val
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    change homotopyOperator (mpullback _ I Φ σ.val) (0, x) _ = 0
    rw [h0]
    rfl

namespace SmoothTwoForm

variable [I.Boundaryless] [T2Space M]

/-- **Symplectomorphisms isotopic to the identity are symplectically isotopic to it.** Let `M` be
a compact boundaryless manifold with `H¹_dR(M) = 0`, `σ` a closed two-form on `M`, and `φ_t` a
smooth isotopy with jointly smooth inverses `ψ_t`, starting at the identity, whose end `φ_1`
preserves `σ`. If every form `σ + s (φ_t^* σ - σ)`, `s ∈ [0, 1]`, is symplectic, then there is a
smooth isotopy `χ_t` with jointly smooth inverses `χ'_t`, starting at the identity and ending at
`φ_1`, all of whose maps preserve `σ`. -/
theorem exists_isotopy_mpullback_eq_of_isotopy [CompactSpace M]
    [Subsingleton (deRhamCohomology I M 1)] (σ : SmoothTwoForm I M) {φ ψ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hφψ : ∀ t y, φ t (ψ t y) = y) (hψφ : ∀ t x, ψ t (φ t x) = x) (hφ0 : ∀ x, φ 0 x = x)
    (h1 : mpullback I I (φ 1) σ.val = σ.val)
    (hseg : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic
      (σ + s • (SmoothForm.mpullback (φ t) (hφ.comp (contMDiff_const.prodMk contMDiff_id)) σ -
        σ))) :
    ∃ χ χ' : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ χ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ χ' p.1 p.2) ∧
      (∀ t y, χ t (χ' t y) = y) ∧ (∀ t x, χ' t (χ t x) = x) ∧ (∀ x, χ 0 x = x) ∧
      (∀ x, χ 1 x = φ 1 x) ∧ ∀ t, mpullback I I (χ t) σ.val = σ.val := by
  have hφt (t : ℝ) : ContMDiff I I ∞ (φ t) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨σt, hσt⟩ :
      ∃ f : ℝ → SmoothTwoForm I M, ∀ t, f t = SmoothForm.mpullback (φ t) (hφt t) σ :=
    ⟨_, fun _ ↦ rfl⟩
  replace hseg (t : ℝ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsSymplectic (σ + s • (σt t - σ)) := by
    rw [hσt]
    exact hseg t s hs
  have hσclosed : mextDeriv σ.val = 0 := by
    have h := (hseg 0 0 ⟨le_rfl, zero_le_one⟩).isClosed
    rw [zero_smul, add_zero] at h
    exact (SmoothForm.isClosed_def σ).1 h
  -- Step 1: primitives `β_t` of `φ_t^* σ - σ`, with `β_0 = 0`.
  obtain ⟨β, hdβ, hβ0⟩ := exists_mextDerivₗ_mpullback_prodMk_eq_sub hφ hφ0 σ hσclosed
  simp only [← hσt] at hdβ
  -- Step 2: `β_1` is closed, so `β_1 = dg`.
  have hσ1 : σt 1 = σ := Subtype.ext (by rw [hσt, SmoothForm.coe_mpullback]; exact h1)
  have hclosed1 : SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) β ∈
      closedForms I M 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, hdβ, hσ1, sub_self]
  have hexact : SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) β ∈
      LinearMap.range (mextDerivₗ I (M := M) (F := ℝ) 0) := by
    have h := (deRhamCohomology.mk_eq_zero_iff I 1 ⟨_, hclosed1⟩).mp (Subsingleton.elim _ _)
    rwa [exactForms_succ] at h
  obtain ⟨g, hg⟩ := LinearMap.mem_range.1 hexact
  -- The corrected primitives `λ_t = β_t - c(t) dg`.
  set c : ℝ → ℝ := Real.smoothTransition with hcdef
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff
  have hc' : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hc0 : c 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hc1 : c 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  set β' := β - SmoothForm.lineMapFamily 0 (mextDerivₗ I 0 g) hc with hβ'
  have hL (t : ℝ) : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β' =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β -
        c t • mextDerivₗ I 0 g := by
    rw [hβ', map_sub, SmoothForm.mpullback_prodMk_lineMapFamily, zero_add, sub_zero]
  have hdL (t : ℝ) : (σt t - σ).val = mextDeriv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β').val := by
    rw [← mextDerivₗ_apply, hL, map_sub, map_smul, hdβ]
    have hdd : mextDerivₗ I 1 (mextDerivₗ I 0 g) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 0) g
    rw [hdd, smul_zero, sub_zero]
  have hL0 : SmoothForm.mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) β' =
      0 := by
    rw [hL, hβ0, hc0, zero_smul, sub_zero]
  have hL1 : SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) β' =
      0 := by
    rw [hL, hc1, one_smul, ← hg, sub_self]
  -- Step 3: the two-parameter families `σ_{t,s} = σ + c(s) (φ_t^* σ - σ)` and `c'(s) λ_t` on
  -- `(ℝ × ℝ) × M`, read off one-parameter families on `ℝ × (ℝ × M)`.
  let G : (ℝ × ℝ) × M → ℝ × (ℝ × M) := fun q ↦ (q.1.2, (q.1.1, q.2))
  have hG : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞ G :=
    (contMDiff_snd.comp contMDiff_fst).prodMk
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  let Sσ : SmoothForm ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ((ℝ × ℝ) × M) ℝ 2 :=
    SmoothForm.mpullback G hG (SmoothForm.lineMapFamily
      (SmoothForm.mpullback Prod.snd contMDiff_snd σ)
      (SmoothForm.mpullback (fun p : ℝ × M ↦ φ p.1 p.2) hφ σ) hc)
  let A : SmoothForm ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ((ℝ × ℝ) × M) ℝ 1 :=
    SmoothForm.mpullback G hG (SmoothForm.lineMapFamily 0 β' hc')
  have hS (t s : ℝ) :
      SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) Sσ =
        σ + c s • (σt t - σ) := by
    have h : SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) Sσ =
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
            (SmoothForm.lineMapFamily (SmoothForm.mpullback Prod.snd contMDiff_snd σ)
              (SmoothForm.mpullback (fun p : ℝ × M ↦ φ p.1 p.2) hφ σ) hc)) := by
      simp only [Sσ, SmoothForm.mpullback_mpullback]
      rfl
    rw [h, SmoothForm.mpullback_prodMk_lineMapFamily, map_add, map_smul, map_sub,
      SmoothForm.mpullback_prodMk_mpullback_snd, SmoothForm.mpullback_mpullback, hσt]
    rfl
  have hA (t s : ℝ) :
      SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) A =
        deriv c s • SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β' := by
    have h : SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) A =
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
            (SmoothForm.lineMapFamily 0 β' hc')) := by
      simp only [A, SmoothForm.mpullback_mpullback]
      rfl
    rw [h, SmoothForm.mpullback_prodMk_lineMapFamily, zero_add, sub_zero, map_smul]
  have hcIcc (s : ℝ) : c s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hSnd (p : ℝ × ℝ) : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk p) (contMDiff_const.prodMk contMDiff_id) Sσ) := by
    rw [hS p.1 p.2]
    exact (hseg p.1 _ (hcIcc p.2)).isNondegenerate
  -- Step 4: Moser's field `Y_{t,s} = (σ_{t,s}♭)⁻¹ (-c'(s) λ_t)`, jointly smooth.
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ → (x : M) → TangentSpace I x, ∀ t s, Y t s =
      (hSnd (t, s)).interiorEquiv.symm
        (SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) (-A)) :=
    ⟨fun t s ↦ (hSnd (t, s)).interiorEquiv.symm _, fun _ _ ↦ rfl⟩
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I.tangent ∞
      (fun z : ℝ × ℝ × M ↦ (⟨z.2.2, Y z.1 z.2.1 z.2.2⟩ : TangentBundle I M)) := by
    have hre : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ∞
        (fun z : ℝ × ℝ × M ↦ ((z.1, z.2.1), z.2.2)) :=
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    simp only [hYdef]
    exact (contMDiff_interiorEquiv_symm_mpullback_prodMk Sσ hSnd (-A)).comp hre
  have hYt (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Y t p.1 p.2⟩ : TangentBundle I M)) :=
    (hY.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  have hcT (t : ℝ) : IsCompleteVectorField (timeDependentSuspensionField (Y t)) :=
    isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hYt t)
  have hdom (t a b : ℝ) (x : M) : ((a, b), x) ∈ timeDependentFlowDomain (Y t) := by
    rw [timeDependentFlowDomain_eq_univ (hcT t)]
    exact mem_univ _
  -- Step 5: Moser's lemma for each `t`: `Θ_t^* φ_t^* σ = σ`.
  have hMoser (t : ℝ) : mpullback I I (timeDependentFlowOf (Y t) 0 1) (σt t).val = σ.val := by
    have h := mpullback_timeDependentFlowOf_eq (SmoothForm.lineMapFamily σ (σt t) hc)
      (SmoothForm.lineMapFamily 0
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β') hc')
      (fun s ↦ by
        rw [SmoothForm.mpullback_prodMk_lineMapFamily]
        exact hseg t _ (hcIcc s))
      (fun s ↦ by
        have h := congrArg Subtype.val
          (SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily σ (σt t) hc s)
        rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv] at h
        rw [h, SmoothForm.mpullback_prodMk_lineMapFamily]
        simp [hdL t])
      (X := Y t) (fun s ↦ by
        have h := (hSnd (t, s)).interior_interiorEquiv_symm
          (SmoothForm.mpullback (Prod.mk (t, s)) (contMDiff_const.prodMk contMDiff_id) (-A))
        rw [← hYdef, hS, map_neg, hA] at h
        rw [SmoothForm.mpullback_prodMk_lineMapFamily, SmoothForm.mpullback_prodMk_lineMapFamily,
          zero_add, sub_zero]
        simpa using h)
      (hcT t) 0 1
    simpa [hc0, hc1, SmoothForm.mpullback_prodMk_lineMapFamily] using h
  -- Step 6: the symplectic isotopy `χ_t = φ_t ∘ Θ_t`.
  have hflow := contMDiff_timeDependentFlowOf_param (n := ⊤) le_top hY
  have hΘ (a b : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ timeDependentFlowOf (Y p.1) a b p.2) :=
    hflow.comp (contMDiff_fst.prodMk ((contMDiff_const (c := (a, b))).prodMk contMDiff_snd))
  have hY0 (t : ℝ) (hLt : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      β' = 0) (x : M) : timeDependentFlowOf (Y t) 0 1 x = x := by
    refine timeDependentFlowOf_eq_self_of_forall_eq_zero (hYt t) (fun s ↦ ?_) 0 1
    rw [hYdef, IsNondegenerate.interiorEquiv_symm_apply_eq_zero_iff, map_neg, hA, hLt]
    simp
  refine ⟨fun t x ↦ φ t (timeDependentFlowOf (Y t) 0 1 x),
    fun t y ↦ timeDependentFlowOf (Y t) 1 0 (ψ t y), hφ.comp (contMDiff_fst.prodMk (hΘ 0 1)),
    (hΘ 1 0).comp (contMDiff_fst.prodMk hψ), fun t y ↦ ?_, fun t x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun t ↦ ?_⟩
  · beta_reduce
    rw [(timeDependentFlowOf_symm_of_mem (hYt t) (hdom t 1 0 _)).2, hφψ]
  · beta_reduce
    rw [hψφ, (timeDependentFlowOf_symm_of_mem (hYt t) (hdom t 0 1 x)).2]
  · beta_reduce
    rw [hY0 0 hL0, hφ0]
  · beta_reduce
    rw [hY0 1 hL1]
  · have hΘt : MDifferentiable I I (timeDependentFlowOf (Y t) 0 1) :=
      ((hΘ 0 1).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    change mpullback I I (φ t ∘ timeDependentFlowOf (Y t) 0 1) σ.val = σ.val
    rw [mpullback_comp hΘt ((hφt t).mdifferentiable (by simp))]
    simpa [hσt, SmoothForm.coe_mpullback] using hMoser t

/-! ### Surfaces -/

omit [T2Space M] in
/-- **On a surface, an isotopy keeps an area form on its positive side.** On a two-dimensional
manifold, let `φ_t` be a smooth isotopy from the identity with inverses `ψ_t`, and `σ` an area
form. Then every form `σ + s (φ_t^* σ - σ)`, `s ∈ [0, 1]`, is again an area form. At each point
`φ_t^* σ = c(t) σ` for a continuous function `c` that never vanishes, since `φ_t` is a
diffeomorphism, and that is `1` at `t = 0`; so `c > 0` and `σ + s (φ_t^* σ - σ) = (1 - s + s c) σ`
with `1 - s + s c > 0`. -/
theorem isSymplectic_add_smul_mpullback_isotopy_sub (hE : Module.finrank ℝ E = 2)
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {φ ψ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hφψ : ∀ t y, φ t (ψ t y) = y) (hψφ : ∀ t x, ψ t (φ t x) = x) (hφ0 : ∀ x, φ 0 x = x)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IsSymplectic
      (σ + s • (SmoothForm.mpullback (φ t) (hφ.comp (contMDiff_const.prodMk contMDiff_id)) σ -
        σ)) := by
  have hφt (u : ℝ) : ContMDiff I I ∞ (φ u) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hψt (u : ℝ) : ContMDiff I I ∞ (ψ u) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨σt, hσt⟩ :
      ∃ f : ℝ → SmoothTwoForm I M, ∀ u, f u = SmoothForm.mpullback (φ u) (hφt u) σ :=
    ⟨_, fun _ ↦ rfl⟩
  have hne := (isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hE).1 hσ
  rw [← hσt t, isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hE]
  intro x
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  -- A two-form at `x` is its value on `b` times the determinant of `b`.
  have hdet (w : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → E) : w v = w b * b.det v := by
    simpa using congrArg (fun f ↦ f v) (AlternatingMap.eq_smul_basis_det b w.toAlternatingMap)
  have hext (w : E [⋀^Fin 2]→L[ℝ] ℝ) (h : w b = 0) : w = 0 :=
    ContinuousAlternatingMap.ext fun v ↦ by rw [hdet w v, h, zero_mul]; rfl
  -- The forms at `x`, as alternating maps on the model space.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ, ∀ u, τ u = (σt u).val x :=
    ⟨fun u ↦ (σt u).val x, fun _ ↦ rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : E [⋀^Fin 2]→L[ℝ] ℝ, τ₀ = σ.val x := ⟨_, rfl⟩
  set a := τ₀ b with ha
  have ha0 : a ≠ 0 := fun h ↦ hne x (hτ₀ ▸ hext _ h)
  set c : ℝ → ℝ := fun u ↦ τ u b / a with hc
  have hτc (u : ℝ) : τ u = c u • τ₀ := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [smul_apply, smul_eq_mul, hdet (τ u) v, hdet τ₀ v, ← ha, hc]
    field_simp
  have hσtc (u : ℝ) : (σt u).val x = c u • σ.val x := by
    rw [← hτ u, hτc, hτ₀]
    rfl
  -- `c` is continuous: the slices of `Ψ^* σ` depend differentiably on `t`.
  have hcont : Continuous c := by
    let Ψσ := SmoothForm.mpullback (fun p : ℝ × M ↦ φ p.1 p.2) hφ σ
    have hsl (u : ℝ) : SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ψσ =
        σt u := by
      rw [hσt]
      simp only [Ψσ, SmoothForm.mpullback_mpullback]
      rfl
    have hf : Continuous τ := by
      refine continuous_iff_continuousAt.2 fun u ↦ ?_
      have h := (SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv Ψσ u x).continuousAt
      simp only [hsl, ← hτ] at h
      exact h
    exact ((ContinuousAlternatingMap.apply ℝ E ℝ (b : Fin 2 → E)).continuous.comp hf).div_const a
  -- `c` never vanishes: `ψ_t^* φ_t^* σ = σ`.
  have hc0 (u : ℝ) : c u ≠ 0 := by
    intro h
    have hzero : (σt u).val x = 0 := by rw [hσtc, h, zero_smul]
    have hback : mpullback I I (ψ u) (σt u).val = σ.val := by
      rw [hσt u, SmoothForm.coe_mpullback, ← mpullback_comp ((hψt u).mdifferentiable (by simp))
        ((hφt u).mdifferentiable (by simp))]
      have hid : φ u ∘ ψ u = id := funext (hφψ u)
      rw [hid, mpullback_id]
    refine hne (φ u x) (ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [← hback, mpullback_apply, hψφ, hzero]
    rfl
  have hc1 : c 0 = 1 := by
    have : σt 0 = σ := by
      apply Subtype.ext
      rw [hσt 0, SmoothForm.coe_mpullback]
      have hid : φ 0 = id := funext hφ0
      rw [hid, mpullback_id]
    simp only [hc]
    rw [hτ 0, this, ← hτ₀, ← ha, div_self ha0]
  -- So `c > 0`, by the intermediate value theorem.
  have hpos : 0 < c t := by
    by_contra hlt
    have hle := not_lt.1 hlt
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨hle, hc1 ▸ zero_le_one⟩))
    exact hc0 u hu
  have hval : (σ + s • (σt t - σ)).val x = (1 + s * (c t - 1)) • σ.val x := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, hσtc]
    module
  rw [hval]
  refine smul_ne_zero (ne_of_gt ?_) (hne x)
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · linarith
  · nlinarith [mul_nonneg hs.1 hpos.le]

omit [T2Space M] in
/-- **The end of an isotopy does not reverse an area form.** On a nonempty two-dimensional
manifold, the end `φ_1` of a smooth isotopy from the identity does not pull an area form `σ` back
to `-σ`: the midpoint `(σ + φ_1^* σ) / 2` of the segment, an area form by
`TauCeti.SmoothTwoForm.isSymplectic_add_smul_mpullback_isotopy_sub`, would vanish. -/
theorem mpullback_isotopy_ne_neg [Nonempty M] (hE : Module.finrank ℝ E = 2)
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {φ ψ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hφψ : ∀ t y, φ t (ψ t y) = y) (hψφ : ∀ t x, ψ t (φ t x) = x) (hφ0 : ∀ x, φ 0 x = x) :
    mpullback I I (φ 1) σ.val ≠ -σ.val := by
  intro h
  have hs := isSymplectic_add_smul_mpullback_isotopy_sub hE hσ hφ hψ hφψ hψφ hφ0 1
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h' : SmoothForm.mpullback (φ 1) (hφ.comp (contMDiff_const.prodMk contMDiff_id)) σ = -σ :=
    Subtype.ext (by rw [SmoothForm.coe_mpullback, h]; rfl)
  have h0 : σ + (1 / 2 : ℝ) • (-σ - σ) = 0 := by module
  rw [h', h0] at hs
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hE).1 hs x rfl

/-- **Area-form-preserving diffeomorphisms isotopic to the identity, on a surface.** On a compact
boundaryless surface with `H¹_dR = 0`, an area-form-preserving diffeomorphism at the end of a
smooth isotopy from the identity is at the end of a smooth isotopy from the identity through
area-form-preserving diffeomorphisms. -/
theorem exists_isotopy_mpullback_eq_of_isotopy_of_finrank_eq_two [CompactSpace M]
    [Subsingleton (deRhamCohomology I M 1)] (hE : Module.finrank ℝ E = 2) {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {φ ψ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hφψ : ∀ t y, φ t (ψ t y) = y) (hψφ : ∀ t x, ψ t (φ t x) = x) (hφ0 : ∀ x, φ 0 x = x)
    (h1 : mpullback I I (φ 1) σ.val = σ.val) :
    ∃ χ χ' : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ χ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ χ' p.1 p.2) ∧
      (∀ t y, χ t (χ' t y) = y) ∧ (∀ t x, χ' t (χ t x) = x) ∧ (∀ x, χ 0 x = x) ∧
      (∀ x, χ 1 x = φ 1 x) ∧ ∀ t, mpullback I I (χ t) σ.val = σ.val :=
  exists_isotopy_mpullback_eq_of_isotopy σ hφ hψ hφψ hψφ hφ0 h1 fun t _ hs ↦
    isSymplectic_add_smul_mpullback_isotopy_sub hE hσ hφ hψ hφψ hψφ hφ0 t hs

end SmoothTwoForm

end TauCeti
