/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.FieldTranslationBounds
public import SchwartzEnsembles.FreeField.Intrinsic
public import SchwartzEnsembles.FreeField.SmearedFields

/-!
# The free scalar field: Wightman's domain

This file is on Proposition 13 of the note "The free massive scalar field: time evolution
and changes of frame" (`book-problems/QF1/QF1-op1.tex`). Wightman's domain is the set of
the finite sums of the states `a†(f₁) ⋯ a†(fₙ) Ω` with `n ≥ 0` and `fᵢ ∈ 𝒮`. It is a subspace of `V`
and of the white noise space `V_G`. The observable `h` is general here. The fields that are averaged over space and time are in
`SpacetimeField`, and the space `V_H` of the energy is in `EnergySpace`.

## Main definitions

* `wightmanDomain h`: Wightman's domain, as a subspace of `V`;
* `finiteStates h`: the finite combinations of the states `|n⟩`;
* `fieldState F l`: the state `F(s₁) ⋯ F(sₖ) Ω`, for a family `F` of operators.

## Main results

* `span_fieldState`: **Proposition 13 (1)**: the states `F(s₁) ⋯ F(sₖ) Ω` span Wightman's domain, if
  `F(s) = c (a†(w(s)) + a(w'(s)))` with `c ≠ 0` and `w(s)` takes every value in `𝒮`;
* `field_mem_wightmanDomain`, `fockOp_mem_wightmanDomain`, `dGamma_mem_wightmanDomain`,
  `prodOp_mem_wightmanDomain`, `exists_gamma_mem_wightmanDomain`: **Proposition 13 (2)**: the
  fields, `D`, `dΓ(b)`, `G` and `Γ(u)` map it to itself;
* `not_exists_weyl_vacuum_mem`: the field translations do not;
* `finiteStates_lt`, `wightmanDomain_lt`, `range_toFock_lt`: **Proposition 13 (3)**: the inclusions
  `𝓕_fin ⊂ 𝓕_W ⊂ V_G ⊂ V`, and they are strict;
* `dense_wightmanDomain`, `dense_wightmanDomainG`: `𝓕_W` is dense in `V` and in `V_G`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {ħ : ℝ}

variable (h) in
/-- **Wightman's domain**: the finite sums of the states `a†(f₁) ⋯ a†(fₙ) Ω`, `fᵢ ∈ 𝒮`. -/
def wightmanDomain : Submodule ℂ (FockSpace h) := Submodule.span ℂ (Set.range (prodState h))

variable (h) in
/-- The finite linear combinations of the states `|n⟩`. -/
def finiteStates : Submodule ℂ (FockSpace h) := Submodule.span ℂ (Set.range (occ h))

lemma prodState_mem_wightmanDomain (l : List (OneParticle h)) :
    prodState h l ∈ wightmanDomain h := Submodule.subset_span ⟨l, rfl⟩

lemma vacuum_mem_wightmanDomain : occ h 0 ∈ wightmanDomain h := prodState_mem_wightmanDomain []

/-- A linear map that maps the product states to a subspace maps Wightman's domain to it. -/
lemma map_mem_of_prodState {W : Type*} [AddCommGroup W] [Module ℂ W] {T : FockSpace h →ₗ[ℂ] W}
    {S : Submodule ℂ W} (hT : ∀ l, T (prodState h l) ∈ S) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : T ψ ∈ S := by
  have h1 : wightmanDomain h ≤ S.comap T := Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hT l)
  exact h1 hψ

/-! ### Proposition 13 (2) -/

theorem creation_mem_wightmanDomain (f : OneParticle h) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : creation f ψ ∈ wightmanDomain h :=
  map_mem_of_prodState (fun l => prodState_mem_wightmanDomain (f :: l)) hψ

/-- An operator `T` with `T Ω = 0` and `[T, a†(f)] = a†(b f)` maps Wightman's domain to itself. -/
lemma mem_wightmanDomain_of_commutator {T : Module.End ℂ (FockSpace h)}
    {b : OneParticle h → OneParticle h} (h0 : T (occ h 0) = 0)
    (hT : ∀ f, T * creation f - creation f * T = creation (b f)) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : T ψ ∈ wightmanDomain h := by
  refine map_mem_of_prodState (fun l => ?_) hψ
  induction l with
  | nil =>
    rw [prodState, h0]
    exact Submodule.zero_mem _
  | cons f l ih =>
    have h1 := LinearMap.congr_fun (hT f) (prodState h l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    rw [prodState, eq_add_of_sub_eq h1]
    exact add_mem (prodState_mem_wightmanDomain (b f :: l)) (creation_mem_wightmanDomain f ih)

variable (h) in
/-- The combinations of the product states with at most `n` particles. -/
def prodLE (n : ℕ) : Submodule ℂ (FockSpace h) :=
  Submodule.span ℂ (prodState h '' {l | l.length ≤ n})

lemma prodState_mem_prodLE {l : List (OneParticle h)} {n : ℕ} (hl : l.length ≤ n) :
    prodState h l ∈ prodLE h n := Submodule.subset_span ⟨l, hl, rfl⟩

lemma prodLE_le (n : ℕ) : prodLE h n ≤ wightmanDomain h :=
  Submodule.span_mono (Set.image_subset_range _ _)

lemma creation_mem_prodLE (f : OneParticle h) {n : ℕ} {ψ : FockSpace h} (hψ : ψ ∈ prodLE h n) :
    creation f ψ ∈ prodLE h (n + 1) := by
  have h1 : prodLE h n ≤ (prodLE h (n + 1)).comap (creation f) := Submodule.span_le.2 (by
    rintro _ ⟨l, hl, rfl⟩
    exact prodState_mem_prodLE (l := f :: l) (Nat.succ_le_succ hl))
  exact h1 hψ

/-- `a(g)` maps a product state to a combination of product states without more particles. -/
lemma annihilation_mem_prodLE (g : OneParticle h) (l : List (OneParticle h)) :
    annihilation g (prodState h l) ∈ prodLE h l.length := by
  induction l with
  | nil =>
    rw [prodState, annihilation_occ_zero]
    exact Submodule.zero_mem _
  | cons f l ih =>
    have h1 := LinearMap.congr_fun (annihilation_mul_creation g f) (prodState h l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    rw [prodState, eq_add_of_sub_eq h1]
    exact add_mem (Submodule.smul_mem _ _ (prodState_mem_prodLE (Nat.le_succ _)))
      (creation_mem_prodLE f ih)

theorem annihilation_mem_wightmanDomain (f : OneParticle h) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : annihilation f ψ ∈ wightmanDomain h :=
  map_mem_of_prodState (fun l => prodLE_le _ (annihilation_mem_prodLE f l)) hψ

/-- **Proposition 13 (2): `Φ(f)` maps Wightman's domain to itself.** -/
theorem field_mem_wightmanDomain (f : OneParticle h) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : field ħ f ψ ∈ wightmanDomain h :=
  Submodule.smul_mem _ _ (add_mem (annihilation_mem_wightmanDomain f hψ)
    (creation_mem_wightmanDomain f hψ))

/-- **Proposition 13 (2): `Π(f)` maps Wightman's domain to itself.** -/
theorem momentum_mem_wightmanDomain (f : OneParticle h) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : momentum ħ f ψ ∈ wightmanDomain h := by
  rw [momentum_eq_field]
  exact field_mem_wightmanDomain _ hψ

/-- **Proposition 13 (2): `D` maps Wightman's domain to itself.** -/
theorem fockOp_mem_wightmanDomain {ψ : FockSpace h} (hψ : ψ ∈ wightmanDomain h) :
    fockOp h ψ ∈ wightmanDomain h := by
  classical
  refine mem_wightmanDomain_of_commutator ?_ fockOp_mul_creation hψ
  ext n
  rw [coeff_diagonalOp, coeff_basisState, coeff_zero]
  split_ifs with hn
  · rw [hn, fockValue, map_zero]
    simp
  · rw [mul_zero]

/-- **Proposition 13 (2): `dΓ(b)` maps Wightman's domain to itself**, for example the energy. -/
theorem dGamma_mem_wightmanDomain [Countable ι] [IsPowerSummable h]
    {b : Module.End ℂ (OneParticle h)} (hb : IsBoundedOneBody b) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : dGamma b hb ψ ∈ wightmanDomain h :=
  mem_wightmanDomain_of_commutator (dGamma_vacuum hb) (dGamma_mul_creation hb) hψ

/-- **Proposition 13 (2): `Γ(u)` maps Wightman's domain to itself**, if `u` maps `𝒮` to itself. For
example the time evolution and the changes of the inertial frame are of this kind. -/
theorem exists_gamma_mem_wightmanDomain {κ : Type*} {h' : κ → ℝ} [IsBoundedBelow h']
    {u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)} (hu : MapsOneParticle h h' u) {ψ : FockSpace h}
    (hψ : ψ ∈ wightmanDomain h) : ∃ φ ∈ wightmanDomain h', incl h' φ = gamma u (incl h ψ) := by
  choose v hv using hu
  have h1 := map_mem_of_prodState (T := (gamma u).toLinearMap ∘ₗ incl h)
    (S := (wightmanDomain h').map (incl h')) (fun l =>
      ⟨_, prodState_mem_wightmanDomain (l.map v), (gamma_prodState hv l).symm⟩) hψ
  exact h1

/-- The states in Wightman's domain have a bounded number of particles. -/
lemma exists_mem_degreeLE {ψ : FockSpace h} (hψ : ψ ∈ wightmanDomain h) :
    ∃ M, ψ ∈ degreeLE h M := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨l, rfl⟩ := hψ
    refine ⟨l.length, fun n hn => ?_⟩
    by_contra hlt
    exact hn (coeff_prodState_eq_zero l fun h1 => hlt h1.le)
  | zero => exact ⟨0, fun n hn => absurd (coeff_zero n) hn⟩
  | add ψ φ _ _ h1 h2 =>
    obtain ⟨M, hM⟩ := h1
    obtain ⟨N, hN⟩ := h2
    exact ⟨max M N, degreeLE_add (degreeLE_mono (le_max_left _ _) hM)
      (degreeLE_mono (le_max_right _ _) hN)⟩
  | smul c ψ _ h1 =>
    obtain ⟨M, hM⟩ := h1
    exact ⟨M, degreeLE_smul c hM⟩

/-- **Proposition 13 (2): the field translation by `f ≠ 0` does not map Wightman's domain to
itself.** It maps the vacuum to a coherent state, in which the number of particles is not
bounded. -/
theorem not_exists_weyl_vacuum_mem {f : ℓ²(ι, ℂ)} (hf : f ≠ 0) :
    ¬ ∃ φ ∈ wightmanDomain h, incl h φ = weylIso f (incl h (occ h 0)) := by
  rintro ⟨φ, hφ, hφf⟩
  obtain ⟨M, hM⟩ := exists_mem_degreeLE hφ
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! h1
    exact hf (lp.ext (funext h1))
  have h1 : coeff φ (single j (M + 1)) = coherentAmp f (single j (M + 1)) := by
    have h2 := weylIso_vacuum f
    rw [show inclN ι (occ _ 0) = incl h (occ h 0) by
      rw [diagonalInclusion_basisState, diagonalInclusion_basisState], ← hφf] at h2
    rw [← coeff_coherentN f]
    exact congrArg (fun z : ℓ²(ι →₀ ℕ, ℂ) => z (single j (M + 1))) h2
  have h2 := hM (single j (M + 1)) (by
    rw [h1, coherentAmp_eq, prod_single_index (by simp)]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (div_ne_zero
      (pow_ne_zero _ hj) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')))
  rw [degree_single] at h2
  omega

/-! ### Proposition 13 (1) -/

/-- The state `F(s₁) ⋯ F(sₖ) Ω`. -/
def fieldState {σ : Type*} (F : σ → Module.End ℂ (FockSpace h)) : List σ → FockSpace h
  | [] => occ h 0
  | s :: l => F s (fieldState F l)

/-- **Proposition 13 (1): the fields generate Wightman's domain from the vacuum.** Let
`F(s) = c (a†(w(s)) + a(w'(s)))` with `c ≠ 0`, where `w(s)` takes every value in `𝒮`. Then the
finite sums of the states `F(s₁) ⋯ F(sₖ) Ω` are those of the states `a†(f₁) ⋯ a†(fₙ) Ω`. -/
theorem span_fieldState {σ : Type*} {F : σ → Module.End ℂ (FockSpace h)} {c : ℂ} (hc : c ≠ 0)
    {w w' : σ → OneParticle h} (hF : ∀ s, F s = c • (creation (w s) + annihilation (w' s)))
    (hw : Function.Surjective w) :
    Submodule.span ℂ (Set.range (fieldState F)) = wightmanDomain h := by
  set S := Submodule.span ℂ (Set.range (fieldState F))
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact vacuum_mem_wightmanDomain
    | cons s l ih =>
      rw [fieldState, hF]
      exact Submodule.smul_mem _ _ (add_mem (creation_mem_wightmanDomain _ ih)
        (annihilation_mem_wightmanDomain _ ih))
  · -- induction on the number of particles
    have hS : ∀ s {ψ}, ψ ∈ S → F s ψ ∈ S := fun s ψ hψ => by
      have h1 : S ≤ S.comap (F s) := Submodule.span_le.2 (by
        rintro _ ⟨l, rfl⟩
        exact Submodule.subset_span ⟨s :: l, rfl⟩)
      exact h1 hψ
    have key : ∀ n, prodLE h n ≤ S := fun n => by
      induction n with
      | zero =>
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, hl, rfl⟩
        obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
        exact Submodule.subset_span ⟨[], rfl⟩
      | succ n ih =>
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, hl, rfl⟩
        rcases l with _ | ⟨f, l⟩
        · exact Submodule.subset_span ⟨[], rfl⟩
        · obtain ⟨s, rfl⟩ := hw f
          have hl' : l.length ≤ n := Nat.le_of_succ_le_succ hl
          have h1 : prodState h (w s :: l) =
              c⁻¹ • F s (prodState h l) - annihilation (w' s) (prodState h l) := by
            rw [hF, LinearMap.smul_apply, inv_smul_smul₀ hc, LinearMap.add_apply,
              add_sub_cancel_right]
            rfl
          rw [SetLike.mem_coe, h1]
          refine sub_mem (Submodule.smul_mem _ _ (hS s (ih (prodState_mem_prodLE hl')))) (ih ?_)
          exact Submodule.span_mono (Set.image_mono fun l' hl'' => le_trans hl'' hl')
            (annihilation_mem_prodLE (w' s) l)
    rintro _ ⟨l, rfl⟩
    exact key l.length (prodState_mem_prodLE le_rfl)

/-! ### Proposition 13 (3) -/

/-- `𝓕_fin ⊆ 𝓕_W`, since the modes are in `𝒮`. -/
theorem finiteStates_le : finiteStates h ≤ wightmanDomain h := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
  rw [SetLike.mem_coe, hc]
  exact Submodule.smul_mem _ _ (prodState_mem_wightmanDomain l)

omit [IsBoundedBelow h] in
/-- A state in `𝓕_fin` has finitely many amplitudes that are not zero. -/
lemma finite_support_of_mem_finiteStates {ψ : FockSpace h} (hψ : ψ ∈ finiteStates h) :
    {n | coeff ψ n ≠ 0}.Finite := by
  classical
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨m, rfl⟩ := hψ
    refine (Set.finite_singleton m).subset fun n hn => ?_
    by_contra h1
    exact hn (by rw [coeff_basisState, ite_eq_right (show n ≠ m from h1)])
  | zero => simp [coeff_zero]
  | add ψ φ _ _ h1 h2 =>
    refine (h1.union h2).subset fun n hn => ?_
    by_contra h3
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h3
    exact hn (by rw [coeff_add, h3.1, h3.2, add_zero])
  | smul c ψ _ h1 =>
    exact h1.subset fun n hn h2 => hn (by rw [coeff_smul, h2, mul_zero])

/-- If there are infinitely many modes and the sums `∑ⱼ e^{-hⱼ}` converge, then there is a
one-particle state in `𝒮` that contains all the modes. -/
lemma exists_oneParticle_ne_zero (hs : Summable fun j => Real.exp (-h j)) :
    ∃ f : OneParticle h, ∀ j, coeff f j ≠ 0 := by
  have h0 : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  refine ⟨mk h0 (fun j => (Real.exp (-h j) : ℂ)) fun k => ?_, fun j => ?_⟩
  · refine ne_top_of_le_ne_top (hs.mul_left ((2 * k).factorial * Real.exp 1)).tsum_ofReal_ne_top
      (tsum_le_tsum fun j => ?_)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by have := h0 j; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.pow_div_factorial_le_exp (1 + h j) (by linarith [h0 j]) (2 * k)
    rw [div_le_iff₀ (by positivity)] at h1
    calc (1 + h j) ^ (2 * k) * Real.exp (-h j) ^ 2
        ≤ (Real.exp (1 + h j) * (2 * k).factorial) * Real.exp (-h j) ^ 2 := by gcongr
      _ = (2 * k).factorial * (Real.exp (1 + h j) * Real.exp (-h j)) * Real.exp (-h j) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel_right]
  · rw [coeff_mk]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

/-- **Proposition 13 (3): `𝓕_fin ⊂ 𝓕_W`**, and they are different. -/
theorem finiteStates_lt [Infinite ι] (hs : Summable fun j => Real.exp (-h j)) :
    finiteStates h < wightmanDomain h := by
  refine lt_of_le_of_ne finiteStates_le fun heq => ?_
  obtain ⟨f, hf⟩ := exists_oneParticle_ne_zero hs
  have h1 := prodState_mem_wightmanDomain [f]
  rw [← heq] at h1
  have h2 := finite_support_of_mem_finiteStates h1
  refine Set.infinite_range_of_injective (single_left_injective (α := ι) one_ne_zero)
    (h2.subset ?_)
  rintro _ ⟨j, rfl⟩
  classical
  rw [Set.mem_ofPred_eq, prodState, prodState, coeff_creation_eq,
    support_single j one_ne_zero, Finset.sum_singleton, single_eq_same, tsub_self,
    coeff_basisState]
  simpa using hf j

section WhiteNoise

variable {g : ι → ℝ} [IsBoundedBelowOne g]

variable (g) in
/-- The state `a†(f₁) ⋯ a†(fₙ) Ω`, as a state of the white noise space `V_G`. -/
def prodStateG : List (OneParticle g) → WhiteNoiseSpace g
  | [] => basisState (prodValue g) 0
  | f :: l => creationG f (prodStateG l)

lemma toFock_basisState (n : ι →₀ ℕ) : toFock g (basisState (prodValue g) n) = occ g n :=
  diagonalInclusion_injective (by
    rw [diagonalInclusion_diagonalMap, diagonalInclusion_basisState, diagonalInclusion_basisState])

lemma toFock_prodStateG (l : List (OneParticle g)) : toFock g (prodStateG g l) = prodState g l := by
  induction l with
  | nil => exact toFock_basisState 0
  | cons f l ih => rw [prodStateG, toFock_creationG, ih, prodState]

lemma toFock_injective : Function.Injective (toFock g) := fun ψ φ hψφ => by
  have h1 := congrArg (incl g) hψφ
  rw [diagonalInclusion_diagonalMap, diagonalInclusion_diagonalMap] at h1
  exact diagonalInclusion_injective h1

variable (g) in
/-- Wightman's domain, as a subspace of `V_G`. -/
def wightmanDomainG : Submodule ℂ (WhiteNoiseSpace g) := Submodule.span ℂ (Set.range (prodStateG g))

/-- Wightman's domain is the same subspace of `V_G` and of `V`. -/
theorem map_wightmanDomainG : (wightmanDomainG g).map (toFock g) = wightmanDomain g := by
  rw [wightmanDomainG, Submodule.map_span, ← Set.range_comp, wightmanDomain]
  congr 2
  exact funext toFock_prodStateG

/-- **Proposition 13 (3): `𝓕_W ⊆ V_G`.** -/
theorem wightmanDomain_le : wightmanDomain g ≤ LinearMap.range (toFock g) := by
  rw [← map_wightmanDomainG]
  exact LinearMap.map_le_range

lemma mem_wightmanDomainG_iff {ψ : WhiteNoiseSpace g} :
    ψ ∈ wightmanDomainG g ↔ toFock g ψ ∈ wightmanDomain g := by
  rw [← map_wightmanDomainG]
  refine ⟨fun hψ => ⟨ψ, hψ, rfl⟩, ?_⟩
  rintro ⟨φ, hφ, hφψ⟩
  exact toFock_injective hφψ ▸ hφ

omit [IsBoundedBelowOne g] in
/-- `G Ω = Ω`. -/
lemma prodOp_vacuum : prodOp g (basisState (prodValue g) 0) = basisState (prodValue g) 0 := by
  classical
  ext n
  rw [coeff_diagonalOp, coeff_basisState]
  split_ifs with hn
  · rw [hn, prodValue, prod_zero_index]
    simp
  · rw [mul_zero]

/-- `G a†(f₁) ⋯ a†(fₙ) Ω = a†(h f₁) ⋯ a†(h fₙ) Ω`. -/
theorem prodOp_prodStateG (l : List (OneParticle g)) :
    prodOp g (prodStateG g l) = prodStateG g (l.map (diagonalOp g)) := by
  induction l with
  | nil => exact prodOp_vacuum
  | cons f l ih =>
    have h1 := LinearMap.congr_fun (prodOp_mul_creationG f) (prodStateG g l)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ih] at h1
    exact h1

/-- **Proposition 13 (2): `G` maps Wightman's domain to itself.** -/
theorem prodOp_mem_wightmanDomain {ψ : WhiteNoiseSpace g} (hψ : ψ ∈ wightmanDomainG g) :
    prodOp g ψ ∈ wightmanDomainG g := by
  have h1 : wightmanDomainG g ≤ (wightmanDomainG g).comap (prodOp g) := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    rw [Submodule.comap_coe, Set.mem_preimage, prodOp_prodStateG]
    exact Submodule.subset_span ⟨_, rfl⟩)
  exact h1 hψ

/-- **Proposition 13 (3): `𝓕_W ≠ V_G`**, because the coherent states are in `V_G`. -/
theorem wightmanDomain_lt [Countable ι] [Nonempty ι] :
    wightmanDomain g < LinearMap.range (toFock g) := by
  refine lt_of_le_of_ne wightmanDomain_le fun heq => ?_
  let j := Classical.arbitrary ι
  obtain ⟨φ, hφ⟩ := exists_whiteNoise_weylIso (mode g j) (basisState (prodValue g) 0)
  have hne : diagonalInclusion g (mode g j) ≠ 0 := by
    rw [diagonalInclusion_basisState]
    exact (diagonalBasis ι).orthonormal.ne_zero j
  refine not_exists_weyl_vacuum_mem (h := g) hne ⟨toFock g φ, heq ▸ ⟨φ, rfl⟩, ?_⟩
  rw [diagonalInclusion_diagonalMap, hφ, diagonalInclusion_basisState (a := prodValue g),
    diagonalInclusion_basisState (a := fockValue g)]

/-- **Proposition 13 (3): `V_G ≠ V`**, because the squeezed states are in `V` and not in `V_G`. -/
theorem range_toFock_lt [Nonempty ι] : LinearMap.range (toFock g) < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq => ?_
  let j := Classical.arbitrary ι
  obtain ⟨ψ, hψ⟩ := exists_fock_squeezed (h := g) (t := 1 / 2) j (by norm_num) (by norm_num)
  obtain ⟨φ, hφ⟩ : ψ ∈ LinearMap.range (toFock g) := heq ▸ Submodule.mem_top
  refine not_exists_whiteNoise_squeezed (h := g) (t := 1 / 2) j (by norm_num) (by norm_num)
    ⟨φ, ?_⟩
  rw [← hψ, ← hφ]
  exact funext fun n => (coeff_diagonalMap _ φ n).symm

/-- **Proposition 13 (3): `𝓕_W` is dense in `V_G`**, in the topology of `V_G`. -/
theorem dense_wightmanDomainG [Countable ι] :
    @Dense _ (whiteNoiseTopology g) (wightmanDomainG g : Set (WhiteNoiseSpace g)) := by
  let := whiteNoiseTopology g
  intro ψ
  refine mem_closure_of_tendsto (tendsto_sum_basisState prodValue_nonneg ψ) (.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (mem_wightmanDomainG_iff.2 ?_)
  rw [toFock_basisState]
  exact finiteStates_le (Submodule.subset_span ⟨n, rfl⟩)

end WhiteNoise

/-- `𝓕_fin` is dense in `V`, in the topology of `V`. -/
theorem dense_finiteStates [Countable ι] :
    @Dense _ (fockTopology h) (finiteStates h : Set (FockSpace h)) := by
  let := fockTopology h
  intro ψ
  exact mem_closure_of_tendsto (tendsto_sum_basisState fockValue_nonneg ψ) (.of_forall fun s =>
    Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

/-- **Proposition 13 (3): `𝓕_W` is dense in `V`**, in the topology of `V`. -/
theorem dense_wightmanDomain [Countable ι] :
    @Dense _ (fockTopology h) (wightmanDomain h : Set (FockSpace h)) :=
  @Dense.mono _ (fockTopology h) _ _ finiteStates_le dense_finiteStates

end QuantumEnsembles.FreeField
