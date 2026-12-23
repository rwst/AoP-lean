/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Topology.NatEmbedding
public import SchwartzEnsembles.FreeField.FieldDynamics
public import SchwartzEnsembles.QuantumVectorSpace.InfiniteTrace

/-!
# The free scalar field: the fields with the energy do not give finite entropy

Remark 5 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Let the observables of a quantum vector space be the fields `Φ(f)`,
`Π(f)`, `f ∈ 𝒮`, the energy `H` and the number `N` of particles. Let it contain the states
`a†(g_s) Ω` of one particle, for infinitely many orthonormal `g_s ∈ 𝒮` such that `‖ωⁱ g_s‖` is
bounded in `s` for every `i`. Then `‖A a†(g_s) Ω‖` is bounded in `s` for every polynomial `A`, and
the entropy condition fails.

Such `g_s` exist. In the note they are the states of a particle with bounded momentum at different
places. Here they are functions of the momentum with disjoint supports in the unit ball
(`exists_orthonormal_bounded_energy`). A quantum vector space with these observables need not be
contained in `V`; it is only assumed that its observables act on the states of `V` that it contains
as `Φ(f)`, `Π(f)`, `H` and `N` do.

**The proof.** One moves the operators `a(f)`, `H` and `N` to the right. The result is a combination
of states `a†(k₁) ⋯ a†(kₙ) Ω`, where every `kᵢ` is a fixed function or `(ħω)ⁱ g_s`, with
coefficients that are bounded in `s` (`movingStates`).

## Main results

* `movingStates`: the families of states described above, and `exists_norm_le_of_mem_movingStates`:
  they are bounded;
* `not_entropyCondition_of_bounded`: **Remark 5** for a general one-particle operator in place of
  the energy;
* `exists_orthonormal_bounded_energy`: the states `g_s`;
* `not_entropyCondition_energy`: **Remark 5**.
-/

open QuantumMechanics QuantumVectorSpaces SchwartzMap MeasureTheory SchwartzEnsembles
open scoped InnerProductSpace SchwartzMap ENNReal lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open diagonalSpace

/-! ### The states with a moving particle -/

section Moving

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h] {β : Type*}
  {b : Module.End ℂ (OneParticle h)} {g : β → OneParticle h}

/-- A fixed one-particle state `f`, or `bⁱ g_s`. -/
def movingOne (b : Module.End ℂ (OneParticle h)) (g : β → OneParticle h) (s : β) :
    OneParticle h ⊕ ℕ → OneParticle h :=
  Sum.elim id fun i => (b ^ i) (g s)

/-- The families `s ↦ c(s) a†(k₁) ⋯ a†(kₙ) Ω`, where `c` is bounded and every `kᵢ` is a fixed state
or `bⁱ g_s`, and their sums. -/
def movingStates (b : Module.End ℂ (OneParticle h)) (g : β → OneParticle h) :
    Submodule ℂ (β → FockSpace h) :=
  Submodule.span ℂ {Ψ | ∃ (c : β → ℂ) (M : ℝ) (L : List (OneParticle h ⊕ ℕ)), (∀ s, ‖c s‖ ≤ M) ∧
    Ψ = fun s => c s • prodState h (L.map (movingOne b g s))}

lemma smul_prodState_mem {c : β → ℂ} {M : ℝ} (hc : ∀ s, ‖c s‖ ≤ M) (L : List (OneParticle h ⊕ ℕ)) :
    (fun s => c s • prodState h (L.map (movingOne b g s))) ∈ movingStates b g :=
  Submodule.subset_span ⟨c, M, L, hc, rfl⟩

lemma prodState_mem (L : List (OneParticle h ⊕ ℕ)) :
    (fun s => prodState h (L.map (movingOne b g s))) ∈ movingStates b g := by
  simpa only [one_smul] using smul_prodState_mem (b := b) (g := g) (c := fun _ => 1) (M := 1)
    (fun _ => by simp) L

/-- A linear operation that maps the generators to `movingStates` maps `movingStates` to itself. -/
lemma movingStates_induction {T : β → Module.End ℂ (FockSpace h)}
    (hT : ∀ (c : β → ℂ) (M : ℝ) (L : List (OneParticle h ⊕ ℕ)), (∀ s, ‖c s‖ ≤ M) →
      (fun s => c s • T s (prodState h (L.map (movingOne b g s)))) ∈ movingStates b g)
    {Ψ : β → FockSpace h} (hΨ : Ψ ∈ movingStates b g) :
    (fun s => T s (Ψ s)) ∈ movingStates b g := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    obtain ⟨c, M, L, hc, rfl⟩ := hΨ
    simp only [map_smul]
    exact hT c M L hc
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (movingStates b g).zero_mem
  | add Ψ Ψ' _ _ h1 h2 =>
    simp only [Pi.add_apply, map_add]
    exact add_mem h1 h2
  | smul r Ψ _ h1 =>
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ r h1

/-- Bounded coefficients can be multiplied. -/
lemma smul_mem_movingStates {c : β → ℂ} {M : ℝ} (hc : ∀ s, ‖c s‖ ≤ M) {Ψ : β → FockSpace h}
    (hΨ : Ψ ∈ movingStates b g) : (fun s => c s • Ψ s) ∈ movingStates b g := by
  refine movingStates_induction (T := fun s => c s • 1) (fun c' M' L hc' => ?_) hΨ
  simp only [LinearMap.smul_apply, one_apply_eq_self, smul_smul]
  refine smul_prodState_mem (M := M' * M) (fun s => ?_) L
  rw [norm_mul]
  exact mul_le_mul (hc' s) (hc s) (norm_nonneg _) ((norm_nonneg _).trans (hc' s))

/-- `a†(k)` for a fixed state `k` or for `k = bⁱ g_s`. -/
lemma creation_mem_movingStates (x : OneParticle h ⊕ ℕ) {Ψ : β → FockSpace h}
    (hΨ : Ψ ∈ movingStates b g) :
    (fun s => creation (movingOne b g s x) (Ψ s)) ∈ movingStates b g :=
  movingStates_induction (T := fun s => creation (movingOne b g s x))
    (fun _ _ L hc => smul_prodState_mem hc (x :: L)) hΨ

/-- `‖bⁱ g_s‖` is bounded in `s`. -/
def IsBoundedFamily (b : Module.End ℂ (OneParticle h)) (g : β → OneParticle h) : Prop :=
  ∀ i : ℕ, ∃ M : ℝ, ∀ s, ‖diagonalInclusion h ((b ^ i) (g s))‖ ≤ M

variable (hg : IsBoundedFamily b g)
include hg

omit [IsBoundedBelow h] in
lemma exists_norm_movingOne_le (x : OneParticle h ⊕ ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖diagonalInclusion h (movingOne b g s x)‖ ≤ M := by
  rcases x with f | i
  · exact ⟨_, norm_nonneg (diagonalInclusion h f), fun s => le_rfl⟩
  · obtain ⟨M, hM⟩ := hg i
    exact ⟨|M|, abs_nonneg M, fun s => (hM s).trans (le_abs_self M)⟩

/-- `a(f)` gives numbers `⟨f, k⟩`, which are bounded in `s`. -/
lemma annihilation_mem_movingStates (f : OneParticle h) {Ψ : β → FockSpace h}
    (hΨ : Ψ ∈ movingStates b g) : (fun s => annihilation f (Ψ s)) ∈ movingStates b g := by
  refine movingStates_induction (T := fun _ => annihilation f)
    (fun c M L hc => smul_mem_movingStates hc ?_) hΨ
  induction L with
  | nil =>
    simp only [List.map_nil, prodState, annihilation_occ_zero]
    exact (movingStates b g).zero_mem
  | cons x L ih =>
    obtain ⟨M, hM, hx⟩ := exists_norm_movingOne_le hg x
    have h1 : ∀ s, annihilation f (prodState h ((x :: L).map (movingOne b g s))) =
        creation (movingOne b g s x) (annihilation f (prodState h (L.map (movingOne b g s)))) +
          ⟪diagonalInclusion h f, diagonalInclusion h (movingOne b g s x)⟫_ℂ •
            prodState h (L.map (movingOne b g s)) := fun s => by
      have h2 := LinearMap.congr_fun (annihilation_mul_creation f (movingOne b g s x))
        (prodState h (L.map (movingOne b g s)))
      rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h2
      exact h2
    simp only [h1]
    refine add_mem (creation_mem_movingStates x ih) (smul_mem_movingStates
      (M := ‖diagonalInclusion h f‖ * M) (fun s => ?_) (prodState_mem L))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx s) (norm_nonneg _))

/-- The families `movingStates` are bounded. -/
theorem exists_norm_le_of_mem_movingStates {Ψ : β → FockSpace h} (hΨ : Ψ ∈ movingStates b g) :
    ∃ M : ℝ, ∀ s, ‖incl h (Ψ s)‖ ≤ M := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    obtain ⟨c, M, L, hc, rfl⟩ := hΨ
    have h1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖incl h (prodState h (L.map (movingOne b g s)))‖ ≤ M := by
      induction L with
      | nil => exact ⟨_, norm_nonneg (incl h (occ h 0)), fun s => le_rfl⟩
      | cons x L ih =>
        obtain ⟨M', hM', hL⟩ := ih
        obtain ⟨K, hK, hx⟩ := exists_norm_movingOne_le hg x
        refine ⟨‖createL (ι := ι) L.length‖ * K * M', by positivity, fun s => ?_⟩
        rw [List.map_cons, incl_prodState_cons, List.length_map]
        refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
        gcongr
        exacts [hx s, hL s]
    obtain ⟨M', hM', hL⟩ := h1
    refine ⟨M * M', fun s => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul (hc s) (hL s) (norm_nonneg _) ((norm_nonneg _).trans (hc s))
  | zero => exact ⟨0, fun s => by simp⟩
  | add Ψ Ψ' _ _ h1 h2 =>
    obtain ⟨M, hM⟩ := h1
    obtain ⟨M', hM'⟩ := h2
    exact ⟨M + M', fun s => by
      rw [Pi.add_apply, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hM s) (hM' s))⟩
  | smul r Ψ _ h1 =>
    obtain ⟨M, hM⟩ := h1
    exact ⟨‖r‖ * M, fun s => by
      rw [Pi.smul_apply, map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _)⟩

omit hg in
/-- `dΓ(b')` replaces one `k` by `b' k`. So it maps `movingStates` to itself, if `b'` maps the fixed
states and the `bⁱ g_s` to such states. This holds for `b' = b` and for `b' = 1`. -/
lemma dGamma_mem_movingStates [Countable ι] [IsPowerSummable h] {b' : Module.End ℂ (OneParticle h)}
    (hb' : IsBoundedOneBody b')
    (hx : ∀ x, ∃ y, ∀ s, b' (movingOne b g s x) = movingOne b g s y) {Ψ : β → FockSpace h}
    (hΨ : Ψ ∈ movingStates b g) : (fun s => dGamma b' hb' (Ψ s)) ∈ movingStates b g := by
  refine movingStates_induction (T := fun _ => dGamma b' hb')
    (fun c M L hc => smul_mem_movingStates hc ?_) hΨ
  induction L with
  | nil =>
    simp only [List.map_nil, prodState, dGamma_vacuum]
    exact (movingStates b g).zero_mem
  | cons x L ih =>
    obtain ⟨y, hy⟩ := hx x
    have h1 : ∀ s, dGamma b' hb' (prodState h ((x :: L).map (movingOne b g s))) =
        creation (movingOne b g s x) (dGamma b' hb' (prodState h (L.map (movingOne b g s)))) +
          creation (movingOne b g s y) (prodState h (L.map (movingOne b g s))) := fun s => by
      have h2 := LinearMap.congr_fun (dGamma_mul_creation hb' (movingOne b g s x))
        (prodState h (L.map (movingOne b g s)))
      rw [LinearMap.sub_apply, sub_eq_iff_eq_add', hy] at h2
      exact h2
    simp only [h1]
    exact add_mem (creation_mem_movingStates x ih) (creation_mem_movingStates y (prodState_mem L))

omit hg [IsBoundedBelow h] in
lemma isBoundedOneBody_one : IsBoundedOneBody (1 : Module.End ℂ (OneParticle h)) :=
  fun k => ⟨k, 1, fun f => by rw [ENNReal.ofReal_one, one_mul]; rfl⟩

variable (h) in
omit hg in
/-- **The number `N = dΓ(1)` of particles** on `V`. -/
def numberOp [IsPowerSummable h] : Module.End ℂ (FockSpace h) := dGamma 1 isBoundedOneBody_one

omit hg in
variable (h) in
/-- The fields `Φ(f)`, `Π(f)` with `f ∈ 𝒮`, the observable `dΓ(b)`, for example the energy, the
number `N` of particles, and the identity. -/
inductive IsFieldOrSum [IsPowerSummable h] (ħ : ℝ) (b : Module.End ℂ (OneParticle h))
    (hb : IsBoundedOneBody b) : Module.End ℂ (FockSpace h) → Prop
  | field (f : OneParticle h) : IsFieldOrSum ħ b hb (field ħ f)
  | momentum (f : OneParticle h) : IsFieldOrSum ħ b hb (momentum ħ f)
  | sum : IsFieldOrSum ħ b hb (dGamma b hb)
  | number : IsFieldOrSum ħ b hb (numberOp h)
  | one : IsFieldOrSum ħ b hb 1

lemma IsFieldOrSum.mem_movingStates [Countable ι] [IsPowerSummable h] {ħ : ℝ}
    {hb : IsBoundedOneBody b} {T : Module.End ℂ (FockSpace h)} (hT : IsFieldOrSum h ħ b hb T)
    {Ψ : β → FockSpace h} (hΨ : Ψ ∈ movingStates b g) :
    (fun s => T (Ψ s)) ∈ movingStates b g := by
  cases hT with
  | field f => exact Submodule.smul_mem _ _ (add_mem (annihilation_mem_movingStates hg f hΨ)
      (creation_mem_movingStates (.inl f) hΨ))
  | momentum f => exact Submodule.smul_mem _ _ (sub_mem (annihilation_mem_movingStates hg f hΨ)
      (creation_mem_movingStates (.inl f) hΨ))
  | sum =>
    refine dGamma_mem_movingStates hb (fun x => ?_) hΨ
    rcases x with f | i
    · exact ⟨.inl (b f), fun s => rfl⟩
    · exact ⟨.inr (i + 1), fun s => by
        change b ((b ^ i) (g s)) = (b ^ (i + 1)) (g s)
        rw [pow_succ', mul_apply_eq_comp]⟩
  | number => exact dGamma_mem_movingStates isBoundedOneBody_one (fun x => ⟨x, fun s => rfl⟩) hΨ
  | one => exact hΨ

omit hg in
/-- `⟨a†(f) Ω, a†(f') Ω⟩ = ⟨f, f'⟩`. -/
lemma inner_creation_vacuum (f f' : OneParticle h) :
    ⟪incl h (creation f (occ h 0)), incl h (creation f' (occ h 0))⟫_ℂ =
      ⟪diagonalInclusion h f, diagonalInclusion h f'⟫_ℂ := by
  have h1 := LinearMap.congr_fun (annihilation_mul_creation f f') (occ h 0)
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, annihilation_occ_zero, map_zero,
    sub_zero, LinearMap.smul_apply, one_apply_eq_self] at h1
  rw [inner_creation, h1, map_smul, inner_smul_right, inner_vacuum, mul_one]

/-- **Remark 5 of the note**, for a general one-particle operator `b` in place of the energy. Let a
quantum vector space `W` in Fock space contain the states `a†(g_s) Ω` for infinitely many
orthonormal `g_s`, such that `‖bⁱ g_s‖` is bounded in `s` for every `i`. Let its observables act on
its states in `V` as `Φ(f)`, `Π(f)`, `dΓ(b)` and `N` do. Then the entropy condition fails for `W`.
-/
theorem not_entropyCondition_of_bounded [Countable ι] [IsPowerSummable h] [Infinite β] {ħ : ℝ}
    {hb : IsBoundedOneBody b} (hon : Orthonormal ℂ fun s => diagonalInclusion h (g s))
    {W : Type*} [AddCommGroup W] [Module ℂ W] {j : W →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ)} {α : Type*}
    {X : α → Module.End ℂ W} (hX : ∀ a, ∃ T, IsFieldOrSum h ħ b hb T ∧
      ∀ w ψ, j w = incl h ψ → j (X a w) = incl h (T ψ))
    (hW : ∀ s, ∃ w, j w = incl h (creation (g s) (occ h 0))) : ¬ EntropyCondition j X := by
  rintro ⟨A, hA, hne⟩
  choose w hw using hW
  -- the polynomials map `movingStates` to itself
  have key : ∀ (v : β → W) (Ψ : β → FockSpace h), Ψ ∈ movingStates b g →
      (∀ s, j (v s) = incl h (Ψ s)) →
        ∃ Ψ' ∈ movingStates b g, ∀ s, j (A (v s)) = incl h (Ψ' s) := by
    clear hne
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨a, rfl⟩ := hA
      obtain ⟨T, hT, hTX⟩ := hX a
      exact fun v Ψ hΨ hv => ⟨_, hT.mem_movingStates hg hΨ, fun s => hTX _ _ (hv s)⟩
    | algebraMap r =>
      exact fun v Ψ hΨ hv => ⟨r • Ψ, Submodule.smul_mem _ r hΨ, fun s => by
        rw [Module.algebraMap_end_apply, map_smul, hv, Pi.smul_apply, map_smul]⟩
    | add A B _ _ hA hB =>
      intro v Ψ hΨ hv
      obtain ⟨Ψ₁, h1, h1'⟩ := hA v Ψ hΨ hv
      obtain ⟨Ψ₂, h2, h2'⟩ := hB v Ψ hΨ hv
      exact ⟨Ψ₁ + Ψ₂, add_mem h1 h2, fun s => by
        rw [LinearMap.add_apply, map_add, h1', h2', Pi.add_apply, map_add]⟩
    | mul A B _ _ hA hB =>
      intro v Ψ hΨ hv
      obtain ⟨Ψ₁, h1, h1'⟩ := hB v Ψ hΨ hv
      exact hA (fun s => B (v s)) Ψ₁ h1 h1'
  obtain ⟨Ψ, hΨ, hA'⟩ := key w _ (prodState_mem [.inr 0]) hw
  obtain ⟨M, hM⟩ := exists_norm_le_of_mem_movingStates hg hΨ
  refine hne (gibbsSum_eq_top_of_orthonormal zero_le_one (v := w) (L := M ^ 2) ?_ fun s => ?_)
  · refine ⟨fun s => ?_, fun s t hst => ?_⟩
    · have h1 := inner_creation_vacuum (g s) (g s)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hon.1] at h1
      change ‖j (w s)‖ = 1
      rw [hw]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by exact_mod_cast h1)
    · change ⟪j (w s), j (w t)⟫_ℂ = 0
      rw [hw, hw, inner_creation_vacuum]
      exact hon.2 hst
  · rw [LinearMap.comp_apply, hA']
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s) 2

end Moving

/-! ### Particles of bounded energy -/

variable {c m ħ : ℝ}

/-- The Schwartz space `𝓢(ℝ³)` of complex functions of the momentum. -/
local notation "𝓢₃" => 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)

/-- There are infinitely many orthonormal functions of the momentum in `𝒮` which vanish outside the
unit ball. -/
lemma exists_orthonormal_support : ∃ G : ℕ → 𝓢₃,
    (Orthonormal ℂ fun s => schwartzInclusion 3 (G s)) ∧ ∀ s p, 1 ≤ ‖p‖ → G s p = 0 := by
  have : Infinite (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Set.infinite_coe_iff.2 (infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨U, hUi, hUo, hUd⟩ :=
    exists_seq_infinite_isOpen_pairwise_disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  -- a smooth function with support in `U s`
  have h1 : ∀ s, ∃ F : 𝓢₃, F ≠ 0 ∧
      ∀ p, F p ≠ 0 → p ∈ ((↑) '' U s : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun s => by
      obtain ⟨p, hp⟩ := (hUi s).nonempty
      have ho : IsOpen ((↑) '' U s : Set (EuclideanSpace ℝ (Fin 3))) :=
        Metric.isOpen_ball.isOpenMap_subtypeVal _ (hUo s)
      obtain ⟨f, hf, hfc, hfs, -, hfp⟩ :=
        exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds ⟨p, hp, rfl⟩)
      have hc : HasCompactSupport fun x => (f x : ℂ) := hfc.comp_left Complex.ofReal_zero
      refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hfs), fun h0 => ?_, fun q hq => ?_⟩
      · have h2 := DFunLike.congr_fun h0 (p : EuclideanSpace ℝ (Fin 3))
        change (f p : ℂ) = 0 at h2
        rw [hfp] at h2
        exact one_ne_zero (Complex.ofReal_eq_zero.1 h2)
      · refine hf (subset_tsupport _ ?_)
        exact fun h2 => hq (by change (f q : ℂ) = 0; rw [h2, Complex.ofReal_zero])
  choose F hF0 hF using h1
  have hn : ∀ s, ‖schwartzInclusion 3 (F s)‖ ≠ 0 := fun s h2 => hF0 s
    (injective_toLp 2 volume ((norm_eq_zero.1 h2).trans (map_zero (schwartzInclusion 3)).symm))
  refine ⟨fun s => ((‖schwartzInclusion 3 (F s)‖⁻¹ : ℝ) : ℂ) • F s,
    ⟨fun s => ?_, fun s t hst => ?_⟩, fun s p hp => ?_⟩
  · change ‖schwartzInclusion 3 (_ • F s)‖ = 1
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hn s)]
  · change ⟪schwartzInclusion 3 _, schwartzInclusion 3 _⟫_ℂ = 0
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    have h2 : ⟪schwartzInclusion 3 (F s), schwartzInclusion 3 (F t)⟫_ℂ = ∫ x, ⟪F s x, F t x⟫_ℂ :=
      inner_toL2_toL2_eq (F s) (F t) volume
    have h3 : ∀ x, ⟪F s x, F t x⟫_ℂ = 0 := fun x => by
      by_contra hne
      have h4 : F s x ≠ 0 := fun h0 => hne (by rw [h0, inner_zero_left])
      have h5 : F t x ≠ 0 := fun h0 => hne (by rw [h0, inner_zero_right])
      obtain ⟨y, hy, rfl⟩ := hF s x h4
      obtain ⟨z, hz, hzy⟩ := hF t _ h5
      rw [Subtype.ext hzy] at hz
      exact Set.disjoint_left.1 (hUd hst) hy hz
    rw [h2, integral_congr_ae (.of_forall h3), integral_zero, mul_zero, mul_zero]
  · rw [_root_.smul_apply]
    by_cases h0 : F s p = 0
    · rw [h0, smul_zero]
    · obtain ⟨y, -, rfl⟩ := hF s p h0
      have h2 := y.2
      rw [Metric.mem_ball, dist_zero_right] at h2
      linarith

/-- **Infinitely many orthonormal states of one particle with bounded `‖ωⁱ g_s‖`**, for every `i`.
-/
theorem exists_orthonormal_bounded_energy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    ∃ g : ℕ → OneParticle modeValue, (Orthonormal ℂ fun s => diagonalInclusion modeValue (g s)) ∧
      IsBoundedFamily (energyOne c m ħ) g := by
  obtain ⟨G, hG, hG0⟩ := exists_orthonormal_support
  have hinner : ∀ s t, ⟪diagonalInclusion modeValue ((fromModes hħ).symm (G s)),
      diagonalInclusion modeValue ((fromModes hħ).symm (G t))⟫_ℂ =
        ⟪schwartzInclusion 3 (G s), schwartzInclusion 3 (G t)⟫_ℂ := fun s t => by
    rw [← inner_fromModes hħ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨fun s => (fromModes hħ).symm (G s), ⟨fun s => ?_, fun s t hst => ?_⟩, fun i => ?_⟩
  · rw [← norm_fromModes hħ, LinearEquiv.apply_symm_apply]
    exact hG.1 s
  · exact (hinner s t).trans (hG.2 hst)
  · set E := √(c ^ 2 + m ^ 2 * c ^ 4)
    refine ⟨E ^ i, fun s => ?_⟩
    have h1 : fromModes hħ ((energyOne c m ħ ^ i) ((fromModes hħ).symm (G s))) =
        (particleEnergy 3 c m ^ i) (G s) := by
      induction i with
      | zero => exact LinearEquiv.apply_symm_apply _ _
      | succ i ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih,
          ← fromModes_energyOne hc hm hħ]
        exact LinearEquiv.apply_symm_apply _ _
    have h2 : ∀ p, (particleEnergy 3 c m ^ i) (G s) p =
        (Relativity.energy c m p : ℂ) ^ i * G s p := fun p => by
      clear h1
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_apply_eq_comp, particleEnergy_apply hc hm, ih, pow_succ', mul_assoc]
    rw [← norm_fromModes hħ, h1]
    have h3 : ‖schwartzInclusion 3 ((particleEnergy 3 c m ^ i) (G s))‖ ≤
        E ^ i * ‖schwartzInclusion 3 (G s)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [((particleEnergy 3 c m ^ i) (G s)).coeFn_toLp 2 volume,
        (G s).coeFn_toLp 2 volume] with p h4 h5
      change ‖((particleEnergy 3 c m ^ i) (G s)).toLp 2 volume p‖ ≤ E ^ i * ‖(G s).toLp 2 volume p‖
      rw [h4, h5, h2, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Relativity.energy_pos hc hm p).le]
      rcases le_or_gt 1 ‖p‖ with hp | hp
      · rw [hG0 s p hp, norm_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Relativity.energy_pos hc hm p).le ?_ i)
          (norm_nonneg _)
        refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
        exact mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ (norm_nonneg p) hp.le)
    exact h3.trans_eq (by rw [hG.1 s, mul_one])

/-- **Remark 5 of the note: the energy does not help.** There are orthonormal states `g_s ∈ 𝒮` of
one particle such that the entropy condition fails for every quantum vector space `W` in Fock space
which contains the `a†(g_s) Ω`, and whose observables act on its states in `V` as the fields `Φ(f)`,
`Π(f)` with `f ∈ 𝒮`, the energy `H` and the number `N` of particles do. -/
theorem not_entropyCondition_energy (hc : 0 < c) (hm : m ≠ 0) (hħ : 0 < ħ) :
    ∃ g : ℕ → OneParticle modeValue, (Orthonormal ℂ fun s => diagonalInclusion modeValue (g s)) ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] {j : W →ₗ[ℂ] ℓ²((Fin 3 → ℕ) →₀ ℕ, ℂ)}
        {α : Type*} {X : α → Module.End ℂ W},
        (∀ a, ∃ T,
          IsFieldOrSum modeValue ħ (energyOne c m ħ) (isBoundedOneBody_energyOne hc hm hħ) T ∧
            ∀ w ψ, j w = incl modeValue ψ → j (X a w) = incl modeValue (T ψ)) →
        (∀ s, ∃ w, j w = incl modeValue (creation (g s) (occ modeValue 0))) →
          ¬ EntropyCondition j X := by
  obtain ⟨g, hg, hb⟩ := exists_orthonormal_bounded_energy hc hm hħ
  exact ⟨g, hg, fun hX hW => not_entropyCondition_of_bounded hb hg hX hW⟩

end QuantumEnsembles.FreeField
