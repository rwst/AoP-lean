/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

/-
Schrödinger equation is equivalent to information conservation: the equation at every time, in
any dimension.
Technical brief by G. Carcassi for the Assumptions of Physics collaboration,
https://assumptionsofphysics.org/resources/briefs

Setting: a complex Hilbert space `E` of any dimension and a two-parameter evolution
`Ψ t₀ t₁ = Φ_{t₀→t₁}`, `t₀ ≤ t₁`, on density operators (`IsEvolutionOp`: [B]EVMIX on equal
mixtures, `Ψ t t = id`, the composition law, joint continuity in operator norm), without EVTI.
This is the any-dimensional form of `UnitaryEntropy.TwoParameter`, whose proof fixes local
unitaries of determinant one; here the determinant is not available.
* `DrInfoPast`  DR-INFO: every `Ψ t₀ t₁` preserves the von Neumann entropy, and every density
  operator has a reconstructed past (necessary: `shift_preserves_not_unitary`);
* `EvDiffOp`  EVDIFF: `t ↦ Ψ r t ρ` is differentiable in operator norm at every `t > r`;
* `DrSceqStrong`  DR-SCEQ: one family of unitaries `U t`, `U 0 = 1`, with
  `(U t ψ)' = (iħ)⁻¹ H(t) U(t) ψ` at every `t` for every `ψ` (a strong derivative), `H(t)` bounded
  self-adjoint, and `Ψ t₀ t₁` conjugation by `U t₁ U t₀†`. In general `U` cannot be chosen
  differentiable in operator norm (`movingPhase_counterexample`);
* `drSceqStrong_iff`  Theorem 2 at every time: DR-SCEQ ⇔ DR-INFO + EVDIFF.

Steps of ⇐:
* `exists_unitary`  every `Ψ r t` is induced by a unitary: near each time the maps between
  nearby times are unitary (`eventually_exists_unitary_of_unitary_or_antiunitary`), and the
  composition law transfers unitarity both ways (`implemented_of_comp`), so the set of such `t`
  is open and closed in `[r, ∞)`;
* `exists_isPropagatorOn_ball`  near each time a propagator (`IsPropagatorOn`: unitaries,
  strongly differentiable, `U t₁ U t₀†` induces `Ψ t₀ t₁`), from the phase choice
  `⟪e, U t e⟫ > 0` of `exists_unitary_differentiableAt_apply`;
* `IsPropagatorOn.exists_eq_smul_mul`  two propagators on an interval differ by a differentiable
  phase and a constant unitary, `W t = c t • (V t * A)`; the phase need not be constant;
* `IsPropagatorOn.glue_right`, `IsPropagatorOn.glue`  overlapping propagators glue: extend the
  phase from a compact interval of the overlap to `ℝ` (`Complex.exists_unit_extend`, by a smooth
  cut-off), correct one propagator by it, and switch at a time where they agree
  (`IsPropagatorOn.piecewise`);
* `exists_isPropagatorOn_Ioo`, `exists_isPropagatorOn_univ`  a propagator on every bounded
  interval (connectedness), then on `ℝ` by correcting the propagators on `(-(n+1), n+1)` to agree
  on `[-n, n]`;
* `drSceqStrong_of_drInfoPast_of_evDiffOp`  `H(t) = iħ U'(t) U(t)†`, bounded by Banach–Steinhaus
  (`exists_hasDerivAt_apply`) and self-adjoint (`star_eq_neg_of_hasDerivAt_apply_of_mem_unitary`);
  mixed states by `AffineOnDensityOperators.eq_conjOp`.

Step of ⇒:
* `differentiableAt_conj`  `s ↦ U s ρ U s†` is differentiable in operator norm for strongly
  differentiable `U`: with `R = √ρ` compact, `U s ρ U s† = (U s R)(U s R)†`, and `s ↦ U s R` is
  norm-differentiable (`ContinuousLinearMap.hasDerivAt_comp_of_isCompactOperator`);
* `drInfoPast_and_evDiffOp_of_drSceqStrong`  the entropy is preserved, the past is `W† ρ W`.
-/

public import ForMathlib.Analysis.Calculus.UnitExtension
public import ForMathlib.Analysis.Normed.Operator.Compact.StrongDerivative
public import ForPhyslib.QuantumMechanics.Wigner.Propagator
public import UnitaryEntropy.InfiniteDimensional

@[expose] public noncomputable section

open InnerProductSpace QuantumMechanics QuantumMechanics.Wigner Filter Set
open scoped Topology

namespace UnitaryEntropy.EveryTimeInfinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## Conditions -/

/-- A two-parameter evolution in any dimension (QST:H + [B]EVMIX): `Ψ t₀ t₁`, `t₀ ≤ t₁`, maps
density operators to density operators and equal mixtures to equal mixtures, `Ψ t t = id`, the
composition law holds, and `(ρ, t₀, t₁) ↦ Ψ t₀ t₁ ρ` is continuous in operator norm. -/
structure IsEvolutionOp (Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop where
  isDensityOperator : ∀ t₀ t₁, t₀ ≤ t₁ → ∀ ρ, IsDensityOperator ρ →
    IsDensityOperator (Ψ t₀ t₁ ρ)
  map_mix : ∀ t₀ t₁, t₀ ≤ t₁ → ∀ ρ σ, IsDensityOperator ρ → IsDensityOperator σ →
    Ψ t₀ t₁ (mix ρ σ) = mix (Ψ t₀ t₁ ρ) (Ψ t₀ t₁ σ)
  map_self : ∀ t ρ, IsDensityOperator ρ → Ψ t t ρ = ρ
  map_comp : ∀ t₀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ → ∀ ρ, IsDensityOperator ρ →
    Ψ t₁ t₂ (Ψ t₀ t₁ ρ) = Ψ t₀ t₂ ρ
  continuousOn : ContinuousOn (fun p : (E →L[ℂ] E) × ℝ × ℝ => Ψ p.2.1 p.2.2 p.1)
    {p | IsDensityOperator p.1 ∧ p.2.1 ≤ p.2.2}

/-- **DR-INFO** with a reconstructed past: every `Ψ t₀ t₁` preserves the von Neumann entropy,
and every density operator is `Ψ t₀ t₁ σ` for a density operator `σ`. -/
def DrInfoPast (Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∀ t₀ t₁, t₀ ≤ t₁ →
    (∀ ρ, IsDensityOperator ρ → vonNeumannEntropy (Ψ t₀ t₁ ρ) = vonNeumannEntropy ρ) ∧
      ∀ ρ, IsDensityOperator ρ → ∃ σ, IsDensityOperator σ ∧ Ψ t₀ t₁ σ = ρ

/-- **EVDIFF**: for every reference time `r` and density operator `ρ`, `t ↦ Ψ r t ρ` is
differentiable in operator norm at every `t > r`. -/
def EvDiffOp (Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∀ r ρ, IsDensityOperator ρ → ∀ t, r < t → DifferentiableAt ℝ (fun s => Ψ r s ρ) t

/-- **DR-SCEQ** in any dimension: one family of unitaries `U t`, `U 0 = 1`, such that every state
`U t ψ` solves `ψ'(t) = (iħ)⁻¹ H(t) ψ(t)` at every time, with `H(t)` bounded and self-adjoint, and
`Ψ t₀ t₁` is conjugation by `U t₁ U t₀†`. -/
def DrSceqStrong (ħ : ℝ) (Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∃ (H U : ℝ → E →L[ℂ] E), (∀ t, IsSelfAdjoint (H t)) ∧ (∀ t, U t ∈ unitary (E →L[ℂ] E)) ∧
    U 0 = 1 ∧ (∀ t ψ, HasDerivAt (fun s => U s ψ) ((Complex.I * ħ)⁻¹ • H t (U t ψ)) t) ∧
    ∀ t₀ t₁, t₀ ≤ t₁ → ∀ ρ, IsDensityOperator ρ →
      Ψ t₀ t₁ ρ = U t₁ * star (U t₀) * ρ * star (U t₁ * star (U t₀))

variable {Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E}

/-! ## Every `Ψ r t` is unitary -/

lemma continuousAt_of_isEvolutionOp (hΨ : IsEvolutionOp Ψ) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ s, f s ≤ g s) {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ)
    (x : ℝ) : ContinuousAt (fun s => Ψ (f s) (g s) ρ) x := by
  have hc : Continuous fun s => (ρ, f s, g s) := by fun_prop
  have hm : Set.MapsTo (fun s => (ρ, f s, g s)) Set.univ
      {p : (E →L[ℂ] E) × ℝ × ℝ | IsDensityOperator p.1 ∧ p.2.1 ≤ p.2.2} :=
    fun s _ => ⟨hρ, hfg s⟩
  exact (continuousWithinAt_univ _ _).mp
    ((hΨ.continuousOn _ ⟨hρ, hfg x⟩).comp (x := x) hc.continuousWithinAt hm)

/-- Wigner's theorem for each `Ψ t₀ t₁`. -/
lemma wigner_of_drInfoPast (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ) {t₀ t₁ : ℝ}
    (h : t₀ ≤ t₁) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 → Ψ t₀ t₁ (proj ψ) = proj (U ψ)) ∨
      ∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 → Ψ t₀ t₁ (proj ψ) = proj (U ψ) :=
  exists_unitary_of_preserves_of_past (Ψ t₀ t₁) (hΨ.isDensityOperator t₀ t₁ h) (hI t₀ t₁ h).1
    (hI t₀ t₁ h).2 (hΨ.map_mix t₀ t₁ h)

omit [CompleteSpace E] in
/-- A unitary is injective on pure states. -/
lemma proj_eq_of_proj_apply_eq (V : E ≃ₗᵢ[ℂ] E) {a b : E} (h : proj (V a) = proj b) :
    proj a = proj (V.symm b) := by
  rw [← conjOp_proj, ← h, conjOp_proj, LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace E] in
/-- If `G ∘ F` and `G` are induced by unitaries and `F` sends pure states to pure states, then
`F` is induced by a unitary. -/
lemma implemented_of_comp {F G : (E →L[ℂ] E) → E →L[ℂ] E} {V W : E ≃ₗᵢ[ℂ] E}
    (hF : ∀ ψ : E, ‖ψ‖ = 1 → ∃ φ : E, ‖φ‖ = 1 ∧ F (proj ψ) = proj φ)
    (hV : ∀ ψ : E, ‖ψ‖ = 1 → G (proj ψ) = proj (V ψ))
    (hW : ∀ ψ : E, ‖ψ‖ = 1 → G (F (proj ψ)) = proj (W ψ)) :
    ∀ ψ : E, ‖ψ‖ = 1 → F (proj ψ) = proj ((W.trans V.symm) ψ) := fun ψ hψ => by
  obtain ⟨φ, hφ, hFψ⟩ := hF ψ hψ
  have h := hW ψ hψ
  rw [hFψ, hV φ hφ] at h
  rw [hFψ, proj_eq_of_proj_apply_eq V h]
  rfl

omit [CompleteSpace E] in
lemma implemented_comp' {F G : (E →L[ℂ] E) → E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
    (hU : ∀ ψ : E, ‖ψ‖ = 1 → F (proj ψ) = proj (U ψ))
    (hV : ∀ ψ : E, ‖ψ‖ = 1 → G (proj ψ) = proj (V ψ)) :
    ∀ ψ : E, ‖ψ‖ = 1 → G (F (proj ψ)) = proj ((U.trans V) ψ) := fun ψ hψ => by
  rw [hU ψ hψ, hV _ (by rw [U.norm_map, hψ])]
  rfl

/-- **Every `Ψ r t` is unitary.** Near any `t'`, the maps between `t'` and nearby times are
unitary (`eventually_exists_unitary_of_unitary_or_antiunitary`), and the composition law
transfers unitarity in both directions, so the set of `t ≥ r` with `Ψ r t` unitary is open and
closed in `[r, ∞)`; it contains `r`. -/
theorem exists_unitary (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ) {r t : ℝ} (h : r ≤ t) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 → Ψ r t (proj ψ) = proj (U ψ) := by
  have hW := fun t₀ t₁ (h : t₀ ≤ t₁) => wigner_of_drInfoPast hΨ hI h
  have hpure : ∀ s, r ≤ s → ∀ ψ : E, ‖ψ‖ = 1 → ∃ φ : E, ‖φ‖ = 1 ∧ Ψ r s (proj ψ) = proj φ :=
    fun s hs ψ hψ => by
      rcases hW r s hs with ⟨U, hU⟩ | ⟨U, hU⟩
      · exact ⟨U ψ, by rw [U.norm_map, hψ], hU ψ hψ⟩
      · exact ⟨U ψ, by rw [U.norm_map, hψ], hU ψ hψ⟩
  let Imp : ℝ → Prop := fun s =>
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 → Ψ r s (proj ψ) = proj (U ψ)
  have hloc : ∀ t', r ≤ t' → ∀ᶠ s in 𝓝 t', r ≤ s → (Imp s ↔ Imp t') := by
    intro t' ht'
    have hK : ∀ᶠ s in 𝓝 t', ∃ V : E ≃ₗᵢ[ℂ] E, ∀ ψ : E, ‖ψ‖ = 1 →
        Ψ (min s t') (max s t') (rankOne ℂ ψ ψ) = rankOne ℂ (V ψ) (V ψ) :=
      eventually_exists_unitary_of_unitary_or_antiunitary (fun s => hW _ _ min_le_max)
        (fun ψ hψ => by simpa using hΨ.map_self t' _ (isDensityOperator_proj hψ))
        (fun ψ hψ => continuousAt_of_isEvolutionOp hΨ (continuous_id.min continuous_const)
          (continuous_id.max continuous_const) (fun _ => min_le_max) (isDensityOperator_proj hψ)
          t')
    filter_upwards [hK] with s ⟨V, hV⟩ hrs
    rcases le_total t' s with hts | hst
    · -- `Ψ r s = Ψ t' s ∘ Ψ r t'`
      have hV' : ∀ ψ : E, ‖ψ‖ = 1 → Ψ t' s (proj ψ) = proj (V ψ) := by
        simpa [min_eq_right hts, max_eq_left hts] using hV
      have hcomp : ∀ ψ : E, ‖ψ‖ = 1 → Ψ t' s (Ψ r t' (proj ψ)) = Ψ r s (proj ψ) :=
        fun ψ hψ => hΨ.map_comp r t' s ht' hts _ (isDensityOperator_proj hψ)
      constructor
      · rintro ⟨W, hW'⟩
        exact ⟨_, implemented_of_comp (hpure t' ht') hV' fun ψ hψ => by
          rw [hcomp ψ hψ]; exact hW' ψ hψ⟩
      · rintro ⟨U, hU⟩
        exact ⟨U.trans V, fun ψ hψ => by
          rw [← hcomp ψ hψ]; exact implemented_comp' hU hV' ψ hψ⟩
    · -- `Ψ r t' = Ψ s t' ∘ Ψ r s`
      have hV' : ∀ ψ : E, ‖ψ‖ = 1 → Ψ s t' (proj ψ) = proj (V ψ) := by
        simpa [min_eq_left hst, max_eq_right hst] using hV
      have hcomp : ∀ ψ : E, ‖ψ‖ = 1 → Ψ s t' (Ψ r s (proj ψ)) = Ψ r t' (proj ψ) :=
        fun ψ hψ => hΨ.map_comp r s t' hrs hst _ (isDensityOperator_proj hψ)
      constructor
      · rintro ⟨U, hU⟩
        exact ⟨U.trans V, fun ψ hψ => by
          rw [← hcomp ψ hψ]; exact implemented_comp' hU hV' ψ hψ⟩
      · rintro ⟨W, hW'⟩
        exact ⟨_, implemented_of_comp (hpure s hrs) hV' fun ψ hψ => by
          rw [hcomp ψ hψ]; exact hW' ψ hψ⟩
  have hf : IsLocallyConstant fun s => Imp (max s r) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have htend : Tendsto (fun s => max s r) (𝓝 x) (𝓝 (max x r)) :=
      (continuous_id.max continuous_const).tendsto x
    filter_upwards [htend.eventually (hloc _ (le_max_right x r))] with s hs
    exact propext (hs (le_max_right s r))
  have h' := hf.apply_eq_of_preconnectedSpace t r
  simp only [max_eq_left h, max_self] at h'
  change Imp t
  rw [h']
  exact ⟨LinearIsometryEquiv.refl ℂ E, fun ψ hψ => hΨ.map_self r _ (isDensityOperator_proj hψ)⟩

/-! ## Propagators on intervals -/

/-- `U` is a propagator of `Ψ` on `J`: every `U t` is unitary, `t ↦ U t x` is differentiable at
every `t ∈ J` for every `x`, and `U t₁ U t₀†` induces `Ψ t₀ t₁` on pure states for
`t₀ ≤ t₁` in `J`. -/
def IsPropagatorOn (Ψ : ℝ → ℝ → (E →L[ℂ] E) → E →L[ℂ] E) (J : Set ℝ) (U : ℝ → E →L[ℂ] E) :
    Prop :=
  (∀ t ∈ J, U t ∈ unitary (E →L[ℂ] E)) ∧
    (∀ t ∈ J, ∀ x, DifferentiableAt ℝ (fun s => U s x) t) ∧
    ∀ t₀ ∈ J, ∀ t₁ ∈ J, t₀ ≤ t₁ → ∀ ψ : E, ‖ψ‖ = 1 →
      Ψ t₀ t₁ (proj ψ) = proj ((U t₁ * star (U t₀)) ψ)

lemma IsPropagatorOn.mono {J J' : Set ℝ} {U : ℝ → E →L[ℂ] E} (h : IsPropagatorOn Ψ J U)
    (hJ : J' ⊆ J) : IsPropagatorOn Ψ J' U :=
  ⟨fun t ht => h.1 t (hJ ht), fun t ht => h.2.1 t (hJ ht),
    fun t₀ h₀ t₁ h₁ => h.2.2 t₀ (hJ h₀) t₁ (hJ h₁)⟩

lemma star_apply_mem_unitary {u : E →L[ℂ] E} (hu : u ∈ unitary (E →L[ℂ] E)) (x : E) :
    u (star u x) = x := by
  change (u * star u) x = x
  rw [Unitary.mul_star_self_of_mem hu]
  rfl

lemma apply_star_mem_unitary {u : E →L[ℂ] E} (hu : u ∈ unitary (E →L[ℂ] E)) (x : E) :
    star u (u x) = x := by
  change (star u * u) x = x
  rw [Unitary.star_mul_self_of_mem hu]
  rfl

lemma norm_apply_mem_unitary {u : E →L[ℂ] E} (hu : u ∈ unitary (E →L[ℂ] E)) {x : E}
    (hx : ‖x‖ = 1) : ‖u x‖ = 1 := by
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hu, hx]

/-- **Local propagators.** Near every time there is a propagator: with `r = τ - 1`, conjugate
`t ↦ Ψ r t` back to the identity at `τ` and choose the phases differentiably
(`exists_unitary_differentiableAt_apply`); a section `V` of `t ↦ Ψ r t` gives `Ψ t₀ t₁` by
`V t₁ V t₀†` through the composition law. -/
theorem exists_isPropagatorOn_ball (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ) (hd : EvDiffOp Ψ)
    (τ : ℝ) : ∃ ε > 0, ∃ U, IsPropagatorOn Ψ (Ioo (τ - ε) (τ + ε)) U := by
  set r := τ - 1
  have hrτ : r < τ := by simp [r]
  obtain ⟨W₀, hW₀⟩ := exists_unitary hΨ hI hrτ.le
  set w : E →L[ℂ] E := (W₀.toContinuousLinearEquiv : E →L[ℂ] E)
  have hw : w ∈ unitary (E →L[ℂ] E) := linearIsometryEquiv_mem_unitary W₀
  have hw' : star w ∈ unitary (E →L[ℂ] E) := Unitary.star_mem hw
  choose X hX using fun t => exists_unitary hΨ hI (le_max_right t r)
  let G : ℝ → (E →L[ℂ] E) → E →L[ℂ] E := fun t ρ => star w * Ψ r (max t r) ρ * w
  have hGp : ∀ t ρ, G t ρ = star w * Ψ r (max t r) ρ * star (star w) := fun t ρ => by
    rw [star_star]
  have hG : ∀ t, ∀ ψ : E, ‖ψ‖ = 1 → G t (rankOne ℂ ψ ψ) =
      rankOne ℂ (((X t).trans (Unitary.linearIsometryEquiv ⟨star w, hw'⟩)) ψ)
        (((X t).trans (Unitary.linearIsometryEquiv ⟨star w, hw'⟩)) ψ) := fun t ψ hψ => by
    rw [hGp, show rankOne ℂ ψ ψ = proj ψ from rfl, hX t ψ hψ,
      mul_proj_mul_star_of_mem_unitary hw']
    rfl
  have hG₀ : ∀ ψ : E, ‖ψ‖ = 1 → G τ (rankOne ℂ ψ ψ) = rankOne ℂ ψ ψ := fun ψ hψ => by
    rw [hGp, max_eq_left hrτ.le, show rankOne ℂ ψ ψ = proj ψ from rfl, hW₀ ψ hψ,
      mul_proj_mul_star_of_mem_unitary hw']
    change proj (star w (w ψ)) = proj ψ
    rw [apply_star_mem_unitary hw]
  have hGd : ∀ t, r < t → ∀ ψ : E, ‖ψ‖ = 1 →
      DifferentiableAt ℝ (fun s => G s (rankOne ℂ ψ ψ)) t := fun t ht ψ hψ => by
    have h1 : DifferentiableAt ℝ (fun s => Ψ r (max s r) (proj ψ)) t :=
      (hd r _ (isDensityOperator_proj hψ) t ht).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [max_eq_left (le_of_lt hs)]
    exact (h1.const_mul (star w)).mul_const w
  obtain ⟨S, hSu, -, hSΦ, -, hSd⟩ := exists_unitary_differentiableAt_apply
    (.of_forall fun t => ⟨_, hG t⟩) hG₀ (hGd τ hrτ)
  have hev : ∀ᶠ t in 𝓝 τ, r < t ∧ (∀ ψ : E, ‖ψ‖ = 1 →
      Ψ r t (proj ψ) = proj ((w * S t) ψ)) ∧
      ∀ x, DifferentiableAt ℝ (fun s => (w * S s) x) t := by
    filter_upwards [Ioi_mem_nhds hrτ, hSΦ, hSd] with t ht hSt hSdt
    have ht' : r < t := ht
    refine ⟨ht', fun ψ hψ => ?_, fun x => ?_⟩
    · have h := congrArg (fun A => w * A * star w) (hSt ψ hψ)
      simp only [G, max_eq_left ht'.le] at h
      rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hw, one_mul, mul_assoc,
        Unitary.mul_star_self_of_mem hw, mul_one] at h
      rw [h, show rankOne ℂ (S t ψ) (S t ψ) = proj (S t ψ) from rfl,
        mul_proj_mul_star_of_mem_unitary hw]
      rfl
    · exact (w.restrictScalars ℝ).differentiableAt.comp t
        (hSdt (fun ψ hψ => hGd t ht' ψ hψ) x)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hIoo : ∀ t ∈ Ioo (τ - ε) (τ + ε), t ∈ Metric.ball τ ε := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ε, hε, fun t => w * S t, fun t _ => mul_mem hw (hSu t),
    fun t ht x => (hball t (hIoo t ht)).2.2 x, fun t₀ h₀ t₁ h₁ h ψ hψ => ?_⟩
  obtain ⟨hr₀, hΨ₀, -⟩ := hball t₀ (hIoo t₀ h₀)
  obtain ⟨-, hΨ₁, -⟩ := hball t₁ (hIoo t₁ h₁)
  have hu₀ : w * S t₀ ∈ unitary (E →L[ℂ] E) := mul_mem hw (hSu t₀)
  set φ := star (w * S t₀) ψ
  have hφ : ‖φ‖ = 1 := norm_apply_mem_unitary (Unitary.star_mem hu₀) hψ
  have h0 : Ψ r t₀ (proj φ) = proj ψ := by
    rw [hΨ₀ φ hφ, star_apply_mem_unitary hu₀]
  rw [← h0, hΨ.map_comp r t₀ t₁ hr₀.le h _ (isDensityOperator_proj hφ), hΨ₁ φ hφ]
  rfl

/-! ## Uniqueness up to a phase and a constant unitary -/

/-- **Uniqueness.** Two propagators on the same set differ by a differentiable phase and a
constant unitary: `W t = c t • (V t * A)` with `A = V τ† W τ`. -/
theorem IsPropagatorOn.exists_eq_smul_mul {J : Set ℝ} {V W : ℝ → E →L[ℂ] E}
    (hV : IsPropagatorOn Ψ J V) (hW : IsPropagatorOn Ψ J W) {τ : ℝ} (hτ : τ ∈ J) :
    ∃ c : ℝ → ℂ, (∀ t ∈ J, ‖c t‖ = 1 ∧ DifferentiableAt ℝ c t) ∧
      star (V τ) * W τ ∈ unitary (E →L[ℂ] E) ∧
      ∀ t ∈ J, W t = c t • (V t * (star (V τ) * W τ)) := by
  set A := star (V τ) * W τ
  have hA : A ∈ unitary (E →L[ℂ] E) := mul_mem (Unitary.star_mem (hV.1 τ hτ)) (hW.1 τ hτ)
  -- `V t * A` and `W t` induce the same map on pure states.
  have hsame : ∀ t ∈ J, ∀ ψ : E, ‖ψ‖ = 1 → proj ((V t * A) ψ) = proj (W t ψ) := by
    intro t ht ψ hψ
    have hWτ : ‖W τ ψ‖ = 1 := norm_apply_mem_unitary (hW.1 τ hτ) hψ
    have hVA : (V t * A) ψ = (V t * star (V τ)) (W τ ψ) := rfl
    rcases le_total τ t with h | h
    · rw [hVA, ← hV.2.2 τ hτ t ht h _ hWτ, hW.2.2 τ hτ t ht h _ hWτ]
      change proj (W t (star (W τ) (W τ ψ))) = _
      rw [apply_star_mem_unitary (hW.1 τ hτ)]
    · -- both are sent to `proj (W τ ψ)` by `Ψ t τ`, which is induced by a unitary
      have hu : V τ * star (V t) ∈ unitary (E →L[ℂ] E) :=
        mul_mem (hV.1 τ hτ) (Unitary.star_mem (hV.1 t ht))
      have hWt : ‖W t ψ‖ = 1 := norm_apply_mem_unitary (hW.1 t ht) hψ
      have h1 := hV.2.2 t ht τ hτ h _ hWt
      rw [hW.2.2 t ht τ hτ h _ hWt] at h1
      have e1 : (W τ * star (W t)) (W t ψ) = W τ ψ := by
        change W τ (star (W t) (W t ψ)) = _
        rw [apply_star_mem_unitary (hW.1 t ht)]
      have e2 : (V τ * star (V t)) ((V t * A) ψ) = W τ ψ := by
        change V τ (star (V t) (V t (star (V τ) (W τ ψ)))) = _
        rw [apply_star_mem_unitary (hV.1 t ht), star_apply_mem_unitary (hV.1 τ hτ)]
      rw [e1] at h1
      have k : ∀ a, star (V τ * star (V t)) * proj ((V τ * star (V t)) a) *
          star (star (V τ * star (V t))) = proj a := fun a => by
        rw [mul_proj_mul_star_of_mem_unitary (Unitary.star_mem hu), apply_star_mem_unitary hu]
      rw [← k ((V t * A) ψ), ← k (W t ψ), e2, ← h1]
  by_cases hE : ∃ e : E, ‖e‖ = 1
  swap
  · have h0 : ∀ x : E, x = 0 := fun x => by
      by_contra hx
      exact hE ⟨(‖x‖⁻¹ : ℂ) • x, by simpa using norm_smul_inv_norm (𝕜 := ℂ) hx⟩
    refine ⟨fun _ => 1, fun _ _ => ⟨by simp, differentiableAt_const _⟩, hA, fun t _ => ?_⟩
    ext x
    simp [h0 x]
  obtain ⟨e, he⟩ := hE
  refine ⟨fun t => ⟪(V t * A) e, W t e⟫_ℂ, fun t ht => ⟨?_, ?_⟩, hA, fun t ht => ?_⟩
  · have h := eq_inner_smul_of_proj_eq (mul_mem (hV.1 t ht) hA) (hW.1 t ht)
      (hsame t ht) he
    have h2 := congrArg (fun X : E →L[ℂ] E => ‖X e‖) h
    simp only [smul_apply, norm_smul] at h2
    rwa [norm_apply_mem_unitary (hW.1 t ht) he,
      norm_apply_mem_unitary (mul_mem (hV.1 t ht) hA) he, mul_one, eq_comm] at h2
  · exact (hV.2.1 t ht (A e)).inner ℂ (hW.2.1 t ht e)
  · exact eq_inner_smul_of_proj_eq (mul_mem (hV.1 t ht) hA) (hW.1 t ht) (hsame t ht) he

/-- A propagator times a differentiable phase and a constant unitary on the right is a
propagator. -/
lemma IsPropagatorOn.smul_mul {J : Set ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsPropagatorOn Ψ J U)
    {l : ℝ → ℂ} (hl : ∀ t ∈ J, ‖l t‖ = 1 ∧ DifferentiableAt ℝ l t) {A : E →L[ℂ] E}
    (hA : A ∈ unitary (E →L[ℂ] E)) : IsPropagatorOn Ψ J fun t => l t • (U t * A) := by
  refine ⟨fun t ht => smul_mem_unitary (hl t ht).1 (mul_mem (hU.1 t ht) hA),
    fun t ht x => (hl t ht).2.smul (hU.2.1 t ht (A x)), fun t₀ h₀ t₁ h₁ h ψ hψ => ?_⟩
  rw [hU.2.2 t₀ h₀ t₁ h₁ h ψ hψ]
  have : (l t₁ • (U t₁ * A)) * star (l t₀ • (U t₀ * A)) =
      (l t₁ * star (l t₀)) • (U t₁ * star (U t₀)) := by
    rw [star_smul, smul_mul_smul_comm, star_mul, ← mul_assoc, mul_assoc (U t₁),
      Unitary.mul_star_self_of_mem hA, mul_one]
  rw [this, smul_apply, proj_smul, norm_mul, norm_star, (hl t₁ h₁).1,
    (hl t₀ h₀).1]
  simp

/-- **Switching propagators at a time `s`** where they agree near `s`. -/
lemma IsPropagatorOn.piecewise (hΨ : IsEvolutionOp Ψ) {a b c d s : ℝ} {V W : ℝ → E →L[ℂ] E}
    (hV : IsPropagatorOn Ψ (Ioo a b) V) (hW : IsPropagatorOn Ψ (Ioo c d) W)
    (has : a < s) (hsb : s < b) (hcs : c < s) (hsd : s < d) (hVW : V =ᶠ[𝓝 s] W) :
    IsPropagatorOn Ψ (Ioo a d) fun t => if t ≤ s then V t else W t := by
  have hl : ∀ t ∈ Ioo a d, t ≤ s → t ∈ Ioo a b := fun t ht h => ⟨ht.1, h.trans_lt hsb⟩
  have hr : ∀ t ∈ Ioo a d, ¬t ≤ s → t ∈ Ioo c d := fun t ht h =>
    ⟨hcs.trans (not_le.mp h), ht.2⟩
  have hVs : V s = W s := hVW.eq_of_nhds
  refine ⟨fun t ht => ?_, fun t ht x => ?_, fun t₀ h₀ t₁ h₁ h ψ hψ => ?_⟩
  · by_cases h : t ≤ s
    · simpa [h] using hV.1 t (hl t ht h)
    · simpa [h] using hW.1 t (hr t ht h)
  · rcases lt_trichotomy t s with h | rfl | h
    · refine (hV.2.1 t (hl t ht h.le) x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [le_of_lt (show u < s from hu)]
    · refine (hV.2.1 t (hl t ht le_rfl) x).congr_of_eventuallyEq ?_
      filter_upwards [hVW] with u hu
      by_cases h : u ≤ t
      · simp [h]
      · simp [h, hu]
    · refine (hW.2.1 t (hr t ht (not_le.mpr h)) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp [not_le.mpr (show s < u from hu)]
  · by_cases h₀s : t₀ ≤ s <;> by_cases h₁s : t₁ ≤ s
    · simpa [h₀s, h₁s] using hV.2.2 t₀ (hl t₀ h₀ h₀s) t₁ (hl t₁ h₁ h₁s) h ψ hψ
    · simp only [h₀s, h₁s, ↓reduceIte]
      have hu₀ : V s * star (V t₀) ∈ unitary (E →L[ℂ] E) :=
        mul_mem (hV.1 s ⟨has, hsb⟩) (Unitary.star_mem (hV.1 t₀ (hl t₀ h₀ h₀s)))
      have hφ : ‖(V s * star (V t₀)) ψ‖ = 1 := norm_apply_mem_unitary hu₀ hψ
      rw [← hΨ.map_comp t₀ s t₁ h₀s (not_le.mp h₁s).le _ (isDensityOperator_proj hψ),
        hV.2.2 t₀ (hl t₀ h₀ h₀s) s ⟨has, hsb⟩ h₀s ψ hψ,
        hW.2.2 s ⟨hcs, hsd⟩ t₁ (hr t₁ h₁ h₁s) (not_le.mp h₁s).le _ hφ, ← hVs]
      change proj (W t₁ (star (V s) (V s (star (V t₀) ψ)))) = _
      rw [apply_star_mem_unitary (hV.1 s ⟨has, hsb⟩)]
      rfl
    · exact absurd (h.trans h₁s) h₀s
    · simpa [h₀s, h₁s] using hW.2.2 t₀ (hr t₀ h₀ h₀s) t₁ (hr t₁ h₁ h₁s) h ψ hψ

/-! ## Gluing -/

lemma star_smul_smul_mul_mul_star {c : ℂ} (hc : ‖c‖ = 1) {A : E →L[ℂ] E}
    (hA : A ∈ unitary (E →L[ℂ] E)) (X : E →L[ℂ] E) : star c • ((c • (X * A)) * star A) = X := by
  have h : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    simp
  rw [smul_mul_assoc, smul_smul, h, one_smul, mul_assoc, Unitary.mul_star_self_of_mem hA, mul_one]

/-- **Gluing two overlapping propagators**, the left one on `(a, b)` and the right one on
`(c, d)`, `a ≤ c < b ≤ d`. On the overlap the right one is the left one times a differentiable
phase and a constant unitary; extend the phase from a compact interval of the overlap to `ℝ`
(`Complex.exists_unit_extend`), correct the right propagator by it, and switch at the middle. -/
theorem IsPropagatorOn.glue_right (hΨ : IsEvolutionOp Ψ) {a b c d : ℝ} {V W : ℝ → E →L[ℂ] E}
    (hV : IsPropagatorOn Ψ (Ioo a b) V) (hW : IsPropagatorOn Ψ (Ioo c d) W) (hac : a ≤ c)
    (hcb : c < b) (hbd : b ≤ d) : ∃ U, IsPropagatorOn Ψ (Ioo a d) U := by
  set s₁ := c + (b - c) / 4
  set s := c + (b - c) / 2
  set s₂ := c + 3 * (b - c) / 4
  have h1 : c < s₁ := by simp only [s₁]; linarith
  have h2 : s₁ < s := by simp only [s₁, s]; linarith
  have h3 : s < s₂ := by simp only [s, s₂]; linarith
  have h4 : s₂ < b := by simp only [s₂]; linarith
  have hJ : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo_left hac
  have hJ' : Ioo c b ⊆ Ioo c d := Ioo_subset_Ioo_right hbd
  obtain ⟨φ, hφ, hA, hWV⟩ := IsPropagatorOn.exists_eq_smul_mul (hV.mono hJ) (hW.mono hJ')
    (τ := s) ⟨by linarith, by linarith⟩
  obtain ⟨l, hl, hlφ⟩ := Complex.exists_unit_extend isOpen_Ioo (fun t ht => (hφ t ht).1)
    (fun t ht => (hφ t ht).2) (h2.trans h3).le
    (Icc_subset_Ioo (by linarith) (by linarith))
  set A := star (V s) * W s
  have hl' : ∀ t ∈ Ioo c d, ‖star (l t)‖ = 1 ∧ DifferentiableAt ℝ (fun u => star (l u)) t :=
    fun t _ => ⟨by rw [norm_star, (hl t).1], (hl t).2.star⟩
  have hW' := hW.smul_mul hl' (Unitary.star_mem hA)
  refine ⟨_, hV.piecewise hΨ hW' (s := s) (by linarith) (by linarith) (by linarith)
    (by linarith) ?_⟩
  filter_upwards [Ioo_mem_nhds h2 h3] with t ht
  have htI : t ∈ Icc s₁ s₂ := ⟨ht.1.le, ht.2.le⟩
  have htJ : t ∈ Ioo c b := ⟨h1.trans ht.1, ht.2.trans h4⟩
  change V t = star (l t) • (W t * star A)
  rw [hWV t htJ, hlφ htI, star_smul_smul_mul_mul_star (hφ t htJ).1 hA]

/-- **Gluing two overlapping propagators** on open intervals. -/
theorem IsPropagatorOn.glue (hΨ : IsEvolutionOp Ψ) {a b c d : ℝ} {V W : ℝ → E →L[ℂ] E}
    (hV : IsPropagatorOn Ψ (Ioo a b) V) (hW : IsPropagatorOn Ψ (Ioo c d) W) (hcb : c < b)
    (had : a < d) : ∃ U, IsPropagatorOn Ψ (Ioo (min a c) (max b d)) U := by
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]
    rcases le_total d b with hdb | hbd
    · exact ⟨V, by rwa [max_eq_left hdb]⟩
    · rw [max_eq_right hbd]
      exact hV.glue_right hΨ hW hac hcb hbd
  · rw [min_eq_right hca]
    rcases le_total b d with hbd | hdb
    · exact ⟨W, by rwa [max_eq_right hbd]⟩
    · rw [max_eq_left hdb]
      exact hW.glue_right hΨ hV hca had hdb

/-- **A propagator on any bounded interval.** The set of `t` such that some propagator lives on
an open interval containing `0` and `t` is open, and closed because a local propagator near a
limit point can be glued to it; so it is all of `ℝ`. -/
theorem exists_isPropagatorOn_Ioo (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ) (hd : EvDiffOp Ψ)
    (T : ℝ) : ∃ U, IsPropagatorOn Ψ (Ioo (-T) T) U := by
  let D : Set ℝ := {t | ∃ a b U, a < min 0 t ∧ max 0 t < b ∧ IsPropagatorOn Ψ (Ioo a b) U}
  have hDo : IsOpen D := isOpen_iff_forall_mem_open.mpr fun t ⟨a, b, U, ha, hb, hU⟩ => by
    have h1 : IsOpen {u : ℝ | a < min 0 u} :=
      isOpen_lt continuous_const (continuous_const.min continuous_id)
    have h2 : IsOpen {u : ℝ | max 0 u < b} :=
      isOpen_lt (continuous_const.max continuous_id) continuous_const
    exact ⟨{u | a < min 0 u} ∩ {u | max 0 u < b}, fun u hu => ⟨a, b, U, hu.1, hu.2, hU⟩,
      h1.inter h2, ha, hb⟩
  have hDc : IsClosed D := isClosed_of_closure_subset fun t ht => by
    obtain ⟨ε, hε, W, hW⟩ := exists_isPropagatorOn_ball hΨ hI hd t
    obtain ⟨s, ⟨a, b, V, ha, hb, hV⟩, hst⟩ := Metric.mem_closure_iff.mp ht ε hε
    rw [Real.dist_eq, abs_lt] at hst
    have has : a < s := ha.trans_le (min_le_right _ _)
    have hsb : s < b := (le_max_right _ _).trans_lt hb
    obtain ⟨U, hU⟩ := hV.glue hΨ hW (by linarith) (by linarith)
    refine ⟨_, _, U, ?_, ?_, hU⟩
    · exact lt_min ((min_le_left _ _).trans_lt (ha.trans_le (min_le_left _ _)))
        ((min_le_right _ _).trans_lt (by linarith))
    · exact max_lt ((hb.trans_le' (le_max_left _ _)).trans_le (le_max_left _ _))
        ((by linarith : t < t + ε).trans_le (le_max_right _ _))
  have h0 : (0 : ℝ) ∈ D := by
    obtain ⟨ε, hε, U, hU⟩ := exists_isPropagatorOn_ball hΨ hI hd 0
    exact ⟨-ε, ε, U, by simpa using hε, by simpa using hε, by simpa using hU⟩
  have hD : D = univ := IsClopen.eq_univ ⟨hDc, hDo⟩ ⟨0, h0⟩
  obtain ⟨a₁, b₁, V₁, ha₁, hb₁, hV₁⟩ : |T| ∈ D := hD ▸ mem_univ _
  obtain ⟨a₂, b₂, V₂, ha₂, hb₂, hV₂⟩ : -|T| ∈ D := hD ▸ mem_univ _
  have k₁ := min_le_left 0 |T|
  have k₂ := le_max_right 0 |T|
  have k₃ := min_le_right 0 (-|T|)
  have k₄ := le_max_left 0 (-|T|)
  have k₅ := min_le_left 0 (-|T|)
  have k₆ := le_max_left 0 |T|
  obtain ⟨U, hU⟩ := hV₂.glue hΨ hV₁ (by linarith) (by linarith)
  refine ⟨U, hU.mono (Ioo_subset_Ioo ?_ ?_)⟩
  · have := le_abs_self T
    exact (min_le_left _ _).trans (by linarith)
  · have := le_abs_self T
    exact le_trans (by linarith) (le_max_right _ _)

/-- **A propagator on all of `ℝ`**, with `U 0 = 1`. Propagators on `(-(n+1), n+1)` are corrected
one after the other, by a phase extended from `[-n, n]` (`Complex.exists_unit_extend`) and a
constant unitary, to agree on `[-n, n]` with the previous one; the limit is a propagator on `ℝ`.
Finally `U t U 0†` is normalized at `0`. -/
theorem exists_isPropagatorOn_univ (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ) (hd : EvDiffOp Ψ) :
    ∃ U, IsPropagatorOn Ψ univ U ∧ U 0 = 1 := by
  let J : ℕ → Set ℝ := fun n => Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hJ : ∀ (n : ℕ) (t : ℝ), |t| ≤ n → t ∈ J n := fun n t ht => by
    rw [abs_le] at ht
    exact ⟨by linarith, by linarith⟩
  have step : ∀ (n : ℕ) (Q : ℝ → E →L[ℂ] E), IsPropagatorOn Ψ (J n) Q →
      ∃ Q', IsPropagatorOn Ψ (J (n + 1)) Q' ∧ ∀ t ∈ Icc (-(n : ℝ)) n, Q' t = Q t := by
    intro n Q hQ
    obtain ⟨P, hP⟩ := exists_isPropagatorOn_Ioo hΨ hI hd (((n + 1 : ℕ) : ℝ) + 1)
    have hsub : J n ⊆ J (n + 1) := Ioo_subset_Ioo (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨φ, hφ, hA, hPQ⟩ := IsPropagatorOn.exists_eq_smul_mul hQ (hP.mono hsub) (τ := 0)
      (hJ n 0 (by simp))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨l, hl, hlφ⟩ := Complex.exists_unit_extend isOpen_Ioo (fun t ht => (hφ t ht).1)
      (fun t ht => (hφ t ht).2) (s₁ := -(n : ℝ)) (s₂ := n) (by linarith)
      (Icc_subset_Ioo (by linarith) (by linarith))
    refine ⟨fun t => star (l t) • (P t * star (star (Q 0) * P 0)),
      hP.smul_mul (fun t _ => ⟨by rw [norm_star, (hl t).1], (hl t).2.star⟩)
        (Unitary.star_mem hA), fun t ht => ?_⟩
    have htJ : t ∈ J n := Icc_subset_Ioo (by linarith) (by linarith) ht
    change star (l t) • (P t * star (star (Q 0) * P 0)) = Q t
    rw [hPQ t htJ, hlφ ht, star_smul_smul_mul_mul_star (hφ t htJ).1 hA]
  choose! next hnext using step
  obtain ⟨P₀, hP₀⟩ := exists_isPropagatorOn_Ioo hΨ hI hd (((0 : ℕ) : ℝ) + 1)
  let seq : ℕ → ℝ → E →L[ℂ] E := fun n => Nat.rec P₀ (fun k Q => next k Q) n
  have hseq : ∀ n, IsPropagatorOn Ψ (J n) (seq n) := by
    intro n
    induction n with
    | zero => exact hP₀
    | succ k ih => exact (hnext k (seq k) ih).1
  have hseq1 : ∀ (k : ℕ), ∀ t ∈ Icc (-(k : ℝ)) k, seq (k + 1) t = seq k t :=
    fun k => (hnext k (seq k) (hseq k)).2
  have hagree : ∀ n m : ℕ, n ≤ m → ∀ t : ℝ, |t| ≤ n → seq m t = seq n t := by
    intro n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_le] at ht
      rw [hseq1 k t ⟨by linarith, by linarith⟩, ih]
  let N : ℝ → ℕ := fun t => ⌈|t|⌉₊
  have hN : ∀ t, |t| ≤ N t := fun t => Nat.le_ceil _
  have hUn : ∀ (n : ℕ) (t : ℝ), |t| ≤ n → seq (N t) t = seq n t := fun n t ht => by
    rcases le_total (N t) n with h | h
    · exact (hagree (N t) n h t (hN t)).symm
    · exact hagree n (N t) h t ht
  let U : ℝ → E →L[ℂ] E := fun t => seq (N t) t
  have hU : IsPropagatorOn Ψ univ U := by
    refine ⟨fun t _ => (hseq (N t)).1 t (hJ _ t (hN t)), fun t _ x => ?_,
      fun t₀ _ t₁ _ h ψ hψ => ?_⟩
    · have ht : |t| < ((N t + 1 : ℕ) : ℝ) := by
        have := hN t
        push_cast
        linarith
      refine ((hseq (N t + 1)).2.1 t (hJ _ t ht.le) x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
      exact congrArg (fun X : E →L[ℂ] E => X x) (hUn _ u (le_of_lt hu))
    · set n := max (N t₀) (N t₁)
      have h₀ : |t₀| ≤ n := (hN t₀).trans (by exact_mod_cast le_max_left _ _)
      have h₁ : |t₁| ≤ n := (hN t₁).trans (by exact_mod_cast le_max_right _ _)
      change Ψ t₀ t₁ (proj ψ) = proj ((seq (N t₁) t₁ * star (seq (N t₀) t₀)) ψ)
      rw [hUn n t₀ h₀, hUn n t₁ h₁]
      exact (hseq n).2.2 t₀ (hJ n t₀ h₀) t₁ (hJ n t₁ h₁) h ψ hψ
  have hu0 := hU.1 0 (mem_univ _)
  refine ⟨fun t => (1 : ℂ) • (U t * star (U 0)),
    hU.smul_mul (fun _ _ => ⟨by simp, differentiableAt_const _⟩) (Unitary.star_mem hu0), ?_⟩
  simp only [one_smul]
  exact Unitary.mul_star_self_of_mem hu0

/-! ## Theorem 2 at every time -/

/-- **Theorem 2 (⇐) at every time, in any dimension.** Under DR-INFO with a reconstructed past
and EVDIFF, one family of unitaries `U t` with `U 0 = 1` solves the Schrödinger equation on every
state at every time, with bounded self-adjoint `H(t) = iħ U'(t) U(t)†`, and `Ψ t₀ t₁` is
conjugation by `U t₁ U t₀†`. -/
theorem drSceqStrong_of_drInfoPast_of_evDiffOp (hΨ : IsEvolutionOp Ψ) (hI : DrInfoPast Ψ)
    (hd : EvDiffOp Ψ) {ħ : ℝ} (hħ : ħ ≠ 0) : DrSceqStrong ħ Ψ := by
  obtain ⟨U, hU, hU₀⟩ := exists_isPropagatorOn_univ hΨ hI hd
  have hu : ∀ t, U t ∈ unitary (E →L[ℂ] E) := fun t => hU.1 t (mem_univ _)
  have hH : ∀ t, ∃ H : E →L[ℂ] E, IsSelfAdjoint H ∧
      ∀ ψ, HasDerivAt (fun s => U s ψ) ((Complex.I * ħ)⁻¹ • H (U t ψ)) t := by
    intro t
    obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_hasDerivAt_apply (hU.2.1 t (mem_univ _))
    have hY : ∀ x, HasDerivAt (fun s => (U s * star (U t)) x) ((A * star (U t)) x) t :=
      fun x => hA (star (U t) x)
    obtain ⟨H, hHsa, hB⟩ := exists_hamiltonian_of_star_eq_neg
      (star_eq_neg_of_hasDerivAt_apply_of_mem_unitary
        (fun s => mul_mem (hu s) (Unitary.star_mem (hu t))) (Unitary.mul_star_self_of_mem (hu t))
        hY) hħ
    refine ⟨H, hHsa, fun ψ => ?_⟩
    have h := hA ψ
    have e : A ψ = (A * star (U t)) (U t ψ) := by
      change A ψ = A (star (U t) (U t ψ))
      rw [apply_star_mem_unitary (hu t)]
    rwa [e, hB] at h
  choose H hHsa hHd using hH
  refine ⟨H, U, hHsa, hu, hU₀, hHd, fun t₀ t₁ h ρ hρ => ?_⟩
  have hW : U t₁ * star (U t₀) ∈ unitary (E →L[ℂ] E) := mul_mem (hu t₁) (Unitary.star_mem (hu t₀))
  have hpure : ∀ ψ : E, ‖ψ‖ = 1 →
      Ψ t₀ t₁ (proj ψ) = proj (Unitary.linearIsometryEquiv ⟨_, hW⟩ ψ) :=
    fun ψ hψ => hU.2.2 t₀ (mem_univ _) t₁ (mem_univ _) h ψ hψ
  rw [(affineOnDensityOperators_of_map_mix (hΨ.isDensityOperator t₀ t₁ h)
    (hΨ.map_mix t₀ t₁ h)).eq_conjOp (hΨ.isDensityOperator t₀ t₁ h) hpure hρ]
  exact (mul_mul_star_eq_conjOp ⟨_, hW⟩ ρ).symm

/-- Conjugation by a strongly differentiable family of unitaries is differentiable in operator
norm on density operators: with `ρ = R²`, `R = √ρ` compact,
`U s ρ U s† = (U s R)(U s R)†` and `s ↦ U s R` is norm-differentiable
(`ContinuousLinearMap.hasDerivAt_comp_of_isCompactOperator`). -/
theorem differentiableAt_conj {U : ℝ → E →L[ℂ] E} {t : ℝ}
    (hU : ∀ x, DifferentiableAt ℝ (fun s => U s x) t) {ρ : E →L[ℂ] E}
    (hρ : IsDensityOperator ρ) : DifferentiableAt ℝ (fun s => U s * ρ * star (U s)) t := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_hasDerivAt_apply hU
  set R := CFC.sqrt ρ
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hRsa : IsSelfAdjoint R := (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have hRc : IsCompactOperator R := by
    have h := (PhyslibAlpha.ProbabilisticTheory.isHilbertSchmidt_sqrt_abs_of_isTraceClass
      hρ.isTraceClass).isCompactOperator
    rwa [CFC.abs_of_nonneg ρ hρ.nonneg] at h
  have hX := ContinuousLinearMap.hasDerivAt_comp_of_isCompactOperator hA hRc
  have hprod := hX.mul hX.star
  refine hprod.differentiableAt.congr_of_eventuallyEq (.of_forall fun s => ?_)
  change U s * ρ * star (U s) = U s * R * star (U s * R)
  rw [star_mul, hRsa.star_eq, ← hRR]
  simp only [mul_assoc]

/-- **Theorem 2 (⇒) at every time, in any dimension.** Conjugation by unitaries preserves the
entropy and has the reconstructed past `W† ρ W`, and is differentiable in operator norm
(`differentiableAt_conj`). -/
theorem drInfoPast_and_evDiffOp_of_drSceqStrong {ħ : ℝ} (h : DrSceqStrong ħ Ψ) :
    DrInfoPast Ψ ∧ EvDiffOp Ψ := by
  obtain ⟨H, U, -, hu, -, hd, hΨU⟩ := h
  have hW : ∀ t₀ t₁, U t₁ * star (U t₀) ∈ unitary (E →L[ℂ] E) := fun t₀ t₁ =>
    mul_mem (hu t₁) (Unitary.star_mem (hu t₀))
  refine ⟨fun t₀ t₁ h => ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩, fun r ρ hρ t ht => ?_⟩
  · rw [hΨU t₀ t₁ h ρ hρ]
    exact hρ.vonNeumannEntropy_conj (Unitary.star_mul_self_of_mem (hW t₀ t₁))
  · set W := U t₁ * star (U t₀)
    have hσ : IsDensityOperator (star W * ρ * star (star W)) :=
      hρ.conj (by rw [star_star]; exact Unitary.mul_star_self_of_mem (hW t₀ t₁))
    refine ⟨_, hσ, ?_⟩
    rw [hΨU t₀ t₁ h _ hσ]
    change W * (star W * ρ * star (star W)) * star W = ρ
    rw [show W * (star W * ρ * star (star W)) * star W = (W * star W) * ρ * (W * star W) by
      simp only [star_star, mul_assoc], Unitary.mul_star_self_of_mem (hW t₀ t₁), one_mul, mul_one]
  · have hd' : ∀ x, DifferentiableAt ℝ (fun s => (U s * star (U r)) x) t := fun x =>
      (hd t (star (U r) x)).differentiableAt
    refine (differentiableAt_conj hd' hρ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hΨU r s (le_of_lt hs) ρ hρ

/-- **Theorem 2 at every time, in any dimension**: over a two-parameter evolution, DR-SCEQ with a
time-dependent bounded Hamiltonian and strong derivatives is equivalent to DR-INFO with a
reconstructed past plus EVDIFF. -/
theorem drSceqStrong_iff (hΨ : IsEvolutionOp Ψ) {ħ : ℝ} (hħ : ħ ≠ 0) :
    DrSceqStrong ħ Ψ ↔ DrInfoPast Ψ ∧ EvDiffOp Ψ :=
  ⟨drInfoPast_and_evDiffOp_of_drSceqStrong,
    fun h => drSceqStrong_of_drInfoPast_of_evDiffOp hΨ h.1 h.2 hħ⟩

end UnitaryEntropy.EveryTimeInfinite
