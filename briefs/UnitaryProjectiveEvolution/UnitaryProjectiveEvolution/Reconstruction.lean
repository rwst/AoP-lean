/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

/-
Unitary evolution as infinitesimal projective processes: reconstruction through branches.
Technical brief by G. Carcassi for the Assumptions of Physics collaboration,
https://assumptionsofphysics.org/resources/briefs

DR-PROJ asks that "the probabilities of the predicted and reconstructed state sequences tend to
one", and the proof of DR-PROJ ⇒ DR-UNIT needs that "every pure future state reconstructs a unique
pure initial state". `DrProj` and `DrProjSub` state reconstruction through the limits:
`Φ' t (Φ t P) = P` and `Φ t (Φ' t P) = P` on pure states. Here reconstruction is stated through
branches, as in the brief: from the predicted state `Φ t P`, a branch of the reconstruction
process has probability tending to one and ends at `P`, and the same with prediction and
reconstruction exchanged. A certain branch ends at the limit, so the two forms agree. Setting as
in `InfiniteDimensional` and `Subdivision`.

* `eq_of_tendsto_isBranch`  **a certain branch ends at the limit**: if `(Ψ (t / n))ⁿ P → Φ t P`
  and branches of `n` steps of `Ψ (t / n)` from `P` have probability tending to one and final
  states converging to `R`, then `R = Φ t P`. The unconditioned output is within `2 (1 - w)` of
  the branch's final state;
* `PerfectReconstruction`  from the predicted state `Φ P` of every pure `P`, a branch of the
  reconstruction process has probability tending to one and ends at `P` in the limit;
* `perfectReconstruction_iff`  for two limits over subdivisions, perfect reconstruction is
  `Φ' t (Φ t P) = P` on pure states;
* `DrProjBranch`  DR-PROJ with limits over subdivisions and reconstruction through branches, in
  both orders;
* `drProjSub_iff_drProjBranch`, `drUnit_iff_drProjBranch`  the two forms of reconstruction agree,
  and **Theorem 18** holds with reconstruction through branches: DR-UNIT ⇔ DR-PROJ.
-/

public import UnitaryProjectiveEvolution.Subdivision

@[expose] public noncomputable section

namespace UnitaryProjectiveEvolution.InfiniteDimensional

open Filter QuantumMechanics QuantumMechanics.Wigner SchroedingerEvolution.InfiniteDimensional
open scoped Topology ENNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Φ Φ' Ψ Ψ' : ℝ → (E →L[ℂ] E) → E →L[ℂ] E}

/-! ## A certain branch ends at the limit -/

/-- **A certain branch ends at the limit.** If `(Ψ (t / n))ⁿ P → Φ t P` in trace norm, and for all
large `n` a branch of `n` steps of `Ψ (t / n)` from `P` has probability tending to one and final
state tending to `R`, then `R = Φ t P`: the unconditioned output `(Ψ (t / n))ⁿ P` is within
`2 (1 - w)` of the branch's final state. -/
theorem eq_of_tendsto_isBranch (hΨ : ∀ τ > 0, IsStateAdaptiveProjective (Ψ τ)) {t : ℝ}
    (ht : 0 < t) {P R : E →L[ℂ] E}
    (hlim : Tendsto (fun n : ℕ => traceENorm ((Ψ (t / n))^[n] P - Φ t P)) atTop (𝓝 0))
    {Q : ℕ → ℕ → E →L[ℂ] E} {p : ℕ → ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, Q n 0 = P ∧ IsBranch (Ψ (t / n)) n (Q n) (p n))
    (hw : Tendsto (fun n => ∏ k ∈ Finset.range n, p n k) atTop (𝓝 1))
    (hR : Tendsto (fun n => traceENorm (Q n n - R)) atTop (𝓝 0)) : Φ t P = R := by
  have h2 : Tendsto (fun n => ENNReal.ofReal (2 * (1 - ∏ k ∈ Finset.range n, p n k))) atTop
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).const_mul 2)
  have hsum := h2.add hR
  rw [add_zero] at hsum
  refine eq_of_tendsto_traceENorm hlim (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_)
  filter_upwards [hb, eventually_gt_atTop 0] with n ⟨h0, hn⟩ hpos
  have hd := traceENorm_iterate_sub_le_of_isBranch (hΨ _ (by positivity)) hn
  rw [h0] at hd
  exact (traceENorm_sub_le _ (Q n n) _).trans (add_le_add hd le_rfl)

/-- With the limit over subdivisions, a certain predicted branch ends at `Φ t P`. -/
theorem IsSubdivisionProjectiveLimit.eq_of_tendsto_isBranch (h : IsSubdivisionProjectiveLimit Φ Ψ)
    {t : ℝ} (ht : 0 < t) {P R : E →L[ℂ] E} (hP : IsDensityOperator P)
    {Q : ℕ → ℕ → E →L[ℂ] E} {p : ℕ → ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, Q n 0 = P ∧ IsBranch (Ψ (t / n)) n (Q n) (p n))
    (hw : Tendsto (fun n => ∏ k ∈ Finset.range n, p n k) atTop (𝓝 1))
    (hR : Tendsto (fun n => traceENorm (Q n n - R)) atTop (𝓝 0)) : Φ t P = R :=
  InfiniteDimensional.eq_of_tendsto_isBranch h.stateAdaptive ht
    (h.subdivision.tendsto_iterate ht hP) hb hw hR

/-! ## Reconstruction through branches -/

/-- Perfect reconstruction over the elapsed time `t`: from the predicted state `Φ P` of every pure
state `P` there is, for all large `n`, a branch of `n` steps of the reconstruction process of
duration `t / n`, whose probability tends to one and whose final state tends to `P` in trace
norm. -/
def PerfectReconstruction (Φ : (E →L[ℂ] E) → E →L[ℂ] E) (Ψ' : ℝ → (E →L[ℂ] E) → E →L[ℂ] E)
    (t : ℝ) : Prop :=
  ∀ P, IsPure P → ∃ (Q : ℕ → ℕ → E →L[ℂ] E) (p : ℕ → ℕ → ℝ),
    (∀ᶠ n in atTop, Q n 0 = Φ P ∧ IsBranch (Ψ' (t / n)) n (Q n) (p n)) ∧
    Tendsto (fun n => ∏ k ∈ Finset.range n, p n k) atTop (𝓝 1) ∧
    Tendsto (fun n => traceENorm (Q n n - P)) atTop (𝓝 0)

/-- For two limits over subdivisions, perfect reconstruction through branches is reconstruction
through the limits: `Φ' t (Φ t P) = P` for every pure `P`. Both directions are the certain branch
ending at the limit; the converse takes the predicted branch of `Ψ'` from the pure state
`Φ t P`. -/
theorem perfectReconstruction_iff (hΨ : IsSubdivisionProjectiveLimit Φ Ψ)
    (hΨ' : IsSubdivisionProjectiveLimit Φ' Ψ') {t : ℝ} (ht : 0 < t) :
    PerfectReconstruction (Φ t) Ψ' t ↔ ∀ P, IsPure P → Φ' t (Φ t P) = P := by
  refine ⟨fun h P hP => ?_, fun h P hP => ?_⟩
  · obtain ⟨Q, p, hb, hw, hR⟩ := h P hP
    exact hΨ'.eq_of_tendsto_isBranch ht
      (isDensityOperator_of_isPure (hΨ.isProjectiveLimit.isPure ht hP)) hb hw hR
  · have hP' := hΨ.isProjectiveLimit.isPure ht hP
    obtain ⟨Q, p, R, hb, hw, hR⟩ := hΨ'.prediction t ht _ hP'
    have hRP : R = P :=
      (hΨ'.eq_of_tendsto_isBranch ht (isDensityOperator_of_isPure hP') hb hw hR).symm.trans
        (h P hP)
    exact ⟨Q, p, hb, hw, hRP ▸ hR⟩

/-- **DR-PROJ** with limits over subdivisions and reconstruction through branches: the evolution
is a limit over subdivisions with perfect prediction, and a second such limit, the
reconstruction, has perfect reconstruction from every predicted state; the same holds with
prediction and reconstruction exchanged. -/
def DrProjBranch (Φ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∃ Ψ, IsSubdivisionProjectiveLimit Φ Ψ ∧ ∃ Φ' Ψ', IsSubdivisionProjectiveLimit Φ' Ψ' ∧
    ∀ t > 0, PerfectReconstruction (Φ t) Ψ' t ∧ PerfectReconstruction (Φ' t) Ψ t

/-- Reconstruction through branches and through the limits agree. -/
theorem drProjSub_iff_drProjBranch : DrProjSub Φ ↔ DrProjBranch Φ := by
  refine ⟨fun ⟨Ψ, hΨ, Φ', Ψ', hΨ', hinv⟩ => ⟨Ψ, hΨ, Φ', Ψ', hΨ', fun t ht => ⟨?_, ?_⟩⟩,
    fun ⟨Ψ, hΨ, Φ', Ψ', hΨ', hrec⟩ => ⟨Ψ, hΨ, Φ', Ψ', hΨ', fun t ht P hP => ⟨?_, ?_⟩⟩⟩
  · exact (perfectReconstruction_iff hΨ hΨ' ht).2 fun P hP => (hinv t ht P hP).1
  · exact (perfectReconstruction_iff hΨ' hΨ ht).2 fun P hP => (hinv t ht P hP).2
  · exact (perfectReconstruction_iff hΨ hΨ' ht).1 (hrec t ht).1 P hP
  · exact (perfectReconstruction_iff hΨ' hΨ ht).1 (hrec t ht).2 P hP

/-- **Theorem 18** in any dimension, possibly unbounded generator: with the limit of DR-PROJ
taken over subdivisions and reconstruction stated through branches, DR-UNIT ⇔ DR-PROJ, with no
further assumption. -/
theorem drUnit_iff_drProjBranch : DrUnit Φ ↔ DrProjBranch Φ :=
  drUnit_iff_drProjSub.trans drProjSub_iff_drProjBranch

end UnitaryProjectiveEvolution.InfiniteDimensional
