/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.Hydrogen.Coulomb
public import Physlib.QuantumMechanics.Hydrogen.Basic
public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint

/-!
# The hydrogen Hamiltonian of Physlib is essentially self-adjoint for `d ≥ 3`

Physlib defines the Hamiltonian `p²/2m - k/‖x‖` of the `d`-dimensional hydrogen atom on Schwartz
functions (`QuantumMechanics.HydrogenAtom.hamiltonianOperator`). For `d ≥ 3` its closure is the
self-adjoint operator `QuantumMechanics.Coulomb.hamiltonian`, whose domain is that of the Laplacian.

## Main results

* `QuantumMechanics.momentumSqOperator_toLp`: Physlib's `p²` is `-ℏ² Δ` on Schwartz functions.
* `QuantumMechanics.HydrogenAtom.closure_hamiltonianOperator`: the closure of the Hamiltonian.
* `QuantumMechanics.HydrogenAtom.hamiltonianOperator_isEssentiallySelfAdjoint`: the Hamiltonian is
  essentially self-adjoint for `d ≥ 3`.
-/

open MeasureTheory SchwartzMap Filter Topology MeasureTheory.L2
open scoped LineDeriv Laplacian InnerProductSpace LinearPMap
open QuantumMechanics SpaceDHilbertSpace SchwartzSubmodule Constants

@[expose] public noncomputable section

namespace QuantumMechanics

variable {d : ℕ}

/-- `pᵢ² = -ℏ² ∂ᵢ²` on Schwartz functions. -/
lemma momentumCLM_momentumCLM (i : Fin d) (f : 𝓢(Space d, ℂ)) :
    momentumCLM i (momentumCLM i f) = -(ℏ : ℝ) ^ 2 • ∂_{Space.basis i} (∂_{Space.basis i} f) := by
  have h (g : 𝓢(Space d, ℂ)) : momentumCLM i g = (-Complex.I * ℏ) • ∂_{Space.basis i} g := by
    ext x
    rw [momentumCLM_apply, smul_apply, smul_eq_mul, Space.deriv_eq]
    rfl
  have h2 : ∂_{Space.basis i} ((-Complex.I * ℏ : ℂ) • ∂_{Space.basis i} f) =
      (-Complex.I * ℏ : ℂ) • ∂_{Space.basis i} (∂_{Space.basis i} f) :=
    (LineDeriv.lineDerivOpCLM ℂ 𝓢(Space d, ℂ) (Space.basis i)).map_smul _ _
  rw [h, h, h2, smul_smul]
  ext x
  simp only [smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination (ℏ : ℂ) ^ 2 * (∂_{Space.basis i} (∂_{Space.basis i} f)) x * Complex.I_sq

/-- Physlib's `𝐩²` on Schwartz functions is `-ℏ² Δ`. -/
lemma momentumSqOperator_toLp (f : 𝓢(Space d, ℂ))
    (h : f.toLp 2 volume ∈ (momentumSqOperator (d := d)).domain) :
    momentumSqOperator ⟨f.toLp 2 volume, h⟩ = (-(ℏ : ℝ) ^ 2 • Δ f).toLp 2 volume := by
  have e : -(ℏ : ℝ) ^ 2 • Δ f = ∑ i, momentumCLM i (momentumCLM i f) := by
    simp_rw [momentumCLM_momentumCLM, ← Finset.smul_sum]
    rw [laplacian_eq_sum Space.basis]
  have e2 : (∑ i, momentumCLM i (momentumCLM i f)).toLp 2 volume =
      ∑ i : Fin d, (momentumCLM i (momentumCLM i f)).toLp 2 volume :=
    map_sum (toLpCLM ℂ ℂ 2 (volume : Measure (Space d))) _ _
  have h1 (i : Fin d) (g : 𝓢(Space d, ℂ)) (hg : g.toLp 2 volume ∈ SchwartzSubmodule d) :
      (momentumOperator i ⟨g.toLp 2 volume, hg⟩ : SpaceDHilbertSpace d) =
        (momentumCLM i g).toLp 2 volume := by
    have : (⟨g.toLp 2 volume, hg⟩ : SchwartzSubmodule d) = schwartzEquiv volume g :=
      Subtype.ext (schwartzEquiv_apply_coe g).symm
    refine (congrArg (momentumOperator i) this).trans ?_
    rw [momentumOperator_apply, LinearEquiv.symm_apply_apply]
    exact schwartzEquiv_apply_coe _
  rw [e, e2]
  refine (LinearPMap.sum_apply _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have hf : f.toLp 2 volume ∈ SchwartzSubmodule d := ⟨f, rfl⟩
  have hf' : (momentumCLM i f).toLp 2 volume ∈ SchwartzSubmodule d := ⟨momentumCLM i f, rfl⟩
  calc _ = momentumOperator i ⟨momentumOperator i ⟨f.toLp 2 volume, hf⟩,
        momentumOperator_range i _⟩ := rfl
    _ = momentumOperator i ⟨(momentumCLM i f).toLp 2 volume, hf'⟩ :=
        congrArg (momentumOperator i) (Subtype.ext (h1 i f hf))
    _ = _ := h1 i _ hf'

namespace HydrogenAtom

variable (H : HydrogenAtom d)

/-- Physlib's Hamiltonian is a restriction of `Coulomb.hamiltonian (Space d) (ℏ²/2m) k`. -/
theorem hamiltonianOperator_le :
    H.hamiltonianOperator ≤ Coulomb.hamiltonian (Space d) ((ℏ : ℝ) ^ 2 / (2 * H.m)) H.k := by
  have key (f : 𝓢(Space d, ℂ)) (h : f.toLp 2 volume ∈ H.hamiltonianOperator.domain) :
      ∃ h' : f.toLp 2 volume ∈ (Coulomb.hamiltonian (Space d) ((ℏ : ℝ) ^ 2 / (2 * H.m)) H.k).domain,
        H.hamiltonianOperator ⟨_, h⟩ =
          Coulomb.hamiltonian (Space d) ((ℏ : ℝ) ^ 2 / (2 * H.m)) H.k ⟨_, h'⟩ := by
    have hp : f.toLp 2 volume ∈ (Coulomb.potential (Space d) H.k).domain := by
      have := (mem_mulOperator_domain_iff.1 h.2 : _)
      refine MemLp.ae_eq (.of_forall fun x => ?_) this
      simp
    refine ⟨⟨(negLaplacian_toLp _ f).1, hp⟩, ?_⟩
    refine (LinearPMap.add_apply _ _ _).trans (Eq.trans ?_ (LinearPMap.add_apply _ _ _).symm)
    congr 1
    · refine Eq.trans ?_ (negLaplacian_toLp _ f).2.symm
      have h1 := momentumSqOperator_toLp f h.1
      calc _ = ((2 * H.m)⁻¹ : ℝ) • momentumSqOperator ⟨f.toLp 2 volume, h.1⟩ := by
            exact Complex.coe_smul _ _
        _ = _ := by
            rw [h1]
            have : -((ℏ : ℝ) ^ 2 / (2 * H.m)) • Δ f = (2 * H.m)⁻¹ • -(ℏ : ℝ) ^ 2 • Δ f := by
              rw [smul_smul]; congr 1; ring
            rw [this]
            exact ((toLpCLM ℝ ℂ 2 (volume : Measure (Space d))).map_smul _ _).symm
    · refine Lp.ext ((mulOperator_apply_ae _).trans (EventuallyEq.trans ?_ (coeFn_mulOp _ _).symm))
      exact .of_forall fun x => by simp
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · obtain ⟨f, rfl⟩ : x ∈ SchwartzSubmodule d := momentumSqOperator_domain_eq (d := d) ▸ hx.1
    exact (key f hx).1
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain rfl : x = y := hxy
    obtain ⟨f, rfl⟩ : x ∈ SchwartzSubmodule d := momentumSqOperator_domain_eq (d := d) ▸ hx.1
    exact (key f hx).2

/-- The closure of Physlib's Hamiltonian is the Hamiltonian on the domain of the Laplacian. -/
theorem closure_hamiltonianOperator (hd : 3 ≤ d) :
    H.hamiltonianOperator.closure =
      Coulomb.hamiltonian (Space d) ((ℏ : ℝ) ^ 2 / (2 * H.m)) H.k := by
  have hc : 0 < (ℏ : ℝ) ^ 2 / (2 * H.m) := by have := H.hm; have := ℏ_pos; positivity
  have hr : 3 ≤ Module.finrank ℝ (Space d) := by simpa using hd
  set T := Coulomb.hamiltonian (Space d) ((ℏ : ℝ) ^ 2 / (2 * H.m)) H.k
  have hT : IsSelfAdjoint T := Coulomb.isSelfAdjoint_hamiltonian hr hc _
  have hle := H.hamiltonianOperator_le
  have hTc : T.IsClosed := by
    rw [← LinearPMap.isSelfAdjoint_def.mp hT]
    exact LinearPMap.adjoint_isClosed hT.dense_domain
  have hcl : H.hamiltonianOperator.IsClosable := hTc.isClosable.leIsClosable hle
  refine LinearPMap.eq_of_eq_graph (le_antisymm ?_ ?_)
  · rw [← hcl.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hTc
  · intro p hp
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
    obtain ⟨s, hs, t1, -, t3⟩ := Coulomb.exists_schwartz_tendsto_hamiltonian hr hc _ x
    rw [← hcl.graph_closure_eq_closure_graph]
    have hsd (n) : (s n).toLp 2 volume ∈ H.hamiltonianOperator.domain := by
      refine ⟨?_, ?_⟩
      · change _ ∈ (momentumSqOperator (d := d)).domain
        rw [momentumSqOperator_domain_eq]; exact ⟨s n, rfl⟩
      · refine mem_mulOperator_domain_iff.2 ?_
        refine MemLp.ae_eq (.of_forall fun y => ?_) ((hs n).2 : MemLp _ 2 volume)
        simp
    have := t1.prodMk_nhds t3
    rw [h1, h2] at this
    refine mem_closure_of_tendsto this (.of_forall fun n => ?_)
    have e : H.hamiltonianOperator ⟨_, hsd n⟩ = T ⟨_, hs n⟩ := hle.2 rfl
    rw [← e]
    exact H.hamiltonianOperator.mem_graph ⟨_, hsd n⟩

/-- **The hydrogen Hamiltonian is essentially self-adjoint** for `d ≥ 3`. -/
theorem hamiltonianOperator_isEssentiallySelfAdjoint (hd : 3 ≤ d) :
    H.hamiltonianOperator.IsEssentiallySelfAdjoint := by
  have hc : 0 < (ℏ : ℝ) ^ 2 / (2 * H.m) := by have := H.hm; have := ℏ_pos; positivity
  rw [LinearPMap.isEssentiallySelfAdjoint_def, H.closure_hamiltonianOperator hd]
  exact Coulomb.isSelfAdjoint_hamiltonian (by simpa using hd) hc _

end HydrogenAtom

end QuantumMechanics
