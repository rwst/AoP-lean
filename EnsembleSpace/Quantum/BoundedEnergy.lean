/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.BoundedEnergy
public import EnsembleSpace.Quantum.OrthonormalStates
public import ForPhyslib.QuantumMechanics.EntropyContinuity
import EnsembleSpace.Quantum.EntropyDiscontinuity

/-!
# Bounded energy needs a finite partition function at every temperature

The paragraph "At bounded energy the two topologies agree" after Theorem 18 of the note on ensemble
space completeness (`book-problems/ES4/ES4.tex`), quantum case. Let the Hamiltonian `H ≥ 0` have the
eigenbasis `b` and the eigenvalues `ω`. If `tr e^{-βH}` is finite for every `β > 0`, then `D → 0` at
bounded energy implies convergence in `τ_S` (`EnsembleSpace.Quantum.tendsto_of_energy_le`). Here the
converse is proved, together with the example of the note: `2ʲ` states of the energy `j ε` for every
`j`.

Both come from the discrete classical case (`EnsembleSpace.DiscreteClassical.BoundedEnergy`). A
distribution `a` of the eigenstates gives the density operator `∑ₖ aₖ |bₖ⟩⟨bₖ|`, with the same
entropy, the same mean energy, and mixing distances that are not larger.

## Main results

* `EnsembleSpace.Quantum.energy_mixOrthonormal`: the energy of `∑ₖ aₖ |bₖ⟩⟨bₖ|` is the mean energy
  of `a`;
* `EnsembleSpace.Quantum.forall_summable_exp_iff`: at bounded energy `D → 0` implies convergence in
  `τ_S` if and only if `tr e^{-βH}` is finite for every `β > 0`;
* `EnsembleSpace.Quantum.energy_heat`, `EnsembleSpace.Quantum.tendsto_mixingDistance_heat`,
  `EnsembleSpace.Quantum.tendsto_vnEntropy_heat`, `EnsembleSpace.Quantum.not_tendsto_heat`: the
  example.
-/

@[expose] public noncomputable section

open Filter QuantumMechanics QuantumMechanics.Wigner Real Set Topology
open EnsembleSpace.DiscreteClassical (DoublingLevels FiniteMean weightedEntropy)
open scoped ENNReal NNReal

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*} (b : HilbertBasis κ ℂ E)

/-- The energy of the mixture `∑ₖ aₖ |bₖ⟩⟨bₖ|` of eigenstates is the mean energy of the distribution
`a`. -/
lemma energy_mixOrthonormal {N : κ → ℝ≥0} (a : FiniteMean (1 : κ → Ioc (0 : ℝ) 1) N) :
    energy b (fun k ↦ (N k : ℝ)) (mixOrthonormal b.orthonormal a.dist).1 =
      ENNReal.ofReal a.mean := by
  refine Eq.trans (tsum_congr fun k ↦ ?_) (ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (N k).2 (a.dist.nonneg k)) a.summable).symm
  rw [ENNReal.ofReal_mul (N k).2]
  exact congrArg (fun x ↦ _ * ENNReal.ofReal x) ((prob_proj (b.orthonormal.1 k) _).symm.trans
    (prob_proj_mixOrthonormal b.orthonormal a.dist k))

/-- **Bounded energy.** For a Hamiltonian `H ≥ 0` with the eigenbasis `b` and the eigenvalues `ω`,
`D → 0` implies convergence in `τ_S` on all sets of bounded energy if and only if the partition
function `tr e^{-βH}` is finite at every temperature. -/
theorem forall_summable_exp_iff {ω : κ → ℝ} (hω : ∀ k, 0 ≤ ω k) :
    (∀ β : ℝ, 0 < β → Summable fun k ↦ exp (-(β * ω k))) ↔
      ∀ (u : ℕ → DensityOperator E) (ρ : DensityOperator E) (h : ℝ≥0),
        (∀ n, energy b ω (u n).1 ≤ h) → Tendsto (fun n ↦ mixingDistance (u n) ρ) atTop (𝓝 0) →
          Tendsto u atTop (𝓝 ρ) := by
  classical
  refine ⟨fun hZ u ρ h hE hD ↦ tendsto_of_energy_le hω hZ (.of_forall hE) hD, fun H β hβ ↦ ?_⟩
  lift ω to κ → ℝ≥0 using hω
  by_contra hZ
  obtain ⟨i, u, hN, hD, hS⟩ := FiniteMean.exists_mean_le_le_weightedEntropy (w := 1) hβ hZ one_pos
    fun _ ↦ le_rfl
  have h := (tendsto_iff.1 (H (fun n ↦ mixOrthonormal b.orthonormal (u n).dist)
    (mixOrthonormal b.orthonormal (DiscreteClassical.pointMass i)) (ω i + 1) (fun n ↦ ?_)
    (squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun n ↦ mixingDistance_mixOrthonormal_le b.orthonormal _ _) hD))).2
  · simp only [vnEntropy_mixOrthonormal, DiscreteClassical.weightedEntropy_pointMass] at h
    exact (ge_of_tendsto' h hS).not_gt (by positivity)
  · refine (energy_mixOrthonormal b (u n)).trans_le ((ENNReal.ofReal_le_ofReal (hN n)).trans_eq ?_)
    rw [← NNReal.coe_one, ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]

/-! ### A system with a highest temperature -/

section Heat

variable (b : HilbertBasis DoublingLevels ℂ E) (ε : ℝ≥0)

/-- The ground state, replaced with the probability `1/n` by one of the `2ⁿ` states of the energy
`n ε`, where `n` stands for the `n + 1` of Lean. -/
def heat (n : ℕ) : DensityOperator E := mixOrthonormal b.orthonormal (DoublingLevels.heat ε n).dist

/-- The energy is `ε` for every `n`. -/
theorem energy_heat (n : ℕ) :
    energy b (fun k ↦ (DoublingLevels.energy ε k : ℝ)) (heat b ε n).1 = ε := by
  rw [heat, energy_mixOrthonormal, DoublingLevels.mean_heat, ENNReal.ofReal_coe_nnreal]

/-- The mixing distance from the ground state is `1/n`. -/
lemma mixingDistance_heat (n : ℕ) :
    mixingDistance (heat b ε n) (pureState (b .ground) (b.orthonormal.1 _)) = ((n : ℝ) + 1)⁻¹ := by
  rw [heat, DoublingLevels.heat, FiniteMean.dist_dilute]
  exact mixingDistance_mixOrthonormal_dilute b.orthonormal _ _
    (DoublingLevels.ground_notMem_level n)

/-- `D → 0`. -/
theorem tendsto_mixingDistance_heat :
    Tendsto (fun n ↦ mixingDistance (heat b ε n) (pureState (b .ground) (b.orthonormal.1 _))) atTop
      (𝓝 0) := by
  simpa only [mixingDistance_heat, DiscreteClassical.coe_natInv] using
    DiscreteClassical.tendsto_natInv

/-- The entropy tends to `log 2`, one bit. -/
theorem tendsto_vnEntropy_heat : Tendsto (fun n ↦ vnEntropy (heat b ε n)) atTop (𝓝 (log 2)) := by
  simpa only [heat, vnEntropy_mixOrthonormal] using DoublingLevels.tendsto_weightedEntropy_heat ε

/-- At the energy `ε`, the density operators tend to the ground state for `D`, but not in `τ_S`. -/
theorem not_tendsto_heat :
    ¬ Tendsto (heat b ε) atTop (𝓝 (pureState (b .ground) (b.orthonormal.1 _))) := fun h ↦ by
  have := tendsto_nhds_unique (tendsto_iff.1 h).2 (tendsto_vnEntropy_heat b ε)
  rw [vnEntropy_pureState] at this
  exact (log_pos one_lt_two).ne this

end Heat

end EnsembleSpace.Quantum
