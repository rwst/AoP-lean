/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.EntropyDiscontinuity
public import EnsembleSpace.Quantum.OrthonormalStates
public import ForPhyslib.QuantumMechanics.EntropyContinuity
import EnsembleSpace.UnboundedEntropy
import ForMathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# The entropy is not continuous for the trace distance

Theorem 18 (c) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`) for the
quantum space: on an infinite-dimensional Hilbert space the topology `τ_S` of `D + |ΔS|` is strictly
finer than the topology `τ_D` of the mixing distance, which is the trace distance. In finite
dimension the two topologies agree.

The example is the one of the note. Let `ψ₀, ψ₁, …` be orthonormal. Replace the pure state `ψ₀` with
the probability `1/n` by one of `2ⁿ` other states `ψᵢ`, each equally likely. This density operator
`ρ⁽ⁿ⁾` has `D(ρ⁽ⁿ⁾, |ψ₀⟩⟨ψ₀|) = 1/n`, so no test tells it from `ψ₀` in the limit. But its entropy is
`I(1/n) + 1` bits, which tends to one bit and not to zero. It is the image of the classical example
(`EnsembleSpace.DiscreteClassical.spread`) under the map of
`EnsembleSpace.Quantum.OrthonormalStates`. In Lean `n` starts at `0`, so the note's `n` is `n + 1`
here.

No state is special: the entropy is unbounded, so every density operator is a limit for `D` of
density operators whose entropies do not converge to its own (`EnsembleSpace.UnboundedEntropy`).

A bound on the energy excludes this. Let the Hamiltonian `H ≥ 0` have the eigenbasis `b`, the
eigenvalues `ω` and a finite partition function `tr e^{-βH}` for all `β > 0`. Then `D → 0` implies
convergence in `τ_S` on the density operators of energy at most `h` (Wehrl's theorem,
`QuantumMechanics.tendsto_vonNeumannEntropy`). The finite-dimensional case is the one with `H = 0`.
The condition on the partition function is also necessary (`EnsembleSpace.Quantum.BoundedEnergy`).

## Main definitions

* `EnsembleSpace.Quantum.spread`: the density operators `ρ⁽ⁿ⁾`.
* `EnsembleSpace.Quantum.mixingTopology`: the topology `τ_D` of the mixing distance.

## Main results

* `EnsembleSpace.Quantum.mixingDistance_spread`: `D(ρ⁽ⁿ⁾, |ψ₀⟩⟨ψ₀|) = 1/n`;
* `EnsembleSpace.Quantum.vnEntropy_spread`: `S(ρ⁽ⁿ⁾) = I(1/n) + 1` bits;
* `EnsembleSpace.Quantum.exists_tendsto_mixingDistance_not_tendsto`: every density operator is a
  limit for `D` of density operators that do not converge to it in `τ_S`;
* `EnsembleSpace.Quantum.lt_mixingTopology`: Theorem 18 (c);
* `EnsembleSpace.Quantum.lt_mixingTopology_iff`: `τ_S` is strictly finer than `τ_D` if and only if
  the Hilbert space is infinite-dimensional;
* `EnsembleSpace.Quantum.tendsto_of_energy_le`: at bounded energy `D → 0` implies convergence
  in `τ_S`.
-/

@[expose] public noncomputable section

open Convexity Filter QuantumMechanics QuantumMechanics.Wigner Real Set Topology unitInterval
open EnsembleSpace.DiscreteClassical (Distribution weightedEntropy)
open scoped ENNReal NNReal

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### A vanishing probability that carries one bit of entropy -/

section Dilute

variable {α : Type*} [DecidableEq α] {ψ : α → E} (hψ : Orthonormal ℂ ψ)

lemma mixOrthonormal_pointMass (i : α) :
    mixOrthonormal hψ (DiscreteClassical.pointMass i) = pureState (ψ i) (hψ.1 i) := by
  refine DensityOperator.ext ?_
  simp only [mixOrthonormal, pureState]
  rw [tsum_eq_single i fun j hj ↦ by simp [DiscreteClassical.pointMass_apply, hj]]
  simp [DiscreteClassical.pointMass_apply]

/-- The state `ψᵢ`, replaced with the probability `1/(n+1)` by one of finitely many other
orthonormal states, has the mixing distance `1/(n+1)` from `ψᵢ`. -/
lemma mixingDistance_mixOrthonormal_dilute {i : α} {s : Finset α} (hs : s.Nonempty) (n : ℕ)
    (hi : i ∉ s) : mixingDistance (mixOrthonormal hψ (DiscreteClassical.dilute i s hs n))
      (pureState (ψ i) (hψ.1 i)) = ((n : ℝ) + 1)⁻¹ := by
  rw [← mixOrthonormal_pointMass hψ]
  refine le_antisymm ((mixingDistance_mixOrthonormal_le hψ _ _).trans
    (DiscreteClassical.mixingDistance_dilute_le hs n)) ?_
  -- the test for `ψᵢ`
  rw [mixingDistance_comm]
  refine le_trans (le_of_eq ?_) (sub_le_mixingDistance_mixOrthonormal hψ _ _ i)
  rw [DiscreteClassical.dilute, DiscreteClassical.mix_apply,
    DiscreteClassical.uniform_apply_of_notMem hs hi]
  simp [DiscreteClassical.pointMass_apply]

end Dilute

section Spread

variable {ψ : ℕ → E} (hψ : Orthonormal ℂ ψ)

/-- The density operator `ρ⁽ⁿ⁺¹⁾`: the state `ψ₀` has the probability `1 - 1/(n+1)`, and `2^(n+1)`
other states `ψᵢ` share the rest equally. -/
def spread (n : ℕ) : DensityOperator E :=
  mixOrthonormal hψ (DiscreteClassical.spread (.refl ℕ) n)

/-- `D(ρ⁽ⁿ⁾, |ψ₀⟩⟨ψ₀|) = 1/n`. -/
lemma mixingDistance_spread (n : ℕ) :
    mixingDistance (spread hψ n) (pureState (ψ 0) (hψ.1 0)) = ((n : ℝ) + 1)⁻¹ :=
  mixingDistance_mixOrthonormal_dilute hψ _ _ (DiscreteClassical.zero_notMem_others (.refl ℕ) n)

/-- `S(ρ⁽ⁿ⁾) = I(1/n) + log 2`: `I(1/n)` and one bit. -/
lemma vnEntropy_spread (n : ℕ) :
    vnEntropy (spread hψ n) = binEntropy ((n : ℝ) + 1)⁻¹ + log 2 := by
  rw [spread, vnEntropy_mixOrthonormal, DiscreteClassical.weightedEntropy_spread]

/-- `ρ⁽ⁿ⁾` tends to `|ψ₀⟩⟨ψ₀|` for the mixing distance. -/
lemma tendsto_mixingDistance_spread :
    Tendsto (fun n ↦ mixingDistance (spread hψ n) (pureState (ψ 0) (hψ.1 0))) atTop (𝓝 0) := by
  simpa only [mixingDistance_spread, DiscreteClassical.coe_natInv] using
    DiscreteClassical.tendsto_natInv

/-- The entropy of `ρ⁽ⁿ⁾` tends to `log 2`, one bit. The pure state `ψ₀` has entropy zero. -/
lemma tendsto_vnEntropy_spread :
    Tendsto (fun n ↦ vnEntropy (spread hψ n)) atTop (𝓝 (log 2)) := by
  simp only [spread, vnEntropy_mixOrthonormal]
  exact DiscreteClassical.tendsto_weightedEntropy_spread (.refl ℕ)

/-- `ρ⁽ⁿ⁾` does not tend to `|ψ₀⟩⟨ψ₀|` in `τ_S`. -/
lemma not_tendsto_spread : ¬ Tendsto (spread hψ) atTop (𝓝 (pureState (ψ 0) (hψ.1 0))) := fun h ↦ by
  have := tendsto_nhds_unique (tendsto_iff.1 h).2 (tendsto_vnEntropy_spread hψ)
  rw [vnEntropy_pureState] at this
  exact (log_pos one_lt_two).ne this

end Spread

/-! ### Every density operator -/

/-- On an infinite-dimensional Hilbert space there are density operators of arbitrarily large finite
entropy: the uniform mixtures of `N` orthonormal states have the entropy `log N`. -/
lemma exists_le_vnEntropy (hE : ¬ FiniteDimensional ℂ E) (C : ℝ) :
    ∃ ρ : DensityOperator E, C ≤ vnEntropy ρ := by
  obtain ⟨ψ, hψ⟩ := exists_orthonormal_of_not_finiteDimensional (ι := ℕ) hE
  obtain ⟨n, hn⟩ := exists_nat_ge (exp C)
  have hn₀ : 0 < n := by exact_mod_cast (exp_pos C).trans_le hn
  refine ⟨mixOrthonormal hψ (DiscreteClassical.uniform (Finset.range n)
    (by simpa using hn₀.ne')), ?_⟩
  rw [vnEntropy_mixOrthonormal, DiscreteClassical.weightedEntropy_uniform_one, Finset.card_range]
  exact (le_log_iff_exp_le (by exact_mod_cast hn₀)).2 hn

section Topology

variable [TopologicalSpace.SeparableSpace E] [Nontrivial E]

/-- On an infinite-dimensional Hilbert space every density operator is a limit for the mixing
distance of density operators that do not converge to it in `τ_S`. -/
theorem exists_tendsto_mixingDistance_not_tendsto (hE : ¬ FiniteDimensional ℂ E)
    (ρ : DensityOperator E) :
    ∃ u : ℕ → DensityOperator E, Tendsto (fun n ↦ mixingDistance (u n) ρ) atTop (𝓝 0) ∧
      ¬ Tendsto u atTop (𝓝 ρ) := by
  obtain ⟨u, h₁, h₂⟩ := exists_tendsto_mixingDistance_not_tendsto_entropy
    (fun C ↦ (exists_le_vnEntropy hE C).imp fun _ h ↦ h.trans (le_abs_self _)) ρ
  exact ⟨u, h₁, fun hu ↦ h₂ ((continuous_entropy.tendsto ρ).comp hu)⟩

/-! ### Bounded energy -/

omit [TopologicalSpace.SeparableSpace E] [Nontrivial E] in
/-- At bounded energy, for a Hamiltonian with a finite partition function at every temperature,
`D → 0` implies convergence in `τ_S`. -/
theorem tendsto_of_energy_le {κ : Type*} {b : HilbertBasis κ ℂ E} {ω : κ → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (hZ : ∀ β : ℝ, 0 < β → Summable fun k ↦ exp (-(β * ω k))) {ι : Type*} {l : Filter ι}
    {u : ι → DensityOperator E} {ρ : DensityOperator E} {h : ℝ≥0}
    (hE : ∀ᶠ n in l, energy b ω (u n).1 ≤ h)
    (hD : Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0)) : Tendsto u l (𝓝 ρ) :=
  tendsto_iff.2 ⟨hD, (ENNReal.tendsto_toReal ρ.vonNeumannEntropy_ne_top).comp
    (tendsto_vonNeumannEntropy hω hZ (fun n ↦ (u n).isDensityOperator) ρ.isDensityOperator
      (tendsto_traceENorm_sub hD) hE)⟩

/-! ### Theorem 18 (c) -/

open MixingMetric

variable (E) in
/-- The topology `τ_D` of the mixing distance. -/
abbrev mixingTopology : TopologicalSpace (DensityOperator E) :=
  .induced toMixingMetric inferInstance

/-- Convergence in `τ_D` is convergence of the mixing distance. -/
lemma tendsto_mixingTopology_iff {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E}
    {ρ : DensityOperator E} : Tendsto u l (@nhds _ (mixingTopology E) ρ) ↔
      Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_iff_dist_tendsto_zero]
  rfl

variable (E) in
/-- `τ_S` is finer than `τ_D`. -/
lemma le_mixingTopology :
    (inferInstance : TopologicalSpace (DensityOperator E)) ≤ mixingTopology E :=
  continuous_iff_le_induced.1 <| continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_dist_tendsto_zero.2 (tendsto_iff.1 tendsto_id).1

omit [TopologicalSpace.SeparableSpace E] [Nontrivial E] in
/-- In finite dimension `D → 0` implies convergence in `τ_S`. -/
lemma tendsto_of_tendsto_mixingDistance [FiniteDimensional ℂ E] {ι : Type*} {l : Filter ι}
    {u : ι → DensityOperator E} {ρ : DensityOperator E}
    (h : Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0)) : Tendsto u l (𝓝 ρ) :=
  tendsto_of_energy_le (b := (stdOrthonormalBasis ℂ E).toHilbertBasis) (ω := 0) (h := 0)
    (fun _ ↦ le_rfl) (fun _ _ ↦ .of_finite) (.of_forall fun n ↦ by simp [energy]) h

variable (E) in
/-- `τ_S` is strictly finer than `τ_D` if and only if the Hilbert space is infinite-dimensional. -/
theorem lt_mixingTopology_iff :
    (inferInstance : TopologicalSpace (DensityOperator E)) < mixingTopology E ↔
      ¬ FiniteDimensional ℂ E := by
  refine ⟨fun h _ ↦ h.not_ge ?_, fun hE ↦ (le_mixingTopology E).lt_of_not_ge fun hle ↦ ?_⟩
  · exact le_iff_nhds _ _ |>.2 fun _ ↦
      tendsto_of_tendsto_mixingDistance (tendsto_mixingTopology_iff.1 tendsto_id)
  · obtain ⟨ρ⟩ := (inferInstance : Nonempty (DensityOperator E))
    obtain ⟨u, h₁, h₂⟩ := exists_tendsto_mixingDistance_not_tendsto hE ρ
    exact h₂ ((tendsto_mixingTopology_iff.2 h₁).mono_right (nhds_mono hle))

/-- **Theorem 18 (c)** of the note, quantum case: on an infinite-dimensional Hilbert space the
topology `τ_S` of `D + |ΔS|` is strictly finer than the topology `τ_D` of the mixing distance. -/
theorem lt_mixingTopology (hE : ¬ FiniteDimensional ℂ E) :
    (inferInstance : TopologicalSpace (DensityOperator E)) < mixingTopology E :=
  (lt_mixingTopology_iff E).2 hE

end Topology

end EnsembleSpace.Quantum
