/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.FinerTopology
public import EnsembleSpace.LinearExtension
public import EnsembleSpace.MissingTail.MixingDistance

/-!
# Two conjectures that fail

The chapter *Ensemble spaces* of *Assumptions of Physics* states five conjectures. Three are true,
see `EnsembleSpace.isSimplex_univ`, `EnsembleSpace.IsChoquetSimplex.monodecomposable` and
`EnsembleSpace.continuous_fraction_isInternal`. This file refutes the other two.

* *A convex open set is `σ`-convex.* In the space with a missing tail the ensemble `m = ∑ᵢ pᵢ δᵢ` is
  an infinite mixture of the `δᵢ`, but no finite mixture of other ensembles. So its complement is
  open and convex, contains all `δᵢ`, and does not contain `m`. This space is not mixture complete.
  See the note `book-problems/ESC1.tex`, which also proves the conjecture for mixture complete
  spaces with an entropy that is bounded below (not formalized).
* *A finite-dimensional ensemble space is affinely homeomorphic to a bounded convex subset of a
  finite-dimensional topological vector space.* The density matrices of dimension at least two with
  the finer topology `EnsembleSpace.FiniteQuantum.tiltTopology` satisfy the axioms. The pure states
  `cos θ |i⟩ + sin θ |j⟩` do not converge for `θ → 0`. But their values under an affine map are
  combinations of three fixed vectors with coefficients that are continuous in `θ`, so they converge
  in every topological vector space. Hence no affine map induces the topology.
  See the note `book-problems/ESC2.tex`.

Two positive statements remain in finite dimension. The embedding into the normed space of
differences is continuous (`EnsembleSpace.continuous_embed`), and its inverse is continuous at the
internal points (`EnsembleSpace.tendsto_of_tendsto_embed`).

## Main results

* `EnsembleSpace.MissingTail.exists_isOpen_convex_not_sigmaConvex`;
* `EnsembleSpace.FiniteQuantum.not_isInducing_tiltTopology`,
  `EnsembleSpace.FiniteQuantum.exists_ensembleSpace_not_isInducing`.
-/

public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace

namespace MissingTail

/-- **A convex open set need not be `σ`-convex**: in the space with a missing tail there is an open
set, closed under mixing, and an infinite mixture of its elements that is not in it. -/
theorem exists_isOpen_convex_not_sigmaConvex (p : Procedure) :
    ∃ U : Set (FinMixture p), IsOpen U ∧ (∀ t : I, ∀ x ∈ U, ∀ y ∈ U, mix t x y ∈ U) ∧
      ∃ (q : Weights) (e : ℕ → FinMixture p) (m : FinMixture p),
        (∀ i, e i ∈ U) ∧ q.HasMixture e m ∧ m ∉ U := by
  refine ⟨{full p}ᶜ, isOpen_compl_singleton, fun t x hx y hy h ↦ ?_, p.toWeights, point p, full p,
    fun i h ↦ ?_, hasMixture_full, by simp⟩
  · rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · obtain rfl : t = 0 := Subtype.ext h0.symm
      exact hy (by simpa using h)
    · exact hx (eq_full_of_mix_eq h0 h.symm)
  · simpa using congrArg weight h

end MissingTail

namespace FiniteQuantum

open Matrix

variable {n : Type*} [Fintype n]

/-- The linear map of the linear extension to the matrices that extends the inclusion of the density
matrices. -/
private def toMatrix : LinearExtension ℝ (DensityMatrix n ℂ) →ₗ[ℝ] Matrix n n ℂ :=
  extendLinear (fun ρ : DensityMatrix n ℂ ↦ ρ.1) fun p a b ↦ val_mix p a b

private lemma injective_toMatrix [Nonempty n] [DecidableEq n] :
    Function.Injective (toMatrix (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨r, s, hr, hs, b, c, rfl⟩ := exists_eq_smul_of_sub_smul_of w
  have h1 : r • b.1 - s • c.1 = 0 := by simpa [toMatrix, extendLinear_of] using hw
  have h2 : r = s := by
    have := congrArg Matrix.trace h1
    rw [trace_sub, trace_smul, trace_smul, b.2.2, c.2.2] at this
    have h3 : ((r - s : ℝ) : ℂ) = 0 := by simpa using this
    exact sub_eq_zero.1 (by exact_mod_cast h3)
  subst h2
  rcases hr.eq_or_lt with h0 | h0
  · simp [← h0]
  · have : b = c := Subtype.ext (by
      have : r • (b.1 - c.1) = 0 := by rw [smul_sub]; exact h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left h0.ne'))
    simp [this]

/-- The space of the density matrices is finite-dimensional. This does not depend on a topology. -/
instance [Nonempty n] [DecidableEq n] :
    FiniteDimensional ℝ (LinearExtension ℝ (DensityMatrix n ℂ)) :=
  .of_injective toMatrix injective_toMatrix

variable [DecidableEq n] [Nonempty n]

/-- **No affine map into a real topological vector space induces the finer topology** on the density
matrices. In particular the space is not affinely homeomorphic to a subset of such a vector
space. -/
theorem not_isInducing_tiltTopology {i j : n} (hij : i ≠ j) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (f : DensityMatrix n ℂ → V)
    (hf : ∀ (p : I) (a b : DensityMatrix n ℂ), f (mix p a b) = (p : ℝ) • f a + (σ p : ℝ) • f b) :
    ¬ @IsInducing _ _ (tiltTopology ℂ i j) _ f := by
  intro h
  let F := extendLinear f hf
  let R := rotated ℂ hij
  have key : ∀ θ : ℝ, LinearExtension.of ℝ (R θ) =
      (Real.cos θ ^ 2 - Real.cos θ * Real.sin θ) • LinearExtension.of ℝ (R 0) +
      (Real.sin θ ^ 2 - Real.cos θ * Real.sin θ) • LinearExtension.of ℝ (R (π / 2)) +
      (2 * (Real.cos θ * Real.sin θ)) • LinearExtension.of ℝ (R (π / 4)) := by
    intro θ
    refine sub_eq_zero.1 (injective_toMatrix (n := n) ?_)
    rw [map_zero]
    have hs : (√2 / 2 : ℝ) * (√2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [toMatrix, map_sub, map_add, map_smul, extendLinear_of, R]
    ext a b
    simp only [rotated, rotatedVec, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
    generalize √2 / 2 = q at hs
    generalize Real.cos θ = c
    generalize Real.sin θ = d
    have hq : (q : ℂ) * q = 1 / 2 := by rw [← Complex.ofReal_mul, hs]; norm_num
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Pi.add_apply, Pi.single_apply, Matrix.zero_apply]
    by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : b = i <;> by_cases h4 : b = j <;>
      first
      | exact absurd (h1.symm.trans h2) hij
      | exact absurd (h3.symm.trans h4) hij
      | (simp [h1, h2, h3, h4, hij, hij.symm, Complex.real_smul]; done)
      | (simp [h1, h2, h3, h4, hij, hij.symm, Complex.real_smul]
         linear_combination (-2 * c * d : ℂ) * hq)
  have hFR : ∀ θ, f (R θ) =
      (Real.cos θ ^ 2 - Real.cos θ * Real.sin θ) • f (R 0) +
      (Real.sin θ ^ 2 - Real.cos θ * Real.sin θ) • f (R (π / 2)) +
      (2 * (Real.cos θ * Real.sin θ)) • f (R (π / 4)) := fun θ ↦ by
    have h1 := congrArg F (key θ)
    have hF : ∀ ρ, F (LinearExtension.of ℝ ρ) = f ρ := extendLinear_of hf
    rwa [map_add, map_add, map_smul, map_smul, map_smul, hF, hF, hF, hF] at h1
  have hcont : Continuous fun θ ↦ f (R θ) := by
    rw [show (fun θ ↦ f (R θ)) = _ from funext hFR]
    fun_prop
  refine not_tendsto_rotated (𝕜 := ℂ) hij ?_
  let _ : TopologicalSpace (DensityMatrix n ℂ) := tiltTopology ℂ i j
  exact (IsInducing.tendsto_nhds_iff h).2 ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)

variable (n) in
/-- **A finite-dimensional ensemble space need not embed into a topological vector space.** On the
density matrices of dimension at least two, a finite-dimensional space, there is a topology that
satisfies the axioms and that no affine map into a real topological vector space induces. -/
theorem exists_ensembleSpace_not_isInducing [Nontrivial n] :
    ∃ (τ : TopologicalSpace (DensityMatrix n ℂ)) (_ : @EnsembleSpace (DensityMatrix n ℂ) _ τ),
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] (f : DensityMatrix n ℂ → V),
        (∀ (p : I) (a b : DensityMatrix n ℂ),
          f (mix p a b) = (p : ℝ) • f a + (σ p : ℝ) • f b) → ¬ @IsInducing _ _ τ _ f := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  exact ⟨tiltTopology ℂ i j, tiltEnsembleSpace ℂ hij,
    fun V _ _ _ _ _ f hf ↦ not_isInducing_tiltTopology hij f hf⟩

end FiniteQuantum

end EnsembleSpace
