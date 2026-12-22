/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.FullGenerator
public import SchwartzEnsembles.QuantumVectorSpace.Subspace

/-!
# The commutator criterion for generators

Let `V` be a quantum vector space with a full generator `Δ`. A symmetric operator `A` on `V` is a
generator, that is, its closure is self-adjoint, if

* `‖A v‖ ≤ c ‖Δ v‖`, and
* `|⟨Δ v, A v⟩ - ⟨A v, Δ v⟩| ≤ 2 c ⟨v, Δ v⟩`: the commutator of `A` and `Δ` is bounded by `Δ`.

This is the commutator theorem of Nelson. The proof is short on a quantum vector space. Let `φ` be
orthogonal to `(A - z) V` with `Re z = 0` and `|Im z| > c`. Choose `vₖ ∈ V` with `Δ vₖ → φ`. Then
`⟨Δ vₖ, (A - z) vₖ⟩ → 0`, while its imaginary part is at least `(|Im z| - c) ⟨vₖ, Δ vₖ⟩`. So
`vₖ → 0`, and `φ = 0`.

## Main results

* `isSelfAdjoint_closureOp_of_im`: the criterion for generators with `± i r` in place of `± i`;
* `IsFullGenerator.isSelfAdjoint_of_commutator`: the commutator theorem.

## References

* E. Nelson, Time-ordered operator products of sharp-time quadratic forms, J. Funct. Anal. 11
  (1972) 211–219.
* W. G. Faris, R. B. Lavine, Commutators and self-adjointness of Hamiltonian operators, Commun.
  Math. Phys. 35 (1974) 39–48.
-/

open Complex Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}
  {Δ : Module.End ℂ V}

/-- **The criterion for generators, with any imaginary number.** If `B` is symmetric on `V`, and
`B + i r` and `B - i r` have dense range in `H` for some `r > 0`, then the closure of `B` is
self-adjoint. -/
theorem isSelfAdjoint_closureOp_of_im (hj : DenseRange j) {B : V →ₗ[ℂ] H}
    (hB : ∀ v w, ⟪B v, j w⟫_ℂ = ⟪j v, B w⟫_ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, z.re = 0 → |z.im| = r → DenseRange fun v => B v - z • j v) :
    IsSelfAdjoint (closureOp j B) := by
  have hsymm : (closureOp j B).IsSymmetric := isFormalAdjoint_closureOp hj hB
  have hd : (closureOp j B).HasDenseDomain := dense_domain_closureOp hj hB
  have hcl : (closureOp j B).IsClosed := isClosed_closureOp hj hB
  have hz : ∀ z : ℂ, z.re = 0 → |z.im| = r → (closureOp j B).defectNumber z = 0 := by
    intro z hz1 hz2
    rw [LinearPMap.defectNumber_eq, rank_zero_iff]
    refine ⟨fun a b => Subtype.ext ?_⟩
    have h0 : ∀ y ∈ (closureOp j B).deficiencySubspace z, y = 0 := fun y hy => by
      refine (h z hz1 hz2).eq_zero_of_inner_left ℂ fun v => ?_
      obtain ⟨h1, h2⟩ := exists_mem_closureOp hj hB v
      have h3 := (Submodule.mem_orthogonal' _ _).1 hy _
        ⟨⟨j v, Submodule.mem_inf.2 ⟨h1, trivial⟩⟩, rfl⟩
      rw [← h2]
      exact h3
    rw [h0 a a.2, h0 b b.2]
  -- the defect number is constant in the upper and in the lower half-plane
  have hreg : ∀ z : ℂ, z.im ≠ 0 → z ∈ (closureOp j B).regularityDomain :=
    fun z hz => hsymm.mem_regularityDomain_of_im_ne_zero hz
  have hclos := hsymm.isClosable hd
  have hup : (closureOp j B).defectNumber I = 0 := by
    have hc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    rw [← hz (r * I) (by simp) (by simp [abs_of_pos hr])]
    exact hclos.defectNumber_const (hc.subset_connectedComponentIn (by simp)
      (fun z hz => hreg z hz.ne') (by simpa using hr))
  have hdown : (closureOp j B).defectNumber (-I) = 0 := by
    have hc : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
    rw [← hz (-(r * I)) (by simp) (by simp [abs_of_pos hr])]
    exact hclos.defectNumber_const (hc.subset_connectedComponentIn (by simp)
      (fun z hz => hreg z hz.ne) (by simpa using hr))
  have h := hsymm.isEssentiallySelfAdjoint_of_defectNumber_eq_zero hd hup hdown
  rwa [LinearPMap.isEssentiallySelfAdjoint_def, hcl.closure_eq] at h

namespace IsFullGenerator

variable (hΔ : IsFullGenerator j X Δ)

include hΔ

/-- A full generator has dense range in `H`. -/
theorem denseRange (h : IsStateSpace j X) : DenseRange fun v => j (Δ v) := by
  change Dense (LinearMap.range (j ∘ₗ Δ) : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro ψ hψ
  have hB : ∀ v w, ⟪(j ∘ₗ Δ) v, j w⟫_ℂ = ⟪j v, (j ∘ₗ Δ) w⟫_ℂ := hΔ.symm
  -- `ψ` is in the domain of `Δ̄`, with `Δ̄ ψ = 0`
  have h1 : (ψ, (0 : H)) ∈ (closureOp j (j ∘ₗ Δ)).graph := by
    refine hΔ.isSelfAdjoint.mem_graph_of_inner_eq fun y => ?_
    obtain ⟨u, hu, hu'⟩ := (closureOp_eq_iff h.denseRange hB).1 ⟨y.2, rfl⟩
    rw [inner_zero_left]
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := ψ)).inner hu')
      (tendsto_const_nhds.congr fun n => ?_)
    exact ((Submodule.mem_orthogonal' _ _).1 hψ _ ⟨u n, rfl⟩).symm
  rw [graph_closureOp h.denseRange hB] at h1
  obtain ⟨v, hv, hv'⟩ := mem_topologicalClosure_iff.1 h1
  have h2 : Tendsto (fun n => ‖j (v n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hv'.norm)
    simpa using hΔ.norm_le_norm_pow zero_le_one (v n)
  exact tendsto_nhds_unique hv (tendsto_zero_iff_norm_tendsto_zero.2 h2)

/-- **The commutator theorem** on a quantum vector space with the full generator `Δ`. Let `A` be
symmetric with `‖A v‖ ≤ c ‖Δ v‖` and `|Im ⟨Δ v, A v⟩| ≤ c ⟨v, Δ v⟩`. Then `A` is a generator. -/
theorem isSelfAdjoint_of_commutator (h : IsStateSpace j X) {A : V →ₗ[ℂ] H}
    (hA : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A w⟫_ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ v, ‖A v‖ ≤ c * ‖j (Δ v)‖)
    (hcomm : ∀ v, |(⟪j (Δ v), A v⟫_ℂ).im| ≤ c * (⟪j v, j (Δ v)⟫_ℂ).re) :
    IsSelfAdjoint (closureOp j A) := by
  refine isSelfAdjoint_closureOp_of_im h.denseRange hA (r := c + 1) (by linarith)
    fun z hz1 hz2 => ?_
  let T : V →ₗ[ℂ] H := A - z • j
  change Dense (LinearMap.range T : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro φ hφ
  have hφT : ∀ v, ⟪φ, T v⟫_ℂ = 0 := fun v => (Submodule.mem_orthogonal' _ _).1 hφ _ ⟨v, rfl⟩
  -- `vₖ` with `Δ vₖ → φ`
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (hΔ.denseRange h φ)
  choose v hv using hx
  simp only at hv
  have hlim' : Tendsto (fun k => j (Δ (v k))) atTop (𝓝 φ) := by simpa only [hv] using hlim
  have hΔ1 : ∀ w, ‖j w‖ ≤ ‖j (Δ w)‖ := fun w => by
    simpa using hΔ.norm_le_norm_pow zero_le_one w
  have hz : ‖z‖ = c + 1 := by
    rw [← hz2, Complex.abs_im_eq_norm.2 hz1]
  have hT : ∀ w, ‖T w‖ ≤ (2 * c + 1) * ‖j (Δ w)‖ := fun w => by
    refine (norm_sub_le _ _).trans ?_
    rw [LinearMap.smul_apply, norm_smul, hz]
    have h1 := mul_le_mul_of_nonneg_left (hΔ1 w) (by linarith : 0 ≤ c + 1)
    linarith [hbound w]
  -- `‖vₖ‖² ≤ |⟨Δ vₖ, T vₖ⟩|`
  have hlow : ∀ w, ‖j w‖ ^ 2 ≤ ‖⟪j (Δ w), T w⟫_ℂ‖ := fun w => by
    set q := (⟪j w, j (Δ w)⟫_ℂ).re
    have hq := hΔ.sq_norm_le w
    have hreal : ⟪j (Δ w), j w⟫_ℂ = q := by
      refine Complex.ext ?_ ?_
      · rw [hΔ.symm]
        simp [q]
      · have h1 : (starRingEnd ℂ) ⟪j (Δ w), j w⟫_ℂ = ⟪j (Δ w), j w⟫_ℂ := by
          rw [inner_conj_symm, hΔ.symm]
        rw [Complex.ofReal_im]
        exact Complex.conj_eq_iff_im.1 h1
    have h1 : (⟪j (Δ w), T w⟫_ℂ).im = (⟪j (Δ w), A w⟫_ℂ).im - z.im * q := by
      rw [LinearMap.sub_apply, inner_sub_right, LinearMap.smul_apply, inner_smul_right, hreal]
      simp
    refine hq.trans (le_trans ?_ (Complex.abs_im_le_norm _))
    rw [h1]
    have hq0 : 0 ≤ q := (sq_nonneg _).trans hq
    have h2 : |z.im * q| = (c + 1) * q := by rw [abs_mul, hz2, abs_of_nonneg hq0]
    have h3 := abs_sub_abs_le_abs_sub (z.im * q) (⟪j (Δ w), A w⟫_ℂ).im
    rw [h2, abs_sub_comm] at h3
    linarith [hcomm w]
  have hup : ∀ k, ‖⟪j (Δ (v k)), T (v k)⟫_ℂ‖ ≤
      ‖j (Δ (v k)) - φ‖ * ((2 * c + 1) * ‖j (Δ (v k))‖) := fun k => by
    have h1 : ⟪j (Δ (v k)), T (v k)⟫_ℂ = ⟪j (Δ (v k)) - φ, T (v k)⟫_ℂ := by
      rw [inner_sub_left, hφT, sub_zero]
    rw [h1]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _))
  have hv0 : Tendsto (fun k => j (v k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖j (Δ (v k)) - φ‖ * ((2 * c + 1) * ‖j (Δ (v k))‖)) atTop (𝓝 0) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim').mul (hlim'.norm.const_mul (2 * c + 1))
      rwa [zero_mul] at h2
    have h3 : Tendsto (fun k => ‖j (v k)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun k => (hlow _).trans (hup k)) h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h4
  refine h.denseRange.eq_zero_of_inner_left ℂ fun w => ?_
  have h1 := hlim'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j w))
  have h2 := hv0.inner (𝕜 := ℂ) (tendsto_const_nhds (x := j (Δ w)))
  rw [inner_zero_left] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun k => (hΔ.symm _ _).symm)

end IsFullGenerator

end QuantumEnsembles
