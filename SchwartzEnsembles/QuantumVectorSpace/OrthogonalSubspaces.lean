/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.OrthogonalSubspace
public import SchwartzEnsembles.QuantumVectorSpace.Axioms
import ForMathlib.Analysis.InnerProductSpace.Orthomodular

/-!
# Orthogonal subspaces of the ensembles over a quantum vector space

Proposition 17 (a) and (b) of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`).

For a subspace `F` of a quantum vector space `V` let `Fᗮ` be the set of the `v ∈ V` that are
orthogonal to `F`. The subspace is *orthoclosed* if `Fᗮᗮ = F`. Let `D(F)` be the set of the
ensembles in `D_S(V)` whose eigenstates with non-zero weight are in `F`.

**Proposition 17.**
* (a) The orthogonal subspaces of `D_S(V)` are the sets `D(F)` with `F` orthoclosed, and
  `D(F)ᗮ = D(Fᗮ)`. So the lattice of the orthogonal subspaces is the one of the orthoclosed
  subspaces of `V`.
* (b) The lattice is orthomodular if and only if `V = H`.

For (b) the note cites the theorem of Amemiya and Araki. It is proved in
`Submodule.completeSpace_iff_orthomodular`.

By Corollary 10 (1) of `QM3-op1`, `V ≠ H` if `V` satisfies the entropy condition and `H` has
infinite dimension. Then the lattice is not orthomodular.

## Main definitions

* `orthocomplement j F`, `IsOrthoclosed j F`: the subspaces `Fᗮ` of `V`, and `Fᗮᗮ = F`;
* `IsStateSpace.ensemblesIn F`: the set `D(F)`.

## Main results

* `orthomodular_iff_surjective`: the theorem of Amemiya and Araki for `V`;
* `IsStateSpace.orthogonal_iff_inner_eq_zero`: two ensembles are orthogonal if and only if their
  eigenstates with non-zero weights are;
* `IsStateSpace.orthogonalSet_ensemblesIn`, `IsStateSpace.isOrthogonalSubspace_iff`,
  `IsStateSpace.ensemblesIn_subset_iff`: **Proposition 17 (a)**;
* `IsStateSpace.isOrthomodular_iff`: **Proposition 17 (b)**;
* `IsStateSpace.not_isOrthomodular`: the entropy condition excludes orthomodularity.
-/

open Convexity unitInterval QuantumMechanics QuantumVectorSpaces ProbabilisticTheory EnsembleSpace
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {V H ι : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V} {F G : Submodule ℂ V}

/-! ### The orthoclosed subspaces of `V` -/

/-- The subspace `Fᗮ` of the `v ∈ V` that are orthogonal to `F`. -/
def orthocomplement (j : V →ₗ[ℂ] H) (F : Submodule ℂ V) : Submodule ℂ V := ((F.map j)ᗮ).comap j

lemma mem_orthocomplement {v : V} : v ∈ orthocomplement j F ↔ ∀ f ∈ F, ⟪j f, j v⟫_ℂ = 0 := by
  rw [orthocomplement, Submodule.mem_comap, Submodule.mem_orthogonal]
  exact ⟨fun h f hf => h _ ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

/-- An orthoclosed subspace of `V`: `Fᗮᗮ = F`. -/
def IsOrthoclosed (j : V →ₗ[ℂ] H) (F : Submodule ℂ V) : Prop :=
  orthocomplement j (orthocomplement j F) = F

lemma le_orthocomplement_comm : F ≤ orthocomplement j G ↔ G ≤ orthocomplement j F :=
  ⟨fun h _ hg => mem_orthocomplement.2 fun _ hf =>
      inner_eq_zero_symm.1 (mem_orthocomplement.1 (h hf) _ hg),
    fun h _ hf => mem_orthocomplement.2 fun _ hg =>
      inner_eq_zero_symm.1 (mem_orthocomplement.1 (h hg) _ hf)⟩

lemma orthocomplement_anti (h : F ≤ G) : orthocomplement j G ≤ orthocomplement j F :=
  fun _ hv => mem_orthocomplement.2 fun f hf => mem_orthocomplement.1 hv f (h hf)

lemma le_orthocomplement_orthocomplement : F ≤ orthocomplement j (orthocomplement j F) :=
  le_orthocomplement_comm.1 le_rfl

lemma isOrthoclosed_orthocomplement (j : V →ₗ[ℂ] H) (F : Submodule ℂ V) :
    IsOrthoclosed j (orthocomplement j F) :=
  le_antisymm (orthocomplement_anti le_orthocomplement_orthocomplement)
    le_orthocomplement_orthocomplement

lemma orthocomplement_sup :
    orthocomplement j (F ⊔ G) = orthocomplement j F ⊓ orthocomplement j G := by
  rw [orthocomplement, Submodule.map_sup, ← Submodule.inf_orthogonal, Submodule.comap_inf]
  rfl

/-- Vectors of `V` that are zero in `H` are in every orthoclosed subspace. -/
lemma IsOrthoclosed.ker_le (hF : IsOrthoclosed j F) : LinearMap.ker j ≤ F := fun v hv => by
  rw [← show _ = F from hF]
  exact mem_orthocomplement.2 fun f _ => by rw [LinearMap.mem_ker.1 hv, inner_zero_right]

lemma IsOrthoclosed.mem_iff (hF : IsOrthoclosed j F) {v : V} : j v ∈ F.map j ↔ v ∈ F := by
  rw [← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.2 hF.ker_le]

/-- The orthocomplement in `V` and the one in the range of `j`. -/
private lemma orthocomplement_eq_comap (F : Submodule ℂ V) :
    orthocomplement j F = (F.map j.rangeRestrict)ᗮ.comap j.rangeRestrict := by
  ext v
  rw [mem_orthocomplement, Submodule.mem_comap, Submodule.mem_orthogonal]
  exact ⟨by rintro h _ ⟨f, hf, rfl⟩; exact h f hf, fun h f hf => h _ ⟨f, hf, rfl⟩⟩

private lemma orthocomplement_comap (K : Submodule ℂ (LinearMap.range j)) :
    orthocomplement j (K.comap j.rangeRestrict) = Kᗮ.comap j.rangeRestrict := by
  rw [orthocomplement_eq_comap,
    Submodule.map_comap_eq_of_surjective j.surjective_rangeRestrict]

/-- If some `f ∈ Fᗮ` with `f ≠ 0` in `H` is in the orthoclosed subspace that is generated by `F` and
`ψ`, then `ψ` is the sum of an element of `Fᗮᗮ` and one of `Fᗮ`. -/
theorem mem_sup_orthocomplement_of_mem_inf {ψ f : V} (hf : j f ≠ 0)
    (hfG : f ∈ orthocomplement j (orthocomplement j (F ⊔ ℂ ∙ ψ)))
    (hfF : f ∈ orthocomplement j F) :
    ψ ∈ orthocomplement j (orthocomplement j F) ⊔ orthocomplement j F := by
  have h1 : j.rangeRestrict ψ ∈ (F.map j.rangeRestrict)ᗮᗮ ⊔ (F.map j.rangeRestrict)ᗮ := by
    refine Submodule.mem_sup_orthogonal_of_mem_inf (f := j.rangeRestrict f)
      (fun h0 => hf (congrArg Subtype.val h0)) ?_ ?_
    · rwa [orthocomplement_eq_comap (F ⊔ ℂ ∙ ψ), orthocomplement_comap, Submodule.map_sup,
        Submodule.map_span, Set.image_singleton] at hfG
    · rwa [orthocomplement_eq_comap] at hfF
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, rfl⟩ := j.surjective_rangeRestrict a
  obtain ⟨b, rfl⟩ := j.surjective_rangeRestrict b
  have hF := orthocomplement_eq_comap (j := j) F
  have hF' : a ∈ orthocomplement j (orthocomplement j F) := by
    rwa [hF, orthocomplement_comap]
  have h2 : j (ψ - a - b) = 0 := by
    have h3 := congrArg Subtype.val hab
    change j a + j b = j ψ at h3
    rw [map_sub, map_sub, ← h3]
    abel
  refine Submodule.mem_sup.2 ⟨a + (ψ - a - b), add_mem hF'
    ((isOrthoclosed_orthocomplement j _).ker_le h2), b, hF ▸ hb, by abel⟩

/-- **The theorem of Amemiya and Araki** for a dense subspace `V` of a Hilbert space `H`: the
orthoclosed subspaces of `V` form an orthomodular lattice if and only if `V = H`. -/
theorem orthomodular_iff_surjective [CompleteSpace H] (hj : DenseRange j) :
    (∀ F G : Submodule ℂ V, IsOrthoclosed j F → IsOrthoclosed j G → F ≤ G →
      orthocomplement j (orthocomplement j (F ⊔ G ⊓ orthocomplement j F)) = G) ↔
        Function.Surjective j := by
  have hsurj : Function.Surjective j ↔ CompleteSpace (LinearMap.range j) := by
    refine Iff.trans ?_ (completeSpace_coe_iff_isComplete (s := (LinearMap.range j : Set H))).symm
    constructor
    · intro h
      rw [LinearMap.range_eq_top.2 h]
      exact isClosed_univ.isComplete
    · intro h x
      have h1 : closure (Set.range j) = Set.range j := h.isClosed.closure_eq
      rw [← LinearMap.mem_range, ← SetLike.mem_coe, LinearMap.coe_range, ← h1]
      exact hj x
  have hinj := Submodule.comap_injective_of_surjective (f := j.rangeRestrict)
    j.surjective_rangeRestrict
  have hcl : ∀ K : Submodule ℂ (LinearMap.range j),
      IsOrthoclosed j (K.comap j.rangeRestrict) ↔ Kᗮᗮ = K := fun K => by
    rw [IsOrthoclosed, orthocomplement_comap, orthocomplement_comap, hinj.eq_iff]
  have hgen : ∀ K L : Submodule ℂ (LinearMap.range j),
      orthocomplement j (orthocomplement j (K.comap j.rangeRestrict ⊔ L.comap j.rangeRestrict ⊓
        orthocomplement j (K.comap j.rangeRestrict))) =
          ((K ⊔ L ⊓ Kᗮ)ᗮᗮ).comap j.rangeRestrict := fun K L => by
    rw [orthocomplement_comap, ← Submodule.comap_inf, orthocomplement_sup, orthocomplement_comap,
      orthocomplement_comap, ← Submodule.comap_inf, Submodule.inf_orthogonal,
      orthocomplement_comap]
  rw [hsurj, Submodule.completeSpace_iff_orthomodular (𝕜 := ℂ)]
  constructor
  · intro h K L hK hL hKL
    have h1 := h _ _ ((hcl K).2 hK) ((hcl L).2 hL) (Submodule.comap_mono hKL)
    rw [hgen] at h1
    exact hinj h1
  · intro h F G hF hG hFG
    have hF' : (F.map j.rangeRestrict).comap j.rangeRestrict = F := by
      rw [Submodule.comap_map_eq, LinearMap.ker_rangeRestrict, sup_eq_left.2 hF.ker_le]
    have hG' : (G.map j.rangeRestrict).comap j.rangeRestrict = G := by
      rw [Submodule.comap_map_eq, LinearMap.ker_rangeRestrict, sup_eq_left.2 hG.ker_le]
    have h1 := h _ _ ((hcl _).1 (hF'.symm ▸ hF)) ((hcl _).1 (hG'.symm ▸ hG))
      (Submodule.map_mono hFG)
    have h2 := hgen (F.map j.rangeRestrict) (G.map j.rangeRestrict)
    rwa [h1, hF', hG'] at h2

/-! ### Orthogonal ensembles -/

/-- `ρ τ = 0` if and only if the eigenstates of `ρ` and `τ` with non-zero weights are orthogonal. -/
lemma mul_eq_zero_iff_inner_eq_zero [CompleteSpace H] {ρ τ : H →L[ℂ] H}
    (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ) :
    ρ * τ = 0 ↔ ∀ (φ ψ : H) (μ ν : ℂ), μ ≠ 0 → ν ≠ 0 → ρ φ = μ • φ → τ ψ = ν • ψ →
      ⟪φ, ψ⟫_ℂ = 0 := by
  have hs : ∀ x y, ⟪ρ x, y⟫_ℂ = ⟪x, ρ y⟫_ℂ := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hρ.isSelfAdjoint) x y
  constructor
  · intro h0 φ ψ μ ν hμ hν hφ hψ
    have h1 : ρ ψ = 0 := by
      have h2 : ρ (τ ψ) = 0 := by rw [← mul_apply_eq_comp, h0]; rfl
      rw [hψ, map_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_left hν
    have h3 := hs φ ψ
    rw [hφ, h1, inner_zero_right, inner_smul_left] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by simpa using hμ)
  · intro h0
    obtain ⟨_, b, μ, -, hb, -⟩ := hρ.isTraceClass.exists_hasSum_rankOne hρ.nonneg
    obtain ⟨_, e, ν, -, he, -⟩ := hτ.isTraceClass.exists_hasSum_rankOne hτ.nonneg
    have h1 : ∀ k, (ρ * τ) (e k) = 0 := fun k => by
      rw [mul_apply_eq_comp, he, map_smul]
      rcases eq_or_ne (ν k : ℂ) 0 with hk | hk
      · rw [hk, zero_smul]
      refine smul_eq_zero_of_right _ ((b.hasSum_repr (ρ (e k))).unique
        (hasSum_zero.congr_fun fun i => ?_))
      rw [b.repr_apply_apply, ← hs, hb, inner_smul_left]
      rcases eq_or_ne (μ i : ℂ) 0 with hi | hi
      · rw [hi, map_zero, zero_mul, zero_smul]
      · rw [h0 _ _ _ _ hi hk (hb i) (he k), mul_zero, zero_smul]
    refine ContinuousLinearMap.ext fun x => ((e.hasSum_repr x).mapL (ρ * τ)).unique
      (hasSum_zero.congr_fun fun k => ?_)
    rw [map_smul, h1, smul_zero]

namespace IsStateSpace

variable [CompleteSpace H] (h : IsStateSpace j X)
include h

/-- **Two ensembles are orthogonal if and only if their eigenstates with non-zero weights are.** -/
theorem orthogonal_iff_inner_eq_zero [Nontrivial H] {ρ τ : h.FiniteEntropyEnsembles} :
    Orthogonal ρ τ ↔ ∀ (φ ψ : H) (μ ν : ℂ), μ ≠ 0 → ν ≠ 0 → ρ.1 φ = μ • φ → τ.1 ψ = ν • ψ →
      ⟪φ, ψ⟫_ℂ = 0 :=
  h.orthogonal_iff.trans (mul_eq_zero_iff_inner_eq_zero ρ.2.1.1 τ.2.1.1)

/-! ### Proposition 17 (a) -/

/-- **The set `D(F)`** of the ensembles whose eigenstates with non-zero weight are in `F`. -/
def ensemblesIn (F : Submodule ℂ V) : Set h.FiniteEntropyEnsembles :=
  {ρ | ∀ (φ : H) (μ : ℂ), μ ≠ 0 → ρ.1 φ = μ • φ → φ ∈ F.map j}

/-- The subspace of `V` that is spanned by the eigenstates, with non-zero weights, of the ensembles
in `U`. -/
def eigenstates (U : Set h.FiniteEntropyEnsembles) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ ρ ∈ U, ∃ μ : ℂ, μ ≠ 0 ∧ ρ.1 (j v) = μ • j v}

/-- The pure ensembles of `F` are in `D(F)`. -/
lemma pureEnsemble_mem_ensemblesIn {v : V} (hv : ‖j v‖ = 1) (hvF : v ∈ F) :
    h.pureEnsemble v hv ∈ h.ensemblesIn F := fun φ μ hμ hφ => by
  change Wigner.proj (j v) φ = _ at hφ
  rw [InnerProductSpace.rankOne_apply] at hφ
  refine ⟨(μ⁻¹ * ⟪j v, φ⟫_ℂ) • v, F.smul_mem _ hvF, ?_⟩
  rw [map_smul, mul_smul, hφ, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- The set `Uᗮ` for a set `U` of ensembles. -/
theorem orthogonalSet_eq [Nontrivial H] (U : Set h.FiniteEntropyEnsembles) :
    orthogonalSet U = h.ensemblesIn (orthocomplement j (h.eigenstates U)) := by
  ext τ
  constructor
  · intro hτ ψ ν hν hψ
    obtain ⟨w, rfl⟩ := τ.2.1.exists_eq_of_apply_eq_smul h hν hψ
    refine ⟨w, mem_orthocomplement.2 fun f hf => ?_, rfl⟩
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨ρ, hρ, μ, hμ, hf⟩ := hf
      exact h.orthogonal_iff_inner_eq_zero.1 (hτ ρ hρ) _ _ μ ν hμ hν hf hψ
    | zero => rw [map_zero, inner_zero_left]
    | add f g _ _ hf hg => rw [map_add, inner_add_left, hf, hg, add_zero]
    | smul a f _ hf => rw [map_smul, inner_smul_left, hf, mul_zero]
  · refine fun hτ ρ hρ => h.orthogonal_iff_inner_eq_zero.2 fun φ ψ μ ν hμ hν hφ hψ => ?_
    obtain ⟨v, rfl⟩ := ρ.2.1.exists_eq_of_apply_eq_smul h hμ hφ
    obtain ⟨w, hw, rfl⟩ := hτ ψ ν hν hψ
    exact mem_orthocomplement.1 hw v (Submodule.subset_span ⟨ρ, hρ, μ, hμ, hφ⟩)

/-- The eigenstates of the ensembles in `D(F)` and `F` have the same orthocomplement. -/
lemma orthocomplement_eigenstates_ensemblesIn (F : Submodule ℂ V) :
    orthocomplement j (h.eigenstates (h.ensemblesIn F)) = orthocomplement j F := by
  refine le_antisymm (fun w hw => mem_orthocomplement.2 fun f hf => ?_) fun w hw =>
    mem_orthocomplement.2 fun f hf => ?_
  · rcases eq_or_ne (j f) 0 with h0 | h0
    · rw [h0, inner_zero_left]
    set r : ℂ := ((‖j f‖⁻¹ : ℝ) : ℂ)
    have hr : r ≠ 0 := by simpa [r] using h0
    have h1 : ‖j (r • f)‖ = 1 := norm_smul_inv h0
    have h2 := mem_orthocomplement.1 hw (r • f) (Submodule.subset_span
      ⟨_, h.pureEnsemble_mem_ensemblesIn h1 (F.smul_mem r hf), 1, one_ne_zero, by
        change Wigner.proj (j (r • f)) _ = _
        rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, h1]
        simp⟩)
    rw [map_smul, inner_smul_left] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by simpa using hr)
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨ρ, hρ, μ, hμ, hf⟩ := hf
      obtain ⟨g, hg, hgf⟩ := hρ _ μ hμ hf
      rw [← hgf]
      exact mem_orthocomplement.1 hw g hg
    | zero => rw [map_zero, inner_zero_left]
    | add f g _ _ hf hg => rw [map_add, inner_add_left, hf, hg, add_zero]
    | smul a f _ hf => rw [map_smul, inner_smul_left, hf, mul_zero]

/-- **Proposition 17 (a)**: `D(F)ᗮ = D(Fᗮ)`. -/
theorem orthogonalSet_ensemblesIn [Nontrivial H] (F : Submodule ℂ V) :
    orthogonalSet (h.ensemblesIn F) = h.ensemblesIn (orthocomplement j F) := by
  rw [h.orthogonalSet_eq, h.orthocomplement_eigenstates_ensemblesIn]

/-- **Proposition 17 (a)**: `D(F)` for an orthoclosed `F` is an orthogonal subspace. -/
theorem isOrthogonalSubspace_ensemblesIn [Nontrivial H] (hF : IsOrthoclosed j F) :
    IsOrthogonalSubspace (h.ensemblesIn F) := by
  rw [IsOrthogonalSubspace, h.orthogonalSet_ensemblesIn, h.orthogonalSet_ensemblesIn, hF]

/-- **Proposition 17 (a)**: the orthogonal subspaces of `D_S(V)` are the sets `D(F)` with
`F = Fᗮᗮ ⊆ V`. -/
theorem isOrthogonalSubspace_iff [Nontrivial H] {U : Set h.FiniteEntropyEnsembles} :
    IsOrthogonalSubspace U ↔ ∃ F, IsOrthoclosed j F ∧ U = h.ensemblesIn F := by
  constructor
  · intro hU
    refine ⟨_, isOrthoclosed_orthocomplement j (h.eigenstates (orthogonalSet U)), ?_⟩
    rw [← h.orthogonalSet_eq]
    exact hU.symm
  · rintro ⟨F, hF, rfl⟩
    exact h.isOrthogonalSubspace_ensemblesIn hF

/-- **Proposition 17 (a)**: `F ↦ D(F)` is an embedding of ordered sets. -/
theorem ensemblesIn_subset_iff (hG : IsOrthoclosed j G) :
    h.ensemblesIn F ⊆ h.ensemblesIn G ↔ F ≤ G := by
  refine ⟨fun hFG f hf => ?_, fun hFG ρ hρ φ μ hμ hφ => Submodule.map_mono hFG (hρ φ μ hμ hφ)⟩
  rw [← show _ = G from hG]
  refine (orthocomplement_anti ?_ : orthocomplement j (orthocomplement j F) ≤ _)
    (le_orthocomplement_orthocomplement hf)
  rw [← h.orthocomplement_eigenstates_ensemblesIn, ← h.orthocomplement_eigenstates_ensemblesIn F]
  refine orthocomplement_anti (Submodule.span_mono ?_)
  rintro v ⟨ρ, hρ, h1⟩
  exact ⟨ρ, hFG hρ, h1⟩

lemma ensemblesIn_inf (F : Submodule ℂ V) (hG : IsOrthoclosed j G) :
    h.ensemblesIn (F ⊓ G) = h.ensemblesIn F ∩ h.ensemblesIn G := by
  refine Set.Subset.antisymm (fun ρ hρ => ⟨fun φ μ hμ hφ => Submodule.map_mono inf_le_left
    (hρ φ μ hμ hφ), fun φ μ hμ hφ => Submodule.map_mono inf_le_right (hρ φ μ hμ hφ)⟩) ?_
  rintro ρ ⟨h1, h2⟩ φ μ hμ hφ
  obtain ⟨v, hv, rfl⟩ := h1 φ μ hμ hφ
  exact ⟨v, ⟨hv, hG.mem_iff.1 (h2 _ μ hμ hφ)⟩, rfl⟩

/-- No ensemble has all its eigenstates in the zero subspace. -/
lemma ensemblesIn_bot : h.ensemblesIn ⊥ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ρ hρ => ρ.2.1.1.ne_zero ?_
  obtain ⟨_, b, μ, -, hb, -⟩ := ρ.2.1.1.isTraceClass.exists_hasSum_rankOne ρ.2.1.1.nonneg
  refine ContinuousLinearMap.ext fun x => ((b.hasSum_repr x).mapL ρ.1).unique
    (hasSum_zero.congr_fun fun k => ?_)
  rw [map_smul, hb]
  rcases eq_or_ne (μ k : ℂ) 0 with hk | hk
  · rw [hk, zero_smul, smul_zero]
  · obtain ⟨v, hv, hvk⟩ := hρ _ _ hk (hb k)
    rw [← hvk, (Submodule.mem_bot ℂ).1 hv, map_zero, smul_zero, smul_zero]

/-- **Proposition 17 (a)**: the orthogonal subspace that is generated by `D(F)` and `D(G)` is
`D((F ⊔ G)ᗮᗮ)`. -/
theorem orthogonalSet_orthogonalSet_union [Nontrivial H] (F G : Submodule ℂ V) :
    orthogonalSet (orthogonalSet (h.ensemblesIn F ∪ h.ensemblesIn G)) =
      h.ensemblesIn (orthocomplement j (orthocomplement j (F ⊔ G))) := by
  rw [orthogonalSet_union, h.orthogonalSet_ensemblesIn, h.orthogonalSet_ensemblesIn,
    ← h.ensemblesIn_inf _ (isOrthoclosed_orthocomplement j G),
    ← orthocomplement_sup, h.orthogonalSet_ensemblesIn]

/-! ### Proposition 17 (b) -/

/-- **Proposition 17 (b).** The orthogonal subspaces of `D_S(V)` form an orthomodular lattice if and
only if `V = H`. -/
theorem isOrthomodular_iff [Nontrivial H] :
    IsOrthomodular h.FiniteEntropyEnsembles ↔ Function.Surjective j := by
  rw [← orthomodular_iff_surjective h.denseRange]
  -- the law for `D(F)` and `D(G)` is the law for `F` and `G`
  have key : ∀ F G : Submodule ℂ V, IsOrthoclosed j G →
      orthogonalSet (orthogonalSet (h.ensemblesIn F ∪
        h.ensemblesIn G ∩ orthogonalSet (h.ensemblesIn F))) =
      h.ensemblesIn (orthocomplement j (orthocomplement j (F ⊔ G ⊓ orthocomplement j F))) :=
    fun F G hG => by
      rw [h.orthogonalSet_ensemblesIn, ← h.ensemblesIn_inf _ (isOrthoclosed_orthocomplement j F),
        h.orthogonalSet_orthogonalSet_union]
  constructor
  · intro hO F G hF hG hFG
    have h1 := hO _ _ (h.isOrthogonalSubspace_ensemblesIn hF)
      (h.isOrthogonalSubspace_ensemblesIn hG) ((h.ensemblesIn_subset_iff hG).2 hFG)
    rw [key F G hG] at h1
    exact le_antisymm ((h.ensemblesIn_subset_iff hG).1 h1.subset)
      ((h.ensemblesIn_subset_iff (isOrthoclosed_orthocomplement j _)).1 h1.superset)
  · intro hO U W hU hW hUW
    obtain ⟨F, hF, rfl⟩ := h.isOrthogonalSubspace_iff.1 hU
    obtain ⟨G, hG, rfl⟩ := h.isOrthogonalSubspace_iff.1 hW
    rw [key F G hG, hO F G hF hG ((h.ensemblesIn_subset_iff hG).1 hUW)]

/-- If `V` satisfies the entropy condition and `H` has infinite dimension, then the orthogonal
subspaces of the ensemble space do not form an orthomodular lattice. -/
theorem not_isOrthomodular [Nontrivial H] (hc : EntropyCondition j X)
    (hH : ¬ FiniteDimensional ℂ H) : ¬ IsOrthomodular h.FiniteEntropyEnsembles := fun hO =>
  not_surjective_of_forall_entropy_ne_top h hH (h.entropyCondition_iff.1 hc)
    (h.isOrthomodular_iff.1 hO)

end IsStateSpace

end QuantumEnsembles
