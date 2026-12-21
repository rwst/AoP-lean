/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FractionCapacity
public import EnsembleSpace.SubspaceLattice

/-!
# Complementary fraction capacities

The proposition `pm-es-complementaryFractionCapacity` of the book (chapter *Ensemble spaces*). For
an event of classical probability the probabilities of the event and of its complement add up to
one. Suppose that the fraction capacities do the same: `fcap_e(A) + fcap_e(Aᴿ) = 1` for every
ensemble `e` and every subspace `A`, where `R` is separateness or orthogonality. Then the fraction
capacity of each subspace respects mixing. In the case of separateness the space is
monodecomposable. In the case of orthogonality the lattice of the orthogonal subspaces is a complete
Boolean subalgebra of the lattice of the separate subspaces, with the same complements.

Some parts need no assumption. The fraction capacity of every set is concave in the ensemble. An
orthogonal subspace `A` consists of the ensembles with the fraction capacity one, and `A^⫫` of the
ensembles with the fraction capacity zero.

## Main definitions

* `EnsembleSpace.HasComplementaryCapacity R`: the assumption `fcap_e(A) + fcap_e(Aᴿ) = 1`;
* `EnsembleSpace.HasComplementaryCapacity.toSeparate`: the inclusion of the lattice of the
  orthogonal subspaces into the lattice of the separate subspaces, a homomorphism of complete
  lattices;
* `EnsembleSpace.HasComplementaryCapacity.completeBooleanAlgebra`.

## Main results

* `EnsembleSpace.le_fractionCapacity_mix`: concavity;
* `EnsembleSpace.IsOrthogonalSubspace.fractionCapacity_eq_one_iff`,
  `EnsembleSpace.IsOrthogonalSubspace.fractionCapacity_eq_zero_iff`;
* `EnsembleSpace.HasComplementaryCapacity.fractionCapacity_mix`: affinity;
* `EnsembleSpace.HasComplementaryCapacity.monodecomposable`;
* `EnsembleSpace.HasComplementaryCapacity.orthogonalSet_eq_separateSet`,
  `EnsembleSpace.HasComplementaryCapacity.toSeparate_injective`,
  `EnsembleSpace.HasComplementaryCapacity.toSeparate_compl`.
-/

@[expose] public noncomputable section

open Convexity Filter Order Real Set Topology unitInterval
open scoped ENNReal

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

/-! ### Concavity -/

section Concave

variable {e : X} {A : Set X}

lemma fractionCapacity_ne_top : fractionCapacity e A ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top fractionCapacity_le_one

/-- A decomposition of `e` with a part in the hull of `A` almost as large as the fraction
capacity. -/
lemma exists_eq_mix_of_lt_fractionCapacity (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : I), ∃ a ∈ convexHull ℝ A, ∃ b : X, e = mix p a b ∧
      (fractionCapacity e A).toReal - ε < p := by
  by_contra! h
  have h₀ : 0 ≤ (fractionCapacity e A).toReal - ε := by
    obtain ⟨a, ha⟩ := hA
    simpa using h 0 a (subset_convexHull_self ha) e (by simp)
  have h₁ : fractionCapacity e A ≤ ENNReal.ofReal ((fractionCapacity e A).toReal - ε) :=
    fractionCapacity_le_iff.2 fun a ha p b he ↦ ENNReal.ofReal_le_ofReal (h p a ha b he)
  have h₂ := ENNReal.toReal_le_of_le_ofReal h₀ h₁
  linarith

variable [IsCancellativeConvexSpace ℝ X]

/-- A mixture of two mixtures, sorted by their first and second parts. -/
lemma exists_mix_mix_mix_eq (p l m : I) (a₁ a₂ b₁ b₂ : X) :
    ∃ r s t : I, (r : ℝ) = p * l + σ p * m ∧
      mix p (mix l a₁ a₂) (mix m b₁ b₂) = mix r (mix s a₁ b₁) (mix t a₂ b₂) := by
  have key (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ∃ s : I, (u + v) * s = u ∧ (u + v) * σ s = v := by
    rcases (add_nonneg hu hv).eq_or_lt with h | h
    · exact ⟨0, by rw [← h]; linarith, by rw [← h]; linarith⟩
    · refine ⟨⟨u / (u + v), by positivity, (div_le_one h).2 (by linarith)⟩, ?_, ?_⟩
      · exact mul_div_cancel₀ _ h.ne'
      · rw [coe_symm_eq, mul_sub, mul_one]
        change u + v - (u + v) * (u / (u + v)) = v
        rw [mul_div_cancel₀ _ h.ne', add_sub_cancel_left]
  obtain ⟨s, hs₁, hs₂⟩ := key _ _ (mul_nonneg p.2.1 l.2.1) (mul_nonneg (σ p).2.1 m.2.1)
  obtain ⟨t, ht₁, ht₂⟩ := key _ _ (mul_nonneg p.2.1 (σ l).2.1) (mul_nonneg (σ p).2.1 (σ m).2.1)
  have hr : (p * l + σ p * m : ℝ) + (p * σ l + σ p * σ m) = 1 := by
    simp only [coe_symm_eq]
    ring
  have h₁ := add_nonneg (mul_nonneg p.2.1 l.2.1) (mul_nonneg (σ p).2.1 m.2.1)
  have h₂ := add_nonneg (mul_nonneg p.2.1 (σ l).2.1) (mul_nonneg (σ p).2.1 (σ m).2.1)
  refine ⟨⟨p * l + σ p * m, h₁, by linarith⟩, s, t, rfl,
    LinearExtension.of_injective (R := ℝ) ?_⟩
  simp only [of_mix, smul_add, smul_smul]
  have h₃ : ((σ ⟨p * l + σ p * m, h₁, by linarith⟩ : I) : ℝ) = p * σ l + σ p * σ m := by
    rw [coe_symm_eq]
    linarith
  rw [h₃, hs₁, hs₂, ht₁, ht₂]
  abel

/-- **The fraction capacity of a set is concave in the ensemble.** -/
theorem le_fractionCapacity_mix (p : I) (a b : X) (A : Set X) :
    ENNReal.ofReal p * fractionCapacity a A + ENNReal.ofReal (σ p) * fractionCapacity b A ≤
      fractionCapacity (mix p a b) A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hp := p.2.1
  have hp' := (σ p).2.1
  rw [← ENNReal.ofReal_toReal (fractionCapacity_ne_top (e := a) (A := A)),
    ← ENNReal.ofReal_toReal (fractionCapacity_ne_top (e := b) (A := A)),
    ← ENNReal.ofReal_toReal (fractionCapacity_ne_top (e := mix p a b) (A := A)),
    ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hp', ← ENNReal.ofReal_add
      (mul_nonneg hp ENNReal.toReal_nonneg) (mul_nonneg hp' ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨l, a₁, ha₁, a₂, ha, hl⟩ := exists_eq_mix_of_lt_fractionCapacity (e := a) hA hε
  obtain ⟨m, b₁, hb₁, b₂, hb, hm⟩ := exists_eq_mix_of_lt_fractionCapacity (e := b) hA hε
  obtain ⟨r, s, t, hr, h⟩ := exists_mix_mix_mix_eq p l m a₁ a₂ b₁ b₂
  have h₁ := le_fractionCapacity (isConvexSet_iff_mix_mem.1 .convexHull s a₁ ha₁ b₁ hb₁) r h
  rw [← ha, ← hb] at h₁
  have h₂ := (ENNReal.ofReal_le_iff_le_toReal fractionCapacity_ne_top).1 h₁
  have h₃ := coe_add_coe_symm p
  have h₄ := mul_le_mul_of_nonneg_left hl.le hp
  have h₅ := mul_le_mul_of_nonneg_left hm.le hp'
  calc _ ≤ (r : ℝ) + ε * (p + σ p) := by rw [hr]; linarith
    _ ≤ _ := by rw [h₃, mul_one]; linarith

end Concave

/-- An assumption on the subspaces of a symmetric relation: the fraction capacities of a subspace
and of its complement add up to one. -/
def HasComplementaryCapacity (R : X → X → Prop) [Std.Symm R] : Prop :=
  ∀ (e : X) (A : Concept X X R), fractionCapacity e A.extent + fractionCapacity e Aᶜ.extent = 1

/-- **Complementary fraction capacities respect mixing.** -/
theorem HasComplementaryCapacity.fractionCapacity_mix [IsCancellativeConvexSpace ℝ X]
    {R : X → X → Prop} [Std.Symm R] (h : HasComplementaryCapacity R) (A : Concept X X R) (p : I)
    (a b : X) : fractionCapacity (mix p a b) A.extent =
      ENNReal.ofReal p * fractionCapacity a A.extent +
        ENNReal.ofReal (σ p) * fractionCapacity b A.extent := by
  refine le_antisymm ?_ (le_fractionCapacity_mix p a b _)
  have h₁ : ENNReal.ofReal p + ENNReal.ofReal (σ p) = 1 := by
    rw [← ENNReal.ofReal_add p.2.1 (σ p).2.1, coe_add_coe_symm, ENNReal.ofReal_one]
  refine (ENNReal.add_le_add_iff_right (fractionCapacity_ne_top (e := mix p a b)
    (A := Aᶜ.extent))).1 ?_
  calc fractionCapacity (mix p a b) A.extent + fractionCapacity (mix p a b) Aᶜ.extent
      = ENNReal.ofReal p * (fractionCapacity a A.extent + fractionCapacity a Aᶜ.extent) +
        ENNReal.ofReal (σ p) * (fractionCapacity b A.extent + fractionCapacity b Aᶜ.extent) := by
        rw [h, h, h, mul_one, mul_one, h₁]
    _ = (ENNReal.ofReal p * fractionCapacity a A.extent +
          ENNReal.ofReal (σ p) * fractionCapacity b A.extent) +
        (ENNReal.ofReal p * fractionCapacity a Aᶜ.extent +
          ENNReal.ofReal (σ p) * fractionCapacity b Aᶜ.extent) := by ring
    _ ≤ _ := add_le_add_right (le_fractionCapacity_mix p a b _) _

/-! ### Separate subspaces -/

namespace HasComplementaryCapacity

variable [IsCancellativeConvexSpace ℝ X]

/-- If the capacities are complementary, then a separate subspace consists of the ensembles with the
fraction capacity one. -/
theorem fractionCapacity_eq_one_iff (h : HasComplementaryCapacity (Separate (X := X)))
    (A : SeparateSubspace X) {e : X} : fractionCapacity e A.extent = 1 ↔ e ∈ A.extent := by
  refine ⟨fun h₁ ↦ ?_, fun he ↦ fractionCapacity_eq_one (subset_convexHull_self he)⟩
  have h₂ : fractionCapacity e Aᶜ.extent = 0 := by
    have := h e A
    rw [h₁] at this
    simpa using this
  rw [← A.lowerPolar_intent]
  intro b hb hc
  obtain ⟨c, hce, hcb⟩ := hasCommonComponent_iff.1 hc
  exact fractionCapacity_eq_zero_iff.1 h₂ c
    (subset_convexHull_self (Aᶜ.isSeparateSubspace.mem_of_isComponent hb hcb)) hce

/-- **If the fraction capacities of separate complements add up to one, the ensemble space is
monodecomposable.** -/
theorem monodecomposable (h : HasComplementaryCapacity (Separate (X := X))) :
    Monodecomposable X := by
  refine monodecomposable_iff.2 (preservesSeparateness_iff_isConvexSet.2 fun U hU ↦
    isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ ?_)
  let A : SeparateSubspace X := .ofIsExtent _ _ (isSeparateSubspace_iff_isExtent.1 hU)
  refine (h.fractionCapacity_eq_one_iff A).1 ?_
  rw [h.fractionCapacity_mix, (h.fractionCapacity_eq_one_iff A).2 ha,
    (h.fractionCapacity_eq_one_iff A).2 hb, mul_one, mul_one,
    ← ENNReal.ofReal_add p.2.1 (σ p).2.1, coe_add_coe_symm, ENNReal.ofReal_one]

end HasComplementaryCapacity

/-! ### Orthogonal subspaces -/

variable [TopologicalSpace X] [EnsembleSpace X] {A : Set X}

/-- **An orthogonal subspace consists of the ensembles with the fraction capacity one.** If `e` has
arbitrarily large parts in `A`, then its mixing entropy with every `b ∈ Aᗮ` is one bit. -/
theorem IsOrthogonalSubspace.fractionCapacity_eq_one_iff (hA : IsOrthogonalSubspace A) {e : X} :
    fractionCapacity e A = 1 ↔ e ∈ A := by
  refine ⟨fun h ↦ ?_, fun he ↦ fractionCapacity_eq_one (subset_convexHull_self he)⟩
  have hne : A.Nonempty := ne_empty_iff_nonempty.1 (by rintro rfl; simp at h)
  rw [← hA]
  intro b hb
  -- parts with weights that tend to one
  have hex (n : ℕ) : ∃ p : I, ∃ a ∈ A, ∃ c : X, e = mix p a c ∧ 1 - 1 / ((n : ℝ) + 1) < p := by
    obtain ⟨p, a, ha, c, he, hp⟩ :=
      exists_eq_mix_of_lt_fractionCapacity (e := e) hne (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    rw [h, ENNReal.toReal_one] at hp
    exact ⟨p, a, hA.convexHull_subset subset_rfl ha, c, he, hp⟩
  choose p a ha c he hp using hex
  have h₀ : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ tendsto_const_nhds (fun n ↦ (hp n).le)
      fun n ↦ (p n).2.2
  have hbound (n : ℕ) : p n * log 2 - binEntropy (p n) ≤ mixingEntropy e b := by
    have h₁ := entropy_mix_ge (p n) (mix half (a n) b) (mix half (c n) b)
    rw [← mix_half_mix_mix, mix_self, ← he n] at h₁
    have h₂ := entropy_mix_le (p n) (a n) (c n)
    rw [← he n] at h₂
    have h₃ := mixingEntropy_eq_log_two_iff.2 (hb (a n) (ha n))
    have h₄ := mul_nonneg (σ (p n)).2.1 (mixingEntropy_nonneg (c n) b)
    have h₅ := binEntropy_nonneg (p n).2.1 (p n).2.2
    rw [coe_symm_eq] at *
    simp only [mixingEntropy] at h₃ h₄ ⊢
    rw [← h₃]
    nlinarith
  refine (mixingEntropy_eq_log_two_iff.1 (le_antisymm (mixingEntropy_le_log_two e b) ?_)).symm
  simpa using le_of_tendsto' ((hlim.mul_const (log 2)).sub
    ((binEntropy_continuous.tendsto 1).comp hlim)) hbound

/-- **The ensembles in which an orthogonal subspace has the fraction capacity zero** are those that
are separate from it. -/
theorem IsOrthogonalSubspace.fractionCapacity_eq_zero_iff (hA : IsOrthogonalSubspace A) {e : X} :
    fractionCapacity e A = 0 ↔ e ∈ separateSet A := by
  rw [EnsembleSpace.fractionCapacity_eq_zero_iff, hA.isConvexSet.convexHull_eq_self]
  refine ⟨fun h a ha hae ↦ ?_, fun h a ha hae ↦ h a ha hae.hasCommonComponent⟩
  obtain ⟨c, hca, hce⟩ := hasCommonComponent_iff.1 hae
  exact h c (hA.mem_of_isComponent ha hca) hce

namespace HasComplementaryCapacity

variable (h : HasComplementaryCapacity (Orthogonal (X := X)))
include h

/-- **If the fraction capacities of orthogonal complements add up to one**, then an ensemble that is
separate from an orthogonal subspace is orthogonal to it: `Aᗮ = A^⫫`. -/
theorem orthogonalSet_eq_separateSet (hA : IsOrthogonalSubspace A) :
    orthogonalSet A = separateSet A := by
  refine (orthogonalSet_subset_separateSet A).antisymm fun e he ↦ ?_
  have h₁ := h e (.ofIsExtent _ _ (isOrthogonalSubspace_iff_isExtent.1 hA))
  change fractionCapacity e A + fractionCapacity e (orthogonalSet A) = 1 at h₁
  rw [hA.fractionCapacity_eq_zero_iff.2 he, zero_add] at h₁
  exact (isOrthogonalSubspace_orthogonalSet A).fractionCapacity_eq_one_iff.1 h₁

/-- **Every orthogonal subspace is a separate subspace.** -/
theorem isSeparateSubspace (hA : IsOrthogonalSubspace A) : IsSeparateSubspace A := by
  rw [IsSeparateSubspace, ← h.orthogonalSet_eq_separateSet hA,
    ← h.orthogonalSet_eq_separateSet (isOrthogonalSubspace_orthogonalSet A), hA]

/-- **Disjoint orthogonal subspaces are orthogonal.** -/
theorem le_compl_of_disjoint {A B : OrthogonalSubspace X} (hAB : Disjoint A B) : A ≤ Bᶜ := by
  refine Concept.le_compl_iff.2 fun a ha b hb ↦ ?_
  have hb' : b ∈ separateSet A.extent := fun a ha hab ↦ by
    obtain ⟨c, hca, hcb⟩ := hasCommonComponent_iff.1 hab
    exact Set.disjoint_left.1 (Concept.disjoint_iff_extent.1 hAB)
      (A.isOrthogonalSubspace.mem_of_isComponent ha hca)
      (B.isOrthogonalSubspace.mem_of_isComponent hb hcb)
  rw [← h.orthogonalSet_eq_separateSet A.isOrthogonalSubspace] at hb'
  exact hb' a ha

/-- **The lattice of the orthogonal subspaces is a complete Boolean algebra.** -/
abbrev completeBooleanAlgebra : CompleteBooleanAlgebra (OrthogonalSubspace X) :=
  Concept.completeBooleanAlgebra fun _ _ ↦ h.le_compl_of_disjoint

/-- **The lattice of the orthogonal subspaces is a complete sublattice of the lattice of the
separate subspaces**: the map that sends each orthogonal subspace to itself respects arbitrary meets
and joins. -/
def toSeparate : CompleteLatticeHom (OrthogonalSubspace X) (SeparateSubspace X) where
  toFun A := ⟨A.extent, A.intent, by
      rw [← separateSet_eq_upperPolar, ← h.orthogonalSet_eq_separateSet A.isOrthogonalSubspace,
        A.orthogonalSet_extent, Concept.extent_compl], by
      rw [lowerPolar_eq_upperPolar, ← separateSet_eq_upperPolar, ← Concept.extent_compl,
        ← h.orthogonalSet_eq_separateSet Aᶜ.isOrthogonalSubspace, Aᶜ.orthogonalSet_extent,
        Concept.compl_compl]⟩
  map_sInf' S := Concept.ext (by simp)
  map_sSup' S := Concept.ext' (by simp)

@[simp] lemma extent_toSeparate (A : OrthogonalSubspace X) :
    (h.toSeparate A).extent = A.extent := rfl

theorem toSeparate_injective : Function.Injective h.toSeparate :=
  fun _ _ hAB ↦ Concept.ext (congrArg (fun C : SeparateSubspace X ↦ C.extent) hAB)

/-- The complements in the two lattices agree. -/
theorem toSeparate_compl (A : OrthogonalSubspace X) : h.toSeparate Aᶜ = (h.toSeparate A)ᶜ := rfl

end HasComplementaryCapacity

end EnsembleSpace
