/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Separate

/-!
# Choquet simplexes are monodecomposable

The book (chapter *Ensemble spaces*, conjecture `em-es-conjChoquetSimplexMonodecomposable`)
conjectures that a Choquet simplex is monodecomposable. This is true
(`EnsembleSpace.IsChoquetSimplex.monodecomposable`).

A *Choquet simplex* is a compact convex set `X` for which the cone over `X` defines a lattice order
on its span (Choquet; Phelps, *Lectures on Choquet's theorem*, section 10). The span of the cone
is the linear extension `W`, and the cone is the cone of weighted ensembles `r · a`, `r ≥ 0`; so
`x ≤ y` means that `y - x` is a weighted ensemble. Compactness is part of the definition but is
not used: the proof needs only that the cone has the Riesz decomposition property.

**Proof.** Let `e` be separate from `a` and `b`, and let `c` be a common component of `e` and
`p a + p̄ b`: for some `t > 0`, `t c ≤ e` and `t c ≤ p a + p̄ b`. By the decomposition property
`t c = u + v` with `0 ≤ u ≤ p a` and `0 ≤ v ≤ p̄ b`. One of `u`, `v` is not zero, say `u = r d` with
`r > 0`. Then `d` is a component of `a`, and of `e` because `r d ≤ t c ≤ e`. This contradicts that
`e` is separate from `a`. So mixtures preserve separateness, which is monodecomposability.

## Main definitions

* `EnsembleSpace.IsLatticeOrdered X`: the cone of weighted ensembles defines a lattice order.
* `EnsembleSpace.IsChoquetSimplex X`.

## Main results

* `EnsembleSpace.IsLatticeOrdered.exists_add`: the Riesz decomposition property.
* `EnsembleSpace.IsLatticeOrdered.preservesSeparateness`.
* `EnsembleSpace.IsChoquetSimplex.monodecomposable`: the conjecture.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ
local notation "m" => LinearExtension.mass ℝ X

variable (X) in
/-- The cone of weighted ensembles defines a lattice order on the linear extension: with `x ≤ y` if
`y - x` is a weighted ensemble, any two elements `u`, `v` have a greatest lower bound. (Then
`-((-u) ∧ (-v))` is their least upper bound.) -/
def IsLatticeOrdered : Prop :=
  ∀ u v : LinearExtension ℝ X, ∃ w, u - w ∈ ensembleCone X ∧ v - w ∈ ensembleCone X ∧
    ∀ z, u - z ∈ ensembleCone X → v - z ∈ ensembleCone X → w - z ∈ ensembleCone X

variable (X) in
/-- A Choquet simplex: a compact convex space whose cone defines a lattice order. -/
structure IsChoquetSimplex [TopologicalSpace X] : Prop where
  compactSpace : CompactSpace X
  isLatticeOrdered : IsLatticeOrdered X

/-- The Riesz decomposition property: if `0 ≤ x ≤ y₁ + y₂` with `y₁, y₂ ≥ 0`, then `x = u + v`
with `0 ≤ u ≤ y₁` and `0 ≤ v ≤ y₂`. -/
theorem IsLatticeOrdered.exists_add (h : IsLatticeOrdered X) {x y₁ y₂ : LinearExtension ℝ X}
    (hx : x ∈ ensembleCone X) (hy₁ : y₁ ∈ ensembleCone X) (hy₂ : y₂ ∈ ensembleCone X)
    (hxy : y₁ + y₂ - x ∈ ensembleCone X) :
    ∃ u v, u ∈ ensembleCone X ∧ v ∈ ensembleCone X ∧ x = u + v ∧ y₁ - u ∈ ensembleCone X ∧
      y₂ - v ∈ ensembleCone X := by
  obtain ⟨u, hux, huy, hu⟩ := h x y₁
  refine ⟨u, x - u, ?_, hux, by abel, huy, ?_⟩
  · simpa using hu 0 (by simpa using hx) (by simpa using hy₁)
  · convert hu (x - y₂) (by simpa using hy₂) (by convert hxy using 1; abel) using 1
    abel

/-- If the cone of weighted ensembles defines a lattice order, then mixtures preserve
separateness. -/
theorem IsLatticeOrdered.preservesSeparateness [IsCancellativeConvexSpace ℝ X]
    (h : IsLatticeOrdered X) : PreservesSeparateness X := by
  -- a nonzero part `u ≤ q a` of `t c ≤ e` gives a common component of `e` and `a`
  have key {e a c : X} {t q : ℝ} {u v : LinearExtension ℝ X} (hu : u ∈ ensembleCone X)
      (hv : v ∈ ensembleCone X) (huv : t • j c = u + v) (hce : j e - t • j c ∈ ensembleCone X)
      (hua : q • j a - u ∈ ensembleCone X) (hea : Separate e a) : u = 0 := by
    rcases eq_zero_or_exists_of_mem_ensembleCone hu with h0 | ⟨r, hr, d, rfl⟩
    · exact h0
    refine absurd (hasCommonComponent_iff.2 ⟨d, isComponent_iff.2 ⟨r, hr, ?_⟩,
      isComponent_of_smul_sub_smul_mem hr hua⟩) hea
    convert add_mem hce hv using 1
    rw [huv]
    abel
  intro e a b hea heb p hc
  obtain ⟨c, hce, hcm⟩ := hasCommonComponent_iff.1 hc
  obtain ⟨s, hs, h₁⟩ := isComponent_iff.1 hce
  obtain ⟨t, ht, h₂⟩ := isComponent_iff.1 hcm
  have hr : 0 < min s t := lt_min hs ht
  have hle {q : ℝ} {x : X} (hq : min s t ≤ q) (hx : j x - q • j c ∈ ensembleCone X) :
      j x - min s t • j c ∈ ensembleCone X := by
    convert add_mem hx (smul_of_mem_ensembleCone (sub_nonneg.2 hq) c) using 1
    module
  have h₁' := hle (min_le_left s t) h₁
  have h₂' := hle (min_le_right s t) h₂
  rw [of_mix] at h₂'
  obtain ⟨u, v, hu, hv, huv, hua, hvb⟩ := h.exists_add (smul_of_mem_ensembleCone hr.le c)
    (smul_of_mem_ensembleCone p.2.1 a) (smul_of_mem_ensembleCone (σ p).2.1 b) h₂'
  have hu0 := key hu hv huv h₁' hua hea
  have hv0 := key hv hu (huv.trans (add_comm u v)) h₁' hvb heb
  have := congrArg m huv
  simp only [hu0, hv0, map_smul, LinearExtension.mass_of, smul_eq_mul, mul_one, add_zero,
    map_zero] at this
  exact hr.ne' this

/-- The book's conjecture `em-es-conjChoquetSimplexMonodecomposable`: a Choquet simplex is
monodecomposable. -/
theorem IsChoquetSimplex.monodecomposable [TopologicalSpace X] [IsCancellativeConvexSpace ℝ X]
    (h : IsChoquetSimplex X) : Monodecomposable X :=
  monodecomposable_iff.2 h.isLatticeOrdered.preservesSeparateness

end EnsembleSpace
