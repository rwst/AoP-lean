/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Order.Concept

/-!
# The concept lattice of a symmetric relation

For a symmetric relation `r` on `α` the two polars agree, and `(s, t) ↦ (t, s)` is an involution of
the concept lattice `Concept α α r` that reverses the order. We take it as the complement `cᶜ`. If
`r` is also irreflexive, then `cᶜ` is a lattice complement of `c`, so the concept lattice is
orthocomplemented. It is a Boolean algebra as soon as disjoint concepts are related: if
`c ⊓ d = ⊥` implies `c ≤ dᶜ`.

## Main definitions

* `Concept.instCompl`: the complement of a concept of a symmetric relation;
* `Concept.completeBooleanAlgebra`: the Boolean algebra of the concepts, if disjoint concepts
  are related.

## Main results

* `upperPolar_eq_upperPolar_upperPolar_iff`, `disjoint_upperPolar`, `upperPolar_univ_of_irrefl`,
  `upperPolar_union_upperPolar`: properties of the polar of a set;
* `Concept.isCompl_compl`: `cᶜ` is a complement of `c`;
* `Concept.compl_sup'`, `Concept.compl_inf'`, `Concept.compl_iSup'`,
  `Concept.compl_iInf'`: de Morgan's laws.
-/

@[expose] public section

open Function Set

variable {α : Type*} {r : α → α → Prop}

/-- The two polars of a symmetric relation agree. -/
theorem lowerPolar_eq_upperPolar [Std.Symm r] : lowerPolar r = upperPolar r :=
  funext fun _ ↦ Set.ext fun _ ↦ forall₂_congr fun _ _ ↦ ⟨symm_of r, symm_of r⟩

section Symm

variable [Std.Symm r] {s t : Set α}

/-- Taking the polar is an involution, up to closure. -/
theorem upperPolar_eq_upperPolar_upperPolar_iff :
    upperPolar r s = upperPolar r (upperPolar r t) ↔
      upperPolar r (upperPolar r s) = upperPolar r t := by
  have key (s : Set α) : upperPolar r (upperPolar r (upperPolar r s)) = upperPolar r s := by
    simpa [lowerPolar_eq_upperPolar] using upperPolar_lowerPolar_upperPolar r s
  exact ⟨fun h ↦ by rw [h, key], fun h ↦ by rw [← h, key]⟩

end Symm

section Irrefl

variable [Std.Irrefl r]

/-- No element of `s` is related to all elements of `s`. -/
theorem disjoint_upperPolar (s : Set α) : Disjoint s (upperPolar r s) :=
  Set.disjoint_left.2 fun a ha h ↦ irrefl_of r a (h ha)

@[simp] theorem upperPolar_univ_of_irrefl : upperPolar r univ = ∅ :=
  eq_empty_of_forall_notMem fun a h ↦ irrefl_of r a (h (mem_univ a))

@[simp] theorem upperPolar_union_upperPolar (s : Set α) :
    upperPolar r (s ∪ upperPolar r s) = ∅ := by
  rw [upperPolar_union]
  exact (disjoint_upperPolar _).inter_eq

end Irrefl

namespace Concept

section Symm

variable [Std.Symm r] {ι : Sort*} {c d : Concept α α r}

/-- The complement of a concept of a symmetric relation: the extent and the intent are swapped. -/
instance instCompl : Compl (Concept α α r) where
  compl c := ⟨c.intent, c.extent, by rw [← lowerPolar_eq_upperPolar, c.lowerPolar_intent],
    by rw [lowerPolar_eq_upperPolar, c.upperPolar_extent]⟩

@[simp] theorem extent_compl (c : Concept α α r) : cᶜ.extent = c.intent := rfl

@[simp] theorem intent_compl (c : Concept α α r) : cᶜ.intent = c.extent := rfl

protected theorem compl_compl (c : Concept α α r) : cᶜᶜ = c := rfl

theorem compl_le_compl_iff : cᶜ ≤ dᶜ ↔ d ≤ c := intent_subset_intent_iff

theorem le_compl_comm : c ≤ dᶜ ↔ d ≤ cᶜ := by
  rw [← compl_le_compl_iff, Concept.compl_compl]

theorem eq_compl_comm' : c = dᶜ ↔ cᶜ = d :=
  ⟨fun h ↦ by rw [h, Concept.compl_compl], fun h ↦ by rw [← h, Concept.compl_compl]⟩

/-- Two concepts are related if all elements of their extents are. -/
theorem le_compl_iff : c ≤ dᶜ ↔ ∀ a ∈ c.extent, ∀ b ∈ d.extent, r a b := by
  rw [← extent_subset_extent_iff, extent_compl, ← d.upperPolar_extent]
  exact forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ⟨symm_of r, symm_of r⟩

/-- De Morgan's law for joins. -/
protected theorem compl_sup' (c d : Concept α α r) : (c ⊔ d)ᶜ = cᶜ ⊓ dᶜ := ext rfl

/-- De Morgan's law for meets. -/
protected theorem compl_inf' (c d : Concept α α r) : (c ⊓ d)ᶜ = cᶜ ⊔ dᶜ := ext' rfl

/-- De Morgan's law for arbitrary joins. -/
protected theorem compl_iSup' (f : ι → Concept α α r) : (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ :=
  ext (by simp)

/-- De Morgan's law for arbitrary meets. -/
protected theorem compl_iInf' (f : ι → Concept α α r) : (⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ :=
  ext' (by simp)

section Irrefl

variable [Std.Irrefl r]

omit [Std.Symm r] in
/-- The least concept of an irreflexive symmetric relation is empty. -/
@[simp] theorem extent_bot' : (⊥ : Concept α α r).extent = ∅ := by
  have := disjoint_extent_intent (c' := (⊥ : Concept α α r))
  rwa [intent_bot, disjoint_univ] at this

/-- **The complement is a lattice complement**: the concepts of an irreflexive symmetric relation
form an orthocomplemented lattice. -/
theorem isCompl_compl (c : Concept α α r) : IsCompl c cᶜ := by
  have h (c : Concept α α r) : c ⊓ cᶜ = ⊥ := ext <| by
    rw [extent_inf, extent_bot', extent_compl]
    exact disjoint_extent_intent.inter_eq
  refine ⟨disjoint_iff.2 (h c), codisjoint_iff.2 ?_⟩
  have h₁ := congrArg Compl.compl (h cᶜ)
  rw [Concept.compl_inf', Concept.compl_compl] at h₁
  refine h₁.trans (top_le_iff.1 (compl_le_compl_iff.1 ?_))
  rw [Concept.compl_compl]
  exact bot_le

omit [Std.Symm r] in
/-- Two concepts are disjoint if and only if their extents are. -/
theorem disjoint_iff_extent : Disjoint c d ↔ Disjoint c.extent d.extent := by
  rw [disjoint_iff, Set.disjoint_iff_inter_eq_empty, ← extent_inf, ← extent_bot' (r := r)]
  exact extent_injective.eq_iff.symm

/-- If disjoint concepts of an irreflexive symmetric relation are related, then the concepts form a
complete Boolean algebra. -/
abbrev completeBooleanAlgebra (h : ∀ c d : Concept α α r, Disjoint c d → c ≤ dᶜ) :
    CompleteBooleanAlgebra (Concept α α r) where
  __ := (inferInstance : CompleteLattice (Concept α α r))
  __ := instCompl
  le_sup_inf := by
    -- distributivity, in the form `a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)`
    have key (a b c : Concept α α r) : a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) := by
      have h₁ {b y : Concept α α r} (hb : a ⊓ b ≤ y) : a ⊓ yᶜ ≤ bᶜ := h _ _ <| disjoint_iff.2 <| by
        rw [inf_right_comm, ← le_bot_iff, ← (isCompl_compl y).inf_eq_bot]
        exact inf_le_inf_right _ hb
      refine h _ ((a ⊓ b) ⊔ (a ⊓ c))ᶜ (disjoint_iff.2 (le_bot_iff.1 ?_))
      rw [← (isCompl_compl (b ⊔ c)).inf_eq_bot, Concept.compl_sup']
      refine le_inf (inf_le_left.trans inf_le_right) ((inf_le_inf_right _ inf_le_left).trans ?_)
      exact le_inf (h₁ le_sup_left) (h₁ le_sup_right)
    exact (DistribLattice.ofInfSupLe key).le_sup_inf
  inf_compl_le_bot c := (isCompl_compl c).inf_eq_bot.le
  top_le_sup_compl c := (isCompl_compl c).sup_eq_top.ge
  le_top _ := le_top
  bot_le _ := bot_le

end Irrefl

end Symm

end Concept
