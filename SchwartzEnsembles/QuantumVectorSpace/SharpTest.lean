/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.AxiomsExamples
public import SchwartzEnsembles.QuantumVectorSpace.OrthogonalSubspaces

/-!
# The sharp test "is `x > 0`?" and the Schwartz space

Proposition 17 (c) of the note "The ensemble space of a quantum vector space"
(`book-problems/QM3/QM3-op3.tex`).

**Proposition 17 (c).** In `𝓢(ℝ)` let `F` be the set of the functions that vanish for `x < 0`. Let
`ψ ∈ 𝓢(ℝ)` with `ψ(0) ≠ 0`, and let `G = (F ∪ {ψ})ᗮᗮ`. Then `F ⊊ G`, but `G ∩ Fᗮ = 0`.

Here this is proved for `𝓢(ℝⁿ)` and every set `s ⊆ ℝⁿ` in place of `x < 0`. The orthocomplement of
the functions that vanish on `s` are the functions that vanish outside the closure of `s`. If
`G ∩ Fᗮ ≠ 0`, then `ψ = f + g` with `f ∈ F` and `g ∈ Fᗮ` (`mem_sup_orthocomplement_of_mem_inf`). By
continuity both vanish at the points that are limits of points of `s` and of points outside its
closure. So `ψ` vanishes there.

## Main definitions

* `vanishingOn n s`: the subspace of the Schwartz functions that vanish on `s`;
* `leftHalf i`: the half-space `x_i < 0`.

## Main results

* `orthocomplement_vanishingOn`: the orthocomplement;
* `lt_and_inf_eq_bot`: **Proposition 17 (c)** for a set `s`;
* `lt_and_inf_eq_bot_leftHalf`: **Proposition 17 (c)** for the test "is `x_i > 0`?";
* `ensemblesIn_ssubset_and_inter_eq_empty`: the same for the sets of ensembles.
-/

open Complex MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces SchwartzEnsembles
open EnsembleSpace Topology
open scoped ContDiff InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

variable (n) in
/-- The subspace of the Schwartz functions that vanish on `s`. -/
def vanishingOn (s : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℂ 𝓢ₙ where
  carrier := {f | ∀ x ∈ s, f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by rw [_root_.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' c f hf x hx := by rw [_root_.smul_apply, hf x hx, smul_zero]

lemma mem_vanishingOn {f : 𝓢ₙ} : f ∈ vanishingOn n s ↔ ∀ x ∈ s, f x = 0 := Iff.rfl

/-- A continuous function that vanishes on `s` vanishes on the closure of `s`. -/
lemma vanishingOn_closure (s : Set (EuclideanSpace ℝ (Fin n))) :
    vanishingOn n (closure s) = vanishingOn n s := by
  refine le_antisymm (fun f hf x hx => hf x (subset_closure hx)) fun f hf => ?_
  exact closure_minimal (t := {x | f x = 0}) hf (isClosed_eq f.continuous continuous_const)

/-- **The orthocomplement**: `g ∈ 𝓢(ℝⁿ)` is orthogonal to all functions that vanish on `s` if and
only if it vanishes outside the closure of `s`. -/
theorem orthocomplement_vanishingOn (s : Set (EuclideanSpace ℝ (Fin n))) :
    orthocomplement (schwartzInclusion n) (vanishingOn n s) = vanishingOn n (closure s)ᶜ := by
  ext g
  rw [mem_orthocomplement]
  constructor
  · intro hg x hx
    by_contra hgx
    -- `f = χ g` with a cut-off `χ` near `x`
    obtain ⟨χ, hχs, hχc, hχ, hχ01, hχx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isClosed_closure.isOpen_compl.mem_nhds hx)
    have hχ0 : ∀ y, 0 ≤ χ y := fun y => (hχ01 ⟨y, rfl⟩).1
    have hfc : HasCompactSupport fun y => (χ y : ℂ) * g y :=
      (hχc.comp_left (g := ((↑) : ℝ → ℂ)) rfl).mul_right
    let f : 𝓢ₙ := hfc.toSchwartzMap ((ofRealCLM.contDiff.comp hχ).mul g.smooth')
    have hf : f ∈ vanishingOn n s := fun y hy => by
      change (χ y : ℂ) * g y = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hχs h (subset_closure hy), ofReal_zero,
        zero_mul]
    have h1 := hg f hf
    change ⟪f.toLp 2, g.toLp 2⟫_ℂ = 0 at h1
    rw [inner_toLp_eq_integral] at h1
    have h2 : ∀ y, starRingEnd ℂ (f y) * g y = ((χ y * ‖g y‖ ^ 2 : ℝ) : ℂ) := fun y => by
      change starRingEnd ℂ ((χ y : ℂ) * g y) * g y = _
      rw [map_mul, conj_ofReal, mul_assoc, conj_mul']
      push_cast
      rfl
    have h3 : ((∫ y, χ y * ‖g y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal, ← h1]
      exact integral_congr_ae (.of_forall fun y => (h2 y).symm)
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
      (f := fun y => χ y * ‖g y‖ ^ 2) (μ := volume) (by have := hχ.continuous; fun_prop)
      hχc.mul_right (fun y => mul_nonneg (hχ0 y) (sq_nonneg _)) ?_).ne' (ofReal_eq_zero.1 h3)
    simpa [hχx] using hgx
  · intro hg f hf
    change ⟪f.toLp 2, g.toLp 2⟫_ℂ = 0
    rw [inner_toLp_eq_integral]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ closure s
    · change starRingEnd ℂ (f x) * g x = 0
      rw [(vanishingOn_closure s ▸ hf : f ∈ vanishingOn n (closure s)) x hx, map_zero, zero_mul]
    · change starRingEnd ℂ (f x) * g x = 0
      rw [hg x hx, mul_zero]

/-- **Proposition 17 (c)** for a set `s`. Let `F` be the set of the Schwartz functions that vanish
on `s`, with `Fᗮᗮ = F`. Let `ψ` be a Schwartz function that is not zero at some point that is a
limit of points of `s` and of points outside the closure of `s`, and let `G = (F ⊔ ℂ ψ)ᗮᗮ`. Then `F
⊊ G`, but `G ⊓ Fᗮ = 0`. -/
theorem lt_and_inf_eq_bot (hF : IsOrthoclosed (schwartzInclusion n) (vanishingOn n s))
    {ψ : 𝓢ₙ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure s) (hx' : x ∈ closure (closure s)ᶜ)
    (hψ : ψ x ≠ 0) :
    vanishingOn n s < orthocomplement (schwartzInclusion n)
        (orthocomplement (schwartzInclusion n) (vanishingOn n s ⊔ ℂ ∙ ψ)) ∧
      orthocomplement (schwartzInclusion n)
        (orthocomplement (schwartzInclusion n) (vanishingOn n s ⊔ ℂ ∙ ψ)) ⊓
          orthocomplement (schwartzInclusion n) (vanishingOn n s) = ⊥ := by
  have hle := le_orthocomplement_orthocomplement (j := schwartzInclusion n)
    (F := vanishingOn n s ⊔ ℂ ∙ ψ)
  have h0 : ∀ f ∈ vanishingOn n s, f x = 0 := fun f hf =>
    (vanishingOn_closure s ▸ hf : f ∈ vanishingOn n (closure s)) x hx
  refine ⟨lt_of_le_of_ne (le_sup_left.trans hle) fun he => hψ (h0 ψ ?_), ?_⟩
  · rw [he]
    exact hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ψ))
  · rw [eq_bot_iff]
    rintro f ⟨hfG, hfF⟩
    by_contra hf
    have hf0 : schwartzInclusion n f ≠ 0 := fun h1 => hf (injective_toLp
      (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume
        (h1.trans (map_zero (schwartzInclusion n)).symm))
    have h2 := mem_sup_orthocomplement_of_mem_inf hf0 hfG hfF
    rw [show _ = vanishingOn n s from hF] at h2
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h2
    rw [orthocomplement_vanishingOn, ← vanishingOn_closure] at hb
    exact hψ (by rw [_root_.add_apply, h0 a ha, hb x hx', add_zero])

/-! ### The half-space -/

/-- The half-space `x_i < 0`. -/
def leftHalf (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) := {x | x i < 0}

lemma closure_leftHalf (i : Fin n) : closure (leftHalf i) = {x | x i ≤ 0} := by
  let f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf : IsOpenMap f := f.isOpenMap fun r => ⟨EuclideanSpace.single i r, by simp [f]⟩
  have h1 := hf.preimage_closure_eq_closure_preimage f.continuous (Set.Iio 0)
  rw [closure_Iio] at h1
  exact h1.symm

lemma closure_compl_closure_leftHalf (i : Fin n) :
    closure (closure (leftHalf i))ᶜ = {x | 0 ≤ x i} := by
  let f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf : IsOpenMap f := f.isOpenMap fun r => ⟨EuclideanSpace.single i r, by simp [f]⟩
  have h1 := hf.preimage_closure_eq_closure_preimage f.continuous (Set.Ioi 0)
  rw [closure_Ioi] at h1
  rw [closure_leftHalf]
  refine Eq.trans (congrArg closure ?_) h1.symm
  ext x
  simp [f]

/-- The orthocomplement of the functions that vanish for `x_i < 0` are the functions that vanish for
`x_i > 0`. -/
theorem mem_orthocomplement_leftHalf {i : Fin n} {g : 𝓢ₙ} :
    g ∈ orthocomplement (schwartzInclusion n) (vanishingOn n (leftHalf i)) ↔
      ∀ x : EuclideanSpace ℝ (Fin n), 0 < x i → g x = 0 := by
  rw [orthocomplement_vanishingOn, closure_leftHalf, mem_vanishingOn]
  simp

lemma isOrthoclosed_leftHalf (i : Fin n) :
    IsOrthoclosed (schwartzInclusion n) (vanishingOn n (leftHalf i)) := by
  rw [IsOrthoclosed, orthocomplement_vanishingOn, orthocomplement_vanishingOn,
    closure_compl_closure_leftHalf]
  congr 1
  ext x
  simp [leftHalf]

/-- **Proposition 17 (c).** Let `F` be the set of the Schwartz functions that vanish for `x_i < 0`,
let `ψ` be a Schwartz function with `ψ(x) ≠ 0` for some `x` with `x_i = 0`, and let
`G = (F ⊔ ℂ ψ)ᗮᗮ`. Then `F ⊊ G`, but `G ⊓ Fᗮ = 0`. -/
theorem lt_and_inf_eq_bot_leftHalf {i : Fin n} {ψ : 𝓢ₙ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x i = 0) (hψ : ψ x ≠ 0) :
    vanishingOn n (leftHalf i) < orthocomplement (schwartzInclusion n)
        (orthocomplement (schwartzInclusion n) (vanishingOn n (leftHalf i) ⊔ ℂ ∙ ψ)) ∧
      orthocomplement (schwartzInclusion n)
        (orthocomplement (schwartzInclusion n) (vanishingOn n (leftHalf i) ⊔ ℂ ∙ ψ)) ⊓
          orthocomplement (schwartzInclusion n) (vanishingOn n (leftHalf i)) = ⊥ :=
  lt_and_inf_eq_bot (isOrthoclosed_leftHalf i) (by rw [closure_leftHalf]; exact hx.le)
    (by rw [closure_compl_closure_leftHalf]; exact hx.ge) hψ

/-- **Proposition 17 (c) for ensembles.** `D(F)` and `D(G)` are orthogonal subspaces of the ensemble
space of the Schwartz space, `D(F) ⊊ D(G)`, and no ensemble in `D(G)` is orthogonal to `D(F)`. So
`D(G)` is not generated by `D(F)` and `D(G) ∩ D(F)ᗮ`. -/
theorem ensemblesIn_ssubset_and_inter_eq_empty [NeZero n] {ħ : ℝ} (hħ : ħ ≠ 0) {i : Fin n}
    {ψ : 𝓢ₙ} {x : EuclideanSpace ℝ (Fin n)} (hx : x i = 0) (hψ : ψ x ≠ 0) :
    have : Nontrivial (L2 (Fin n)) := nontrivial_L2 n
    let h := isStateSpace_schwartz n hħ
    let F := vanishingOn n (leftHalf i)
    let G := orthocomplement (schwartzInclusion n)
      (orthocomplement (schwartzInclusion n) (F ⊔ ℂ ∙ ψ))
    IsOrthogonalSubspace (h.ensemblesIn F) ∧ IsOrthogonalSubspace (h.ensemblesIn G) ∧
      h.ensemblesIn F ⊂ h.ensemblesIn G ∧
        h.ensemblesIn G ∩ orthogonalSet (h.ensemblesIn F) = ∅ := by
  intro _ h F G
  have hF : IsOrthoclosed (schwartzInclusion n) F := isOrthoclosed_leftHalf i
  have hG : IsOrthoclosed (schwartzInclusion n) G := isOrthoclosed_orthocomplement _ _
  obtain ⟨hlt, hbot⟩ := lt_and_inf_eq_bot_leftHalf hx hψ
  refine ⟨h.isOrthogonalSubspace_ensemblesIn hF, h.isOrthogonalSubspace_ensemblesIn hG,
    ⟨(h.ensemblesIn_subset_iff hG).2 hlt.le, fun hGF =>
      hlt.not_ge ((h.ensemblesIn_subset_iff hF).1 hGF)⟩, ?_⟩
  rw [h.orthogonalSet_ensemblesIn, ← h.ensemblesIn_inf _ (isOrthoclosed_orthocomplement _ _), hbot]
  exact h.ensemblesIn_bot

end QuantumEnsembles
