/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteClassical.Basic
public import EnsembleSpace.FiniteClassical.MixingDistance
public import EnsembleSpace.Reducible
public import EnsembleSpace.Simplex
import EnsembleSpace.EntropyDilution
import EnsembleSpace.FiniteDimension
import EnsembleSpace.MixtureEntropy
import EnsembleSpace.Orthogonality

/-!
# Compact reducible ensemble spaces

Proposition 13 of `book-problems/ES4/ES4-op1-op1.tex`: a compact reducible ensemble space is a finite
classical space, up to the entropies of its extreme points.

**Proof.** Pairwise orthogonal ensembles have the mixing entropy `log 2`, and along a convergent
subsequence the mixing entropy of consecutive terms tends to zero. So a compact space has no infinite
sequence of pairwise orthogonal ensembles. If an ensemble were not a finite mixture of extreme points,
one could split it again and again into two orthogonal parts, one of which is again no such mixture.
The parts left behind would be such a sequence. Distinct extreme points are separate, hence orthogonal,
so there are finitely many. In a reducible space mixtures preserve separateness, because they preserve
orthogonality. So the extreme points are affinely independent, and the space is a simplex. The
barycentric coordinates respect mixtures, hence are continuous, because the space is
finite-dimensional.

## Main definitions

* `EnsembleSpace.IsReducible.coord`: the coefficients of an ensemble as a homeomorphism from a compact
  reducible space onto the probability distributions on its extreme points.

## Main results

* `EnsembleSpace.not_forall_orthogonal_of_compactSpace`: a compact ensemble space has no infinite
  sequence of pairwise orthogonal ensembles;
* `EnsembleSpace.IsReducible.finite_setOf_isExtremePoint`,
  `EnsembleSpace.IsReducible.orthogonal_of_isExtremePoint`,
  `EnsembleSpace.IsReducible.convexHull_eq_univ`, `EnsembleSpace.IsReducible.isSimplex`;
* `EnsembleSpace.IsReducible.coord_mix`, `EnsembleSpace.IsReducible.coord_extremePoint`,
  `EnsembleSpace.IsReducible.entropy_eq`, `EnsembleSpace.IsReducible.mixingDistance_eq`,
  `EnsembleSpace.IsReducible.continuous_mixingDistance`: Proposition 13.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]

local notation "j" => LinearExtension.of ℝ

/-- A compact ensemble space has no infinite sequence of pairwise orthogonal ensembles. -/
theorem not_forall_orthogonal_of_compactSpace [CompactSpace X] (u : ℕ → X) :
    ¬ ∀ m n : ℕ, m < n → Orthogonal (u m) (u n) := by
  intro h
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_univ.tendsto_subseq fun n ↦ mem_univ (u n)
  have h₁ : Tendsto (fun n ↦ mixingEntropy (u (φ n)) (u (φ (n + 1)))) atTop (𝓝 0) := by
    have := (continuous_mixingEntropy.tendsto (a, a)).comp
      (ha.prodMk_nhds (ha.comp (tendsto_add_atTop_nat 1)))
    simpa [Function.comp_def] using this
  have h₂ (n : ℕ) : mixingEntropy (u (φ n)) (u (φ (n + 1))) = log 2 :=
    mixingEntropy_eq_log_two_iff.2 (h _ _ (hφ n.lt_succ_self))
  simp only [h₂] at h₁
  exact (log_pos one_lt_two).ne' (tendsto_nhds_unique tendsto_const_nhds h₁)

namespace IsReducible

variable (h : IsReducible X)

include h

/-- In a reducible space mixtures preserve separateness. -/
theorem preservesSeparateness : PreservesSeparateness X := by
  intro e a b ha hb p
  rw [h.separate_iff_orthogonal] at ha hb ⊢
  rcases p.2.1.eq_or_lt with h₀ | h₀
  · obtain rfl : p = 0 := Subtype.ext h₀.symm
    simpa using hb
  rcases p.2.2.eq_or_lt with h₁ | h₁
  · obtain rfl : p = 1 := Subtype.ext h₁
    simpa using ha
  exact (isOrthogonalFor_mix_iff p e a b h₀ h₁).1 ⟨ha, hb⟩

/-- Distinct extreme points of a reducible space are orthogonal. -/
theorem orthogonal_of_isExtremePoint {a b : X} (ha : IsExtremePoint a) (hb : IsExtremePoint b)
    (hab : a ≠ b) : Orthogonal a b := h.orthogonal_of_separate a b (ha.separate hb hab)

/-- The extreme points of a reducible space are affinely independent. -/
theorem linearIndependent :
    LinearIndependent ℝ fun e : {e : X | IsExtremePoint e} ↦ j (e : X) :=
  linearIndependent_isExtremePoint h.preservesSeparateness

variable [CompactSpace X]

/-- **Proposition 13** of `ES4-op1-op1`: a compact reducible space has finitely many extreme points. -/
theorem finite_setOf_isExtremePoint : {e : X | IsExtremePoint e}.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  exact not_forall_orthogonal_of_compactSpace (fun n ↦ (f n : X)) fun m n hmn ↦
    h.orthogonal_of_isExtremePoint (f m).2 (f n).2 fun he ↦
      hmn.ne (f.injective (Subtype.ext he))

/-- In a compact reducible space every ensemble is a finite mixture of extreme points. -/
theorem convexHull_eq_univ : convexHull ℝ {e : X | IsExtremePoint e} = univ := by
  set H := convexHull ℝ {e : X | IsExtremePoint e} with hH
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem _).1 hne
  -- an ensemble outside the hull has two orthogonal components, one of them outside the hull
  have step (x : {x // x ∉ H}) : ∃ (y : {x // x ∉ H}) (w : X),
      Orthogonal w (y : X) ∧ IsComponent (y : X) (x : X) ∧ IsComponent w (x : X) := by
    obtain ⟨x, hx⟩ := x
    have hx' : IsDecomposable x := by
      by_contra hd
      exact hx (subset_convexHull_self (isExtremePoint_iff_not_isDecomposable.2 hd))
    obtain ⟨p, hp₀, hp₁, a, b, hab, rfl⟩ := h.separatelyDecomposable x hx'
    have hab := h.orthogonal_of_separate a b hab
    by_cases ha : a ∈ H
    · have hb : b ∉ H := fun hb ↦ hx (mix_mem .convexHull ha hb p)
      exact ⟨⟨b, hb⟩, a, hab, isComponent_mix_right hp₁ a b, isComponent_mix_left hp₀ a b⟩
    · exact ⟨⟨a, ha⟩, b, hab.symm, isComponent_mix_left hp₀ a b, isComponent_mix_right hp₁ a b⟩
  choose f w hw hf hfw using step
  let x : ℕ → {x // x ∉ H} := fun n ↦ f^[n] ⟨x₀, hx₀⟩
  have hsucc (n : ℕ) : x (n + 1) = f (x n) := Function.iterate_succ_apply' f n _
  have hx {m n : ℕ} (hmn : m ≤ n) : IsComponent (x n : X) (x m : X) := by
    induction n, hmn using Nat.le_induction with
    | base => exact .refl _
    | succ n _ ih => exact (hsucc n ▸ hf (x n)).trans ih
  refine not_forall_orthogonal_of_compactSpace (fun n ↦ w (x n)) fun m n hmn ↦ ?_
  have h₁ : Orthogonal (w (x m)) (x (m + 1) : X) := hsucc m ▸ hw (x m)
  exact h₁.of_isComponent ((hfw (x n)).trans (hx hmn))

/-- The barycentric coordinates: the extreme points as a basis of the linear extension. -/
def basis : Module.Basis {e : X | IsExtremePoint e} ℝ (LinearExtension ℝ X) :=
  vertexBasis h.linearIndependent h.convexHull_eq_univ

theorem finiteDimensional : FiniteDimensional ℝ (LinearExtension ℝ X) :=
  have := h.finite_setOf_isExtremePoint.to_subtype
  .of_basis h.basis

/-- **Proposition 13** of `ES4-op1-op1`: a compact reducible space is a simplex. -/
theorem isSimplex : IsSimplex (univ : Set X) :=
  have := h.finiteDimensional
  isSimplex_univ h.separatelyDecomposable (monodecomposable_iff.2 h.preservesSeparateness)

/-! ### The coefficients -/

omit [TopologicalSpace X] [EnsembleSpace X] [CompactSpace X] h in
/-- The coefficients of a mixture add up to one. -/
private lemma sum_repr {ι : Type*} (b : Module.Basis ι ℝ (LinearExtension ℝ X)) {u : ι → X}
    (hb : ∀ i, b i = j (u i)) (w : LinearExtension ℝ X) :
    ((b.repr w).sum fun _ r ↦ r) = LinearExtension.mass ℝ X w := by
  conv_rhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hb]

lemma basis_apply (e : {e : X | IsExtremePoint e}) : h.basis e = j (e : X) := by
  rw [basis, vertexBasis, Module.Basis.mk_apply]

/-- The coefficients `q` in `a = ∑ₑ qₑ e`, `e` the extreme points, as a probability distribution. -/
def coordFun (a : X) : StdSimplex ℝ {e : X | IsExtremePoint e} where
  weights := h.basis.repr (j a)
  nonneg e := (mem_ensembleCone_iff_repr _ _).1 (of_mem_ensembleCone a) e
  total := by rw [sum_repr h.basis h.basis_apply, LinearExtension.mass_of]

lemma coordFun_mix (p : I) (a b : X) :
    h.coordFun (mix p a b) = mix p (h.coordFun a) (h.coordFun b) := by
  refine StdSimplex.ext ?_
  rw [weights_mix]
  simp only [coordFun, of_mix, map_add, map_smul]

lemma bijective_coordFun : Function.Bijective h.coordFun := by
  refine ⟨fun a b hab ↦ LinearExtension.of_injective (R := ℝ)
    (h.basis.repr.injective (congrArg StdSimplex.weights hab)), fun q ↦ ?_⟩
  have hw : h.basis.repr.symm q.weights ∈ ensembleCone X :=
    (mem_ensembleCone_iff_repr h.linearIndependent h.convexHull_eq_univ).2 fun e ↦ by
      change 0 ≤ h.basis.repr (h.basis.repr.symm q.weights) e
      rw [LinearEquiv.apply_symm_apply]
      exact q.nonneg e
  have hm := sum_repr h.basis h.basis_apply (h.basis.repr.symm q.weights)
  rw [LinearEquiv.apply_symm_apply, q.total] at hm
  rcases eq_zero_or_exists_of_mem_ensembleCone hw with h₀ | ⟨r, -, a, ha⟩
  · rw [h₀, map_zero] at hm
    exact absurd hm one_ne_zero
  · obtain rfl : r = 1 := by simpa [ha] using hm.symm
    refine ⟨a, StdSimplex.ext ?_⟩
    change h.basis.repr (j a) = q.weights
    rw [← one_smul ℝ (j a), ← ha, LinearEquiv.apply_symm_apply]

lemma continuous_coordFun : Continuous h.coordFun := by
  have := h.finite_setOf_isExtremePoint.to_subtype
  have := h.finiteDimensional
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 (continuous_pi fun e ↦ ?_)
  refine continuous_of_affine_of_finiteDimensional (F := fun a ↦ (h.coordFun a).weights e)
    fun p a b ↦ ?_
  simp only [coordFun_mix, weights_mix, Finsupp.add_apply, Finsupp.smul_apply]

/-- **Proposition 13** of `ES4-op1-op1`: the coefficients `q` in `a = ∑ₑ qₑ e` are a homeomorphism from
a compact reducible space onto the probability distributions on its extreme points. -/
def coord : X ≃ₜ StdSimplex ℝ {e : X | IsExtremePoint e} :=
  have := h.finite_setOf_isExtremePoint.to_subtype
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ {e : X | IsExtremePoint e}).t2Space
  h.continuous_coordFun.homeoOfEquivCompactToT2 (f := .ofBijective _ h.bijective_coordFun)

lemma weights_coord (a : X) : (h.coord a).weights = h.basis.repr (j a) := rfl

/-- The homeomorphism respects mixtures. -/
theorem coord_mix (p : I) (a b : X) : h.coord (mix p a b) = mix p (h.coord a) (h.coord b) :=
  h.coordFun_mix p a b

theorem coord_symm_mix (p : I) (q r : StdSimplex ℝ {e : X | IsExtremePoint e}) :
    h.coord.symm (mix p q r) = mix p (h.coord.symm q) (h.coord.symm r) := by
  rw [Homeomorph.symm_apply_eq, coord_mix, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

/-- The homeomorphism maps an extreme point to the distribution that always gives it. -/
theorem coord_extremePoint (e : {e : X | IsExtremePoint e}) :
    h.coord (e : X) = StdSimplex.single e := by
  refine StdSimplex.ext ?_
  rw [weights_coord, ← h.basis_apply, Module.Basis.repr_self, StdSimplex.weights_single]

/-- `a = ∑ₑ qₑ e` in the linear extension. -/
theorem of_eq_sum [Fintype {e : X | IsExtremePoint e}] (a : X) :
    j a = ∑ e, (h.coord a).weights e • j (e : X) := by
  conv_lhs => rw [← h.basis.sum_repr (j a)]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [h.basis_apply, weights_coord]

/-- **Proposition 13** of `ES4-op1-op1`, in nats: `S(∑ₑ qₑ e) = H(q) + ∑ₑ qₑ S(e)`. -/
theorem entropy_eq [Fintype {e : X | IsExtremePoint e}] (a : X) :
    entropy a = FiniteClassical.shannon (h.coord a) +
      ∑ e, (h.coord a).weights e * entropy (e : X) := by
  classical
  set q := (h.coord a).weights with hq
  have hsum : ∑ e ∈ q.support, q e = 1 := (h.coord a).total
  have hpos (e) (he : e ∈ q.support) : 0 < q e :=
    ((h.coord a).nonneg e).lt_of_ne' (Finsupp.mem_support_iff.1 he)
  have hne : q.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have ha : a = finMix q (fun e ↦ (e : X)) q.support (fun e he ↦ (hpos e he).le)
      (Finset.sum_pos hpos hne) := by
    refine LinearExtension.of_injective (R := ℝ) ?_
    rw [of_finMix, h.of_eq_sum a, hsum]
    simp only [div_one]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.1 he, zero_smul]
  conv_lhs => rw [ha]
  rw [(entropy_finMix_eq_iff q (fun e ↦ (e : X)) hne hpos).2 fun e _ e' _ hee ↦
    h.orthogonal_of_isExtremePoint e.2 e'.2 fun he ↦ hee (Subtype.ext he), mixBound, hsum]
  simp only [div_one, FiniteClassical.shannon, ← hq]
  congr 1 <;> refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  · rw [Finsupp.notMem_support_iff.1 he, negMulLog_zero]
  · rw [Finsupp.notMem_support_iff.1 he, zero_mul]

/-- **Proposition 13** of `ES4-op1-op1`: the mixing distance is the total variation distance of the
coefficients. -/
theorem mixingDistance_eq [Fintype {e : X | IsExtremePoint e}] (a b : X) :
    mixingDistance a b = FiniteClassical.tvDist (h.coord a) (h.coord b) := by
  rw [← FiniteClassical.mixingDistance_eq_tvDist]
  refine le_antisymm ?_ (mixingDistance_map_le h.coord_mix a b)
  simpa using mixingDistance_map_le h.coord_symm_mix (h.coord a) (h.coord b)

/-- **Proposition 13** of `ES4-op1-op1`: the mixing distance of a compact reducible space is
continuous. -/
theorem continuous_mixingDistance : Continuous fun q : X × X ↦ mixingDistance q.1 q.2 :=
  have := h.finiteDimensional
  continuous_mixingDistance_of_finiteDimensional

end IsReducible

end EnsembleSpace
