/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.EntropicTopology
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import EnsembleSpace.EntropyDilution
import EnsembleSpace.MixtureEntropy
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local convexity fails; finite dimension

Sections 7.3 and 7.4 of the note *Affine and linear extensions of ensemble spaces*
(`book-problems/ES1/ES1.tex`).

Assume (B) and that the ensemble space contains, for every `n`, `n` pairwise orthogonal ensembles
of entropy at most `s₁`. Mixing many preparations of low variability gives high variability:
every convex set that contains a `(D + |ΔS|)`-ball around an ensemble `a` has unbounded entropy
(Theorem 18). Hence no topology between the topology of `D + |ΔS|` and one making the entropy
continuous at `a` has a base of convex neighbourhoods at `a` (18(a)), no locally convex topology
on the linear extension induces such a topology (18(b)), and the entropic vector topology is not
locally convex (18(c)).

In finite dimension every Hausdorff vector topology on the linear extension is the Euclidean
(module) topology, so a compatible Hausdorff vector topology exists exactly when the ensemble
topology is the Euclidean one (Proposition 19).

## Main definitions

* `EnsembleSpace.IsMixConvex K`: `K` is closed under mixing.
* `EnsembleSpace.entropicBall a δ`: the ball `D(x, a) + |S(x) - S(a)| < δ`.
* `EnsembleSpace.HasOrthogonalFamilies s₁`: the hypothesis of Theorem 18.
* `EnsembleSpace.uniformMix e`: the uniform mixture of finitely many ensembles.

## Main results

* Theorem 18: `not_bddAbove_entropy_of_entropicBall_subset`.
* Theorem 18(a): `not_forall_exists_isMixConvex_nhds`.
* Theorem 18(b): `not_forall_entropicBall_subset_of_locallyConvex`.
* Theorem 18(c): `EntropicExtension.not_locallyConvexSpace`.
* Proposition 19: `eq_moduleTopology_of_t2`, `exists_t2_vector_topology_iff`.
-/

@[expose] public noncomputable section

open Convexity unitInterval Set Filter Topology Real NNReal Finset

namespace EnsembleSpace

variable {X : Type*} [ConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ

/-- `K` is closed under mixing (a convex subset of the ensemble space). -/
def IsMixConvex (K : Set X) : Prop := ∀ (p : I) (a b : X), a ∈ K → b ∈ K → mix p a b ∈ K

/-- A set closed under mixing is closed under finite mixtures. -/
lemma IsMixConvex.finMix_mem {ι : Type*} [DecidableEq ι] {K : Set X} (hK : IsMixConvex K)
    {p : ι → ℝ} {e : ι → X} {s : Finset ι} (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i)
    (he : ∀ i ∈ s, e i ∈ K) :
    finMix p e s (fun i hi ↦ (hp i hi).le) (Finset.sum_pos hp hs) ∈ K := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [finMix_singleton]
    exact he a (mem_singleton_self a)
  | cons a t h ht ih =>
    rw [finMix_cons e h hp ht]
    exact hK _ _ _ (he a (mem_cons_self a t))
      (ih (fun i hi ↦ hp i (mem_cons_of_mem hi)) fun i hi ↦ he i (mem_cons_of_mem hi))

/-- The uniform mixture of `n + 1` ensembles. -/
def uniformMix {n : ℕ} (e : Fin (n + 1) → X) : X :=
  finMix (fun _ ↦ (1 : ℝ)) e univ (fun _ _ ↦ zero_le_one) (Finset.sum_pos (fun _ _ ↦ one_pos)
    univ_nonempty)

lemma of_uniformMix {n : ℕ} (e : Fin (n + 1) → X) :
    j (uniformMix e) = ∑ k, ((n : ℝ) + 1)⁻¹ • j (e k) := by
  rw [uniformMix, of_finMix]
  simp

omit [ConvexSpace ℝ X] in
lemma sum_inv_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (n : ℕ) (v : M) :
    ∑ _k : Fin (n + 1), ((n : ℝ) + 1)⁻¹ • v = v := by
  rw [Finset.sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_smul]

/-- The uniform mixture of the mixtures `q a + q̄ eₖ` is `q a + q̄ ē`. -/
lemma uniformMix_mix [IsCancellativeConvexSpace ℝ X] {n : ℕ} (q : I) (a : X)
    (e : Fin (n + 1) → X) :
    uniformMix (fun k ↦ mix q a (e k)) = mix q a (uniformMix e) := by
  apply LinearExtension.of_injective (R := ℝ)
  rw [of_uniformMix, of_mix, of_uniformMix]
  conv_rhs => rw [← sum_inv_smul n (j a)]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [of_mix]
  module

/-- The difference `j(q a + q̄ ē) - j(a)` is the average of the differences `q̄ (j(eₖ) - j(a))`. -/
lemma of_mix_uniformMix_sub {n : ℕ} (q : I) (a : X) (e : Fin (n + 1) → X) :
    j (mix q a (uniformMix e)) - j a =
      ∑ k, ((n : ℝ) + 1)⁻¹ • ((σ q : ℝ) • (j (e k) - j a)) := by
  rw [of_mix, of_uniformMix, coe_symm_eq]
  have : ∑ k, ((n : ℝ) + 1)⁻¹ • ((1 - (q : ℝ)) • (j (e k) - j a)) =
      (1 - (q : ℝ)) • ∑ k, ((n : ℝ) + 1)⁻¹ • j (e k) -
        (1 - (q : ℝ)) • ∑ _k : Fin (n + 1), ((n : ℝ) + 1)⁻¹ • j a := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by module
  rw [this, sum_inv_smul]
  module

variable [TopologicalSpace X] [EnsembleSpace X]

/-- The ball of `D + |ΔS|` around `a`. -/
def entropicBall (a : X) (δ : ℝ) : Set X :=
  {x | mixingDistance x a + |entropy x - entropy a| < δ}

/-- The hypothesis of Theorem 18: for every `n` there are `n + 1` pairwise orthogonal ensembles
of entropy at most `s₁`. -/
def HasOrthogonalFamilies (X : Type*) [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X]
    (s₁ : ℝ) : Prop :=
  ∀ n : ℕ, ∃ e : Fin (n + 1) → X,
    (∀ i k, i ≠ k → Orthogonal (e i) (e k)) ∧ ∀ i, entropy (e i) ≤ s₁

variable [NonnegEntropy X]

/-- Proposition 11 of the completeness note for a uniform mixture of orthogonal ensembles:
`S(ē) ≥ log (n + 1)`. -/
lemma log_le_entropy_uniformMix {n : ℕ} {e : Fin (n + 1) → X}
    (he : ∀ i k, i ≠ k → Orthogonal (e i) (e k)) : log (n + 1) ≤ entropy (uniformMix e) := by
  have h := (entropy_finMix_eq_iff (fun _ ↦ (1 : ℝ)) e univ_nonempty (fun _ _ ↦ one_pos)).2
    fun i _ k _ hik ↦ he i k hik
  rw [uniformMix, h, mixBound]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : ((n + 1 : ℕ) : ℝ) * negMulLog (((n + 1 : ℕ) : ℝ))⁻¹ = log (n + 1) := by
    rw [negMulLog, log_inv]; push_cast; field_simp
  have h2 : 0 ≤ ∑ i, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * entropy (e i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (entropy_nonneg _)
  simp only [one_div] at h2 ⊢
  linarith

/-- The mixtures `x = (1 - t) a + t e` with `S(e) ≤ s₁` lie in a small `(D + |ΔS|)`-ball. -/
lemma mem_entropicBall_mix {t s₁ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a e : X)
    (he : entropy e ≤ s₁) :
    mixingDistance (mix (toI (1 - t)) a e) a + |entropy (mix (toI (1 - t)) a e) - entropy a| ≤
      t + (t * entropy a + binEntropy t + t * max s₁ 0) := by
  have hq : (toI (1 - t) : ℝ) = 1 - t := coe_toI (by linarith) (by linarith)
  have hσ : (σ (toI (1 - t)) : ℝ) = t := by rw [coe_symm_eq, hq]; ring
  have hD : mixingDistance (mix (toI (1 - t)) a e) a ≤ t := by
    have := mixingDistance_mix_self_le (toI (1 - t)) a e
    rw [hσ] at this
    rwa [mixingDistance_comm]
  have hge := entropy_mix_ge (toI (1 - t)) a e
  have hle := entropy_mix_le (toI (1 - t)) a e
  rw [hq, hσ] at hge hle
  rw [binEntropy_one_sub] at hle
  have hSa := entropy_nonneg a
  have hSe := entropy_nonneg e
  have hb := binEntropy_nonneg ht0 ht1
  have h1 : t * entropy e ≤ t * max s₁ 0 := mul_le_mul_of_nonneg_left (he.trans (le_max_left _ _))
    ht0
  have h2 : 0 ≤ t * max s₁ 0 := mul_nonneg ht0 (le_max_right _ _)
  have h3 : |entropy (mix (toI (1 - t)) a e) - entropy a| ≤
      t * entropy a + binEntropy t + t * max s₁ 0 := by
    rw [abs_le]; constructor <;> nlinarith
  linarith

/-- Theorem 18: every set closed under mixing that contains a `(D + |ΔS|)`-ball around `a` has
unbounded entropy. -/
theorem not_bddAbove_entropy_of_entropicBall_subset {s₁ : ℝ} (hfam : HasOrthogonalFamilies X s₁)
    (a : X) {δ : ℝ} (hδ : 0 < δ) {K : Set X} (hK : IsMixConvex K)
    (hball : entropicBall a δ ⊆ K) : ¬ BddAbove (entropy '' K) := by
  rintro ⟨B, hB⟩
  -- a small weight `t`
  have hg : Tendsto (fun t : ℝ ↦ t + (t * entropy a + binEntropy t + t * max s₁ 0)) (𝓝 0)
      (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ t + (t * entropy a + binEntropy t + t * max s₁ 0) := by
      fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t + (t * entropy a + binEntropy t + t * max s₁ 0) < δ ∧ t < 1 :=
    ((hg.eventually (gt_mem_nhds hδ)).and (eventually_lt_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨hgt, ht1⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  -- many orthogonal ensembles
  obtain ⟨n, hn⟩ := exists_nat_gt (exp (B / t))
  obtain ⟨e, horth, hes⟩ := hfam n
  have hx : ∀ k, mix (toI (1 - t)) a (e k) ∈ K := fun k ↦ hball
    (lt_of_le_of_lt (mem_entropicBall_mix ht0.le ht1.le a (e k) (hes k)) hgt)
  have havg : uniformMix (fun k ↦ mix (toI (1 - t)) a (e k)) ∈ K :=
    hK.finMix_mem univ_nonempty (fun _ _ ↦ one_pos) fun k _ ↦ hx k
  rw [uniformMix_mix] at havg
  have hS := hB (mem_image_of_mem entropy havg)
  have hge := entropy_mix_ge (toI (1 - t)) a (uniformMix e)
  have hq : (toI (1 - t) : ℝ) = 1 - t := coe_toI (by linarith) (by linarith)
  rw [coe_symm_eq, hq] at hge
  have hlog := log_le_entropy_uniformMix horth
  have hlog' : B / t < log (n + 1) := by
    rw [← log_exp (B / t)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hSa := entropy_nonneg a
  have : B < t * log (n + 1) := by rwa [div_lt_iff₀' ht0] at hlog'
  nlinarith

/-- Theorem 18(a): no topology that is coarser than the topology of `D + |ΔS|` at `a` and makes
the entropy continuous at `a` has a base of mixing-closed neighbourhoods at `a`. We state it for
the neighbourhood filter `F` of `a`: `F` is coarser than the `(D + |ΔS|)`-balls and the entropy
tends to `S(a)` along `F`. -/
theorem not_forall_exists_isMixConvex_nhds {s₁ : ℝ} (hfam : HasOrthogonalFamilies X s₁) (a : X)
    (F : Filter X) (hF : ∀ U ∈ F, ∃ δ > 0, entropicBall a δ ⊆ U)
    (hS : Tendsto entropy F (𝓝 (entropy a))) :
    ¬ ∀ U ∈ F, ∃ V ∈ F, IsMixConvex V ∧ V ⊆ U := by
  intro H
  have hU : entropy ⁻¹' Iio (entropy a + 1) ∈ F := hS (Iio_mem_nhds (by linarith))
  obtain ⟨V, hV, hVc, hVU⟩ := H _ hU
  obtain ⟨δ, hδ, hball⟩ := hF V hV
  refine not_bddAbove_entropy_of_entropicBall_subset hfam a hδ hVc hball ⟨entropy a + 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hVU hx).le

/-- Theorem 18(b): no locally convex topology `T` on the linear extension induces on the ensembles
a topology that makes the entropy continuous at `a` and is coarser than the topology of
`D + |ΔS|` at `a`. -/
theorem not_forall_entropicBall_subset_of_locallyConvex {s₁ : ℝ}
    (hfam : HasOrthogonalFamilies X s₁) (a : X) (T : TopologicalSpace (LinearExtension ℝ X))
    (hT : LocallyConvexSpace ℝ (LinearExtension ℝ X))
    (hS : Tendsto entropy (@nhds X (T.induced j) a) (𝓝 (entropy a))) :
    ¬ ∀ U ∈ @nhds X (T.induced j) a, ∃ δ > 0, entropicBall a δ ⊆ U := by
  intro hτ
  refine not_forall_exists_isMixConvex_nhds hfam a _ hτ hS fun U hU ↦ ?_
  rw [nhds_induced] at hU
  obtain ⟨C, hC, hCU⟩ := mem_comap.1 hU
  obtain ⟨C', hC', hconv, hC'C⟩ := (locallyConvexSpace_iff_exists_convex_subset ℝ _).1 hT _ C hC
  refine ⟨j ⁻¹' C', ?_, fun p x y hx hy ↦ ?_, (preimage_mono hC'C).trans hCU⟩
  · rw [nhds_induced]; exact preimage_mem_comap hC'
  · change j (mix p x y) ∈ C'
    rw [of_mix]
    exact hconv hx hy p.2.1 (σ p).2.1 (coe_add_coe_symm p)

open WeightedEnsemble in
/-- Theorem 18(c): the entropic vector topology is not locally convex. -/
theorem EntropicExtension.not_locallyConvexSpace {s₁ : ℝ} (hfam : HasOrthogonalFamilies X s₁) :
    ¬ LocallyConvexSpace ℝ (EntropicExtension X) := by
  intro hlc
  obtain ⟨a⟩ := (EnsembleSpace.nonempty : Nonempty X)
  -- a radius `δ` with `φ(δ) + δ < 1`
  have hφ : Tendsto (fun δ ↦ mixingBound δ + δ) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_mixingBound le_rfl).tendsto.add tendsto_id
  obtain ⟨δ, ⟨hδ1, hδc⟩, hδ0⟩ := (((hφ.eventually (gt_mem_nhds one_pos)).and
    (eventually_lt_nhds (exp_pos (-1)))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hδ0 : 0 < δ := hδ0
  -- a convex neighbourhood of `0` inside the `δ`-ball, and an `ε`-ball inside it
  obtain ⟨C, hC, hconv, hCsub⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ _).1 hlc 0 _ (Metric.ball_mem_nhds 0 hδ0)
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 hC
  -- a small weight `t`
  have hg : Tendsto (fun t : ℝ ↦ 2 * t + 2 * negMulLog t + t * (max s₁ 0 + entropy a)) (𝓝 0)
      (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ 2 * t + 2 * negMulLog t + t * (max s₁ 0 + entropy a) := by
      fun_prop
    simpa using this.tendsto 0
  obtain ⟨t, ⟨hgt, htc⟩, ht0⟩ := (((hg.eventually (gt_mem_nhds hε)).and
    (eventually_lt_nhds (exp_pos (-1)))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  have ht0 : 0 < t := ht0
  have ht1 : t < 1 := htc.trans exp_neg_one_lt_one
  -- many orthogonal ensembles
  obtain ⟨n, hn⟩ := exists_nat_gt (exp ((1 + t * entropy a) / t))
  obtain ⟨e, horth, hes⟩ := hfam n
  have hη := negMulLog_nonneg ht0.le ht1.le
  have hv : ∀ k, EntropicExtension.ofW (t • (j (e k) - j a)) ∈ C := fun k ↦ hεC (by
    rw [mem_ball_zero_iff, EntropicExtension.norm_ofW]
    have hrep : t • (j (e k) - j a) = toW (pos t ht0 (e k)) - toW (pos t ht0 a) := by
      simp [smul_sub]
    have h1 := nu_le_add (x := pos t ht0 (e k)) (by simpa using htc)
    have h2 := nu_le_add (x := pos t ht0 a) (by simpa using htc)
    simp only [weight_pos, entropyContributed_pos] at h1 h2
    have h3 : t * entropy (e k) ≤ t * max s₁ 0 :=
      mul_le_mul_of_nonneg_left ((hes k).trans (le_max_left _ _)) ht0.le
    linarith [entropicSize_le hrep])
  -- their average
  have hq : (toI (1 - t) : ℝ) = 1 - t := coe_toI (by linarith) (by linarith)
  have hσ : (σ (toI (1 - t)) : ℝ) = t := by rw [coe_symm_eq, hq]; ring
  have havg : EntropicExtension.ofW (j (mix (toI (1 - t)) a (uniformMix e)) - j a) ∈ C := by
    rw [of_mix_uniformMix_sub, map_sum]
    simp_rw [map_smul, hσ]
    refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦ hv k
    simpa using sum_inv_smul n (1 : ℝ)
  have hlt : entropicSize (j (mix (toI (1 - t)) a (uniformMix e)) - j a) < δ := by
    have := hCsub havg
    rwa [mem_ball_zero_iff, EntropicExtension.norm_ofW] at this
  have habs := abs_entropy_sub_lt_of_entropicSize_lt hlt hδc.le
  -- but the entropy increases by more than one
  have hge := entropy_mix_ge (toI (1 - t)) a (uniformMix e)
  rw [hσ, hq] at hge
  have hlog := log_le_entropy_uniformMix horth
  have hlog' : (1 + t * entropy a) / t < log (n + 1) := by
    rw [← log_exp ((1 + t * entropy a) / t)]
    exact log_lt_log (exp_pos _) (by linarith)
  have : 1 + t * entropy a < t * log (n + 1) := by rwa [div_lt_iff₀' ht0] at hlog'
  have hSa := entropy_nonneg a
  rw [abs_lt] at habs
  nlinarith

end EnsembleSpace

/-! ### Finite dimension (Proposition 19) -/

namespace EnsembleSpace

/-- Proposition 19: on a finite-dimensional real vector space every Hausdorff vector topology is
the Euclidean (module) topology. -/
theorem eq_moduleTopology_of_t2 {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (t : TopologicalSpace E) (h₁ : @IsTopologicalAddGroup E t _)
    (h₂ : @ContinuousSMul ℝ E _ _ t) (h₃ : @T2Space E t) : t = moduleTopology ℝ E :=
  (isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)).eq_moduleTopology'

variable {X : Type*} [ConvexSpace ℝ X]

/-- Proposition 19: if the linear extension is finite-dimensional, a Hausdorff vector topology on
it induces the topology `τ` on the ensembles if and only if `τ` is the trace of the Euclidean
topology. -/
theorem exists_t2_vector_topology_iff [FiniteDimensional ℝ (LinearExtension ℝ X)]
    (τ : TopologicalSpace X) :
    (∃ t : TopologicalSpace (LinearExtension ℝ X), @IsTopologicalAddGroup _ t _ ∧
        @ContinuousSMul ℝ _ _ _ t ∧ @T2Space _ t ∧ τ = t.induced (LinearExtension.of ℝ)) ↔
      τ = (moduleTopology ℝ (LinearExtension ℝ X)).induced (LinearExtension.of ℝ) := by
  constructor
  · rintro ⟨t, h₁, h₂, h₃, rfl⟩
    rw [eq_moduleTopology_of_t2 t h₁ h₂ h₃]
  · intro hτ
    let b := Module.finBasis ℝ (LinearExtension ℝ X)
    let t : TopologicalSpace (LinearExtension ℝ X) :=
      TopologicalSpace.induced b.equivFun inferInstance
    have h₁ : @IsTopologicalAddGroup _ t _ := isTopologicalAddGroup_induced b.equivFun.toLinearMap
    have h₂ : @ContinuousSMul ℝ _ _ _ t := continuousSMul_induced b.equivFun.toLinearMap
    have h₃ : @T2Space _ t := (b.equivFun.injective.isEmbedding_induced).t2Space
    exact ⟨t, h₁, h₂, h₃, by rw [hτ, eq_moduleTopology_of_t2 t h₁ h₂ h₃]⟩

end EnsembleSpace
