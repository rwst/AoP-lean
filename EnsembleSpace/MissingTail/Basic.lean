/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.Basic
public import EnsembleSpace.InfiniteMixture
public import EnsembleSpace.Submodel

/-!
# A missing tail

The space of Example 5 of the note `book-problems/ES4/ES4-op1.tex`. Let `m = ∑ᵢ pᵢ δᵢ` be a
distribution on `ℕ` of finite Shannon entropy with all `pᵢ > 0`. The ensembles are the finite
mixtures of `m` and the point masses `δᵢ`,

`x = α m + ∑_{i ∈ J} βᵢ δᵢ`, `J` finite, `α, βᵢ ≥ 0`, `α + ∑ᵢ βᵢ = 1`,

with the entropy and the topology `τ_S` of the discrete classical space: a laboratory that can
prepare each outcome `i`, can run one fixed procedure `m`, and can select at random among finitely
many of these.

The weight `α` of `m` is determined by `x`, because `xⱼ = α pⱼ` for all `j ∉ J`. So `α` is a
quantity that respects mixing, with values in `[0, 1]`. The infinite mixture `∑ᵢ pᵢ δᵢ` converges to
`m`, for which `α = 1`, but its partial mixtures have `α = 0`. The consequences for the mixing
distance are in `EnsembleSpace.MissingTail.MixingDistance`.

The outcomes are numbered from `0`, those of the note from `1`.

## Main definitions

* `EnsembleSpace.MissingTail.Procedure`: the probabilities `pᵢ > 0`, of finite Shannon entropy.
* `EnsembleSpace.MissingTail.FinMixture`: the finite mixtures of `m` and the `δᵢ`, an ensemble space
  as a convex subset of the discrete classical space.
* `EnsembleSpace.MissingTail.full`, `EnsembleSpace.MissingTail.point`: the ensembles `m` and `δᵢ`.
* `EnsembleSpace.MissingTail.weight`: the weight `α` of `m`.

## Main results

* `EnsembleSpace.MissingTail.weight_mix`: the weight of `m` respects mixing;
* `EnsembleSpace.MissingTail.hasMixture_full`: the infinite mixture `∑ᵢ pᵢ δᵢ` converges to `m`;
* `EnsembleSpace.MissingTail.not_exists_hasMixture_comp`: an infinite submixture that leaves out
  some outcome does not converge;
* `EnsembleSpace.MissingTail.entropy_full_halving`: for `pᵢ = 2^{-(i + 1)}` the entropy of `m` is
  `2 log 2`, that is two bits.
-/

@[expose] public noncomputable section

open Convexity Filter Real Set Topology unitInterval

namespace EnsembleSpace.MissingTail

open DiscreteClassical

/-- The probabilities `pᵢ > 0` of the outcomes of the procedure `m`, of finite Shannon entropy. -/
structure Procedure extends Weights where
  summable_negMulLog : Summable fun i ↦ negMulLog (toFun i)

variable (p : Procedure)

/-- The distribution `m` of the outcomes of the procedure. -/
def Procedure.dist : Distribution (1 : ℕ → Ioc (0 : ℝ) 1) :=
  .ofFun p.toFun p.toWeights.nonneg p.hasSum (by simpa using p.summable_negMulLog)

@[simp] lemma Procedure.dist_apply (i : ℕ) : p.dist i = p.toWeights i := rfl

/-! ### The space -/

/-- The finite mixtures `α m + ∑_{i ∈ J} βᵢ δᵢ`, as a set of distributions. The condition
`α + ∑ᵢ βᵢ = 1` follows, see `EnsembleSpace.MissingTail.add_sum_eq_one`. -/
def finMixtures : Set (Distribution (1 : ℕ → Ioc (0 : ℝ) 1)) :=
  {x | ∃ (α : ℝ) (β : ℕ →₀ ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ β i) ∧ ∀ i, x i = α * p.toWeights i + β i}

variable {p} in
/-- The weights of `m` and of the `δᵢ` have the sum one. -/
lemma add_sum_eq_one {x : Distribution (1 : ℕ → Ioc (0 : ℝ) 1)} {α : ℝ} {β : ℕ →₀ ℝ}
    (h : ∀ i, x i = α * p.toWeights i + β i) : α + β.sum (fun _ r ↦ r) = 1 := by
  have h₁ : HasSum (fun i ↦ α * p.toWeights i + β i) (α * 1 + ∑ i ∈ β.support, β i) :=
    (p.hasSum.mul_left α).add (hasSum_sum_of_ne_finset_zero fun i hi ↦ by simpa using hi)
  simpa [Finsupp.sum] using h₁.unique (x.hasSum.congr_fun fun i ↦ (h i).symm)

lemma isConvexSet_finMixtures : IsConvexSet ℝ (finMixtures p) := by
  refine .of_convexCombPair_mem fun s t hs ht hst x hx y hy ↦ ?_
  obtain ⟨α, β, hα, hβ, hx⟩ := hx
  obtain ⟨α', β', hα', hβ', hy⟩ := hy
  rw [mix_eq_convexCombPair]
  set r : I := ⟨s, hs, by linarith⟩
  refine ⟨r * α + σ r * α', (r : ℝ) • β + (σ r : ℝ) • β', add_nonneg (mul_nonneg r.2.1 hα)
    (mul_nonneg (σ r).2.1 hα'), fun i ↦ ?_, fun i ↦ ?_⟩
  · exact add_nonneg (mul_nonneg r.2.1 (hβ i)) (mul_nonneg (σ r).2.1 (hβ' i))
  · simp only [mix_apply, hx, hy, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring

/-- The ensemble space of the finite mixtures of `m` and the point masses. -/
def FinMixture : Type := finMixtures p

instance : ConvexSpace ℝ (FinMixture p) := ConvexSpace.subtype _ (isConvexSet_finMixtures p)

instance : TopologicalSpace (FinMixture p) := instTopologicalSpaceSubtype

/-- The ensemble `m`. -/
def full : FinMixture p := ⟨p.dist, 1, 0, zero_le_one, fun _ ↦ le_rfl, fun i ↦ by simp⟩

/-- The ensemble `δᵢ`. -/
def point (i : ℕ) : FinMixture p :=
  ⟨pointMass i, 0, Finsupp.single i 1, le_rfl, fun j ↦ Finsupp.single_nonneg.2 zero_le_one j,
    fun j ↦ by simp [pointMass_apply, Finsupp.single_apply, eq_comm]⟩

instance : Nonempty (FinMixture p) := ⟨full p⟩

/-- The finite mixtures of `m` and the point masses, with the Shannon entropy and the topology of
the discrete classical space, form an ensemble space. -/
instance instEnsembleSpace : EnsembleSpace (FinMixture p) :=
  have : Nonempty (finMixtures p) := inferInstanceAs (Nonempty (FinMixture p))
  EnsembleSpace.subtype _ (isConvexSet_finMixtures p)

variable {p}

/-- The distribution of the outcome. -/
def dist (x : FinMixture p) : Distribution (1 : ℕ → Ioc (0 : ℝ) 1) := x.1

lemma dist_injective : Function.Injective (dist (p := p)) := Subtype.val_injective

lemma isEmbedding_dist : IsEmbedding (dist (p := p)) := .subtypeVal

@[simp] lemma dist_full : dist (full p) = p.dist := rfl

@[simp] lemma dist_point (i : ℕ) : dist (point p i) = pointMass i := rfl

lemma entropy_eq (x : FinMixture p) : entropy x = weightedEntropy (dist x) := rfl

lemma entropy_nonneg (x : FinMixture p) : 0 ≤ entropy x := weightedEntropy_nonneg _

/-- The distribution of the outcome respects mixing. -/
lemma dist_mix (t : I) (x y : FinMixture p) : dist (mix t x y) = mix t (dist x) (dist y) :=
  val_mix_subtype _ (isConvexSet_finMixtures p) t x y

/-- Orthogonality is disjointness of the supports. -/
lemma orthogonal_iff_dist {x y : FinMixture p} :
    Orthogonal x y ↔ ∀ i, dist x i = 0 ∨ dist y i = 0 := by
  have : Nonempty (finMixtures p) := inferInstanceAs (Nonempty (FinMixture p))
  exact (orthogonal_subtype_iff _ (isConvexSet_finMixtures p) x y).trans orthogonal_iff_of_one

/-! ### The weight of `m` -/

/-- The weight `α` of the procedure `m` in a finite mixture. -/
def weight (x : FinMixture p) : ℝ := x.2.choose

lemma weight_nonneg (x : FinMixture p) : 0 ≤ weight x := x.2.choose_spec.choose_spec.1

/-- `x = α m + ∑ᵢ βᵢ δᵢ` with `α = weight x`. -/
lemma exists_dist_eq (x : FinMixture p) :
    ∃ β : ℕ →₀ ℝ, (∀ i, 0 ≤ β i) ∧ ∀ i, dist x i = weight x * p.toWeights i + β i :=
  ⟨_, x.2.choose_spec.choose_spec.2⟩

lemma weight_mul_le (x : FinMixture p) (i : ℕ) : weight x * p.toWeights i ≤ dist x i := by
  obtain ⟨β, hβ, h⟩ := exists_dist_eq x
  linarith [hβ i, h i]

lemma weight_le_one (x : FinMixture p) : weight x ≤ 1 := by
  simpa using hasSum_le (weight_mul_le x) (p.hasSum.mul_left _) (dist x).hasSum

/-- The weight of `m` is determined by the distribution: if `xᵢ = α pᵢ` for infinitely many `i`, it
is `α`. -/
lemma weight_eq_of_infinite {x : FinMixture p} {α : ℝ} {s : Set ℕ} (hs : s.Infinite)
    (h : ∀ i ∈ s, dist x i = α * p.toWeights i) : weight x = α := by
  obtain ⟨β, -, hβ⟩ := exists_dist_eq x
  obtain ⟨i, hi, hi'⟩ := hs.exists_notMem_finset β.support
  have h₁ := (hβ i).symm.trans (h i hi)
  rw [Finsupp.notMem_support_iff.1 hi', add_zero] at h₁
  exact mul_right_cancel₀ (p.pos i).ne' h₁

/-- The weight of `m` respects mixing. -/
lemma weight_mix (t : I) (x y : FinMixture p) :
    weight (mix t x y) = t * weight x + σ t * weight y := by
  obtain ⟨β, -, hβ⟩ := exists_dist_eq x
  obtain ⟨β', -, hβ'⟩ := exists_dist_eq y
  refine weight_eq_of_infinite (β.support ∪ β'.support).finite_toSet.infinite_compl fun i hi ↦ ?_
  simp only [Finset.coe_union, mem_compl_iff, mem_union, Finset.mem_coe, not_or,
    Finsupp.notMem_support_iff] at hi
  rw [dist_mix, mix_apply, hβ, hβ', hi.1, hi.2]
  ring

@[simp] lemma weight_full : weight (full p) = 1 :=
  weight_eq_of_infinite infinite_univ fun i _ ↦ by simp

/-- The weight of `m` is zero exactly for the distributions of finite support. -/
lemma weight_eq_zero_iff {x : FinMixture p} :
    weight x = 0 ↔ (Function.support (dist x)).Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ weight_eq_of_infinite h.infinite_compl fun i hi ↦ ?_⟩
  · obtain ⟨β, -, hβ⟩ := exists_dist_eq x
    refine β.support.finite_toSet.subset fun i hi ↦ ?_
    simpa [hβ, h] using hi
  · simpa using hi

@[simp] lemma weight_point (i : ℕ) : weight (point p i) = 0 :=
  weight_eq_zero_iff.2 <| (finite_singleton i).subset fun j hj ↦ by
    simpa [pointMass_apply] using hj

/-- `m` is the only ensemble in which `m` has the weight one. -/
lemma eq_full_of_weight_eq_one {x : FinMixture p} (h : weight x = 1) : x = full p := by
  have hle (i : ℕ) : p.toWeights i ≤ dist x i := by simpa [h] using weight_mul_le x i
  refine dist_injective (Distribution.ext fun i ↦ ?_)
  by_contra hne
  exact (hasSum_lt hle ((hle i).lt_of_ne (Ne.symm hne)) p.hasSum (dist x).hasSum).false

/-! ### The infinite mixture `∑ᵢ pᵢ δᵢ` and its submixtures -/

lemma dist_partialMix_apply (q : Weights) (e : ℕ → FinMixture p) (n j : ℕ) :
    dist (q.partialMix e n) j = (q.P n)⁻¹ * ∑ i ∈ Finset.range (n + 1), q i * dist (e i) j :=
  map_finMix (F := fun x : FinMixture p ↦ dist x j) (fun t x y ↦ by rw [dist_mix, mix_apply]) e
    Finset.nonempty_range_add_one fun i _ ↦ q.pos i

/-- The partial mixtures `mₙ` of `∑ᵢ pᵢ δᵢ` have the probabilities `pⱼ / Pₙ`, `j ≤ n`. -/
lemma dist_partialMix_point (n j : ℕ) : dist (p.toWeights.partialMix (point p) n) j =
    if j ≤ n then (p.toWeights.P n)⁻¹ * p.toWeights j else 0 := by
  simp [dist_partialMix_apply, pointMass_apply]

/-- No partial mixture of point masses contains `m`. -/
lemma weight_partialMix_point (q : Weights) (f : ℕ → ℕ) (n : ℕ) :
    weight (q.partialMix (point p ∘ f) n) = 0 := by
  have := map_finMix (F := weight (p := p)) weight_mix (point p ∘ f)
    (Finset.nonempty_range_add_one (n := n)) fun i _ ↦ q.pos i
  rw [Weights.partialMix, Weights.mixOn, this]
  simp

/-- The entropy of the partial mixtures: `S(mₙ) = Pₙ η(1 / Pₙ) + ∑_{i ≤ n} η(pᵢ) / Pₙ`. -/
lemma entropy_partialMix_point (n : ℕ) : entropy (p.toWeights.partialMix (point p) n) =
    p.toWeights.P n * negMulLog (p.toWeights.P n)⁻¹ +
      (p.toWeights.P n)⁻¹ * ∑ i ∈ Finset.range (n + 1), negMulLog (p.toWeights i) := by
  rw [entropy_eq, weightedEntropy, tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
    rw [dist_partialMix_point, ite_eq_right (by simpa using hi)]; simp, Weights.P, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dist_partialMix_point, ite_eq_left (by simpa [Nat.lt_succ_iff] using hi), negMulLog_mul,
    Weights.P]
  simp

/-- Example 5 (a): the infinite mixture `∑ᵢ pᵢ δᵢ` converges to `m`. -/
theorem hasMixture_full : p.toWeights.HasMixture (point p) (full p) := by
  have hP : Tendsto (fun n ↦ (p.toWeights.P n)⁻¹) atTop (𝓝 1) := by
    simpa using p.toWeights.tendsto_P.inv₀ one_ne_zero
  rw [Weights.HasMixture, isEmbedding_dist.tendsto_nhds_iff, isEmbedding_toProd.tendsto_nhds_iff,
    toProd, nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have : Tendsto (fun n ↦ (p.toWeights.P n)⁻¹ * p.toWeights j) atTop (𝓝 (p.toWeights j)) := by
      simpa using hP.mul_const (p.toWeights j)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [toProd, dist_partialMix_point, hn]
  · have hS : HasSum (fun i ↦ negMulLog (p.toWeights i)) (weightedEntropy p.dist) := by
      simpa using hasSum_weightedEntropy p.dist
    have := (p.toWeights.tendsto_P.mul ((continuous_negMulLog.tendsto 1).comp hP)).add
      (hP.mul (hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
    simp only [negMulLog_one, mul_zero, zero_add, one_mul] at this
    exact this.congr fun n ↦ (entropy_partialMix_point n).symm

/-- Example 5 (c): the submixture `∑_{i ∈ I} (pᵢ / p_I) δᵢ` over an infinite set `I`, given as the
range of `f`, does not converge if `I` leaves out some outcome. -/
theorem not_exists_hasMixture_comp (f : ℕ ↪ ℕ) (hf : range f ≠ univ) :
    ¬ ∃ x, (p.toWeights.comp f).HasMixture (point p ∘ f) x := by
  rintro ⟨x, hx⟩
  set P := ∑' k, p.toWeights (f k)
  have hP₀ : 0 < P := p.toWeights.tsum_comp_pos f
  have hP₁ : P < 1 := by
    obtain ⟨j, hj⟩ := (ne_univ_iff_exists_notMem _).1 hf
    have hle (s : Finset ℕ) : ∑ k ∈ s, p.toWeights (f k) ≤ 1 - p.toWeights j := by
      have hjs : j ∉ s.map f := fun h ↦ by
        obtain ⟨k, -, hk⟩ := Finset.mem_map.1 h
        exact hj ⟨k, hk⟩
      have := p.toWeights.sum_le_one ((s.map f).cons j hjs)
      rw [Finset.sum_cons, Finset.sum_map] at this
      linarith
    have := (p.toWeights.summable_comp f).tsum_le_of_sum_le hle
    linarith [p.pos j]
  -- the limit has the probabilities `pᵢ / P`, `i ∈ I`
  have hx' (k : ℕ) : dist x (f k) = P⁻¹ * p.toWeights (f k) := by
    have h₁ : Tendsto (fun n ↦ dist ((p.toWeights.comp f).partialMix (point p ∘ f) n) (f k)) atTop
        (𝓝 (dist x (f k))) :=
      (((DiscreteClassical.continuous_apply (f k)).comp
        isEmbedding_dist.continuous).tendsto x).comp hx
    have h₂ : Tendsto (fun n ↦ ((p.toWeights.comp f).P n)⁻¹ * p.toWeights.comp f k) atTop
        (𝓝 (p.toWeights.comp f k)) := by
      simpa using ((p.toWeights.comp f).tendsto_P.inv₀ one_ne_zero).mul_const _
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [dist_partialMix_apply, pointMass_apply, hn]
  have := weight_eq_of_infinite (infinite_range_of_injective f.injective) (x := x) (α := P⁻¹) <| by
    rintro _ ⟨k, rfl⟩
    exact hx' k
  exact (this ▸ weight_le_one x).not_gt ((one_lt_inv₀ hP₀).2 hP₁)

/-! ### The example `pᵢ = 2^{-(i + 1)}` -/

lemma negMulLog_half_pow (i : ℕ) :
    negMulLog ((1 / 2 : ℝ) ^ (i + 1)) = ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ (i + 1) * log 2 := by
  rw [negMulLog, log_pow, one_div, log_inv]
  ring

lemma hasSum_negMulLog_half_pow :
    HasSum (fun i : ℕ ↦ negMulLog ((1 / 2 : ℝ) ^ (i + 1))) (2 * log 2) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h' := ((hasSum_nat_add_iff' 1).2 h).mul_right (log 2)
  simp only [negMulLog_half_pow]
  convert h' using 1
  norm_num

/-- The note's example: the probabilities `1/2, 1/4, 1/8, …`. -/
def Procedure.halving : Procedure where
  toFun i := (1 / 2) ^ (i + 1)
  pos i := by positivity
  hasSum := by
    simpa [pow_succ, div_eq_mul_inv] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  summable_negMulLog := hasSum_negMulLog_half_pow.summable

/-- For the probabilities `1/2, 1/4, 1/8, …` the entropy of `m` is `2 log 2`, two bits. -/
lemma entropy_full_halving : entropy (full .halving) = 2 * log 2 := by
  rw [entropy_eq, ← hasSum_negMulLog_half_pow.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [Pi.one_apply, Ioc.coe_one, one_mul]
  rfl

end EnsembleSpace.MissingTail
