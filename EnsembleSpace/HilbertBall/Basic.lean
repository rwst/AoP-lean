/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The ball of `ℓ²` as an ensemble space

The space of Remark 8 of the note `book-problems/ES4/ES4-op1.tex`: the real sequences `x` with
`∑ᵢ xᵢ² ≤ 1/4`, with the mixing of sequences, the topology of convergence of each coordinate, and
the entropy `S(x) = -∑ᵢ xᵢ² / (i + 1)`, `i = 0, 1, …`. It satisfies the axioms of ensemble, mixture
and entropy, has no orthogonal pair, and serves as a counterexample only; see
`EnsembleSpace.HilbertBall.MixingDistance`.

With `Q(v) = ∑ᵢ vᵢ² / (i + 1)`, so that `S = -Q`, the increase of the entropy in a mixture is
`S(p a + p̄ b) - p S(a) - p̄ S(b) = p p̄ Q(a - b)`. It is positive for `a ≠ b` and `p ∈ (0, 1)`, and
at most `p p̄ ‖a - b‖² ≤ p p̄`, which is less than `I(p) ≥ 2 p p̄`. So the upper variability bound
is strict, and the two axioms on orthogonality hold because no two ensembles are orthogonal.

`S` is continuous for the topology of the coordinates because `∑_{i ≥ N} xᵢ² / (i + 1)` is at most
`1 / (4 (N + 1))` on the whole ball. The space is compact: the condition `∑ᵢ xᵢ² ≤ 1/4` says that
every finite partial sum is at most `1/4`, and so describes a closed subset of a product of
intervals.

## Main definitions

* `EnsembleSpace.HilbertBall.Ball`: the ball of radius `1/2` in `ℓ²`, with the topology of the
  coordinates.
* `EnsembleSpace.HilbertBall.ballEntropy`: the entropy `S`.
* `EnsembleSpace.HilbertBall.instEnsembleSpace`: the ensemble space.

## Main results

* `EnsembleSpace.HilbertBall.ballEntropy_mix`: the increase of the entropy in a mixture;
* `EnsembleSpace.HilbertBall.not_orthogonal`: no two ensembles are orthogonal;
* `EnsembleSpace.HilbertBall.instCompactSpace`: the space is compact.
-/

@[expose] public noncomputable section

open Convexity Filter Metric Real Set Topology unitInterval

namespace EnsembleSpace.HilbertBall

/-- The Hilbert space `ℓ²` of real square summable sequences. -/
abbrev Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

lemma hasSum_sq (v : Seq) : HasSum (fun i ↦ v i ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) v

/-! ### The quadratic form -/

/-- The quadratic form `Q(v) = ∑ᵢ vᵢ² / (i + 1)`. -/
def quad (v : Seq) : ℝ := ∑' i : ℕ, v i ^ 2 / (i + 1)

lemma quadTerm_nonneg (v : Seq) (i : ℕ) : 0 ≤ v i ^ 2 / ((i : ℝ) + 1) := by positivity

lemma quadTerm_le (v : Seq) (i : ℕ) : v i ^ 2 / ((i : ℝ) + 1) ≤ v i ^ 2 :=
  div_le_self (sq_nonneg _) (by linarith [i.cast_nonneg (α := ℝ)])

lemma hasSum_quad (v : Seq) : HasSum (fun i : ℕ ↦ v i ^ 2 / ((i : ℝ) + 1)) (quad v) :=
  (Summable.of_nonneg_of_le (quadTerm_nonneg v) (quadTerm_le v) (hasSum_sq v).summable).hasSum

lemma quad_nonneg (v : Seq) : 0 ≤ quad v := tsum_nonneg (quadTerm_nonneg v)

lemma quad_le (v : Seq) : quad v ≤ ‖v‖ ^ 2 :=
  hasSum_le (quadTerm_le v) (hasSum_quad v) (hasSum_sq v)

lemma quad_eq_zero_iff {v : Seq} : quad v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ lp.ext (funext fun i ↦ ?_), ?_⟩
  · have hv := hasSum_quad v
    rw [h, hasSum_zero_iff_of_nonneg (quadTerm_nonneg v)] at hv
    have hi : v i ^ 2 / ((i : ℝ) + 1) = 0 := congrFun hv i
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    simpa [h1] using hi
  · rintro rfl
    simp [quad]

/-- The quadratic form of a mixture. -/
lemma quad_mix (p : I) (a b : Seq) :
    quad ((p : ℝ) • a + (σ p : ℝ) • b) =
      p * quad a + σ p * quad b - p * σ p * quad (a - b) := by
  refine (hasSum_quad _).unique ?_
  refine ((((hasSum_quad a).mul_left (p : ℝ)).add ((hasSum_quad b).mul_left (σ p : ℝ))).sub
    ((hasSum_quad (a - b)).mul_left (p * σ p : ℝ))).congr_fun fun i ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, coe_symm_eq]
  ring

/-! ### The ball -/

/-- The ball of radius `1/2` in `ℓ²`, that is the sequences with `∑ᵢ xᵢ² ≤ 1/4`. It is not
reducible to a subtype of `ℓ²`, whose topology is finer. -/
def Ball : Type := closedBall (0 : Seq) 2⁻¹

namespace Ball

/-- The underlying square summable sequence. -/
def toSeq (a : Ball) : Seq := a.1

lemma toSeq_injective : Function.Injective toSeq := Subtype.val_injective

/-- The point of the ball with the given sequence. -/
def ofSeq (v : Seq) (hv : ‖v‖ ≤ 2⁻¹) : Ball := ⟨v, by rwa [mem_closedBall_zero_iff]⟩

@[simp] lemma toSeq_ofSeq (v : Seq) (hv : ‖v‖ ≤ 2⁻¹) : (ofSeq v hv).toSeq = v := rfl

lemma norm_le (a : Ball) : ‖a.toSeq‖ ≤ 2⁻¹ := mem_closedBall_zero_iff.1 a.2

instance : FunLike Ball ℕ ℝ where
  coe a := a.toSeq
  coe_injective _ _ h := toSeq_injective (lp.ext h)

lemma toSeq_apply (a : Ball) (i : ℕ) : a.toSeq i = a i := rfl

@[ext] lemma ext {a b : Ball} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h

/-- The defining condition of the note. -/
lemma tsum_sq_le (a : Ball) : ∑' i, a i ^ 2 ≤ 1 / 4 := by
  rw [show ∑' i, a i ^ 2 = ‖a.toSeq‖ ^ 2 from (hasSum_sq a.toSeq).tsum_eq]
  nlinarith [a.norm_le, norm_nonneg a.toSeq]

lemma norm_sub_le (a b : Ball) : ‖a.toSeq - b.toSeq‖ ≤ 1 := by
  linarith [_root_.norm_sub_le a.toSeq b.toSeq, a.norm_le, b.norm_le]

instance : Zero Ball := ⟨ofSeq 0 (by simp)⟩

@[simp] lemma toSeq_zero : (0 : Ball).toSeq = 0 := rfl

@[simp] lemma zero_apply (i : ℕ) : (0 : Ball) i = 0 := rfl

end Ball

lemma isConvexSet_closedBall :
    letI := ConvexSpace.ofModule (R := ℝ) (M := Seq)
    IsConvexSet ℝ (closedBall (0 : Seq) 2⁻¹) := by
  let := ConvexSpace.ofModule (R := ℝ) (M := Seq)
  refine .of_convexCombPair_mem fun p q hp hq hpq f hf g hg ↦ ?_
  rw [convexCombPair_eq_sum]
  exact convex_closedBall (0 : Seq) 2⁻¹ hf hg hp hq hpq

instance : ConvexSpace ℝ Ball :=
  letI := ConvexSpace.ofModule (R := ℝ) (M := Seq)
  ConvexSpace.subtype _ isConvexSet_closedBall

/-- Mixing is the mixing of sequences. -/
lemma toSeq_mix (p : I) (a b : Ball) :
    (mix p a b).toSeq = (p : ℝ) • a.toSeq + (σ p : ℝ) • b.toSeq := by
  let := ConvexSpace.ofModule (R := ℝ) (M := Seq)
  rw [mix, Ball.toSeq]
  erw [subtypeVal_convexCombPair _ isConvexSet_closedBall]
  rw [convexCombPair_eq_sum]
  rfl

lemma mix_apply (p : I) (a b : Ball) (i : ℕ) : mix p a b i = p * a i + σ p * b i :=
  congrArg (fun v : Seq ↦ v i) (toSeq_mix p a b)

/-! ### The entropy -/

/-- The entropy `S(x) = -∑ᵢ xᵢ² / (i + 1)`. -/
def ballEntropy (a : Ball) : ℝ := -quad a.toSeq

/-- The increase of the entropy in a mixture is `p p̄ Q(a - b)`. -/
lemma ballEntropy_mix (p : I) (a b : Ball) :
    ballEntropy (mix p a b) =
      p * ballEntropy a + σ p * ballEntropy b + p * σ p * quad (a.toSeq - b.toSeq) := by
  rw [ballEntropy, toSeq_mix, quad_mix, ballEntropy, ballEntropy]
  ring

lemma quad_sub_le_one (a b : Ball) : quad (a.toSeq - b.toSeq) ≤ 1 :=
  (quad_le _).trans (pow_le_one₀ (norm_nonneg _) (a.norm_sub_le b))

lemma ballEntropy_mix_le (p : I) (a b : Ball) :
    ballEntropy (mix p a b) ≤ binEntropy p + p * ballEntropy a + σ p * ballEntropy b := by
  have h := two_mul_mul_one_sub_le_binEntropy p.2.1 p.2.2
  have h0 : 0 ≤ (p : ℝ) * σ p := mul_nonneg p.2.1 (σ p).2.1
  rw [← coe_symm_eq] at h
  rw [ballEntropy_mix]
  nlinarith [mul_le_of_le_one_right h0 (quad_sub_le_one a b)]

/-- The upper variability bound is strict. -/
lemma ballEntropy_mix_lt (p : I) (a b : Ball) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ballEntropy (mix p a b) < binEntropy p + p * ballEntropy a + σ p * ballEntropy b := by
  have h := two_mul_mul_one_sub_le_binEntropy p.2.1 p.2.2
  have h0 : 0 < (p : ℝ) * σ p := mul_pos hp₀ (by rw [coe_symm_eq]; linarith)
  rw [← coe_symm_eq] at h
  rw [ballEntropy_mix]
  nlinarith [mul_le_of_le_one_right h0.le (quad_sub_le_one a b)]

lemma not_isOrthogonalFor (a b : Ball) : ¬ IsOrthogonalFor ballEntropy a b := fun h ↦
  (ballEntropy_mix_lt ⟨2⁻¹, by norm_num, by norm_num⟩ a b (by norm_num) (by norm_num)).ne (h _)

/-! ### The topology of the coordinates -/

/-- The topology of convergence of each coordinate. -/
instance : TopologicalSpace Ball := .induced (fun a ↦ (a : ℕ → ℝ)) inferInstance

lemma isEmbedding_coe : IsEmbedding fun a : Ball ↦ (a : ℕ → ℝ) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

lemma continuous_apply (i : ℕ) : Continuous fun a : Ball ↦ a i :=
  (_root_.continuous_apply i).comp isEmbedding_coe.continuous

lemma continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Ball} :
    Continuous f ↔ ∀ i, Continuous fun y ↦ f y i := by
  rw [isEmbedding_coe.continuous_iff, continuous_pi_iff]
  rfl

lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → Ball} {a : Ball} :
    Tendsto u l (𝓝 a) ↔ ∀ i, Tendsto (fun n ↦ u n i) l (𝓝 (a i)) := by
  rw [isEmbedding_coe.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- The terms with `i ≥ N` contribute at most `1 / (4 (N + 1))` to the entropy, on the whole
ball. -/
lemma quad_sub_sum_le (a : Ball) (N : ℕ) :
    quad a.toSeq - ∑ i ∈ Finset.range N, a i ^ 2 / ((i : ℝ) + 1) ≤ 1 / (4 * ((N : ℝ) + 1)) := by
  have h₁ := (hasSum_nat_add_iff' N).2 (hasSum_quad a.toSeq)
  have h₂ := (hasSum_nat_add_iff' N).2 (hasSum_sq a.toSeq)
  have hle := hasSum_le (fun i ↦ ?_) h₁ (h₂.mul_left (1 / ((N : ℝ) + 1)))
  · have h0 : 0 ≤ ∑ i ∈ Finset.range N, a.toSeq i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ‖a.toSeq‖ ^ 2 - ∑ i ∈ Finset.range N, a.toSeq i ^ 2 ≤ 1 / 4 := by
      nlinarith [a.norm_le, norm_nonneg a.toSeq]
    calc _ ≤ _ := hle
      _ ≤ 1 / ((N : ℝ) + 1) * (1 / 4) := by gcongr
      _ = 1 / (4 * ((N : ℝ) + 1)) := by rw [one_div_mul_one_div, mul_comm]
  · rw [div_eq_mul_inv, mul_comm, ← one_div]
    gcongr
    linarith [i.cast_nonneg (α := ℝ)]

lemma continuous_ballEntropy : Continuous ballEntropy := by
  refine Continuous.neg (continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_)
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨fun a ↦ ∑ i ∈ Finset.range N, a i ^ 2 / ((i : ℝ) + 1),
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).pow 2).div_const _, fun a ↦ hu ?_⟩
  rw [Real.dist_eq, abs_of_nonneg]
  · refine (quad_sub_sum_le a N).trans_lt (lt_of_le_of_lt ?_ hN)
    gcongr
    linarith [N.cast_nonneg (α := ℝ)]
  · exact sub_nonneg.2 (sum_le_hasSum _ (fun i _ ↦ quadTerm_nonneg a.toSeq i)
      (hasSum_quad a.toSeq))

/-- The ball is the set of sequences whose finite sums of squares are at most `1/4`. -/
lemma range_coe : range (fun a : Ball ↦ (a : ℕ → ℝ)) =
    ⋂ s : Finset ℕ, {f : ℕ → ℝ | ∑ i ∈ s, f i ^ 2 ≤ 1 / 4} := by
  ext f
  simp only [mem_range, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl⟩ s
    exact ((hasSum_sq a.toSeq).summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans a.tsum_sq_le
  · intro h
    have hf : Memℓp f 2 := memℓp_gen' (C := 1 / 4) fun s ↦ by simpa using h s
    refine ⟨Ball.ofSeq ⟨f, hf⟩ (lp.norm_le_of_forall_sum_le (by norm_num) (by norm_num) ?_), rfl⟩
    intro s
    refine le_trans (by simpa using h s) ?_
    norm_num

/-- The ball is compact for the topology of the coordinates. -/
instance instCompactSpace : CompactSpace Ball := by
  rw [← isCompact_univ_iff, isEmbedding_coe.isCompact_iff, image_univ, range_coe]
  refine (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_iInter fun s ↦ isClosed_le (by fun_prop) continuous_const) fun f hf i _ ↦ ?_
  have hi : f i ^ 2 ≤ 1 / 4 := by simpa using mem_iInter.1 hf {i}
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

/-! ### The ensemble space -/

/-- The ball of `ℓ²` with the topology of the coordinates and the entropy `-∑ᵢ xᵢ² / (i + 1)` is an
ensemble space. -/
instance instEnsembleSpace : EnsembleSpace Ball where
  toT0Space := isEmbedding_coe.t0Space
  toSecondCountableTopology := isEmbedding_coe.isInducing.secondCountableTopology
  nonempty := ⟨0⟩
  continuous_mix := continuous_iff.2 fun i ↦ by
    have h₁ : Continuous fun q : I × Ball × Ball ↦ q.2.1 i :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have h₂ : Continuous fun q : I × Ball × Ball ↦ q.2.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    simp only [mix_apply]
    fun_prop
  entropy := ballEntropy
  continuous_entropy := continuous_ballEntropy
  entropy_mix_ge p a b := by
    rw [ballEntropy_mix]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg p.2.1 (σ p).2.1) (quad_nonneg _))
  eq_of_entropy_mix_eq p a b h := by
    rw [ballEntropy_mix, add_eq_left, mul_eq_zero, mul_eq_zero, quad_eq_zero_iff, sub_eq_zero] at h
    rcases h with (h | h) | h
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (Subtype.ext (by rw [coe_symm_eq, sub_eq_zero] at h; exact h.symm)))
    · exact .inl (Ball.toSeq_injective h)
  entropy_mix_le := ballEntropy_mix_le
  isOrthogonalFor_of_eq p a b hp₀ hp₁ h := absurd h (ballEntropy_mix_lt p a b hp₀ hp₁).ne
  isOrthogonalFor_mix_iff p a b c _ _ :=
    iff_of_false (fun h ↦ not_isOrthogonalFor a b h.1) (not_isOrthogonalFor a _)

@[simp] lemma entropy_eq_ballEntropy (a : Ball) : entropy a = ballEntropy a := rfl

/-- The ball has no orthogonal pair: no two of its ensembles are mutually exclusive. -/
theorem not_orthogonal (a b : Ball) : ¬ Orthogonal a b := not_isOrthogonalFor a b

end EnsembleSpace.HilbertBall
