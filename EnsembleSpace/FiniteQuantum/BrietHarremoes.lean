/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.FiniteQuantum.Basic
public import EnsembleSpace.MixingDistance
public import EnsembleSpace.MixingEntropy
public import ForMathlib.Analysis.SpecialFunctions.BinaryEntropy
import EnsembleSpace.FiniteQuantum.MixingDistance
import ForMathlib.Analysis.Matrix.Log
import ForMathlib.Analysis.Matrix.PositivePart
import ForMathlib.InformationTheory.JensenShannon
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# The Briët–Harremoës bounds for the finite quantum space

Proposition 17 of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case in finite dimension: in nats, the mixing entropy and the mixing distance of two density
matrices, that is their quantum Jensen–Shannon divergence and their trace distance, satisfy

`D² / 2 ≤ log 2 - I((1 + D) / 2) ≤ MS ≤ D log 2`.

The note cites Briët and Harremoës. The proof here compares the entropy `S(ρ_p)` along the segment
`ρ_p = p ρ + (1 - p) τ` with two binary entropies. For positive definite `ρ` and `τ` its derivative
is `G(p) = -Tr ((ρ - τ) log ρ_p)`, by Klein's inequality.

* *Upper bound.* `S(ρ_p) - D I(p)` is convex. Write `ρ - τ = U - V` with `U, V ≥ 0` the positive and
  the negative part, both of trace `D`. For `p ≤ q`, `ρ_q ≤ (q / p) ρ_p` and
  `ρ_p ≤ ((1 - p) / (1 - q)) ρ_q`, and the logarithm is operator monotone. Hence
  `G(p) - G(q) ≤ D (log (q / p) + log ((1 - p) / (1 - q)))`, the corresponding difference for
  `D I(p)`.
* *Lower bound.* `S(ρ_p) - I(x_p)` is concave for every yes/no test, with `x_p` the probability of
  "yes" in `ρ_p`. This follows from `(q - p) (x₁ - x₀)² ≤ x (1 - x) (G(p) - G(q))`, where `x` is
  the mean of `x_p` and `x_q`, by letting `q → p`. The inequality is a Cauchy–Schwarz inequality in
  the eigenbases of `ρ_p` and `ρ_q` (`Matrix.PosDef.two_mul_re_trace_mul_sub_le`). So a test does
  not increase the mixing entropy. The projector onto the positive eigenspace of `ρ - τ` gives two
  probabilities that differ by `D`, and the classical bound for two outcomes applies.

Both statements pass to all density matrices by continuity, since the positive definite ones are
dense. The second one is the monotonicity of the Jensen–Shannon divergence under a measurement with
two outcomes. It is a case of the monotonicity of the relative entropy under quantum channels, but
it needs neither that theorem nor Lieb's concavity theorem.

## Main definitions

* `EnsembleSpace.FiniteQuantum.yesProb`: the probability `Tr (E ρ)` of "yes" in a test.

## Main results

* `EnsembleSpace.FiniteQuantum.mixingEntropy_le`: `MS ≤ D log 2`;
* `EnsembleSpace.FiniteQuantum.le_mixingEntropy`: `log 2 - I((1 + D) / 2) ≤ MS`;
* `EnsembleSpace.FiniteQuantum.sq_div_two_le_mixingEntropy`: `D² / 2 ≤ MS`;
* `EnsembleSpace.FiniteQuantum.tendsto_mixingEntropy_iff`: `MS → 0` if and only if `D → 0`;
* `EnsembleSpace.FiniteQuantum.vonNeumann_mix_le_mixingDistance`: the upper variability bound with
  `D I(p)` in place of `I(p)`;
* `EnsembleSpace.FiniteQuantum.binEntropy_sub_le`,
  `EnsembleSpace.FiniteQuantum.negMulLogGap_add_le_mixingEntropy`: a yes/no test does not increase
  the mixing entropy;
* `EnsembleSpace.FiniteQuantum.dense_posDef`: the positive definite density matrices are dense.
-/

public noncomputable section

open Convexity Filter Matrix Real Set Topology unitInterval
open scoped ComplexOrder MatrixOrder

namespace EnsembleSpace.FiniteQuantum

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-! ### Two facts about real functions -/

/-- A function with a continuous supergradient is differentiable. -/
private lemma hasDerivAt_of_supergradient {s : Set ℝ} (hs : IsOpen s) {g G : ℝ → ℝ}
    (h : ∀ p ∈ s, ∀ q ∈ s, g q ≤ g p + (q - p) * G p) {p : ℝ} (hp : p ∈ s)
    (hG : ContinuousAt G p) : HasDerivAt g (G p) p := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hs.mem_nhds hp, (Metric.tendsto_nhds.1 hG) c hc] with q hq hqc
  rw [Real.dist_eq] at hqc
  have h₁ := h p hp q hq
  have h₂ := h q hq p hp
  rw [smul_eq_mul, norm_eq_abs, norm_eq_abs, abs_of_nonpos (by linarith)]
  calc -(g q - g p - (q - p) * G p) ≤ -((q - p) * (G q - G p)) := by linarith
    _ ≤ |q - p| * |G q - G p| := by rw [← abs_mul]; exact neg_le_abs _
    _ ≤ c * |q - p| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hqc.le (abs_nonneg _)

/-- A continuous function with non-positive upper right derivatives is decreasing. -/
private lemma antitoneOn_of_slope {s : Set ℝ} (hs : s.OrdConnected) {K : ℝ → ℝ}
    (hK : ContinuousOn K s) (h : ∀ p ∈ s, ∀ r > 0, ∀ᶠ z in 𝓝[>] p, slope K p z < r) :
    AntitoneOn K s := by
  intro p hp q hq hpq
  have hsub : Icc p q ⊆ s := hs.out hp hq
  exact image_le_of_liminf_slope_right_le_deriv_boundary (hK.mono hsub) (B := fun _ ↦ K p)
    (B' := fun _ ↦ 0) le_rfl continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const ..)
    (fun x hx r hr ↦ (h x (hsub (Ico_subset_Icc_self hx)) r hr).frequently) (right_mem_Icc.2 hpq)

private lemma continuous_mix_left {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] (p : I) : Continuous fun q : X × X ↦ mix p q.1 q.2 :=
  continuous_mix.comp (continuous_const.prodMk continuous_id)

private lemma tendsto_mix_zero {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [EnsembleSpace X] {t : ℕ → I} (ht : Tendsto t atTop (𝓝 0)) (a b : X) :
    Tendsto (fun k ↦ mix (t k) a b) atTop (𝓝 b) := by
  have h := (continuous_mix.tendsto ((0 : I), a, b)).comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := (a, b))))
  simpa [Function.comp_def] using h

/-! ### The probability of "yes" -/

/-- The probability `Tr (E ρ)` of "yes" in the test with the effect `E`. -/
def yesProb (E : Matrix n n 𝕜) (ρ : DensityMatrix n 𝕜) : ℝ := RCLike.re (E * ρ.1).trace

lemma continuous_yesProb (E : Matrix n n 𝕜) : Continuous (yesProb E) := by
  unfold yesProb
  exact RCLike.continuous_re.comp (continuous_const.matrix_mul continuous_subtypeVal).matrix_trace

lemma yesProb_mix (E : Matrix n n 𝕜) (p : I) (ρ τ : DensityMatrix n 𝕜) :
    yesProb E (mix p ρ τ) = p * yesProb E ρ + σ p * yesProb E τ := by
  simp [yesProb, val_mix, mul_add, RCLike.smul_re]

lemma yesProb_nonneg {E : Matrix n n 𝕜} (hE : E.PosSemidef) (ρ : DensityMatrix n 𝕜) :
    0 ≤ yesProb E ρ := hE.re_trace_mul_nonneg ρ.posSemidef

variable [DecidableEq n]

lemma yesProb_le_one {E : Matrix n n 𝕜} (hE₁ : (1 - E).PosSemidef) (ρ : DensityMatrix n 𝕜) :
    yesProb E ρ ≤ 1 := by
  have := hE₁.re_trace_mul_nonneg ρ.posSemidef
  rw [sub_mul, one_mul, trace_sub, ρ.trace_eq_one, map_sub, RCLike.one_re] at this
  exact sub_nonneg.1 this

/-! ### The entropy along a segment -/

section Segment

variable (ρ τ : DensityMatrix n 𝕜)

/-- The points `p ρ + (1 - p) τ` of the segment, for real `p`. -/
private def seg (p : ℝ) : Matrix n n 𝕜 := p • ρ.1 + (1 - p) • τ.1

/-- The supergradient `-Tr ((ρ - τ) log (p ρ + (1 - p) τ))` of the entropy along the segment. -/
private def grad (p : ℝ) : ℝ := -RCLike.re ((ρ.1 - τ.1) * cfc Real.log (seg ρ τ p)).trace

omit [DecidableEq n] in
private lemma seg_eq_mix (p : I) : seg ρ τ p = (mix p ρ τ).1 := by rw [val_mix, seg, coe_symm_eq]

omit [DecidableEq n] in
private lemma continuous_seg : Continuous (seg ρ τ) := by unfold seg; fun_prop

omit [DecidableEq n] in
private lemma seg_sub_seg (p q : ℝ) : seg ρ τ q - seg ρ τ p = (q - p) • (ρ.1 - τ.1) := by
  unfold seg; module

omit [DecidableEq n] in
private lemma trace_seg (p : ℝ) : (seg ρ τ p).trace = 1 := by
  rw [seg, trace_add, trace_smul, trace_smul, ρ.trace_eq_one, τ.trace_eq_one, ← add_smul,
    add_sub_cancel, one_smul]

variable {ρ τ} (hρ : ρ.1.PosDef) (hτ : τ.1.PosDef)
include hρ hτ

omit [DecidableEq n] in
private lemma posDef_seg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : (seg ρ τ p).PosDef := by
  rcases hp.1.eq_or_lt with rfl | h
  · simpa [seg] using hτ
  · exact (hρ.smul h).add_posSemidef (hτ.posSemidef.smul (sub_nonneg.2 hp.2))

private lemma continuousOn_grad : ContinuousOn (grad ρ τ) (Icc 0 1) := by
  have h : ContinuousOn (fun p ↦ cfc Real.log (seg ρ τ p)) (Icc 0 1) := by
    open scoped Matrix.Norms.L2Operator in
    exact (contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := 0)).continuousOn.comp
      (continuous_seg ρ τ).continuousOn fun p hp ↦ posDef_seg hρ hτ hp
  unfold grad
  exact ((RCLike.continuous_re.comp (continuous_id.matrix_trace)).comp_continuousOn
    (continuousOn_const.mul h)).neg

private lemma continuousOn_entropy_seg :
    ContinuousOn (fun p ↦ (seg ρ τ p).vonNeumannEntropy) (Icc 0 1) :=
  continuousOn_vonNeumannEntropy.comp (continuous_seg ρ τ).continuousOn
    fun _ hp ↦ (posDef_seg hρ hτ hp).1

/-- The tangent inequality for the entropy along the segment, from Klein's inequality. -/
private lemma entropy_seg_le {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    (seg ρ τ q).vonNeumannEntropy ≤ (seg ρ τ p).vonNeumannEntropy + (q - p) * grad ρ τ p := by
  have hP := posDef_seg hρ hτ hp
  have hQ := posDef_seg hρ hτ hq
  have h := hQ.posSemidef.re_trace_sub_trace_le_relativeEntropy hP.posSemidef
  rw [hQ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
    rw [LinearMap.ker_eq_bot.2 hP.mulVec_injective]; exact bot_le), EReal.coe_le_coe_iff,
    trace_seg, trace_seg, sub_self, map_zero] at h
  have e : seg ρ τ q = seg ρ τ p + (q - p) • (ρ.1 - τ.1) := by rw [← seg_sub_seg]; abel
  have e' : RCLike.re (seg ρ τ q * cfc Real.log (seg ρ τ p)).trace =
      -(seg ρ τ p).vonNeumannEntropy - (q - p) * grad ρ τ p := by
    rw [hP.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, e, add_mul, trace_add, smul_mul_assoc,
      trace_smul, map_add, RCLike.smul_re, grad]
    ring
  linarith

private lemma hasDerivAt_entropy_seg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p ↦ (seg ρ τ p).vonNeumannEntropy) (grad ρ τ p) p :=
  hasDerivAt_of_supergradient isOpen_Ioo (fun _ hp _ hq ↦ entropy_seg_le hρ hτ
    (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq)) hp
    ((continuousOn_grad hρ hτ).continuousAt (Icc_mem_nhds hp.1 hp.2))

/-! #### The upper bound -/

/-- The supergradient decreases at most as fast as that of `D(ρ, τ) I(p)`: on the positive and the
negative part of `ρ - τ` the logarithm is monotone, and `ρ_q ≤ (q / p) ρ_p`,
`ρ_p ≤ ((1 - p) / (1 - q)) ρ_q` for `p ≤ q`. -/
private lemma grad_sub_grad_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    grad ρ τ p - grad ρ τ q ≤
      traceDist ρ τ * ((log q - log p) + (log (1 - p) - log (1 - q))) := by
  have hq₀ : 0 < q := hp.trans_le hpq
  have hp₁ : 0 < 1 - p := by linarith
  have hq₁ : 0 < 1 - q := by linarith
  have hP := posDef_seg hρ hτ (p := p) ⟨hp.le, by linarith⟩
  have hQ := posDef_seg hρ hτ (p := q) ⟨hq₀.le, hq.le⟩
  have hA := isHermitian_sub ρ τ
  set U := cfc (fun x : ℝ ↦ x⁺) (ρ.1 - τ.1)
  set V := cfc (fun x : ℝ ↦ x⁻) (ρ.1 - τ.1)
  have hUV : ρ.1 - τ.1 = U - V := hA.cfc_posPart_sub_cfc_negPart.symm
  have hU : RCLike.re U.trace = traceDist ρ τ := by
    rw [hA.trace_cfc, traceDist_eq_sum_posPart, map_sum]
    simp only [RCLike.ofReal_re]
  have hV : RCLike.re V.trace = traceDist ρ τ := by
    rw [hA.trace_cfc, traceDist_eq_sum_negPart, map_sum]
    simp only [RCLike.ofReal_re]
  have h₁ := hP.re_trace_mul_cfc_log_le_add hQ (c := q / p) (by positivity) (by
    have : (q / p) • seg ρ τ p - seg ρ τ q = ((q - p) / p) • τ.1 := by
      unfold seg
      match_scalars <;> field_simp <;> ring
    rw [this]
    exact τ.posSemidef.smul (div_nonneg (by linarith) hp.le))
    (posSemidef_cfc (ρ.1 - τ.1) (f := fun x : ℝ ↦ x⁺) posPart_nonneg)
  have h₂ := hQ.re_trace_mul_cfc_log_le_add hP (c := (1 - p) / (1 - q)) (by positivity) (by
    have : ((1 - p) / (1 - q)) • seg ρ τ q - seg ρ τ p = ((q - p) / (1 - q)) • ρ.1 := by
      unfold seg
      match_scalars <;> field_simp <;> ring
    rw [this]
    exact ρ.posSemidef.smul (div_nonneg (by linarith) hq₁.le))
    (posSemidef_cfc (ρ.1 - τ.1) (f := fun x : ℝ ↦ x⁻) negPart_nonneg)
  rw [log_div hq₀.ne' hp.ne', hU] at h₁
  rw [log_div hp₁.ne' hq₁.ne', hV] at h₂
  simp only [grad, hUV, sub_mul, trace_sub, map_sub]
  linarith

/-- `S(p ρ + (1 - p) τ) - D(ρ, τ) I(p)` is convex in `p`. -/
private lemma convexOn_entropy_seg :
    ConvexOn ℝ (Icc 0 1) fun p ↦
      (seg ρ τ p).vonNeumannEntropy - traceDist ρ τ * binEntropy p := by
  have hd {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :=
    (hasDerivAt_entropy_seg hρ hτ hp).sub
      ((hasDerivAt_binEntropy hp.1.ne' hp.2.ne).const_mul (traceDist ρ τ))
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    ((continuousOn_entropy_seg hρ hτ).sub (by fun_prop)) ?_ ?_ <;> rw [interior_Icc]
  · exact fun p hp ↦ (hd hp).differentiableAt.differentiableWithinAt
  · intro p hp q hq hpq
    have h₁ := (hd hp).deriv
    have h₂ := (hd hq).deriv
    have := grad_sub_grad_le hρ hτ hp.1 hpq hq.2
    simp only [Pi.sub_def] at h₁ h₂
    rw [h₁, h₂]
    linarith

private lemma entropy_mix_le_of_posDef (p : I) :
    vonNeumann (mix p ρ τ) ≤
      p * vonNeumann ρ + σ p * vonNeumann τ + traceDist ρ τ * binEntropy p := by
  have h := (convexOn_entropy_seg hρ hτ).2 (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) p.2.1 (σ p).2.1 (coe_add_coe_symm p)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, binEntropy_one, binEntropy_zero, sub_zero,
    seg_eq_mix] at h
  rw [show seg ρ τ 1 = ρ.1 by simp [seg], show seg ρ τ 0 = τ.1 by simp [seg]] at h
  unfold vonNeumann
  linarith

/-! #### The lower bound -/

variable {E : Matrix n n 𝕜} (hE : E.PosSemidef) (hE₁ : (1 - E).PosSemidef)
include hE hE₁

/-- For the mean `x` of the probabilities of "yes" at `p` and `q`,
`(q - p) (Tr (E (ρ - τ)))² ≤ x (1 - x) (G(p) - G(q))`, with the supergradient `G` of the entropy. -/
private lemma sq_le_grad_sub_grad {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p < q) {x : ℝ}
    (hx : x = (RCLike.re (E * seg ρ τ p).trace + RCLike.re (E * seg ρ τ q).trace) / 2)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    (q - p) * (yesProb E ρ - yesProb E τ) ^ 2 / (x * (1 - x)) ≤ grad ρ τ p - grad ρ τ q := by
  have hP := posDef_seg hρ hτ hp
  have hQ := posDef_seg hρ hτ hq
  have hN : 0 < x * (1 - x) := mul_pos hx₀ (sub_pos.2 hx₁)
  have ht : 0 < q - p := sub_pos.2 hpq
  set δ := yesProb E ρ - yesProb E τ with hδ
  set y := (q - p) * δ / (x * (1 - x)) with hy
  have hH : (y • (E - x • (1 : Matrix n n 𝕜))).IsHermitian :=
    (hE.1.sub (isHermitian_one.smul (IsSelfAdjoint.all x))).smul (IsSelfAdjoint.all y)
  have key := hQ.two_mul_re_trace_mul_sub_le hP hH
  -- the left-hand side
  have e₁ : RCLike.re (y • (E - x • (1 : Matrix n n 𝕜)) * (seg ρ τ q - seg ρ τ p)).trace =
      y * ((q - p) * δ) := by
    rw [seg_sub_seg, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, sub_mul, smul_mul_assoc,
      one_mul, trace_sub, trace_smul, trace_sub ρ.1, ρ.trace_eq_one, τ.trace_eq_one, sub_self,
      smul_zero, sub_zero, RCLike.smul_re, RCLike.smul_re, mul_sub, trace_sub, map_sub]
    rfl
  -- the symmetric relative entropy
  have e₂ : RCLike.re ((seg ρ τ q - seg ρ τ p) *
      (cfc Real.log (seg ρ τ q) - cfc Real.log (seg ρ τ p))).trace =
      (q - p) * (grad ρ τ p - grad ρ τ q) := by
    rw [seg_sub_seg, smul_mul_assoc, trace_smul, RCLike.smul_re, mul_sub, trace_sub, map_sub, grad,
      grad]
    ring
  -- the second moment
  have e₃ : RCLike.re (y • (E - x • (1 : Matrix n n 𝕜)) * y • (E - x • (1 : Matrix n n 𝕜)) *
      (seg ρ τ q + seg ρ τ p)).trace / 2 ≤ y ^ 2 * (x * (1 - x)) := by
    have hEE : (E - E * E).PosSemidef := by
      have : E - E * E = Eᴴ * (1 - E) * E + (1 - E)ᴴ * E * (1 - E) := by
        rw [hE.1.eq, hE₁.1.eq]
        noncomm_ring
      rw [this]
      exact (hE₁.conjTranspose_mul_mul_same E).add (hE.conjTranspose_mul_mul_same (1 - E))
    have h := hEE.re_trace_mul_nonneg (hQ.posSemidef.add hP.posSemidef)
    have hM : RCLike.re (E * (seg ρ τ q + seg ρ τ p)).trace = 2 * x := by
      rw [mul_add, trace_add, map_add, hx]
      ring
    have hM₁ : RCLike.re (seg ρ τ q + seg ρ τ p).trace = 2 := by
      rw [trace_add, trace_seg, trace_seg, map_add, RCLike.one_re]
      norm_num
    rw [sub_mul, trace_sub, map_sub, hM] at h
    have e : y • (E - x • (1 : Matrix n n 𝕜)) * y • (E - x • (1 : Matrix n n 𝕜)) *
        (seg ρ τ q + seg ρ τ p) = (y ^ 2) • (E * E * (seg ρ τ q + seg ρ τ p)) -
          (y ^ 2 * (2 * x)) • (E * (seg ρ τ q + seg ρ τ p)) +
          (y ^ 2 * x ^ 2) • (seg ρ τ q + seg ρ τ p) := by
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
      module
    rw [e, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, map_add, map_sub,
      RCLike.smul_re, RCLike.smul_re, RCLike.smul_re, hM, hM₁]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg y)]
  rw [e₁, e₂] at key
  have e₄ : 2 * (y * ((q - p) * δ)) - y ^ 2 * (x * (1 - x)) =
      (q - p) * ((q - p) * δ ^ 2 / (x * (1 - x))) := by
    rw [hy]
    field_simp
    ring
  exact le_of_mul_le_mul_left (by linarith) ht

omit [DecidableEq n] hρ hτ hE hE₁ in
private lemma re_trace_mul_seg (p : ℝ) : RCLike.re (E * seg ρ τ p).trace =
    yesProb E τ + p * (yesProb E ρ - yesProb E τ) := by
  simp only [seg, yesProb, mul_add, mul_smul_comm, trace_add, trace_smul, map_add, RCLike.smul_re]
  ring

/-- `S(p ρ + (1 - p) τ) - I(x_p)` is concave in `p`, where `x_p` is the probability of "yes". -/
private lemma concaveOn_entropy_seg (hne : yesProb E ρ ≠ yesProb E τ) :
    ConcaveOn ℝ (Icc 0 1) fun p ↦ (seg ρ τ p).vonNeumannEntropy -
      binEntropy (yesProb E τ + p * (yesProb E ρ - yesProb E τ)) := by
  set a := yesProb E ρ
  set b := yesProb E τ
  set x : ℝ → ℝ := fun p ↦ b + p * (a - b) with hx
  have ha₀ : 0 ≤ a := yesProb_nonneg hE ρ
  have hb₀ : 0 ≤ b := yesProb_nonneg hE τ
  have ha₁ : a ≤ 1 := yesProb_le_one hE₁ ρ
  have hb₁ : b ≤ 1 := yesProb_le_one hE₁ τ
  have hx₀ {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < x p := by
    change 0 < b + p * (a - b)
    rcases ha₀.eq_or_lt with h | h
    · have := mul_pos (sub_pos.2 hp.2) (hb₀.lt_of_ne (h ▸ hne))
      rw [← h]
      linarith
    · nlinarith [mul_pos hp.1 h, mul_nonneg (sub_pos.2 hp.2).le hb₀]
  have hx₁ {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : x p < 1 := by
    change b + p * (a - b) < 1
    rcases ha₁.eq_or_lt with h | h
    · have := mul_pos (sub_pos.2 hp.2) (sub_pos.2 (hb₁.lt_of_ne (h ▸ hne.symm)))
      rw [h]
      linarith
    · nlinarith [mul_pos hp.1 (sub_pos.2 h), mul_nonneg (sub_pos.2 hp.2).le (sub_nonneg.2 hb₁)]
  have hdx (p : ℝ) : HasDerivAt x (a - b) p := by
    simpa only [one_mul] using ((hasDerivAt_id' p).mul_const (a - b)).const_add b
  set L : ℝ → ℝ := fun p ↦ (a - b) * (log (x p) - log (1 - x p)) with hL
  have hdL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt L ((a - b) ^ 2 / (x p * (1 - x p))) p := by
    have h₀ := (hx₀ hp).ne'
    have h₁ := (sub_pos.2 (hx₁ hp)).ne'
    refine ((((hdx p).log h₀).sub (((hdx p).const_sub 1).log h₁)).const_mul (a - b)).congr_deriv ?_
    field_simp
    ring
  have hd {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun p ↦ (seg ρ τ p).vonNeumannEntropy - binEntropy (x p))
        (grad ρ τ p + L p) p := by
    refine ((hasDerivAt_entropy_seg hρ hτ hp).sub
      ((hasDerivAt_binEntropy (hx₀ hp).ne' (hx₁ hp).ne).comp p (hdx p))).congr_deriv ?_
    simp only [hL]
    ring
  have hcont : Continuous x := by fun_prop
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
    ((continuousOn_entropy_seg hρ hτ).sub (binEntropy_continuous.comp hcont).continuousOn) ?_ ?_ <;>
    rw [interior_Icc]
  · exact fun p hp ↦ (hd hp).differentiableAt.differentiableWithinAt
  refine AntitoneOn.congr (f₁ := fun p ↦ grad ρ τ p + L p) ?_ fun p hp ↦ (hd hp).deriv.symm
  refine antitoneOn_of_slope ordConnected_Ioo (((continuousOn_grad hρ hτ).mono
    Ioo_subset_Icc_self).add fun p hp ↦ (hdL hp).continuousAt.continuousWithinAt)
    fun p hp r hr ↦ ?_
  -- the slope of `L` tends to its derivative, which is also the limit of the bound on `G`
  have hlim : Tendsto (fun z ↦ slope L p z -
      (a - b) ^ 2 / ((x p + x z) / 2 * (1 - (x p + x z) / 2))) (𝓝[>] p) (𝓝 0) := by
    have h₁ := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
      (hdL hp).hasDerivWithinAt
    have h₂ : ContinuousAt
        (fun z ↦ (a - b) ^ 2 / ((x p + x z) / 2 * (1 - (x p + x z) / 2))) p := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [add_self_div_two]
      exact (mul_pos (hx₀ hp) (sub_pos.2 (hx₁ hp))).ne'
    have h₃ := h₁.sub (h₂.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [add_self_div_two, sub_self] at h₃
  filter_upwards [hlim.eventually (gt_mem_nhds hr), Ioo_mem_nhdsGT hp.2] with z hz hpz
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hpz.1, hpz.2⟩
  have key := sq_le_grad_sub_grad hρ hτ hE hE₁ (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hz')
    hpz.1 (x := (x p + x z) / 2) (by simp only [re_trace_mul_seg, hx, a, b])
    (by linarith [hx₀ hp, hx₀ hz']) (by linarith [hx₁ hp, hx₁ hz'])
  have ht : 0 < z - p := sub_pos.2 hpz.1
  refine lt_of_le_of_lt ?_ hz
  rw [slope_def_field, slope_def_field, add_sub_add_comm, add_div, add_comm, sub_eq_add_neg]
  refine add_le_add_right ?_ _
  rw [div_le_iff₀ ht]
  rw [mul_div_assoc] at key
  linarith

private lemma binEntropy_sub_le_of_posDef (p : I) :
    binEntropy (p * yesProb E ρ + σ p * yesProb E τ) -
        p * binEntropy (yesProb E ρ) - σ p * binEntropy (yesProb E τ) ≤
      vonNeumann (mix p ρ τ) - p * vonNeumann ρ - σ p * vonNeumann τ := by
  have hp := coe_add_coe_symm p
  rcases eq_or_ne (yesProb E ρ) (yesProb E τ) with h | h
  · rw [h, ← add_mul, hp, one_mul, sub_sub, ← add_mul, hp, one_mul, sub_self]
    linarith [vonNeumann_mix_ge p ρ τ]
  have h := (concaveOn_entropy_seg hρ hτ hE hE₁ h).2 (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) p.2.1 (σ p).2.1 hp
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_mul, one_mul, add_sub_cancel,
    seg_eq_mix] at h
  rw [show seg ρ τ 1 = ρ.1 by simp [seg], show seg ρ τ 0 = τ.1 by simp [seg],
    show yesProb E τ + p * (yesProb E ρ - yesProb E τ) =
      p * yesProb E ρ + σ p * yesProb E τ by rw [coe_symm_eq]; ring] at h
  unfold vonNeumann
  linarith

end Segment

/-! ### Density of the positive definite density matrices -/

variable [Nonempty n]

variable (n 𝕜) in
/-- The positive definite density matrices are dense. -/
lemma dense_posDef : Dense {ρ : DensityMatrix n 𝕜 | ρ.1.PosDef} := by
  intro ρ
  let t (k : ℕ) : I := ⟨1 / (k + 1 : ℝ), by positivity, by
    rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  have ht : Tendsto t atTop (𝓝 0) := tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_closure_of_tendsto (tendsto_mix_zero ht maximallyMixed ρ) (.of_forall fun k ↦ ?_)
  have h₀ : 0 < (t k : ℝ) := by positivity
  have hm : (maximallyMixed : DensityMatrix n 𝕜).1.PosDef := PosDef.one.smul (by positivity)
  change (mix (t k) maximallyMixed ρ).1.PosDef
  rw [val_mix]
  exact (hm.smul h₀).add_posSemidef (ρ.posSemidef.smul (σ (t k)).2.1)

/-- A closed property of two density matrices holds if it holds for positive definite ones. -/
private lemma forall_of_posDef {P : DensityMatrix n 𝕜 → DensityMatrix n 𝕜 → Prop}
    (hP : IsClosed {q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 | P q.1 q.2})
    (h : ∀ ρ τ : DensityMatrix n 𝕜, ρ.1.PosDef → τ.1.PosDef → P ρ τ) (ρ τ : DensityMatrix n 𝕜) :
    P ρ τ :=
  isClosed_property2 (dense_posDef n 𝕜).denseRange_subtypeVal hP (fun ρ τ ↦ h ρ τ ρ.2 τ.2) ρ τ

private lemma continuous_vonNeumann_mix (p : I) :
    Continuous fun q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ vonNeumann (mix p q.1 q.2) :=
  continuous_vonNeumann.comp (continuous_mix_left p)

/-! ### The bounds -/

/-- The upper variability bound, sharpened by the mixing distance:
`S(p ρ + p̄ τ) ≤ p S(ρ) + p̄ S(τ) + D(ρ, τ) I(p)`. -/
theorem vonNeumann_mix_le_mixingDistance (p : I) (ρ τ : DensityMatrix n 𝕜) :
    vonNeumann (mix p ρ τ) ≤
      p * vonNeumann ρ + σ p * vonNeumann τ + mixingDistance ρ τ * binEntropy p := by
  refine forall_of_posDef (P := fun ρ τ ↦ vonNeumann (mix p ρ τ) ≤
    p * vonNeumann ρ + σ p * vonNeumann τ + mixingDistance ρ τ * binEntropy p) ?_
    (fun ρ τ hρ hτ ↦ ?_) ρ τ
  · exact isClosed_le (continuous_vonNeumann_mix p)
      (((continuous_const.mul (continuous_vonNeumann.comp continuous_fst)).add
        (continuous_const.mul (continuous_vonNeumann.comp continuous_snd))).add
        (continuous_mixingDistance.mul continuous_const))
  · rw [mixingDistance_eq_traceDist]
    exact entropy_mix_le_of_posDef hρ hτ p

/-- A yes/no test does not increase the gap in the concavity of the entropy. For the effect `E` with
the probabilities `x` and `y` of "yes" in `ρ` and `τ`,
`I(p x + p̄ y) - p I(x) - p̄ I(y) ≤ S(p ρ + p̄ τ) - p S(ρ) - p̄ S(τ)`. -/
theorem binEntropy_sub_le {E : Matrix n n 𝕜} (hE : E.PosSemidef) (hE₁ : (1 - E).PosSemidef) (p : I)
    (ρ τ : DensityMatrix n 𝕜) :
    binEntropy (p * yesProb E ρ + σ p * yesProb E τ) -
        p * binEntropy (yesProb E ρ) - σ p * binEntropy (yesProb E τ) ≤
      vonNeumann (mix p ρ τ) - p * vonNeumann ρ - σ p * vonNeumann τ := by
  refine forall_of_posDef (P := fun ρ τ ↦ binEntropy (p * yesProb E ρ + σ p * yesProb E τ) -
        p * binEntropy (yesProb E ρ) - σ p * binEntropy (yesProb E τ) ≤
      vonNeumann (mix p ρ τ) - p * vonNeumann ρ - σ p * vonNeumann τ) ?_
    (fun ρ τ hρ hτ ↦ binEntropy_sub_le_of_posDef hρ hτ hE hE₁ p) ρ τ
  have h := continuous_yesProb E
  have h₁ : Continuous fun q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ yesProb E q.1 :=
    h.comp continuous_fst
  have h₂ : Continuous fun q : DensityMatrix n 𝕜 × DensityMatrix n 𝕜 ↦ yesProb E q.2 :=
    h.comp continuous_snd
  exact isClosed_le (by fun_prop)
    (((continuous_vonNeumann_mix p).sub
      (continuous_const.mul (continuous_vonNeumann.comp continuous_fst))).sub
      (continuous_const.mul (continuous_vonNeumann.comp continuous_snd)))

/-- **Proposition 17**, upper bound, quantum case in finite dimension: `MS ≤ D log 2`. -/
theorem mixingEntropy_le (ρ τ : DensityMatrix n 𝕜) :
    mixingEntropy ρ τ ≤ mixingDistance ρ τ * log 2 := by
  have := vonNeumann_mix_le_mixingDistance half ρ τ
  rw [coe_half, coe_symm_half, binEntropy_two_inv] at this
  rw [mixingEntropy, entropy_eq_vonNeumann, entropy_eq_vonNeumann, entropy_eq_vonNeumann]
  linarith

/-- A yes/no test does not increase the mixing entropy. -/
theorem negMulLogGap_add_le_mixingEntropy {E : Matrix n n 𝕜} (hE : E.PosSemidef)
    (hE₁ : (1 - E).PosSemidef) (ρ τ : DensityMatrix n 𝕜) :
    negMulLogGap (yesProb E ρ) (yesProb E τ) +
      negMulLogGap (1 - yesProb E ρ) (1 - yesProb E τ) ≤ mixingEntropy ρ τ := by
  have := binEntropy_sub_le hE hE₁ half ρ τ
  simp only [coe_half, coe_symm_half, binEntropy_eq_negMulLog_add_negMulLog_one_sub] at this
  rw [mixingEntropy, entropy_eq_vonNeumann, entropy_eq_vonNeumann, entropy_eq_vonNeumann,
    negMulLogGap, negMulLogGap,
    show (yesProb E ρ + yesProb E τ) / 2 = 2⁻¹ * yesProb E ρ + 2⁻¹ * yesProb E τ by ring,
    show (1 - yesProb E ρ + (1 - yesProb E τ)) / 2 =
      1 - (2⁻¹ * yesProb E ρ + 2⁻¹ * yesProb E τ) by ring]
  linarith

/-- **Proposition 17** (Briët–Harremoës), lower bound, quantum case in finite dimension:
`log 2 - I((1 + D) / 2) ≤ MS`. -/
theorem le_mixingEntropy (ρ τ : DensityMatrix n 𝕜) :
    log 2 - binEntropy ((1 + mixingDistance ρ τ) / 2) ≤ mixingEntropy ρ τ := by
  set E := cfc ((Ioi 0).indicator (1 : ℝ → ℝ)) (ρ.1 - τ.1)
  have hP : IsStarProjection E := isStarProjection_cfc_indicator_Ioi _
  have hE := posSemidef_of_isStarProjection hP
  have hE₁ := posSemidef_of_isStarProjection hP.one_sub
  have hD : yesProb E ρ - yesProb E τ = mixingDistance ρ τ := re_trace_cfc_indicator_mul_sub ρ τ
  have key (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      log 2 - binEntropy ((1 + |a - b|) / 2) ≤
        negMulLogGap a b + negMulLogGap (1 - a) (1 - b) := by
    have h (c : ℝ) : HasSum (fun i : Bool ↦ if i then c else 1 - c) 1 := by
      simpa using hasSum_fintype fun i : Bool ↦ if i then c else 1 - c
    have := le_tsum_negMulLogGap (h a) (h b)
      (by rintro (_ | _) <;> simp [ha.1, ha.2]) (by rintro (_ | _) <;> simp [hb.1, hb.2])
    simpa [tsum_fintype, abs_sub_comm b a] using this
  have := (key _ _ ⟨yesProb_nonneg hE ρ, yesProb_le_one hE₁ ρ⟩
    ⟨yesProb_nonneg hE τ, yesProb_le_one hE₁ τ⟩).trans
    (negMulLogGap_add_le_mixingEntropy hE hE₁ ρ τ)
  rwa [hD, abs_of_nonneg (mixingDistance_nonneg ρ τ)] at this

/-- **Proposition 17**, the quadratic lower bound: `D² / 2 ≤ MS`. -/
theorem sq_div_two_le_mixingEntropy (ρ τ : DensityMatrix n 𝕜) :
    mixingDistance ρ τ ^ 2 / 2 ≤ mixingEntropy ρ τ :=
  (sq_div_two_le_log_two_sub_binEntropy
    ⟨by linarith [mixingDistance_nonneg ρ τ], mixingDistance_le_one ρ τ⟩).trans
    (le_mixingEntropy ρ τ)

/-- `MS → 0` if and only if `D → 0`, for any two families of density matrices. So `MS` and `D` have
the same limits and the same Cauchy sequences. -/
theorem tendsto_mixingEntropy_iff {ι : Type*} {l : Filter ι} {u v : ι → DensityMatrix n 𝕜} :
    Tendsto (fun k ↦ mixingEntropy (u k) (v k)) l (𝓝 0) ↔
      Tendsto (fun k ↦ mixingDistance (u k) (v k)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _) (fun k ↦ le_sqrt_of_sq_le ?_)
      (show Tendsto (fun k ↦ √(2 * mixingEntropy (u k) (v k))) l (𝓝 0) by
        simpa using (h.const_mul 2).sqrt)
    linarith [sq_div_two_le_mixingEntropy (u k) (v k)]
  · exact squeeze_zero (fun _ ↦ mixingEntropy_nonneg _ _) (fun _ ↦ mixingEntropy_le _ _)
      (by simpa using h.mul_const (log 2))

end EnsembleSpace.FiniteQuantum
