/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Fourier.ShortTimeFourier.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Bargmann transform

The Bargmann transform of `ψ : ℝ → ℂ` is
`B ψ (z) = 2^{1/4} ∫ ψ(y) e^{2π y z - π y² - (π/2) z²} dy`.
For `ψ ∈ L²(ℝ)` it is an entire function, and it is related to the short-time Fourier transform
with the Gaussian window by
`V ψ (x, -ω) = e^{-π x² + (π/2) z²} B ψ (z)` for `z = x + i ω`,
so that `|V ψ (x, -ω)| = |B ψ (z)| e^{-π |z|² / 2}`. The Fock density `|B ψ|² e^{-π|z|²}` is thus
the spectrogram `|V ψ|²`, which is bounded by `‖ψ‖₂²` and tends to zero at infinity. These are
the hypotheses of Lieb's inequality `Complex.one_le_lintegral_negMulLog_fockDensity`, apart from
the normalization `∫ |V ψ|² = ‖ψ‖₂²` (Moyal's identity).

Entireness is proved by differentiating under the integral, with the Gaussian majorant
`|ψ(y)| e^{-π y²} max(1, 2π|y|) e^{2π R |y|} ≤ C_R |ψ(y)| e^{-π y² / 2}` for `|z| ≤ R`, which is
integrable because both factors are in `L²`.

## Main definitions

* `Real.bargmann ψ`: the Bargmann transform.

## Main results

* `Real.stft_neg_eq`, `Real.norm_stft_neg_eq`: the relation to the STFT;
* `Real.differentiable_bargmann`: `B ψ` is entire for `ψ ∈ L²`;
* `Real.continuous_stft`: `V ψ` is jointly continuous;
* `Real.norm_bargmann_sq_mul_exp_eq`: `|B ψ (z)|² e^{-π|z|²} = |V ψ (Re z, -Im z)|²`;
* `Real.norm_bargmann_sq_mul_exp_le`, `Real.tendsto_norm_bargmann_sq_mul_exp`: the bound by
  `‖ψ‖₂²` and decay at infinity.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform*,
  Comm. Pure Appl. Math. 14 (1961).
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser (2001), Section 3.4.
* F. Nicola, P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  arXiv:2106.03423, Section 2.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal

@[expose] public section

namespace Real

/-- The Bargmann transform `B ψ (z) = 2^{1/4} ∫ ψ(y) e^{2π y z - π y² - (π/2) z²} dy`. -/
noncomputable def bargmann (ψ : ℝ → ℂ) (z : ℂ) : ℂ :=
  2 ^ (1 / 4 : ℂ) * ∫ y : ℝ, ψ y * cexp (2 * π * y * z - π * y ^ 2 - π / 2 * z ^ 2)

/-- The STFT in terms of the Bargmann transform: `V ψ (x, -ω) = e^{-π x² + (π/2) z²} B ψ (z)`
for `z = x + i ω`. -/
theorem stft_neg_eq (ψ : ℝ → ℂ) (x ω : ℝ) :
    stft ψ x (-ω) =
      cexp (-π * x ^ 2 + π / 2 * (x + ω * I) ^ 2) * bargmann ψ (x + ω * I) := by
  rw [stft, bargmann, ← mul_assoc, mul_comm _ (2 ^ (1 / 4 : ℂ)), mul_assoc, ← integral_const_mul]
  congr 1 with y
  simp only [gaussianWindow, ofReal_mul, ofReal_exp]
  rw [ofReal_cpow (by norm_num)]
  push_cast
  have e1 (a d b c : ℂ) : cexp a * b * (c * cexp d) = c * b * cexp (a + d) := by
    rw [Complex.exp_add]; ring
  have e2 (a d b c : ℂ) : c * cexp a * (b * cexp d) = c * b * cexp (a + d) := by
    rw [Complex.exp_add]; ring
  rw [e1, e2]
  congr 2
  ring

/-- `|V ψ (x, -ω)| = |B ψ (x + i ω)| e^{-π (x² + ω²) / 2}`. -/
theorem norm_stft_neg_eq (ψ : ℝ → ℂ) (x ω : ℝ) :
    ‖stft ψ x (-ω)‖ = ‖bargmann ψ (x + ω * I)‖ * rexp (-π / 2 * (x ^ 2 + ω ^ 2)) := by
  rw [stft_neg_eq, norm_mul, Complex.norm_exp, mul_comm]
  congr 2
  simp [sq, mul_re, mul_im]
  ring

/-! ### The Bargmann transform is entire -/

/-- The Gaussian majorant used to differentiate the Bargmann integral. -/
private theorem exp_le_majorant (R y : ℝ) :
    max 1 (2 * π * |y|) * rexp (2 * π * R * |y| - π * y ^ 2) ≤
      2 * π * rexp ((2 * π * R + 1) ^ 2 / (2 * π)) * rexp (-(π / 2) * y ^ 2) := by
  have hπ := Real.pi_pos
  have h1 : max 1 (2 * π * |y|) ≤ 2 * π * rexp |y| := by
    have := Real.add_one_le_exp |y|
    have h3 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    refine max_le ?_ ?_ <;> nlinarith [abs_nonneg y]
  have h2 : |y| + (2 * π * R * |y| - π * y ^ 2) ≤
      (2 * π * R + 1) ^ 2 / (2 * π) + -(π / 2) * y ^ 2 := by
    rw [← sq_abs y]
    have := sq_nonneg (π * |y| - (2 * π * R + 1))
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  calc max 1 (2 * π * |y|) * rexp (2 * π * R * |y| - π * y ^ 2)
      ≤ 2 * π * rexp |y| * rexp (2 * π * R * |y| - π * y ^ 2) := by gcongr
    _ = 2 * π * rexp (|y| + (2 * π * R * |y| - π * y ^ 2)) := by rw [Real.exp_add]; ring
    _ ≤ 2 * π * rexp ((2 * π * R + 1) ^ 2 / (2 * π) + -(π / 2) * y ^ 2) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

private theorem norm_cexp_two_pi_mul_le {y : ℝ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖cexp (2 * π * y * z)‖ ≤ rexp (2 * π * R * |y|) := by
  rw [Complex.norm_exp]
  gcongr
  have : (2 * π * y * z).re = 2 * π * (y * z.re) := by simp; ring
  have h : y * z.re ≤ R * |y| := calc
    y * z.re ≤ |y * z.re| := le_abs_self _
    _ = |y| * |z.re| := abs_mul _ _
    _ ≤ |y| * R := by gcongr; exact (Complex.abs_re_le_norm z).trans hz
    _ = R * |y| := mul_comm _ _
  rw [this]
  nlinarith [Real.pi_pos]

private theorem memLp_exp_neg_half_sq : MemLp (fun y : ℝ ↦ rexp (-(π / 2) * y ^ 2)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  have : (fun y : ℝ ↦ ‖rexp (-(π / 2) * y ^ 2)‖ ^ 2) = fun y ↦ rexp (-π * y ^ 2) := by
    funext y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    ring_nf
  rw [this]
  exact integrable_exp_neg_mul_sq Real.pi_pos

/-- The Bargmann transform of a square integrable function is entire. -/
theorem differentiable_bargmann {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) : Differentiable ℂ (bargmann ψ) := by
  set g : ℝ → ℂ := fun y ↦ ψ y * cexp (-π * y ^ 2)
  have hB : bargmann ψ = fun z ↦ 2 ^ (1 / 4 : ℂ) * cexp (-(π / 2) * z ^ 2) *
      ∫ y : ℝ, g y * cexp (2 * π * y * z) := by
    funext z
    rw [bargmann, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext y
    simp only [g]
    rw [show ∀ a b c d : ℂ, a * (b * c * d) = b * (a * c * d) by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [hB]
  refine (differentiable_const _).mul (by fun_prop) |>.mul fun z₀ ↦ ?_
  set R := ‖z₀‖ + 1
  set K := 2 * π * rexp ((2 * π * R + 1) ^ 2 / (2 * π))
  set bnd : ℝ → ℝ := fun y ↦ ‖ψ y‖ * (K * rexp (-(π / 2) * y ^ 2))
  have hbnd : Integrable bnd :=
    hψ.norm.integrable_mul (memLp_exp_neg_half_sq.const_mul K)
  have hg (y : ℝ) : ‖g y‖ = ‖ψ y‖ * rexp (-π * y ^ 2) := by
    simp only [g, norm_mul]
    congr 1
    rw [show (-π * y ^ 2 : ℂ) = ((-π * y ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  have hball {z : ℂ} (hz : z ∈ Metric.ball z₀ 1) : ‖z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' z z₀
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [R]; linarith [norm_sub_rev z z₀]
  have hmaj {z : ℂ} (hz : ‖z‖ ≤ R) (y : ℝ) (m : ℝ) (hm : m ≤ max 1 (2 * π * |y|)) (hm0 : 0 ≤ m) :
      ‖g y‖ * m * ‖cexp (2 * π * y * z)‖ ≤ bnd y := by
    rw [hg]
    calc ‖ψ y‖ * rexp (-π * y ^ 2) * m * ‖cexp (2 * π * y * z)‖
        ≤ ‖ψ y‖ * rexp (-π * y ^ 2) * max 1 (2 * π * |y|) * rexp (2 * π * R * |y|) := by
          gcongr
          exact norm_cexp_two_pi_mul_le hz
      _ = ‖ψ y‖ * (max 1 (2 * π * |y|) * rexp (2 * π * R * |y| - π * y ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ bnd y := mul_le_mul_of_nonneg_left (exp_le_majorant R y) (norm_nonneg _)
  have hmeas (z : ℂ) : AEStronglyMeasurable (fun y : ℝ ↦ g y * cexp (2 * π * y * z)) :=
    (hψ.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)
  have hint : Integrable (fun y : ℝ ↦ g y * cexp (2 * π * y * z₀)) := by
    refine hbnd.mono' (hmeas z₀) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul]
    simpa using hmaj (le_of_lt (by simp [R])) y 1 (le_max_left _ _) zero_le_one
  have hmeas' : AEStronglyMeasurable
      (fun y : ℝ ↦ g y * (2 * π * y) * cexp (2 * π * y * z₀)) :=
    ((hψ.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z y ↦ g y * cexp (2 * π * y * z))
    (F' := fun z y ↦ g y * (2 * π * y) * cexp (2 * π * y * z)) (x₀ := z₀) (bound := bnd)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas) hint
    hmeas'
    (ae_of_all _ fun y z hz ↦ ?_) hbnd (ae_of_all _ fun y z _ ↦ ?_)
  · exact h.2.differentiableAt
  · rw [norm_mul, norm_mul]
    refine hmaj (hball hz) y _ ?_ (norm_nonneg _)
    rw [show (2 * π * y : ℂ) = ((2 * π * y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact le_max_right _ _
  · have := ((hasDerivAt_id z).const_mul (2 * π * y : ℂ)).cexp.const_mul (g y)
    simp only [id, mul_one] at this
    convert this using 1
    ring

/-- The STFT of a square integrable function is jointly continuous, since it is the entire
function `B ψ` times a continuous factor. -/
theorem continuous_stft {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Continuous fun p : ℝ × ℝ ↦ stft ψ p.1 p.2 := by
  have h (p : ℝ × ℝ) : stft ψ p.1 p.2 = cexp (-π * p.1 ^ 2 + π / 2 * (p.1 + (-p.2 : ℝ) * I) ^ 2) *
      bargmann ψ (p.1 + (-p.2 : ℝ) * I) := by
    rw [← stft_neg_eq, neg_neg]
  simp_rw [h]
  have hB := (differentiable_bargmann hψ).continuous
  fun_prop

/-! ### The Fock density -/

/-- The Fock density `|B ψ (z)|² e^{-π|z|²}` is the spectrogram `|V ψ (Re z, -Im z)|²`. -/
theorem norm_bargmann_sq_mul_exp_eq (ψ : ℝ → ℂ) (z : ℂ) :
    ‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2) = ‖stft ψ z.re (-z.im)‖ ^ 2 := by
  rw [norm_stft_neg_eq, Complex.re_add_im, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

/-- The Fock density is bounded by `‖ψ‖₂²`. -/
theorem norm_bargmann_sq_mul_exp_le {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) (z : ℂ) :
    ‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2) ≤ ∫ y, ‖ψ y‖ ^ 2 := by
  rw [norm_bargmann_sq_mul_exp_eq]
  exact norm_stft_sq_le hψ _ _

/-- The Fock density tends to zero at infinity. -/
theorem tendsto_norm_bargmann_sq_mul_exp {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    Tendsto (fun z ↦ ‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))
  have h := ((tendsto_stft_cocompact hψ).comp e.isClosedEmbedding.tendsto_cocompact).norm.pow 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  convert h using 1
  funext z
  rw [norm_bargmann_sq_mul_exp_eq]
  rfl

end Real
