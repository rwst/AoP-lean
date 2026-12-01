/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Complex.WehrlInequality
public import ForMathlib.Analysis.Fourier.ShortTimeFourier.Moyal

/-!
# Lieb's inequality for the short-time Fourier transform

For `ψ ∈ L²(ℝ)` with `‖ψ‖₂ = 1`, the spectrogram `|V ψ|²` with the Gaussian window has Wehrl
entropy at least `1`:
`-∫∫ |V ψ (x, ω)|² log |V ψ (x, ω)|² dx dω ≥ 1`.
This is Lieb's solution of Wehrl's conjecture. The Fock density `u = |B ψ|² e^{-π|z|²}` of the
Bargmann transform is entire times Gaussian, bounded by `1`, tends to zero at infinity and has
total mass `1` by Moyal's identity, so `Complex.one_le_lintegral_negMulLog_fockDensity` applies.
The map `z ↦ (Re z, -Im z)` is measure preserving and carries `u` to `|V ψ|²`.

## Main results

* `Real.lintegral_comp_fockDensity`: the change of variables between `ℂ` and `ℝ × ℝ`;
* `Real.one_le_lintegral_negMulLog_fockDensity_bargmann`: Lieb's inequality for `B ψ`;
* `Real.one_le_lintegral_negMulLog_norm_stft_sq`: Lieb's inequality for `V ψ`.

## References

* E. H. Lieb, *Proof of an entropy conjecture of Wehrl*, Comm. Math. Phys. 62 (1978).
* F. Nicola, P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  arXiv:2106.03423, Section 2.
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal

@[expose] public section

namespace Real

/-- The measurable equivalence `z ↦ (Re z, -Im z)` from `ℂ` to the time-frequency plane. -/
noncomputable def complexEquivTimeFreq : ℂ ≃ᵐ ℝ × ℝ :=
  Complex.measurableEquivRealProd.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ))

/-- `complexEquivTimeFreq z = (Re z, -Im z)`. -/
theorem complexEquivTimeFreq_apply (z : ℂ) : complexEquivTimeFreq z = (z.re, -z.im) := rfl

/-- The map `z ↦ (Re z, -Im z)` preserves Lebesgue measure. -/
theorem measurePreserving_complexEquivTimeFreq :
    MeasurePreserving complexEquivTimeFreq := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).comp
    Complex.volume_preserving_equiv_real_prod
  rw [← Measure.volume_eq_prod] at h
  exact h

/-- Integrals of functions of the Fock density over `ℂ` are integrals of the same functions of
the spectrogram over the time-frequency plane. -/
theorem lintegral_comp_fockDensity (ψ : ℝ → ℂ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ z, G (‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2)) =
      ∫⁻ p : ℝ × ℝ, G (‖stft ψ p.1 p.2‖ ^ 2) := by
  rw [← measurePreserving_complexEquivTimeFreq.lintegral_comp_emb
    complexEquivTimeFreq.measurableEmbedding]
  simp_rw [complexEquivTimeFreq_apply, norm_bargmann_sq_mul_exp_eq]

/-- The Fock density of `ψ ∈ L²` has total mass `‖ψ‖₂²`, by Moyal's identity. -/
theorem lintegral_ofReal_fockDensity {ψ : ℝ → ℂ} (hψ : MemLp ψ 2) :
    ∫⁻ z, ENNReal.ofReal (‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2)) =
      ENNReal.ofReal (∫ y, ‖ψ y‖ ^ 2) := by
  rw [lintegral_comp_fockDensity ψ ENNReal.ofReal]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_eNorm_stft_sq_prod hψ, lintegral_eNorm_sq_eq hψ]

/-- **Lieb's inequality** for the Bargmann transform: for `‖ψ‖₂ = 1`, the Fock density
`u = |B ψ|² e^{-π|z|²}` satisfies `-∫ u log u ≥ 1`. -/
theorem one_le_lintegral_negMulLog_fockDensity_bargmann {ψ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (h1 : ∫ y, ‖ψ y‖ ^ 2 = 1) :
    1 ≤ ∫⁻ z, ENNReal.ofReal (negMulLog (‖bargmann ψ z‖ ^ 2 * rexp (-π * ‖z‖ ^ 2))) :=
  Complex.one_le_lintegral_negMulLog_fockDensity (differentiable_bargmann hψ)
    (by rw [lintegral_ofReal_fockDensity hψ, h1, ENNReal.ofReal_one])
    (fun z ↦ h1 ▸ norm_bargmann_sq_mul_exp_le hψ z) (tendsto_norm_bargmann_sq_mul_exp hψ)

/-- **Lieb's inequality** for the short-time Fourier transform with Gaussian window: for
`‖ψ‖₂ = 1`, the Wehrl entropy of the spectrogram is at least `1`. -/
theorem one_le_lintegral_negMulLog_norm_stft_sq {ψ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (h1 : ∫ y, ‖ψ y‖ ^ 2 = 1) :
    1 ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (negMulLog (‖stft ψ p.1 p.2‖ ^ 2)) := by
  rw [← lintegral_comp_fockDensity ψ (fun t ↦ ENNReal.ofReal (negMulLog t))]
  exact one_le_lintegral_negMulLog_fockDensity_bargmann hψ h1

end Real
