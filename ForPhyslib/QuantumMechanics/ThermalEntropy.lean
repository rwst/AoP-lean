/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.EntropyContinuity
public import ForPhyslib.QuantumMechanics.VonNeumannEntropyMixture

/-!
# The thermal state has the largest entropy

## i. Overview

Let `H = ∑ₖ ωₖ |bₖ⟩⟨bₖ| ≥ 0` be given by a Hilbert basis `bₖ` and eigenvalues `ωₖ ≥ 0`, and let
`β ≥ 0` with `Z = tr e^{-βH} < ∞`. Every density operator `ρ` satisfies the Gibbs variational
inequality

`S(ρ) ≤ β tr ρH + log Z`,

with equality for the thermal state `e^{-βH} / Z`. So among the states of a given energy the thermal
state has the largest entropy.

The proof is the scalar Klein inequality `-a log a ≤ -a log b + b - a` with `b = e^{-βωₖ} / Z`,
averaged over the weights `|⟨bₖ, eᵢ⟩|²` of an eigenbasis `eᵢ` of `ρ`. No operator logarithm is
needed.

`log Z` can be negative, and the energy and the entropy can be infinite. The general statement
therefore has the negative part of `log Z` on the left side: `S(ρ) + (log Z)⁻ ≤ β tr ρH + (log Z)⁺`
in `[0, ∞]`.

The energy of the thermal state is `-d/dβ log Z`. This follows from the variational inequality
without differentiating the series: `β' ↦ β' E + log Z(β')` is at least `S`, with equality at
`β' = β`, so its derivative vanishes there.

## ii. Key results

- `QuantumMechanics.vonNeumannEntropy_add_le`: the inequality in `[0, ∞]`, for every `ρ`.
- `QuantumMechanics.toReal_vonNeumannEntropy_le`: the inequality at finite energy.
- `QuantumMechanics.thermalState`: `e^{-βH} / Z`.
- `QuantumMechanics.vonNeumannEntropy_thermalState_add`: equality for the thermal state.
- `QuantumMechanics.vonNeumannEntropy_le_thermalState`: the thermal state has the largest entropy
  among the states of at most its energy.
- `QuantumMechanics.toReal_energy_thermalState`: its energy is `-d/dβ log Z`.

## iii. Table of contents

- A. The variational inequality
- B. The thermal state

## iv. References

- A. Wehrl, *General properties of entropy*, Rev. Mod. Phys. **50** (1978), 221–260, Sec. I.B.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology Real QuantumMechanics.Wigner

namespace QuantumMechanics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*} {b : HilbertBasis κ ℂ E} {ω : κ → ℝ} {β : ℝ}

/-! ## A. The variational inequality -/

omit [CompleteSpace E] in
lemma nonempty_of_hilbertBasis [Nontrivial E] (b : HilbertBasis κ ℂ E) : Nonempty κ := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 := tsum_ofReal_norm_inner_sq b x
  rw [tsum_empty] at h1
  have : 0 < ‖x‖ ^ 2 := by positivity
  exact (ENNReal.ofReal_pos.2 this).ne h1

lemma tsum_exp_pos [Nonempty κ] (hZ : Summable fun k => exp (-(β * ω k))) :
    0 < ∑' k, exp (-(β * ω k)) :=
  hZ.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary κ) (exp_pos _)

/-- The scalar Klein inequality with `b = e^{-u} / Z`, in `[0, ∞]`. -/
private lemma ofReal_negMulLog_add_le {a u Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u)
    (hZ : 0 < Z) :
    ENNReal.ofReal (negMulLog a) + ENNReal.ofReal a + ENNReal.ofReal a * ENNReal.ofReal (-log Z) ≤
      ENNReal.ofReal (u * a) + ENNReal.ofReal (exp (-u) / Z) +
        ENNReal.ofReal a * ENNReal.ofReal (log Z) := by
  have hb : 0 < exp (-u) / Z := by positivity
  have hk := kleinReal_nonneg ha hb
  rw [Real.log_div (exp_pos _).ne' hZ.ne', Real.log_exp] at hk
  have h1 : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have h2 : max (log Z) 0 - max (-log Z) 0 = log Z := by
    rcases le_total (log Z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h3 := negMulLog_nonneg ha ha1
  rw [h1 (-log Z), h1 (log Z), ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add h3 ha, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hb.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : a * max (log Z) 0 - a * max (-log Z) 0 = a * log Z := by rw [← mul_sub, h2]
  unfold negMulLog
  linarith

/-- **The Gibbs variational inequality** `S(ρ) ≤ β tr ρH + log Z` for every density operator `ρ`,
with `Z = tr e^{-βH}`. Here `log Z` is split into its positive and negative part, so that all terms
are in `[0, ∞]`; the energy and the entropy can be infinite. -/
theorem vonNeumannEntropy_add_le {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) (hω : ∀ k, 0 ≤ ω k)
    (hβ : 0 ≤ β) (hZ : Summable fun k => exp (-(β * ω k))) :
    vonNeumannEntropy ρ + ENNReal.ofReal (-log (∑' k, exp (-(β * ω k)))) ≤
      ENNReal.ofReal β * energy b ω ρ + ENNReal.ofReal (log (∑' k, exp (-(β * ω k)))) := by
  have := hρ.nontrivial
  have := nonempty_of_hilbertBasis b
  have hZ0 := tsum_exp_pos hZ
  set Z := ∑' k, exp (-(β * ω k))
  have he := hρ.isEigenbasis
  set ev := hρ.eigenvalue
  set e := hρ.eigenbasis
  have hev := fun i => he.eigenvalue_mem_Icc hρ i
  set c : hρ.eigenIndex → κ → ℝ≥0∞ := fun i k => ENNReal.ofReal (‖⟪b k, e i⟫_ℂ‖ ^ 2) with hc
  have hc1 : ∀ i, ∑' k, c i k = 1 := fun i => by
    rw [hc, tsum_ofReal_norm_inner_sq b, e.orthonormal.1 i]; simp
  have hc2 : ∀ k, ∑' i, c i k = 1 := fun k => by
    simp_rw [hc, norm_inner_symm (b k)]
    rw [tsum_ofReal_norm_inner_sq e, b.orthonormal.1 k]; simp
  have hE : ∀ k, ENNReal.ofReal (⟪b k, ρ (b k)⟫_ℂ).re = ∑' i, c i k * ENNReal.ofReal (ev i) := by
    intro k
    rw [he.ofReal_re_inner_apply hρ (b k)]
    refine tsum_congr fun i => ?_
    rw [hc, norm_inner_symm, mul_comm]
  have hq : ∑' k, ENNReal.ofReal (exp (-(β * ω k)) / Z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hZ.div_const Z), tsum_div_const,
      div_self hZ0.ne', ENNReal.ofReal_one]
  have hone := he.tsum_ofReal_eq_one hρ
  set p := ENNReal.ofReal (log Z)
  set m := ENNReal.ofReal (-log Z)
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
  calc vonNeumannEntropy ρ + m + 1
      = ∑' i, ∑' k, c i k * (ENNReal.ofReal (negMulLog (ev i)) + ENNReal.ofReal (ev i) +
          ENNReal.ofReal (ev i) * m) := by
        simp_rw [ENNReal.tsum_mul_right, hc1, one_mul, tsum_add, ENNReal.tsum_mul_right]
        rw [hone, ← he.vonNeumannEntropy_eq hρ, one_mul]
        ring
    _ ≤ ∑' i, ∑' k, c i k * (ENNReal.ofReal β * (ENNReal.ofReal (ω k) * ENNReal.ofReal (ev i)) +
          ENNReal.ofReal (exp (-(β * ω k)) / Z) + ENNReal.ofReal (ev i) * p) := by
        refine tsum_le_tsum fun i => tsum_le_tsum fun k => ?_
        refine mul_le_mul_right ?_ _
        refine (ofReal_negMulLog_add_le (hev i).1 (hev i).2 (mul_nonneg hβ (hω k)) hZ0).trans_eq ?_
        rw [mul_assoc, ENNReal.ofReal_mul hβ, ENNReal.ofReal_mul (hω k)]
    _ = ENNReal.ofReal β * ∑' k, ENNReal.ofReal (ω k) * ∑' i, c i k * ENNReal.ofReal (ev i) +
          ∑' k, ENNReal.ofReal (exp (-(β * ω k)) / Z) * ∑' i, c i k +
            ∑' i, (∑' k, c i k) * (ENNReal.ofReal (ev i) * p) := by
        simp_rw [mul_add, tsum_add]
        congr 1
        · congr 1
          · rw [tsum_comm, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun i => by ring
          · rw [tsum_comm]
            refine tsum_congr fun k => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun i => by ring
        · exact tsum_congr fun i => ENNReal.tsum_mul_right
    _ = ENNReal.ofReal β * energy b ω ρ + p + 1 := by
        simp_rw [hc1, hc2, mul_one, one_mul, ← hE, ENNReal.tsum_mul_right]
        rw [hq, hone, one_mul, energy]
        ring

/-- **The Gibbs variational inequality at finite energy**: `S(ρ) ≤ β tr ρH + log tr e^{-βH}`. -/
theorem toReal_vonNeumannEntropy_le {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ)
    (hω : ∀ k, 0 ≤ ω k) (hβ : 0 ≤ β) (hZ : Summable fun k => exp (-(β * ω k)))
    (hE : energy b ω ρ ≠ ⊤) :
    (vonNeumannEntropy ρ).toReal ≤
      β * (energy b ω ρ).toReal + log (∑' k, exp (-(β * ω k))) := by
  have h := vonNeumannEntropy_add_le (b := b) hρ hω hβ hZ
  have hS := vonNeumannEntropy_ne_top (b := b) hρ hω hβ hZ hE
  have hr := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := β)) hE,
    ENNReal.ofReal_ne_top (r := log (∑' k, exp (-(β * ω k))))⟩
  have h1 := ENNReal.toReal_mono hr h
  rw [ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hβ, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h1
  rcases le_total (log (∑' k, exp (-(β * ω k)))) 0 with h0 | h0
  · rw [max_eq_left (by linarith), max_eq_right h0] at h1
    linarith
  · rw [max_eq_right (by linarith), max_eq_left h0] at h1
    linarith

/-! ## B. The thermal state -/

variable (b ω β) in
/-- The thermal state `e^{-βH} / tr e^{-βH}` of `H = ∑ₖ ωₖ |bₖ⟩⟨bₖ|`. -/
def thermalState : E →L[ℂ] E :=
  ∑' k, ((exp (-(β * ω k)) / ∑' j, exp (-(β * ω j)) : ℝ) : ℂ) • proj (b k)

lemma hasSum_thermalWeight [Nonempty κ] (hZ : Summable fun k => exp (-(β * ω k))) :
    HasSum (fun k => exp (-(β * ω k)) / ∑' j, exp (-(β * ω j))) 1 := by
  rw [← div_self (tsum_exp_pos hZ).ne']
  exact hZ.hasSum.div_const _

lemma thermalWeight_nonneg (k : κ) : 0 ≤ exp (-(β * ω k)) / ∑' j, exp (-(β * ω j)) :=
  div_nonneg (exp_pos _).le (tsum_nonneg fun _ => (exp_pos _).le)

theorem isDensityOperator_thermalState [Nonempty κ] (hZ : Summable fun k => exp (-(β * ω k))) :
    IsDensityOperator (thermalState b ω β) :=
  isDensityOperator_tsum_smul_proj b.orthonormal thermalWeight_nonneg (hasSum_thermalWeight hZ)

/-- `e^{-βH} / Z` has the eigenvectors `bₖ`, with eigenvalues `e^{-βωₖ} / Z`. -/
lemma thermalState_apply [Nonempty κ] (hZ : Summable fun k => exp (-(β * ω k))) (k : κ) :
    thermalState b ω β (b k) =
      ((exp (-(β * ω k)) / ∑' j, exp (-(β * ω j)) : ℝ) : ℂ) • b k :=
  tsum_smul_proj_apply_self b.orthonormal (hasSum_thermalWeight hZ).summable k

/-- A moment `∑ₖ gₖ ⟨bₖ, σ bₖ⟩` of the thermal state `σ`. -/
lemma energy_thermalState [Nonempty κ] (hZ : Summable fun k => exp (-(β * ω k))) (g : κ → ℝ) :
    energy b g (thermalState b ω β) =
      ∑' k, ENNReal.ofReal (g k) * ENNReal.ofReal (exp (-(β * ω k)) / ∑' j, exp (-(β * ω j))) := by
  refine tsum_congr fun k => ?_
  rw [thermalState_apply hZ, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]

/-- **Equality in the Gibbs variational inequality** for the thermal state:
`S(σ) = β tr σH + log Z`. -/
theorem vonNeumannEntropy_thermalState_add [Nonempty κ] (hω : ∀ k, 0 ≤ ω k) (hβ : 0 ≤ β)
    (hZ : Summable fun k => exp (-(β * ω k))) :
    vonNeumannEntropy (thermalState b ω β) + ENNReal.ofReal (-log (∑' k, exp (-(β * ω k)))) =
      ENNReal.ofReal β * energy b ω (thermalState b ω β) +
        ENNReal.ofReal (log (∑' k, exp (-(β * ω k)))) := by
  have hZ0 := tsum_exp_pos hZ
  have hw := hasSum_thermalWeight hZ
  have hS := vonNeumannEntropy_tsum_smul_proj b.orthonormal thermalWeight_nonneg hw
  rw [energy_thermalState hZ]
  change vonNeumannEntropy (thermalState b ω β) = _ at hS
  rw [hS]
  have hw0 := fun k => thermalWeight_nonneg (β := β) (ω := ω) k
  have hw1 : ∀ k, exp (-(β * ω k)) / ∑' j, exp (-(β * ω j)) ≤ 1 := fun k =>
    le_hasSum hw k fun j _ => hw0 j
  have hone : ∑' k, ENNReal.ofReal (exp (-(β * ω k)) / ∑' j, exp (-(β * ω j))) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hw.summable, hw.tsum_eq, ENNReal.ofReal_one]
  set Z := ∑' k, exp (-(β * ω k))
  have h1 : ∀ x : ℝ, ENNReal.ofReal x =
      ∑' k, ENNReal.ofReal (exp (-(β * ω k)) / Z) * ENNReal.ofReal x := fun x => by
    rw [ENNReal.tsum_mul_right, hone, one_mul]
  rw [h1 (-log Z), h1 (log Z), ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_congr fun k => ?_
  set w := exp (-(β * ω k)) / Z with hwdef
  have hlog : log w = -(β * ω k) - log Z := by
    rw [hwdef, Real.log_div (exp_pos _).ne' hZ0.ne', Real.log_exp]
  have h2 : negMulLog w = β * (ω k * w) + w * log Z := by rw [negMulLog, hlog]; ring
  have h3 := negMulLog_nonneg (hw0 k) (hw1 k)
  have h4 : 0 ≤ β * (ω k * w) := mul_nonneg hβ (mul_nonneg (hω k) (hw0 k))
  rw [← ENNReal.ofReal_mul (hω k), ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul (hw0 k),
    ← ENNReal.ofReal_mul (hw0 k), mul_neg]
  rcases le_total (w * log Z) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, add_zero, ← ENNReal.ofReal_add h3 (by linarith), h2]
    congr 1
    ring
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, ← ENNReal.ofReal_add h4 h, h2]

/-- **The thermal state has the largest entropy** among the density operators whose energy is at
most its own. -/
theorem vonNeumannEntropy_le_thermalState [Nonempty κ] (hω : ∀ k, 0 ≤ ω k) (hβ : 0 ≤ β)
    (hZ : Summable fun k => exp (-(β * ω k))) {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ)
    (hE : energy b ω ρ ≤ energy b ω (thermalState b ω β)) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (thermalState b ω β) := by
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
    ((vonNeumannEntropy_add_le (b := b) hρ hω hβ hZ).trans ?_)
  rw [vonNeumannEntropy_thermalState_add hω hβ hZ]
  gcongr

/-- The entropy of a thermal state of finite energy: `S(σ) = β tr σH + log Z`. -/
theorem toReal_vonNeumannEntropy_thermalState [Nonempty κ] (hω : ∀ k, 0 ≤ ω k) (hβ : 0 ≤ β)
    (hZ : Summable fun k => exp (-(β * ω k))) (hE : energy b ω (thermalState b ω β) ≠ ⊤) :
    (vonNeumannEntropy (thermalState b ω β)).toReal =
      β * (energy b ω (thermalState b ω β)).toReal + log (∑' k, exp (-(β * ω k))) := by
  refine le_antisymm
    (toReal_vonNeumannEntropy_le (isDensityOperator_thermalState hZ) hω hβ hZ hE) ?_
  have hS := vonNeumannEntropy_ne_top (isDensityOperator_thermalState (b := b) hZ) hω hβ hZ hE
  have h := congrArg ENNReal.toReal (vonNeumannEntropy_thermalState_add (b := b) hω hβ hZ)
  rw [ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hβ, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h
  rcases le_total (log (∑' k, exp (-(β * ω k)))) 0 with h0 | h0
  · rw [max_eq_left (by linarith), max_eq_right h0] at h
    linarith
  · rw [max_eq_right (by linarith), max_eq_left h0] at h
    linarith

/-- **The energy of the thermal state is `-d/dβ log Z`.** -/
theorem toReal_energy_thermalState [Nonempty κ] (hω : ∀ k, 0 ≤ ω k) (hβ : 0 < β)
    (hZ : ∀ β' > 0, Summable fun k => exp (-(β' * ω k)))
    (hE : energy b ω (thermalState b ω β) ≠ ⊤) {L : ℝ}
    (hL : HasDerivAt (fun β' => log (∑' k, exp (-(β' * ω k)))) L β) :
    (energy b ω (thermalState b ω β)).toReal = -L := by
  set M := (energy b ω (thermalState b ω β)).toReal
  have hmin : IsLocalMin (fun β' => β' * M + log (∑' k, exp (-(β' * ω k)))) β := by
    filter_upwards [lt_mem_nhds hβ] with β' hβ'
    rw [← toReal_vonNeumannEntropy_thermalState hω hβ.le (hZ β hβ) hE]
    exact toReal_vonNeumannEntropy_le (isDensityOperator_thermalState (hZ β hβ)) hω hβ'.le
      (hZ β' hβ') hE
  have := hmin.hasDerivAt_eq_zero (((hasDerivAt_id β).mul_const M).add hL)
  linarith

end QuantumMechanics
