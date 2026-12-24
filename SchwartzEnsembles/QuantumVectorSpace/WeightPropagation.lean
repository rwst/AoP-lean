/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction

/-!
# How fast a system can grow in size

Proposition 3.12 of the document "The hydrogen atom as an ensemble space" (`QFT/hydrogen.tex`), in
an abstract form.

Let `U(t)` be a time evolution with the generator `A` (the Hamiltonian) on a space `V` of states.
Let `G₀, G₁, …` be bounded operators, and `S : V → H` with

`‖S v‖² = ⟨v, A v⟩ + e ‖v‖²` and `|d/dt ‖Gₙ v‖| ≤ c ‖S v‖`.

In the document `Gₙ` is multiplication with `r / √(1 + δ r²)` for some `δ > 0`, and these functions
increase to `r` for `δ → 0`. `e = E_h`, so that `‖S v‖²` is the mean of `H + E_h`, and
`c = 2 / √m`. The second assumption then follows from `|d/dt ‖Gₙ v‖| ≤ ‖P v‖ / m` and
`P² ≤ 4 m (H + E_h)`.

The result is that the size of the system grows at most linearly in time, with a speed that is given
by the mean energy. This holds for all density operators, where both sides can be infinite.

## Main definitions

* `weightMean G ρ`: the mean `supₙ tr (Gₙ ρ Gₙ†) ∈ [0, ∞]`. In the document it is `E[r²|ρ]`.

## Main results

* `norm_apply_le`: `‖G U(t) v‖ ≤ ‖G v‖ + c |t| ‖S v‖` for `v ∈ V`;
* `enorm_apply_le`: the same for all states with a finite mean energy;
* `meanSq_groupEquiv`: the mean of `H + e` is constant, in every density operator;
* `sqrt_weightMean_le`: **Proposition 3.12**,
  `E[G²|ρₜ]^(1/2) ≤ E[G²|ρ]^(1/2) + c |t| E[H + e|ρ]^(1/2)`.
-/

open Filter Topology QuantumMechanics Complex
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

/-! ### Two inequalities -/

/-- If `|φ'| ≤ 2 C √φ`, then `√φ` grows at most with the speed `C`. -/
lemma sqrt_le_add_of_abs_deriv_le {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : ∀ t, 0 ≤ φ t) {C : ℝ} (hC : ∀ t, |φ' t| ≤ 2 * C * √(φ t)) (hC0 : 0 ≤ C) (t : ℝ) :
    √(φ t) ≤ √(φ 0) + C * |t| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : ∀ s, 0 < φ s + ε ^ 2 := fun s => by have := h0 s; positivity
  have h1 : ∀ s, HasDerivAt (fun s => √(φ s + ε ^ 2)) (φ' s / (2 * √(φ s + ε ^ 2))) s := fun s =>
    ((hφ s).add_const _).sqrt (hpos s).ne'
  have h2 : ∀ s, ‖φ' s / (2 * √(φ s + ε ^ 2))‖ ≤ C := fun s => by
    have h3 : 0 < √(φ s + ε ^ 2) := Real.sqrt_pos.2 (hpos s)
    have h4 : √(φ s) ≤ √(φ s + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 2 * √(φ s + ε ^ 2) by positivity),
      div_le_iff₀ (by positivity)]
    refine (hC s).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h4 hC0]
  have h5 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := t)
    (fun s _ => (h1 s).hasDerivWithinAt) (fun s _ => h2 s) trivial trivial
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h5
  have h6 : √(φ t) ≤ √(φ t + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h7 : √(φ 0 + ε ^ 2) ≤ √(φ 0) + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (h0 0), Real.sqrt_nonneg (φ 0)]
  linarith [le_abs_self (√(φ t + ε ^ 2) - √(φ 0 + ε ^ 2))]

/-- Minkowski's inequality for a sum with weights. -/
lemma rpow_tsum_mul_add_sq_le {κ : Type*} (q f g : κ → ℝ≥0∞) :
    (∑' i, q i * (f i + g i) ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑' i, q i * f i ^ 2) ^ (1 / 2 : ℝ) + (∑' i, q i * g i ^ 2) ^ (1 / 2 : ℝ) := by
  let : MeasurableSpace κ := ⊤
  have h1 : ∀ f : κ → ℝ≥0∞, ∀ i, (q i ^ (1 / 2 : ℝ) * f i) ^ (2 : ℝ) = q i * f i ^ 2 := by
    intro f i
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have h2 := ENNReal.lintegral_Lp_add_le (μ := MeasureTheory.Measure.count) (p := 2)
    (f := fun i => q i ^ (1 / 2 : ℝ) * f i) (g := fun i => q i ^ (1 / 2 : ℝ) * g i)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable (by norm_num)
  rw [MeasureTheory.lintegral_count, MeasureTheory.lintegral_count,
    MeasureTheory.lintegral_count, tsum_congr (h1 f), tsum_congr (h1 g)] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  refine tsum_congr fun i => ?_
  rw [Pi.add_apply, ← mul_add]
  exact (h1 (fun i => f i + g i) i).symm

/-! ### Pure states -/

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {j : V →ₗ[ℂ] H} {A : Module.End ℂ V} {ħ : ℝ}
  {U : StronglyContinuousUnitaryGroup H} {S : V →ₗ[ℂ] H} {e c : ℝ}

/-- The mean of `H + e` does not change. -/
lemma norm_eq_of_eq_apply (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) {t : ℝ} {v w : V}
    (hw : j w = U t (j v)) : ‖S w‖ = ‖S v‖ := by
  have h1 : ‖S w‖ ^ 2 = ‖S v‖ ^ 2 := by
    rw [hS, hS, hU.apply_apply hħ hw, hw, ← groupEquiv_apply, ← groupEquiv_apply,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- `‖G U(t) v‖ ≤ ‖G v‖ + c |t| ‖S v‖` for `v ∈ V`. The assumption `hG` is a bound on
`d/dt ‖G v‖² / 2 = Re ⟨G v, G (iħ)⁻¹ H v⟩`. -/
theorem norm_apply_le (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (hc : 0 ≤ c) {G : H →L[ℂ] H}
    (hG : ∀ v, |(⟪G (j v), G ((I * ħ)⁻¹ • j (A v))⟫_ℂ).re| ≤ c * ‖G (j v)‖ * ‖S v‖) (t : ℝ)
    (v : V) : ‖G (U t (j v))‖ ≤ ‖G (j v)‖ + c * |t| * ‖S v‖ := by
  set x : ℝ → H := fun s => G (U s (j v))
  have h1 : ∀ s, HasDerivAt x (G ((I * ħ)⁻¹ • U s (j (A v)))) s := fun s =>
    (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hU.hasDerivAt s v)
  have h2 : ∀ s, HasDerivAt (fun s => ‖x s‖ ^ 2)
      (2 * (⟪x s, G ((I * ħ)⁻¹ • U s (j (A v)))⟫_ℂ).re) s := fun s => by
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((h1 s).inner ℂ (h1 s))
    have h4 : (fun s => ‖x s‖ ^ 2) = ⇑Complex.reCLM ∘ fun s => ⟪x s, x s⟫_ℂ := by
      ext s
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (x s)).symm
    rw [h4]
    convert h3 using 1
    rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (𝕜 := ℂ) (G _) (x s),
      Complex.conj_re, two_mul]
  have h5 := sqrt_le_add_of_abs_deriv_le h2 (fun s => sq_nonneg _) (C := c * ‖S v‖) (fun s => by
    obtain ⟨w, hw⟩ := hU.exists_eq s v
    have h6 := hG w
    rw [hU.apply_apply hħ hw, norm_eq_of_eq_apply hħ hU hS hw, hw] at h6
    rw [Real.sqrt_sq (norm_nonneg _), abs_mul, abs_two]
    linarith) (by positivity) t
  have h7 : x 0 = G (j v) := by
    simp only [x, U.map_zero, one_apply_eq_self]
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), h7] at h5
  linarith

section Closure

variable (hj : DenseRange j) (hSs : ∀ v w, ⟪S v, j w⟫_ℂ = ⟪j v, S w⟫_ℂ)
include hj hSs

/-- `‖G U(t) x‖ ≤ ‖G x‖ + c |t| ‖S̄ x‖` for all `x` in the domain of the closure of `S`: the states
with a finite mean of `H + e`. -/
theorem norm_apply_le_of_mem (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (hc : 0 ≤ c) {G : H →L[ℂ] H}
    (hG : ∀ v, |(⟪G (j v), G ((I * ħ)⁻¹ • j (A v))⟫_ℂ).re| ≤ c * ‖G (j v)‖ * ‖S v‖) (t : ℝ)
    {x : H} (hx : x ∈ (closureOp j S).domain) :
    ‖G (U t x)‖ ≤ ‖G x‖ + c * |t| * ‖closureOp j S ⟨x, hx⟩‖ := by
  obtain ⟨v, h1, h2⟩ := (closureOp_eq_iff hj hSs).1 ⟨hx, rfl⟩
  exact le_of_tendsto_of_tendsto' (((G.comp (U t)).continuous.tendsto x).comp h1).norm
    (((G.continuous.tendsto x).comp h1).norm.add (h2.norm.const_mul _))
    fun n => norm_apply_le hħ hU hS hc hG t (v n)

/-- The mean of `H + e` in `U(t) x` is at most that in `x`. -/
lemma enormSq_apply_le (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (t : ℝ) (x : H) :
    (closureOp j S).enormSq (U t x) ≤ (closureOp j S).enormSq x := by
  by_cases hx : x ∈ (closureOp j S).domain
  swap
  · rw [LinearPMap.enormSq.eq_def _ x, dite_eq_right hx]
    exact le_top
  obtain ⟨v, h1, h2⟩ := (closureOp_eq_iff hj hSs).1 ⟨hx, rfl⟩
  choose w hw using fun n => hU.exists_eq t (v n)
  have h3 : ∀ m n, ‖S (w m) - S (w n)‖ = ‖S (v m) - S (v n)‖ := fun m n => by
    rw [← map_sub, ← map_sub]
    exact norm_eq_of_eq_apply hħ hU hS (t := t) (by rw [map_sub, map_sub, map_sub, hw, hw])
  have h4 : CauchySeq fun n => S (w n) := by
    have := h2.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [dist_eq_norm, h3] using this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h4
  have h5 : Tendsto (fun n => j (w n)) atTop (𝓝 (U t x)) := by
    simp_rw [hw]
    exact ((U t).continuous.tendsto x).comp h1
  obtain ⟨h6, h7⟩ := (closureOp_eq_iff hj hSs).2 ⟨w, h5, hy⟩
  have h8 : ‖y‖ = ‖closureOp j S ⟨x, hx⟩‖ := tendsto_nhds_unique hy.norm
    (by simpa only [norm_eq_of_eq_apply hħ hU hS (hw _)] using h2.norm)
  rw [LinearPMap.enormSq_of_mem h6, LinearPMap.enormSq_of_mem hx, h7, ← ofReal_norm, h8,
    ofReal_norm]

/-- `U(t)` does not change the mean of `H + e`. -/
lemma enormSq_apply (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (t : ℝ) (x : H) :
    (closureOp j S).enormSq (U t x) = (closureOp j S).enormSq x := by
  refine le_antisymm (enormSq_apply_le hj hSs hħ hU hS t x) ?_
  have h1 := enormSq_apply_le hj hSs hħ hU hS (-t) (U t x)
  rwa [← groupEquiv_symm_apply, ← groupEquiv_apply, LinearIsometryEquiv.symm_apply_apply] at h1

/-- `norm_apply_le` for all states, with the value `∞` where the mean of `H + e` is not finite. -/
theorem enorm_apply_le (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (hc : 0 < c) {G : H →L[ℂ] H}
    (hG : ∀ v, |(⟪G (j v), G ((I * ħ)⁻¹ • j (A v))⟫_ℂ).re| ≤ c * ‖G (j v)‖ * ‖S v‖) (t : ℝ)
    (x : H) : ‖G (U t x)‖ₑ ≤
      ‖G x‖ₑ + ENNReal.ofReal (c * |t|) * (closureOp j S).enormSq x ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [U.map_zero, one_apply_eq_self]
    exact le_self_add
  by_cases hx : x ∈ (closureOp j S).domain
  · have h1 := norm_apply_le_of_mem hj hSs hħ hU hS hc.le hG t hx
    rw [LinearPMap.enormSq_of_mem hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [LinearPMap.enormSq, dite_eq_right hx, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (by simp [hc, ht]), add_top]
    exact le_top

end Closure

/-! ### Ensembles -/

/-- The mean `supₙ tr (Gₙ ρ Gₙ†) ∈ [0, ∞]`. If the `Gₙ† Gₙ` increase to an unbounded observable, for
example to `r²`, this is its mean in `ρ`. -/
def weightMean (G : ℕ → H →L[ℂ] H) (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ n, ContinuousLinearMap.posTrace (G n * ρ * star (G n))

/-- A decomposition of `U ρ U†`. -/
lemma hasSum_conj_proj {κ : Type*} (u : H ≃ₗᵢ[ℂ] H) {p : κ → ℝ} {φ : κ → H} {ρ : H →L[ℂ] H}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (φ i) x) (ρ x)) (x : H) :
    HasSum (fun i => (p i : ℂ) • Wigner.proj (u (φ i)) x) (u.conjStarAlgEquiv ρ x) := by
  refine ((hdec (u.symm x)).mapL
    u.toContinuousLinearEquiv.toContinuousLinearMap).congr_fun fun i => ?_
  rw [map_smul, ← conjStarAlgEquiv_proj_apply]
  rfl

variable (hj : DenseRange j) (hSs : ∀ v w, ⟪S v, j w⟫_ℂ = ⟪j v, S w⟫_ℂ)
include hj hSs

/-- The mean of `H + e` does not change, in every density operator. -/
theorem meanSq_groupEquiv (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (t : ℝ) {ρ : H →L[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    meanSq j S ((groupEquiv U t).conjStarAlgEquiv ρ) = meanSq j S ρ := by
  obtain ⟨κ, _, p, φ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  rw [meanSq_eq_tsum hj hSs (fun i => (hp i).le) (hasSum_conj_proj _ hdec),
    meanSq_eq_tsum hj hSs (fun i => (hp i).le) hdec]
  simp_rw [groupEquiv_apply, enormSq_apply hj hSs hħ hU hS]

/-- **Proposition 3.12.** `E[G²|ρₜ]^(1/2) ≤ E[G²|ρ]^(1/2) + c |t| E[H + e|ρ]^(1/2)`, where `ρₜ` is
`U(t) ρ U(t)†` and `E[H + e|ρ]` is `meanSq j S ρ`. In the document `G² = r²`, `e = E_h` and
`c = 2 / √m`. -/
theorem sqrt_weightMean_le (hħ : ħ ≠ 0) (hU : IsGeneratedOn ħ j A U)
    (hS : ∀ v, ‖S v‖ ^ 2 = (⟪j v, j (A v)⟫_ℂ).re + e * ‖j v‖ ^ 2) (hc : 0 < c)
    {G : ℕ → H →L[ℂ] H}
    (hG : ∀ n v, |(⟪G n (j v), G n ((I * ħ)⁻¹ • j (A v))⟫_ℂ).re| ≤ c * ‖G n (j v)‖ * ‖S v‖)
    (t : ℝ) {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    weightMean G ((groupEquiv U t).conjStarAlgEquiv ρ) ^ (1 / 2 : ℝ) ≤
      weightMean G ρ ^ (1 / 2 : ℝ) + ENNReal.ofReal (c * |t|) * meanSq j S ρ ^ (1 / 2 : ℝ) := by
  obtain ⟨κ, _, p, φ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  have hp0 := fun i => (hp i).le
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num), weightMean]
  refine iSup_le fun n => ?_
  rw [← ENNReal.rpow_inv_le_iff (by norm_num), ← one_div]
  have h1 : (ContinuousLinearMap.posTrace (G n * ρ * star (G n))) ^ (1 / 2 : ℝ) ≤
      weightMean G ρ ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (le_iSup (fun n => ContinuousLinearMap.posTrace (G n * ρ * star (G n))) n)
      (by norm_num)
  refine le_trans ?_ (add_le_add h1 le_rfl)
  rw [posTrace_conj_eq_tsum hp0 (hasSum_conj_proj _ hdec), posTrace_conj_eq_tsum hp0 hdec,
    meanSq_eq_tsum hj hSs hp0 hdec]
  set K : ℝ≥0∞ := ENNReal.ofReal (c * |t|)
  have h2 : ∀ i, ‖G n (groupEquiv U t (φ i))‖ₑ ≤
      ‖G n (φ i)‖ₑ + K * (closureOp j S).enormSq (φ i) ^ (1 / 2 : ℝ) := fun i =>
    enorm_apply_le hj hSs hħ hU hS hc (hG n) t (φ i)
  refine (ENNReal.rpow_le_rpow (tsum_le_tsum fun i => mul_le_mul_right
    (pow_le_pow_left' (h2 i) 2) _) (by norm_num)).trans ((rpow_tsum_mul_add_sq_le _ _ _).trans
      (add_le_add le_rfl (le_of_eq ?_)))
  have h3 : ∀ i, ENNReal.ofReal (p i) * (K * (closureOp j S).enormSq (φ i) ^ (1 / 2 : ℝ)) ^ 2 =
      K ^ 2 * (ENNReal.ofReal (p i) * (closureOp j S).enormSq (φ i)) := fun i => by
    rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
    norm_num
    ring
  simp_rw [h3]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

end QuantumEnsembles
