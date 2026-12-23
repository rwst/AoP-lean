/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Families of operators on Schwartz space with uniform bounds

Mathlib's `SchwartzMap.smulLeftCLM` and `SchwartzMap.compCLM` are the multiplication by a function
of temperate growth and the composition with such a function. This file gives the bounds of these
operators for a family of functions, uniformly in the parameter `t : T`. `T` is any type, without a
topology.

A family has *uniform temperate growth* if the bounds of the derivatives can be chosen independent
of `t`. The main source of examples is a function `g (t, x)` that has temperate growth in both
variables together: then the functions `g (t, ·)` have uniform temperate growth for `t` in a bounded
set.

## Main definitions

* `Function.HasUniformTemperateGrowth φ`: the functions `φ t` have temperate growth, uniformly in
  `t`;
* `SchwartzMap.IsUniformlyBounded L`: every seminorm of `L t f` is bounded by seminorms of `f`,
  uniformly in `t`.

## Main results

* `Function.HasTemperateGrowth.hasUniformTemperateGrowth_slice`: `g (t, ·)` for `t` in a bounded
  set;
* `SchwartzMap.isUniformlyBounded_smulLeftCLM`: multiplications;
* `SchwartzMap.isUniformlyBounded_comp`: compositions;
* `SchwartzMap.IsUniformlyBounded.comp`: products of uniformly bounded families;
* `SchwartzMap.tendsto_toLp_of_isUniformlyBounded`: a uniformly bounded family that converges at
  every point converges in `Lᵖ`; `SchwartzMap.tendsto_toLp_of_eventually_le`: the same, if only the
  functions are bounded, and not their derivatives.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff ENNReal

variable {T P D E F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Function

/-- The functions `φ t` are smooth, and their derivatives are bounded by polynomials that do not
depend on `t`. -/
def HasUniformTemperateGrowth (φ : T → E → F) : Prop :=
  (∀ t, ContDiff ℝ ∞ (φ t)) ∧
    ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), ∀ t x, ‖iteratedFDeriv ℝ n (φ t) x‖ ≤ C * (1 + ‖x‖) ^ k

namespace HasUniformTemperateGrowth

variable {φ : T → E → F}

lemma hasTemperateGrowth (h : HasUniformTemperateGrowth φ) (t : T) : (φ t).HasTemperateGrowth :=
  ⟨h.1 t, fun n => have ⟨k, C, hC⟩ := h.2 n; ⟨k, C, hC t⟩⟩

/-- One bound for all derivatives up to the order `n`. -/
lemma norm_iteratedFDeriv_le_uniform (h : HasUniformTemperateGrowth φ) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ N ≤ n, ∀ t x,
      ‖iteratedFDeriv ℝ N (φ t) x‖ ≤ C * (1 + ‖x‖) ^ k := by
  choose k C hC using h.2
  refine ⟨(Finset.range (n + 1)).sup k, ∑ N ∈ Finset.range (n + 1), |C N|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun N hN t x => (hC N t x).trans ?_⟩
  have hN' : N ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.2 hN
  have h1 : C N ≤ ∑ N ∈ Finset.range (n + 1), |C N| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun N => |C N|) (fun _ _ => abs_nonneg _) hN')
  have h2 : (1 + ‖x‖) ^ k N ≤ (1 + ‖x‖) ^ (Finset.range (n + 1)).sup k :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) (Finset.le_sup hN')
  exact mul_le_mul h1 h2 (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end HasUniformTemperateGrowth

/-- **Slices.** If `g` has temperate growth on `P × E`, then the functions `g (t, ·)` have uniform
temperate growth for `t` in a bounded set. -/
theorem HasTemperateGrowth.hasUniformTemperateGrowth_slice {g : P × E → F}
    (hg : g.HasTemperateGrowth) {R : ℝ} {p : T → P} (hp : ∀ t, ‖p t‖ ≤ R) :
    HasUniformTemperateGrowth fun t x => g (p t, x) := by
  refine ⟨fun t => hg.1.comp (contDiff_const.prodMk contDiff_id), fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hg.2 n
  refine ⟨k, |C| * (1 + |R|) ^ k, fun t x => ?_⟩
  have h1 : (fun x => g (p t, x)) =
      (fun y => g ((p t, 0) + y)) ∘ ContinuousLinearMap.inr ℝ P E := by
    funext x
    simp
  have h2 : ContDiff ℝ ∞ fun y => g ((p t, 0) + y) :=
    hg.1.comp (by fun_prop)
  change ‖iteratedFDeriv ℝ n (fun x => g (p t, x)) x‖ ≤ _
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 x (mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h3 : ‖ContinuousLinearMap.inr ℝ P E‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  have h4 : ((p t, 0) + ContinuousLinearMap.inr ℝ P E x : P × E) = (p t, x) := by simp
  rw [h4]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h3)).trans ?_
  refine (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  gcongr
  refine (add_le_add_right (norm_prod_le_iff.2 ⟨?_, ?_⟩ : ‖(p t, x)‖ ≤ |R| + ‖x‖) 1).trans ?_
  · exact ((hp t).trans (le_abs_self R)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · nlinarith [abs_nonneg R, norm_nonneg x]

end Function

namespace SchwartzMap

/-- **Uniformly bounded families of maps between Schwartz spaces**: every seminorm of `L t f` is
bounded by finitely many seminorms of `f`, uniformly in `t`. -/
def IsUniformlyBounded (L : T → 𝓢(D, F) → 𝓢(E, G)) : Prop :=
  ∀ m : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ t f,
    SchwartzMap.seminorm ℝ m.1 m.2 (L t f) ≤ C * s.sup (schwartzSeminormFamily ℝ D F) f

lemma isUniformlyBounded_of_bound {L : T → 𝓢(D, F) → 𝓢(E, G)}
    (h : ∀ k n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ t f x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (L t f) x‖ ≤ C * s.sup (schwartzSeminormFamily ℝ D F) f) :
    IsUniformlyBounded L := fun m => by
  obtain ⟨s, C, hC, hle⟩ := h m.1 m.2
  exact ⟨s, C, hC, fun t f =>
    seminorm_le_bound ℝ _ _ _ (mul_nonneg hC (apply_nonneg _ _)) (hle t f)⟩

namespace IsUniformlyBounded

variable {L : T → 𝓢(D, F) → 𝓢(E, G)}

lemma congr (hL : IsUniformlyBounded L) {L' : T → 𝓢(D, F) → 𝓢(E, G)}
    (h : ∀ t f, L t f = L' t f) : IsUniformlyBounded L' := by
  have h1 : L = L' := funext fun t => funext (h t)
  rwa [← h1]

/-- The bound for finitely many seminorms together. -/
lemma exists_sup_le (hL : IsUniformlyBounded L) (s : Finset (ℕ × ℕ)) :
    ∃ (s' : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ t f,
      s.sup (schwartzSeminormFamily ℝ E G) (L t f) ≤
        C * s'.sup (schwartzSeminormFamily ℝ D F) f := by
  classical
  choose σ C hC hle using hL
  refine ⟨s.biUnion σ, ∑ m ∈ s, C m, Finset.sum_nonneg fun m _ => hC m, fun t f => ?_⟩
  refine Seminorm.finset_sup_apply_le
    (mul_nonneg (Finset.sum_nonneg fun m _ => hC m) (apply_nonneg _ _)) fun m hm => ?_
  refine (hle m t f).trans (mul_le_mul (Finset.single_le_sum (fun m _ => hC m) hm) ?_
    (apply_nonneg _ _) (Finset.sum_nonneg fun m _ => hC m))
  exact Finset.sup_mono (f := schwartzSeminormFamily ℝ D F) (Finset.subset_biUnion_of_mem σ hm) f

/-- **Products** of uniformly bounded families are uniformly bounded. -/
theorem comp {D' F' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {L' : T → 𝓢(D', F') → 𝓢(D, F)} (hL : IsUniformlyBounded L)
    (hL' : IsUniformlyBounded L') : IsUniformlyBounded fun t f => L t (L' t f) := fun m => by
  obtain ⟨s, C, hC, h1⟩ := hL m
  obtain ⟨s', C', hC', h2⟩ := hL'.exists_sup_le s
  refine ⟨s', C * C', mul_nonneg hC hC', fun t f => (h1 t _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2 t f) hC

/-- The values of a continuous linear map on `L t f` are bounded, uniformly in `t`. -/
lemma exists_norm_apply_le (hL : IsUniformlyBounded L) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : 𝓢(E, G) →L[ℝ] H) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ t f,
      ‖A (L t f)‖ ≤ C * s.sup (schwartzSeminormFamily ℝ D F) f := by
  obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E G)
    ((normSeminorm ℝ H).comp A.toLinearMap) (continuous_norm.comp A.continuous)
  obtain ⟨s', C', hC', h1⟩ := hL.exists_sup_le s
  refine ⟨s', C * C', by positivity, fun t f => (hle (L t f)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 t f) C.2

end IsUniformlyBounded

/-! ### Multiplications -/

/-- **Multiplications by functions of uniform temperate growth** are uniformly bounded. -/
theorem isUniformlyBounded_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] {g : T → E → 𝕜}
    (hg : Function.HasUniformTemperateGrowth g) {L : T → 𝓢(E, F) → 𝓢(E, F)}
    (hL : ∀ t f x, L t f x = g t x • f x) : IsUniformlyBounded L :=
  isUniformlyBounded_of_bound fun k n => by
  obtain ⟨l, C, hC, hgrowth⟩ := hg.norm_iteratedFDeriv_le_uniform n
  refine ⟨Finset.Iic (l + k, n), ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * 2 ^ (l + k),
    Finset.sum_nonneg fun _ _ => by positivity, fun t f x => ?_⟩
  have h1 : (L t f : E → F) = fun x => g t x • f x := funext (hL t f)
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (n := n) (hg.1 t) (f.smooth ⊤) x
    (mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 := hgrowth i (Finset.mem_range_succ_iff.1 hi) t x
  have h3 := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l + k, n)) (k := l + k) (n := n - i)
    le_rfl (Nat.sub_le n i) f x
  have h4 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  calc ‖x‖ ^ k * (n.choose i * ‖iteratedFDeriv ℝ i (g t) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖)
      ≤ (1 + ‖x‖) ^ k * (n.choose i * (C * (1 + ‖x‖) ^ l) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
        gcongr
    _ = n.choose i * C * ((1 + ‖x‖) ^ (l + k) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by ring
    _ ≤ n.choose i * C * (2 ^ (l + k) *
          (Finset.Iic (l + k, n)).sup (schwartzSeminormFamily ℝ E F) f) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ### Compositions -/

/-- **Compositions with functions of uniform temperate growth** are uniformly bounded, if `‖x‖` is
bounded by a polynomial in `‖φ t x‖`, uniformly in `t`. -/
theorem isUniformlyBounded_comp {φ : T → D → E} (hφ : Function.HasUniformTemperateGrowth φ)
    {k₀ : ℕ} {C₀ : ℝ} (hupper : ∀ t x, ‖x‖ ≤ C₀ * (1 + ‖φ t x‖) ^ k₀)
    {L : T → 𝓢(E, F) → 𝓢(D, F)} (hL : ∀ t f x, L t f x = f (φ t x)) : IsUniformlyBounded L :=
  isUniformlyBounded_of_bound fun k n => by
  obtain ⟨l, C, hC, hgrowth⟩ := hφ.norm_iteratedFDeriv_le_uniform n
  set k' := k₀ * (k + l * n) with hk'
  refine ⟨Finset.Iic (k', n), (1 + |C₀|) ^ (k + l * n) * ((C + 1) ^ n * n.factorial * 2 ^ k'),
    by positivity, fun t f x => ?_⟩
  have h1 : (L t f : D → F) = f ∘ φ t := funext (hL t f)
  rw [h1]
  set q := (Finset.Iic (k', n)).sup (schwartzSeminormFamily ℝ E F) f
  have hq : 0 ≤ q := apply_nonneg _ _
  have hy : 1 ≤ 1 + ‖φ t x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  -- `(1 + ‖x‖)` is bounded by a power of `1 + ‖φ t x‖`
  have h2 : (1 + ‖x‖) ^ (k + l * n) ≤ (1 + |C₀|) ^ (k + l * n) * (1 + ‖φ t x‖) ^ k' := by
    rw [hk', pow_mul, ← mul_pow]
    gcongr
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hy) ((hupper t x).trans (by gcongr; exact le_abs_self _))
  have hbound (i) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i f (φ t x)‖ ≤ 2 ^ k' * q / (1 + ‖φ t x‖) ^ k' := by
    rw [le_div_iff₀' (by positivity)]
    exact one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k', n)) le_rfl hi f _
  have hgrowth' (N : ℕ) (hN₁ : 1 ≤ N) (hN₂ : N ≤ n) :
      ‖iteratedFDeriv ℝ N (φ t) x‖ ≤ ((C + 1) * (1 + ‖x‖) ^ l) ^ N := by
    have hN : N ≠ 0 := Nat.one_le_iff_ne_zero.1 hN₁
    refine (hgrowth N hN₂ t x).trans (le_trans ?_ (le_self_pow₀ ?_ hN))
    · gcongr
      exact le_add_of_nonneg_right zero_le_one
    · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC) (one_le_pow₀ hx)
  have h3 := norm_iteratedFDeriv_comp_le (f.smooth ⊤) (hφ.1 t) (mod_cast le_top) x hbound hgrowth'
  have h4 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  refine (mul_le_mul h4 h3 (norm_nonneg _) (by positivity)).trans ?_
  calc (1 + ‖x‖) ^ k * (n.factorial * (2 ^ k' * q / (1 + ‖φ t x‖) ^ k') *
        ((C + 1) * (1 + ‖x‖) ^ l) ^ n)
      = (1 + ‖x‖) ^ (k + l * n) / (1 + ‖φ t x‖) ^ k' *
          ((C + 1) ^ n * n.factorial * 2 ^ k' * q) := by
        rw [mul_pow, pow_add, ← pow_mul]
        ring
    _ ≤ (1 + |C₀|) ^ (k + l * n) * ((C + 1) ^ n * n.factorial * 2 ^ k' * q) := by
        gcongr
        rwa [div_le_iff₀ (by positivity)]
    _ = _ := by ring

/-! ### Convergence in `Lᵖ` -/

/-- **A family that converges at every point converges in `Lᵖ`**, if it is bounded by one rapidly
decreasing function. Only the functions enter, and not their derivatives. -/
theorem tendsto_toLp_of_eventually_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {μ : Measure E}
    [μ.HasTemperateGrowth] {l : Filter T} [l.IsCountablyGenerated] {φ : T → 𝓢(E, G)}
    (hφ : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ t in l, ∀ x, (1 + ‖x‖) ^ k * ‖φ t x‖ ≤ M) {g : 𝓢(E, G)}
    (hlim : ∀ x, Tendsto (fun t => φ t x) l (𝓝 (g x))) :
    Tendsto (fun t => (φ t).toLp p μ) l (𝓝 (g.toLp p μ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- a common bound of the functions
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_eLpNorm_lt_top (E := E) p (μ := μ)
    inferInstance
  obtain ⟨M, hM⟩ := hφ k
  set M' := 2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℝ E G) g
  let B : E → ℝ := fun x => (M + M') * (1 + ‖x‖) ^ (-k : ℝ)
  have hpt : ∀ (q : 𝓢(E, G)) (C : ℝ) x, (1 + ‖x‖) ^ k * ‖q x‖ ≤ C →
      ‖q x‖ ≤ C * (1 + ‖x‖) ^ (-k : ℝ) := fun q C x h1 => by
    rwa [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
  have hg : ∀ x, (1 + ‖x‖) ^ k * ‖g x‖ ≤ M' := fun x => by
    have h1 := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl g x
    rwa [norm_iteratedFDeriv_zero] at h1
  have hB : ∀ᶠ t in l, ∀ x, ‖(φ t - g) x‖ ≤ B x := hM.mono fun t ht x => by
    rw [sub_apply]
    refine (norm_sub_le _ _).trans ?_
    simp only [B, add_mul]
    exact add_le_add (hpt _ _ x (ht x)) (hpt _ _ x (hg x))
  have hBfin : ∫⁻ x, ‖B x‖ₑ ^ p.toReal ∂μ ≠ ⊤ := by
    refine (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp ?_).ne
    exact (eLpNorm_const_smul_le (c := M + M')).trans_lt (ENNReal.mul_lt_top (by simp) hk)
  have hint : Tendsto (fun t => ∫⁻ x, ‖(φ t - g) x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    have h1 := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := l)
      (F := fun t x => ‖(φ t - g) x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => ‖B x‖ₑ ^ p.toReal)
      (Eventually.of_forall fun t =>
        ((φ t - g).continuous.aestronglyMeasurable.eNorm.pow_const _))
      (hB.mono fun t ht => ae_of_all _ fun x => by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((ht x).trans (le_abs_self _)))
      hBfin (ae_of_all _ fun x => ?_)
    · simpa using h1
    · have h2 : Tendsto (fun t => ‖(φ t - g) x‖ₑ) l (𝓝 0) := by
        have h3 := ((hlim x).sub_const (g x)).eNorm
        simpa using h3
      have h4 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h2
      rwa [ENNReal.zero_rpow_of_pos hpr] at h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 : ∀ t, ‖(φ t).toLp p μ - g.toLp p μ‖ =
      ((∫⁻ x, ‖(φ t - g) x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)).toReal := fun t => by
    rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (φ t - g).continuous.aestronglyMeasurable, ← norm_toLp]
    exact congrArg norm (map_sub (toLpCLM ℝ G p μ) (φ t) g).symm
  simp only [h5]
  have h6 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hint
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h6
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6

/-- **A uniformly bounded family that converges at every point converges in `Lᵖ`.** Only the bounds
of `L t f` for the given `f` enter. -/
theorem tendsto_toLp_of_isUniformlyBounded [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {μ : Measure E}
    [μ.HasTemperateGrowth] {l : Filter T} [l.IsCountablyGenerated] {L : T → 𝓢(D, F) → 𝓢(E, G)}
    (hL : IsUniformlyBounded L) {f : 𝓢(D, F)} {g : 𝓢(E, G)}
    (hlim : ∀ x, Tendsto (fun t => L t f x) l (𝓝 (g x))) :
    Tendsto (fun t => (L t f).toLp p μ) l (𝓝 (g.toLp p μ)) := by
  refine tendsto_toLp_of_eventually_le hp (fun k => ?_) hlim
  obtain ⟨s, C, -, hle⟩ := hL.exists_sup_le (Finset.Iic (k, 0))
  refine ⟨2 ^ k * (C * s.sup (schwartzSeminormFamily ℝ D F) f), .of_forall fun t x => ?_⟩
  have h1 := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl (L t f) x
  rw [norm_iteratedFDeriv_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hle t f) (by positivity))

end SchwartzMap
