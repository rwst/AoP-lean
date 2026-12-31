/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Interpolation between weighted `ℓ²` spaces

Let `T : ℓ²(ι) → ℓ²(κ)` be a contraction, and let `a : ι → ℝ` and `b : κ → ℝ` be positive weights
with `∑ⱼ bⱼ² |(T f)ⱼ|² ≤ C² ∑ᵢ aᵢ² |fᵢ|²`. Then for `0 ≤ θ ≤ 1`

`∑ⱼ bⱼ^{2θ} |(T f)ⱼ|² ≤ C^{2θ} ∑ᵢ aᵢ^{2θ} |fᵢ|²`.

The proof is by the three lines theorem of Hadamard. The sums are in `[0, ∞]`, so `f` is arbitrary.

## Main results

* `lp.tsum_rpow_mul_le_of_tsum_sq_mul_le`: the statement above;
* `lp.tsum_mul_le_of_forall_finite`: a bound between weighted `ℓ²` norms holds for all `f`, if it
  holds for the finitely supported ones.
-/

open Complex Filter Topology
open scoped ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace lp

variable {ι κ : Type*} [DecidableEq ι]

/-- The finitely supported sequence with the entries `g i` for `i ∈ s`. -/
def ofFinset (s : Finset ι) (g : ι → ℂ) : ℓ²(ι, ℂ) := ∑ i ∈ s, lp.single 2 i (g i)

lemma ofFinset_apply (s : Finset ι) (g : ι → ℂ) (i : ι) :
    ofFinset s g i = if i ∈ s then g i else 0 := by
  rw [ofFinset, FunLike.coe_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  exact Finset.sum_ite_eq s i g

lemma norm_ofFinset_sq (s : Finset ι) (g : ι → ℂ) : ‖ofFinset s g‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h := lp.norm_sum_single (p := 2) (by norm_num) g s
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  exact h

lemma apply_ofFinset (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (s : Finset ι) (g : ι → ℂ) (j : κ) :
    T (ofFinset s g) j = ∑ i ∈ s, g i * T (lp.single 2 i 1) j := by
  rw [ofFinset, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (lp.single 2 i (g i) : ℓ²(ι, ℂ)) = g i • lp.single 2 i 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

lemma sum_sq_le_norm_sq (x : ℓ²(κ, ℂ)) (t : Finset κ) : ∑ j ∈ t, ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x t
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

/-- The interpolation for finite sums. -/
lemma sum_rpow_mul_le {T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hT : ‖T‖ ≤ 1) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {C : ℝ} (hC : 0 ≤ C) {s : Finset ι} {t : Finset κ}
    (hab : ∀ g : ι → ℂ, ∑ j ∈ t, b j ^ 2 * ‖T (ofFinset s g) j‖ ^ 2 ≤
      C ^ 2 * ∑ i ∈ s, a i ^ 2 * ‖g i‖ ^ 2) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (g : ι → ℂ) :
    ∑ j ∈ t, b j ^ (2 * θ) * ‖T (ofFinset s g) j‖ ^ 2 ≤
      C ^ (2 * θ) * ∑ i ∈ s, a i ^ (2 * θ) * ‖g i‖ ^ 2 := by
  set e : κ → ℂ := fun j => ((b j ^ θ : ℝ) : ℂ) * T (ofFinset s g) j
  set k : ι → ℂ := fun i => ((a i ^ θ : ℝ) : ℂ) * g i
  set φ : ℂ → ι → ℂ := fun z i => (a i : ℂ) ^ (-z) * k i
  set F : ℂ → ℂ := fun z => ∑ j ∈ t, conj (e j) * ((b j : ℂ) ^ z * T (ofFinset s (φ z)) j)
  set E := √(∑ j ∈ t, ‖e j‖ ^ 2)
  set K := √(∑ i ∈ s, ‖k i‖ ^ 2)
  have hnb : ∀ j (z : ℂ), ‖(b j : ℂ) ^ z‖ = b j ^ z.re := fun j z =>
    norm_cpow_eq_rpow_re_of_pos (hb j) z
  have hna : ∀ i (z : ℂ), ‖(a i : ℂ) ^ (-z)‖ = a i ^ (-z.re) := fun i z => by
    rw [norm_cpow_eq_rpow_re_of_pos (ha i), neg_re]
  -- the Cauchy-Schwarz inequality
  have hcs : ∀ x : κ → ℂ, ‖∑ j ∈ t, conj (e j) * x j‖ ≤ E * √(∑ j ∈ t, ‖x j‖ ^ 2) := fun x => by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  -- the lines `re z = 0` and `re z = 1`
  have hF0 : ∀ z ∈ re ⁻¹' {0}, ‖F z‖ ≤ E * K := fun z hz => by
    have hz : z.re = 0 := hz
    refine (hcs _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    simp only [norm_mul, hnb, hz, Real.rpow_zero, one_mul]
    refine (sum_sq_le_norm_sq _ t).trans ?_
    have h2 : ‖T (ofFinset s (φ z))‖ ≤ ‖ofFinset s (φ z)‖ :=
      (T.le_of_opNorm_le hT _).trans_eq (one_mul _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    rw [norm_ofFinset_sq]
    simp only [φ, norm_mul, hna, hz, neg_zero, Real.rpow_zero, one_mul]
  have hF1 : ∀ z ∈ re ⁻¹' {1}, ‖F z‖ ≤ E * (C * K) := fun z hz => by
    have hz : z.re = 1 := hz
    refine (hcs _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg hC (Real.sqrt_nonneg _), ?_⟩
    simp only [norm_mul, hnb, hz, Real.rpow_one, mul_pow]
    refine (hab _).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, norm_mul, hna, hz, Real.rpow_neg_one, mul_pow]
    have h2 := (ha i).ne'
    field_simp
  -- `F` is differentiable and bounded
  have hF : F = fun z => ∑ j ∈ t, conj (e j) * ((b j : ℂ) ^ z *
      ∑ i ∈ s, (a i : ℂ) ^ (-z) * k i * T (lp.single 2 i 1) j) :=
    funext fun z => Finset.sum_congr rfl fun j _ => by rw [apply_ofFinset]
  have hd : Differentiable ℂ F := by
    have hb' : ∀ j, (b j : ℂ) ≠ 0 := fun j => ofReal_ne_zero.2 (hb j).ne'
    have ha' : ∀ i, (a i : ℂ) ≠ 0 := fun i => ofReal_ne_zero.2 (ha i).ne'
    rw [hF]
    refine Differentiable.fun_sum fun j _ => (differentiable_const _).mul (Differentiable.mul
      (differentiable_id.const_cpow (.inl (hb' j))) (Differentiable.fun_sum fun i _ =>
        ((differentiable_id.neg.const_cpow (.inl (ha' i))).mul_const _).mul_const _))
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ j ∈ t, ‖e j‖ * (max 1 (b j) *
      ∑ i ∈ s, max 1 (a i)⁻¹ * ‖k i‖ * ‖T (lp.single 2 i 1) j‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz0, hz1⟩ : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    have hmax : ∀ x : ℝ, 0 < x → x ^ z.re ≤ max 1 x := fun x hx => by
      rcases le_total x 1 with h | h
      · exact (Real.rpow_le_one hx.le h hz0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le h hz1).trans
          ((Real.rpow_one x).le.trans (le_max_right _ _))
    rw [Function.comp_apply, hF]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, hnb]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hmax _ (hb j)) ?_ (norm_nonneg _)
      (by positivity)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, hna, Real.rpow_neg (ha i).le, ← Real.inv_rpow (ha i).le]
    gcongr
    exact hmax _ (inv_pos.2 (ha i))
  -- the three lines theorem
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F (z := (θ : ℂ))
    (by exact ⟨h0, h1⟩) hd.diffContOnCl hB hF0 hF1
  rw [ofReal_re] at h3
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have h4 : (E * K) ^ (1 - θ) * (E * (C * K)) ^ θ = E * (C ^ θ * K) := by
    rw [mul_left_comm E C K, Real.mul_rpow hC (mul_nonneg hE hK), mul_left_comm,
      ← Real.rpow_add_of_nonneg (mul_nonneg hE hK) (by linarith) h0, sub_add_cancel, Real.rpow_one]
    ring
  -- the value at `θ`
  have h5 : F θ = ((E ^ 2 : ℝ) : ℂ) := by
    have h6 : φ θ = g := funext fun i => by
      simp only [φ, k]
      rw [← ofReal_neg, ← ofReal_cpow (ha i).le, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add (ha i),
        neg_add_cancel, Real.rpow_zero, ofReal_one, one_mul]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h6, ← ofReal_cpow (hb j).le]
    change conj (e j) * e j = _
    rw [conj_mul', ofReal_pow]
  rw [h4, h5, norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two] at h3
  have h7 : E ≤ C ^ θ * K := by
    rcases hE.eq_or_lt with h | h
    · rw [← h]
      positivity
    · exact le_of_mul_le_mul_left h3 h
  have h8 := pow_le_pow_left₀ hE h7 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h8
  have h9 : ∀ x : ℝ, 0 ≤ x → (x ^ θ) ^ 2 = x ^ (2 * θ) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]
    norm_num
  simp only [e, k, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (ha _).le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (hb _).le _), mul_pow, h9 _ (ha _).le, h9 _ (hb _).le,
    h9 _ hC] at h8
  exact h8

omit [DecidableEq ι] in
lemma sum_ofReal_mul_enorm_sq (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℂ) :
    ∑ i ∈ s, ENNReal.ofReal (w i) * ‖x i‖ₑ ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, w i * ‖x i‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (hw i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Bounds for finitely supported sequences extend to all sequences.** -/
theorem tsum_mul_le_of_forall_finite (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ)) {a : ι → ℝ≥0∞} {b : κ → ℝ≥0∞}
    (hb : ∀ j, b j ≠ ⊤) {C : ℝ≥0∞} (h : ∀ (s : Finset ι) (g : ι → ℂ),
      ∑' j, b j * ‖T (ofFinset s g) j‖ₑ ^ 2 ≤ C * ∑ i ∈ s, a i * ‖g i‖ₑ ^ 2) (f : ℓ²(ι, ℂ)) :
    ∑' j, b j * ‖T f j‖ₑ ^ 2 ≤ C * ∑' i, a i * ‖f i‖ₑ ^ 2 := by
  have h1 : Tendsto (fun s => ofFinset s f) atTop (𝓝 f) := lp.hasSum_single ENNReal.ofNat_ne_top f
  have h2 : ∀ j, Tendsto (fun s => T (ofFinset s f) j) atTop (𝓝 (T f j)) := fun j =>
    ((lp.evalCLM ℂ (fun _ : κ => ℂ) 2 j).continuous.comp T.continuous).tendsto f |>.comp h1
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  have h3 : Tendsto (fun s => ∑ j ∈ t, b j * ‖T (ofFinset s f) j‖ₑ ^ 2) atTop
      (𝓝 (∑ j ∈ t, b j * ‖T f j‖ₑ ^ 2)) := tendsto_finsetSum _ fun j _ =>
    ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow 2).comp continuous_eNorm).tendsto _ |>.comp
      (h2 j)) (.inr (hb j))
  refine le_of_tendsto h3 (.of_forall fun s => ?_)
  refine (_root_.sum_le_tsum t).trans ((h s f).trans ?_)
  gcongr
  exact _root_.sum_le_tsum s

/-- **Interpolation between weighted `ℓ²` spaces.** -/
theorem tsum_rpow_mul_le_of_tsum_sq_mul_le {T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hT : ‖T‖ ≤ 1)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {C : ℝ} (hC : 0 ≤ C)
    (hab : ∀ (s : Finset ι) (g : ι → ℂ), ∑' j, ENNReal.ofReal (b j ^ 2) * ‖T (ofFinset s g) j‖ₑ ^ 2
      ≤ ENNReal.ofReal (C ^ 2) * ∑ i ∈ s, ENNReal.ofReal (a i ^ 2) * ‖g i‖ₑ ^ 2)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ℓ²(ι, ℂ)) :
    ∑' j, ENNReal.ofReal (b j ^ (2 * θ)) * ‖T f j‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ (2 * θ)) * ∑' i, ENNReal.ofReal (a i ^ (2 * θ)) * ‖f i‖ₑ ^ 2 := by
  refine tsum_mul_le_of_forall_finite T (fun _ => ENNReal.ofReal_ne_top) (fun s g => ?_) f
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  rw [sum_ofReal_mul_enorm_sq t fun j => Real.rpow_nonneg (hb j).le _,
    sum_ofReal_mul_enorm_sq s fun i =>
    Real.rpow_nonneg (ha i).le _, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
  refine ENNReal.ofReal_le_ofReal (sum_rpow_mul_le hT ha hb hC (fun g => ?_) h0 h1 g)
  have h2 := (_root_.sum_le_tsum t).trans (hab s g)
  rw [sum_ofReal_mul_enorm_sq t fun j => sq_nonneg _,
    sum_ofReal_mul_enorm_sq s fun i => sq_nonneg _, ← ENNReal.ofReal_mul (sq_nonneg C)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity))).1 h2

end lp
