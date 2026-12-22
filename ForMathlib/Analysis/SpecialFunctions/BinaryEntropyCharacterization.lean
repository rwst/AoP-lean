/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fundamental equation of information

Let `f` be a continuous function on `(0, 1)` with `f (1 - x) = f x` and

`f x + (1 - x) * f (y / (1 - x)) = f y + (1 - y) * f (x / (1 - y))`

for `x, y > 0`, `x + y < 1`. Then `f` is a multiple of the binary entropy. The equation says that
the entropy of a choice between three cases does not depend on which case is split off first.

The proof goes through `k s = (1 + s) * f (1 / (1 + s))`, `s > 0`, which satisfies

`k b + (1 + b) * k (c / (1 + b)) = k (b + c) + b * k (c / b)`.

Integrating over `c ∈ [1, 2]` expresses `k` by its primitives, so that `k` is continuously
differentiable. Differentiating in `c` gives `k' (c / (1 + b)) = k' (b + c) + k' (c / b)`, which is
`L (x * y) = L x + L y` for `L x = k' (1 / (x - 1))` and `x, y > 1`. So `L` is a multiple of the
logarithm, and two integrations are not needed: `k` is determined up to a constant, which vanishes
because `k s = s * k (1 / s)`.

## Main results

* `Real.exists_eq_mul_of_add_of_pos`: a continuous additive function on `(0, ∞)` is linear;
* `Real.exists_eq_mul_log_of_mul`: a continuous function on `(1, ∞)` with `L (x * y) = L x + L y`
  is a multiple of the logarithm;
* `Real.exists_eq_mul_binEntropy`: the continuous symmetric solutions of the fundamental equation
  of information are the multiples of the binary entropy.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Real

/-- A function that is additive and continuous on `(0, ∞)` is linear there. -/
theorem exists_eq_mul_of_add_of_pos {l : ℝ → ℝ} (hc : ContinuousOn l (Ioi 0))
    (h : ∀ s t, 0 < s → 0 < t → l (s + t) = l s + l t) : ∃ κ, ∀ t, 0 < t → l t = κ * t := by
  -- the additive extension to `ℝ`
  have hpos (t : ℝ) : 0 < |t| + 1 + t := by linarith [neg_abs_le t]
  have hpos' (t : ℝ) : 0 < |t| + 1 := by positivity
  let A : ℝ →+ ℝ := AddMonoidHom.mk' (fun t ↦ l (|t| + 1 + t) - l (|t| + 1)) fun s t ↦ by
    have e1 := h _ _ (add_pos (hpos s) (hpos t)) (hpos' (s + t))
    have e2 := h _ _ (hpos s) (hpos t)
    have e3 := h _ _ (add_pos (hpos' s) (hpos' t)) (hpos (s + t))
    have e4 := h _ _ (hpos' s) (hpos' t)
    have e5 : |s| + 1 + s + (|t| + 1 + t) + (|s + t| + 1) =
        |s| + 1 + (|t| + 1) + (|s + t| + 1 + (s + t)) := by ring
    rw [e5] at e1
    linarith
  have hA : Continuous A := by
    refine Continuous.sub ?_ ?_
    · exact hc.comp_continuous (by fun_prop) hpos
    · exact hc.comp_continuous (by fun_prop) hpos'
  have hAl (t : ℝ) (ht : 0 < t) : A t = l t := by
    have := h _ _ (hpos' t) ht
    change l (|t| + 1 + t) - l (|t| + 1) = l t
    linarith
  refine ⟨A 1, fun t ht ↦ ?_⟩
  have := map_real_smul A hA t 1
  rw [← hAl t ht]
  simpa [mul_comm] using this

/-- A continuous function on `(1, ∞)` that takes products to sums is a multiple of the
logarithm. -/
theorem exists_eq_mul_log_of_mul {L : ℝ → ℝ} (hc : ContinuousOn L (Ioi 1))
    (h : ∀ x y, 1 < x → 1 < y → L (x * y) = L x + L y) : ∃ κ, ∀ x, 1 < x → L x = κ * log x := by
  obtain ⟨κ, hκ⟩ := exists_eq_mul_of_add_of_pos (l := fun t ↦ L (exp t))
    (hc.comp continuous_exp.continuousOn fun t ht ↦ one_lt_exp_iff.2 ht)
    fun s t hs ht ↦ by
      rw [exp_add]
      exact h _ _ (one_lt_exp_iff.2 hs) (one_lt_exp_iff.2 ht)
  refine ⟨κ, fun x hx ↦ ?_⟩
  simpa [exp_log (zero_lt_one.trans hx)] using hκ (log x) (log_pos hx)

section Cocycle

variable {k : ℝ → ℝ}

/-- A continuous solution of the equation for `k` is continuously differentiable. -/
private lemma contDiffOn_of_cocycle (hc : ContinuousOn k (Ioi 0))
    (h : ∀ b c, 0 < b → 0 < c →
      k b + (1 + b) * k (c / (1 + b)) = k (b + c) + b * k (c / b)) :
    ContDiffOn ℝ 1 k (Ioi 0) := by
  have hint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable k volume a b :=
    ContinuousOn.intervalIntegrable (hc.mono fun _ hx ↦ (lt_min ha hb).trans_le hx.1)
  -- the primitive
  set P : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, k t
  have hP (x : ℝ) (hx : 0 < x) : HasDerivAt P (k x) x :=
    integral_hasDerivAt_right (hint one_pos hx)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))
  have hP1 : ContDiffOn ℝ 1 P (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hP x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hc.congr fun x hx ↦ (hP x hx).deriv)
  have hPsub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ t in a..b, k t = P b - P a :=
    (integral_interval_sub_left (hint one_pos hb) (hint one_pos ha)).symm
  have hdiv (b : ℝ) (hb : 0 < b) :
      ∫ c in (1 : ℝ)..2, k (c / b) = b * (P (2 / b) - P (1 / b)) := by
    rw [integral_comp_div k hb.ne', hPsub (by positivity) (by positivity), smul_eq_mul]
  have hdivint (b : ℝ) (hb : 0 < b) :
      IntervalIntegrable (fun c ↦ k (c / b)) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) fun c hc ↦ ?_)
    rw [uIcc_of_le one_le_two] at hc
    exact div_pos (one_pos.trans_le hc.1) hb
  have key : ∀ b ∈ Ioi (0 : ℝ), k b = (P (b + 2) - P (b + 1)) +
      b * (b * (P (2 / b) - P (1 / b))) -
      (1 + b) * ((1 + b) * (P (2 / (1 + b)) - P (1 / (1 + b)))) := by
    intro b (hb : 0 < b)
    have hb' : 0 < 1 + b := by positivity
    have hadd : IntervalIntegrable (fun c ↦ k (b + c)) volume 1 2 := by
      refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) fun c hc ↦ ?_)
      rw [uIcc_of_le one_le_two] at hc
      exact add_pos hb (one_pos.trans_le hc.1)
    have e : ∫ _ in (1 : ℝ)..2, k b =
        ∫ c in (1 : ℝ)..2, (k (b + c) + b * k (c / b) - (1 + b) * k (c / (1 + b))) := by
      refine integral_congr fun c hc ↦ ?_
      rw [uIcc_of_le one_le_two] at hc
      have := h b c hb (one_pos.trans_le hc.1)
      linarith
    rw [intervalIntegral.integral_sub (hadd.add ((hdivint b hb).const_mul b))
      ((hdivint _ hb').const_mul _), intervalIntegral.integral_add hadd
      ((hdivint b hb).const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hdiv b hb, hdiv _ hb', integral_comp_add_left,
      hPsub (by positivity) (by positivity)] at e
    rw [← e]
    norm_num
  refine ContDiffOn.congr ?_ key
  have hid : ContDiffOn ℝ 1 (fun b : ℝ ↦ b) (Ioi 0) := contDiffOn_id
  have h1 : ContDiffOn ℝ 1 (fun b : ℝ ↦ 1 + b) (Ioi 0) := contDiffOn_const.add hid
  have hcomp {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hg0 : ∀ b ∈ Ioi (0 : ℝ), 0 < g b) :
      ContDiffOn ℝ 1 (fun b ↦ P (g b)) (Ioi 0) := hP1.comp hg hg0
  have hq (a : ℝ) (ha : 0 < a) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
      (hg0 : ∀ b ∈ Ioi (0 : ℝ), 0 < g b) : ContDiffOn ℝ 1 (fun b ↦ P (a / g b)) (Ioi 0) :=
    hcomp (contDiffOn_const.div hg fun b hb ↦ (hg0 b hb).ne') fun b hb ↦ div_pos ha (hg0 b hb)
  have hpos : ∀ b ∈ Ioi (0 : ℝ), 0 < 1 + b := fun b (hb : 0 < b) ↦ by positivity
  refine (ContDiffOn.add (ContDiffOn.sub ?_ ?_) ?_).sub ?_
  · exact hcomp (hid.add contDiffOn_const) fun b (hb : 0 < b) ↦ by positivity
  · exact hcomp (hid.add contDiffOn_const) fun b (hb : 0 < b) ↦ by positivity
  · exact hid.mul (hid.mul ((hq 2 two_pos hid fun _ h ↦ h).sub (hq 1 one_pos hid fun _ h ↦ h)))
  · exact h1.mul (h1.mul ((hq 2 two_pos h1 hpos).sub (hq 1 one_pos h1 hpos)))

/-- The solutions of the equation for `k`. -/
private lemma exists_eq_of_cocycle (hc : ContinuousOn k (Ioi 0))
    (h : ∀ b c, 0 < b → 0 < c →
      k b + (1 + b) * k (c / (1 + b)) = k (b + c) + b * k (c / b))
    (hsymm : ∀ s, 0 < s → k s = s * k (1 / s)) :
    ∃ κ, ∀ s, 0 < s → k s = κ * ((1 + s) * log (1 + s) - s * log s) := by
  have hk := contDiffOn_of_cocycle hc h
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hk
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt k (deriv k s) s :=
    (hk.1.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  -- the derivative in `c`
  have hder (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
      deriv k (c / (1 + b)) = deriv k (b + c) + deriv k (c / b) := by
    have hb' : 0 < 1 + b := by positivity
    have e1 : HasDerivAt (fun c ↦ k b + (1 + b) * k (c / (1 + b)))
        ((1 + b) * (deriv k (c / (1 + b)) * (1 / (1 + b)))) c :=
      (((hd _ (div_pos hc hb')).comp c ((hasDerivAt_id c).div_const _)).const_mul _).const_add _
    have e2 : HasDerivAt (fun c ↦ k (b + c) + b * k (c / b))
        (deriv k (b + c) * 1 + b * (deriv k (c / b) * (1 / b))) c :=
      ((hd _ (add_pos hb hc)).comp c ((hasDerivAt_id c).const_add _)).add
        (((hd _ (div_pos hc hb)).comp c ((hasDerivAt_id c).div_const _)).const_mul _)
    have e3 := e1.unique (e2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hc) fun c hc ↦ h b c hb hc))
    field_simp at e3
    linarith
  obtain ⟨κ, hκ⟩ := exists_eq_mul_log_of_mul (L := fun x ↦ deriv k (1 / (x - 1)))
    ((contDiffOn_zero.1 hk.2.2).comp
      (continuousOn_const.div (by fun_prop) fun x (hx : 1 < x) ↦ (sub_pos.2 hx).ne')
      fun x (hx : 1 < x) ↦ one_div_pos.2 (sub_pos.2 hx)) fun x y hx hy ↦ by
    -- `x = (b + c) / c`, `y = (1 + b + c) / (b + c)`
    have hx0 : 0 < x - 1 := sub_pos.2 hx
    have hy0 : 0 < y - 1 := sub_pos.2 hy
    have hxy : 0 < x * y - 1 := by nlinarith
    have hx1 : 0 < x := by linarith
    have := hder ((x - 1) / (x * (y - 1))) (1 / (x * (y - 1))) (by positivity) (by positivity)
    have a1 : 1 / (x * (y - 1)) / (1 + (x - 1) / (x * (y - 1))) = 1 / (x * y - 1) := by
      have : 1 + (x - 1) / (x * (y - 1)) = (x * y - 1) / (x * (y - 1)) := by
        field_simp; ring
      rw [this]; field_simp
    have a2 : (x - 1) / (x * (y - 1)) + 1 / (x * (y - 1)) = 1 / (y - 1) := by
      field_simp; ring
    have a3 : 1 / (x * (y - 1)) / ((x - 1) / (x * (y - 1))) = 1 / (x - 1) := by field_simp
    rw [a1, a2, a3] at this
    linarith
  have hκ' (s : ℝ) (hs : 0 < s) : deriv k s = κ * (log (1 + s) - log s) := by
    have h1 : 1 < 1 + 1 / s := by linarith [one_div_pos.2 hs]
    have := hκ _ h1
    rw [add_sub_cancel_left, one_div_one_div] at this
    rw [this, show 1 + 1 / s = (1 + s) / s by field_simp; ring, log_div (by positivity) hs.ne']
  -- `k` minus the claimed function is constant
  set D : ℝ → ℝ := fun s ↦ k s - κ * ((1 + s) * log (1 + s) - s * log s)
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt D 0 s := by
    have hs' : 1 + s ≠ 0 := by positivity
    have e1 : HasDerivAt (fun s ↦ 1 + s) 1 s := (hasDerivAt_id s).const_add 1
    have := (hd s hs).sub (((e1.mul (e1.log hs')).sub
      ((hasDerivAt_id s).mul (hasDerivAt_log hs.ne'))).const_mul κ)
    refine this.congr_deriv ?_
    rw [hκ' s hs]
    simp only [id]
    field_simp
    ring
  have hDc (s : ℝ) (hs : 0 < s) : D s = D 2 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hD s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hD s hs).deriv) hs (two_pos (α := ℝ))
  have hD0 : D 2 = 0 := by
    have e1 := hDc (1 / 2) (by norm_num)
    have e2 := hsymm 2 two_pos
    have e3 : log (1 + 1 / 2) = log 3 - log 2 := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have e4 : log (1 / 2) = - log 2 := by rw [one_div, log_inv]
    simp only [D, e3, e4] at e1 ⊢
    norm_num at e1 e2 ⊢
    linarith
  exact ⟨κ, fun s hs ↦ sub_eq_zero.1 ((hDc s hs).trans hD0)⟩

end Cocycle

/-- **The fundamental equation of information.** A continuous function on `(0, 1)` that is
symmetric under `x ↦ 1 - x` and satisfies
`f x + (1 - x) f (y / (1 - x)) = f y + (1 - y) f (x / (1 - y))` is a multiple of the binary
entropy. -/
theorem exists_eq_mul_binEntropy {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo 0 1))
    (hsymm : ∀ x ∈ Ioo (0 : ℝ) 1, f (1 - x) = f x)
    (h : ∀ x y, 0 < x → 0 < y → x + y < 1 →
      f x + (1 - x) * f (y / (1 - x)) = f y + (1 - y) * f (x / (1 - y))) :
    ∃ κ, ∀ x ∈ Ioo (0 : ℝ) 1, f x = κ * binEntropy x := by
  have hmem (s : ℝ) (hs : 0 < s) : 1 / (1 + s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  obtain ⟨κ, hκ⟩ := exists_eq_of_cocycle (k := fun s ↦ (1 + s) * f (1 / (1 + s)))
    (ContinuousOn.mul (by fun_prop) (hc.comp
      (continuousOn_const.div (by fun_prop) fun s (hs : 0 < s) ↦ by positivity) hmem))
    (fun b c hb hc ↦ by
      have hT : 0 < 1 + b + c := by positivity
      have e := h (c / (1 + b + c)) (1 / (1 + b + c)) (by positivity) (by positivity)
        (by rw [← add_div, div_lt_one hT]; linarith)
      have a1 : 1 - c / (1 + b + c) = (1 + b) / (1 + b + c) := by field_simp; ring
      have a2 : 1 - 1 / (1 + b + c) = (b + c) / (1 + b + c) := by field_simp; ring
      have a3 : 1 / (1 + b + c) / ((1 + b) / (1 + b + c)) = 1 / (1 + b) := by field_simp
      have a4 : c / (1 + b + c) / ((b + c) / (1 + b + c)) = c / (b + c) := by field_simp
      have s1 := hsymm (c / (1 + b + c)) ⟨by positivity, (div_lt_one hT).2 (by linarith)⟩
      have s2 := hsymm (c / (b + c))
        ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
      rw [a1] at s1
      rw [show 1 - c / (b + c) = b / (b + c) by field_simp; ring] at s2
      rw [a1, a2, a3, a4, ← s1, ← s2] at e
      have b1 : 1 / (1 + c / (1 + b)) = (1 + b) / (1 + b + c) := by field_simp
      have b2 : 1 / (1 + c / b) = b / (b + c) := by field_simp
      have b3 : 1 / (1 + (b + c)) = 1 / (1 + b + c) := by rw [add_assoc]
      simp only [b1, b2, b3]
      field_simp at e ⊢
      linarith)
    (fun s hs ↦ by
      have e := hsymm (1 / (1 + s)) (hmem s hs)
      rw [show 1 - 1 / (1 + s) = s / (1 + s) by field_simp; ring] at e
      have b1 : 1 / (1 + 1 / s) = s / (1 + s) := by field_simp; ring
      simp only [b1, e]
      field_simp
      ring)
  refine ⟨κ, fun x hx ↦ ?_⟩
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have e := hκ ((1 - x) / x) (by positivity)
  have a1 : 1 + (1 - x) / x = 1 / x := by field_simp; ring
  simp only [a1, one_div_one_div] at e
  rw [log_div hx1.ne' hx0.ne', one_div, log_inv] at e
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  field_simp at e
  linarith

end Real
