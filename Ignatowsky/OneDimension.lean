/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ignatowsky's transformation in one space dimension

Transformations of `(t, x)` between frames in relative motion along one axis, as in
S. S. Stepanov, *On simplified axiomatic foundations of special relativity* (2010), §4. In one
dimension the inverse transformation is assumed to have the velocity `-v` (reciprocity); in space
dimension at least three this is not needed, see `Ignatowsky.KinematicalGroup`.

## Main results

* `exists_const`: closure under composition, reciprocity and symmetry under reflection give one
  constant `K ≥ 0` with `σ v = K v` and `γ v = 1 / √(1 - K v²)`. No continuity is assumed, and the
  set of velocities is arbitrary.
* `const_eq_zero_of_absolute_time`, `const_eq_of_invariant_speed`: absolute time gives `K = 0`
  (Galilei), an invariant speed `c` gives `K = 1 / c²` (Lorentz).
* `inverse_of_even`: with two frames only, `K` may be any even function of `v`. This is the gap in
  K. M. Browne, *Classical and special relativity in four steps* (2018), Step 2.
* `exists_without_reflection`: without the symmetry under reflection the theorem is false.
-/

@[expose] public section

open Matrix

namespace Ignatowsky.OneDimension

/-- The transformation `x' = γ (x - v t)`, `t' = γ (t - σ x)`, acting on `(t, x)`. -/
def boost (γ σ : ℝ → ℝ) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ v, -(γ v * σ v); -(γ v * v), γ v]

/-- The transformations between frames with relative velocities in `V`. -/
structure IsRelative (V : Set ℝ) (γ σ : ℝ → ℝ) : Prop where
  /-- Time is not reversed. -/
  pos : ∀ v ∈ V, 0 < γ v
  neg_mem : ∀ v ∈ V, -v ∈ V
  /-- Relativity: two transformations compose to a third. -/
  comp : ∀ u ∈ V, ∀ v ∈ V, ∃ w ∈ V, boost γ σ v * boost γ σ u = boost γ σ w
  /-- Relativity and reciprocity: the inverse belongs to the velocity `-v`. -/
  inv : ∀ v ∈ V, boost γ σ (-v) * boost γ σ v = 1

/-- Isotropy: reflecting space reverses the velocity. -/
def IsReflectionSymmetric (V : Set ℝ) (γ σ : ℝ → ℝ) : Prop :=
  ∀ v ∈ V, boost γ σ (-v) = !![1, 0; 0, -1] * boost γ σ v * !![1, 0; 0, -1]

/-- **Ignatowsky's theorem** in one space dimension. -/
theorem exists_const {V : Set ℝ} {γ σ : ℝ → ℝ} (h : IsRelative V γ σ)
    (refl : IsReflectionSymmetric V γ σ) (nt : ∃ v ∈ V, v ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ V, K * v ^ 2 < 1 ∧ σ v = K * v ∧ γ v = 1 / √(1 - K * v ^ 2) := by
  obtain ⟨pos, neg, comp, inv⟩ := h
  have hc : ∀ u ∈ V, ∀ v ∈ V, ∃ w ∈ V, γ w = γ v * γ u * (1 + σ v * u) ∧
      γ w = γ v * γ u * (1 + v * σ u) ∧ γ w * w = γ v * γ u * (u + v) := by
    intro u hu v hv
    obtain ⟨w, hw, h⟩ := comp u hu v hv
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h10
    exact ⟨w, hw, by linarith, by linarith, by linarith⟩
  have hσ : ∀ u ∈ V, ∀ v ∈ V, σ v * u = v * σ u := by
    intro u hu v hv
    obtain ⟨w, -, h1, h2, -⟩ := hc u hu v hv
    have : γ v * γ u ≠ 0 := (mul_pos (pos v hv) (pos u hu)).ne'
    have := mul_left_cancel₀ this (h1.symm.trans h2)
    linarith
  obtain ⟨a, ha, ha0⟩ := nt
  have hK : ∀ v ∈ V, σ v = σ a / a * v := by
    intro v hv
    have := hσ a ha v hv
    field_simp
    linarith
  set K := σ a / a with hKdef
  have hγ : ∀ v ∈ V, γ v ^ 2 * (1 - K * v ^ 2) = 1 := by
    intro v hv
    have h := congrFun (congrFun (inv v hv) 0) 0
    have h' := congrFun (congrFun (refl v hv) 0) 0
    have h2 := hK _ (neg v hv)
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two] at h h'
    rw [h', h2] at h
    linarith
  refine ⟨K, ?_, fun v hv => ?_⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨b, hb, hb0⟩ : ∃ b ∈ V, 0 < b := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · exact ⟨-a, neg a ha, by linarith⟩
      · exact ⟨a, ha, h⟩
    have key : ∀ u ∈ V, 0 ≤ u → 0 < 1 + K * b * u ∧ ∃ w ∈ V, u + b ≤ w := by
      intro u hu hu0
      obtain ⟨w, hw, h1, -, h3⟩ := hc u hu b hb
      rw [hK b hb] at h1
      have hp := mul_pos (pos b hb) (pos u hu)
      have hd : 0 < 1 + K * b * u := by
        have := pos w hw
        rw [h1] at this
        exact (pos_iff_pos_of_mul_pos this).mp hp
      refine ⟨hd, w, hw, ?_⟩
      have e : (1 + K * b * u) * w = u + b := by
        rw [h1] at h3
        exact mul_left_cancel₀ hp.ne' (by linarith)
      have hw0 : 0 < w := by
        by_contra hh
        push Not at hh
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hneg.le) hb0.le) (mul_nonneg hu0 hw0.le)]
    have it : ∀ n : ℕ, ∃ u ∈ V, (n + 1 : ℝ) * b ≤ u := by
      intro n
      induction n with
      | zero => exact ⟨b, hb, by simp⟩
      | succ n ih =>
        obtain ⟨u, hu, hle⟩ := ih
        obtain ⟨-, w, hw, h⟩ := key u hu (le_trans (by positivity) hle)
        exact ⟨w, hw, by push_cast; linarith⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-K * b * b))
    obtain ⟨u, hu, hle⟩ := it n
    have h1 := (key u hu (le_trans (by positivity) hle)).1
    have hq : 0 < -K * b * b := by have := neg_pos.mpr hneg; positivity
    rw [div_lt_iff₀ hq] at hn
    have : (-K * b) * ((n + 1 : ℝ) * b) ≤ (-K * b) * u :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (neg_nonneg.mpr hneg.le) hb0.le)
    nlinarith
  · have h := hγ v hv
    have hg := pos v hv
    have hd : 0 < 1 - K * v ^ 2 := by
      have : 0 < γ v ^ 2 * (1 - K * v ^ 2) := by rw [h]; exact one_pos
      exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
    refine ⟨by linarith, hK v hv, ?_⟩
    rw [eq_div_iff (Real.sqrt_pos.mpr hd).ne']
    have : (γ v * √(1 - K * v ^ 2)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hd.le, h]
    nlinarith [mul_pos hg (Real.sqrt_pos.mpr hd)]

/-- If simultaneity is absolute for one nonzero velocity, then `K = 0`. -/
theorem const_eq_zero_of_absolute_time {K v : ℝ} (hv : v ≠ 0) {σ : ℝ → ℝ} (hσ : σ v = K * v)
    (h : σ v = 0) : K = 0 :=
  (mul_eq_zero.1 (hσ.symm.trans h)).resolve_right hv

/-- If the speed `c` is invariant under one transformation with nonzero velocity, then
`K = 1 / c²`. -/
theorem const_eq_of_invariant_speed {K v c s : ℝ} (hv : v ≠ 0) {γ σ : ℝ → ℝ} (hγ : γ v ≠ 0)
    (hσ : σ v = K * v) (h : boost γ σ v *ᵥ ![1, c] = s • ![1, c]) : K = 1 / c ^ 2 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hσ] at h0 h1
  have h2 : γ v * v * (K * c ^ 2 - 1) = 0 := by rw [← h0] at h1; linear_combination h1
  have h3 : K * c ^ 2 = 1 := by
    linarith [(mul_eq_zero.1 h2).resolve_left (mul_ne_zero hγ hv)]
  have hc : c ≠ 0 := by rintro rfl; simp at h3
  rw [eq_div_iff (pow_ne_zero 2 hc), h3]

/-- For any even function `n`, the transformation with `σ v = n(v) v` has an inverse of the same
form with the velocity `-v`. So two frames do not show that `n` is constant. -/
theorem inverse_of_even (n : ℝ → ℝ) (hn : ∀ v, n (-v) = n v) (v : ℝ) (hv : n v * v ^ 2 < 1) :
    boost (fun v => 1 / √(1 - n v * v ^ 2)) (fun v => n v * v) (-v) *
      boost (fun v => 1 / √(1 - n v * v ^ 2)) (fun v => n v * v) v = 1 := by
  have hd : 0 < 1 - n v * v ^ 2 := by linarith
  have hs := Real.sq_sqrt hd.le
  have h0 := (Real.sqrt_pos.mpr hd).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two, hn] <;> field_simp <;> nlinarith

/-- The transformations `x' = eᵛ (x - v t)`, `t' = eᵛ t` satisfy everything except the symmetry
under reflection, and are not of Ignatowsky's form. -/
theorem exists_without_reflection : ∃ γ σ : ℝ → ℝ, IsRelative Set.univ γ σ ∧
    ¬ ∃ K : ℝ, ∀ v, γ v = 1 / √(1 - K * v ^ 2) := by
  refine ⟨Real.exp, fun _ => 0, ⟨fun v _ => Real.exp_pos v, fun _ _ => trivial, fun u _ v _ =>
    ⟨u + v, trivial, ?_⟩, fun v _ => ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boost, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boost, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    ring
  · rintro ⟨K, hK⟩
    have h1 := hK 1
    have h2 := hK (-1)
    rw [show ((-1 : ℝ)) ^ 2 = 1 ^ 2 by norm_num, ← h1] at h2
    have := Real.exp_injective h2
    norm_num at this

end Ignatowsky.OneDimension
