/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear extension of an affine function on a convex set

Let `K` be a convex subset of a real vector space `E` such that every ray from the origin meets `K`
at most once. An affine function `f` on `K` is then the restriction of a linear function on `E`. An
example are the density operators in the space of bounded operators, where `a ρ = b σ` gives `a = b`
by taking traces.

## Main results

* `Convex.exists_linearMap_eq`: the linear extension.
-/

@[expose] public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {f : E → ℝ}

/-- A nonnegative combination of two points `(x, f x)` of the graph of an affine function on a
convex set is a multiple of such a point. -/
private lemma exists_smul_prodMk_eq (hK : Convex ℝ K)
    (hf : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) :
    ∃ z ∈ K, (a + b) • (z, f z) = a • (x, f x) + b • (y, f y) := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    exact ⟨x, hx, by simp⟩
  · have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self h0.ne']
    have ha' : 0 ≤ a / (a + b) := by positivity
    have hb' : 0 ≤ b / (a + b) := by positivity
    refine ⟨_, hK hx hy ha' hb' h1, ?_⟩
    rw [hf x hx y hy _ _ ha' hb' h1]
    ext
    · simp [smul_smul, mul_div_cancel₀ _ h0.ne']
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      field_simp

/-- **Linear extension.** An affine function on a convex set that meets every ray from the origin
at most once is the restriction of a linear function. -/
theorem Convex.exists_linearMap_eq (hK : Convex ℝ K)
    (hray : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x = b • y → a = b)
    (hf : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ x ∈ K, g x = f x := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  set M : Submodule ℝ (E × ℝ) := Submodule.span ℝ ((fun x => (x, f x)) '' K)
  -- every element of the span is a difference of two multiples of points of the graph
  have key : ∀ z ∈ M, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∃ x ∈ K, ∃ y ∈ K,
      z = a • (x, f x) - b • (y, f y) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨1, 0, zero_le_one, le_rfl, x, hx, x, hx, by simp⟩
    | zero => exact ⟨0, 0, le_rfl, le_rfl, x₀, hx₀, x₀, hx₀, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, b, ha, hb, x, hx, y, hy, rfl⟩ := hz
      obtain ⟨c, d, hc, hd, u, hu, v, hv, rfl⟩ := hw
      obtain ⟨p, hp, hp'⟩ := exists_smul_prodMk_eq hK hf ha hc hx hu
      obtain ⟨q, hq, hq'⟩ := exists_smul_prodMk_eq hK hf hb hd hy hv
      exact ⟨a + c, b + d, by positivity, by positivity, p, hp, q, hq, by
        rw [hp', hq', add_sub_add_comm]⟩
    | smul c z _ hz =>
      obtain ⟨a, b, ha, hb, x, hx, y, hy, rfl⟩ := hz
      rcases le_total 0 c with hc | hc
      · exact ⟨c * a, c * b, by positivity, by positivity, x, hx, y, hy, by
          rw [smul_sub, smul_smul, smul_smul]⟩
      · exact ⟨-c * b, -c * a, mul_nonneg (neg_nonneg.2 hc) hb, mul_nonneg (neg_nonneg.2 hc) ha,
          y, hy, x, hx, by
            rw [smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_smul,
              neg_sub_neg]⟩
  -- so the span is the graph of a function
  have hM : ∀ z ∈ M, z.1 = 0 → z.2 = 0 := by
    rintro z hz hz0
    obtain ⟨a, b, ha, hb, x, hx, y, hy, rfl⟩ := key z hz
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at hz0 ⊢
    have hxy := sub_eq_zero.1 hz0
    obtain rfl := hray x hx y hy a b ha hb hxy
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [smul_right_injective E ha.ne' hxy, sub_self]
  obtain ⟨g, hg⟩ := M.toLinearPMap.toFun.exists_extend
  refine ⟨g, fun x hx => ?_⟩
  have h1 : (x, f x) ∈ M.toLinearPMap.graph := by
    rw [Submodule.toLinearPMap_graph_eq M hM]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 h1
  have h2 := LinearMap.congr_fun hg y
  simp only at hy hy'
  rw [← hy', ← hy]
  exact h2
