/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Combinatorics.Enumerative.FinsuppCount
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Annihilation and creation operators in the occupation number representation

Let `ι` be a set of modes. An occupation number is a finitely supported function `n : ι →₀ ℕ`, and a
state of the symmetric Fock space over `ℓ²(ι)` is given by its amplitudes `ψ : (ι →₀ ℕ) → ℂ` in the
basis of the occupation numbers. This file studies the annihilation and creation operators of a
one-particle state `f : ι → ℂ` on such amplitudes,

`(a(f) ψ)(n) = ∑ⱼ conj (fⱼ) √(nⱼ + 1) ψ(n + δⱼ)`, `(a†(f) ψ)(n) = ∑_{j ∈ supp n} fⱼ √nⱼ ψ(n - δⱼ)`.

They are unbounded on `ℓ²(ι →₀ ℕ)`. Here they are defined on all functions, and the statements are
estimates and identities for weighted `ℓ²` sums in `[0, ∞]`. The value `∑ⱼ nⱼ gⱼ` of the second
quantization `dΓ(g)` of a diagonal one-particle operator `g` is `Finsupp.weight g n`, and the number
of particles `∑ⱼ nⱼ` is `Finsupp.degree n`.

## Main definitions

* `Occupation.annihilate f ψ`, `Occupation.create f ψ`.

## Main results

* `Occupation.tsum_add_single`: the change of variables `m = n + δⱼ` in sums over `n` and `j`;
* `Occupation.tsum_annihilate_le`: `‖w a(f) ψ‖² ≤ (∑ⱼ |fⱼ|² / gⱼ) ∑ₘ w(m)² dΓ(g)(m) |ψ(m)|²` for a
  monotone weight `w`;
* `Occupation.tsum_create_le`: `‖w a†(f) ψ‖² ≤ (∑ⱼ vⱼ |fⱼ|²) ∑ₘ w(m) (N(m) + 1) |ψ(m)|²`, if
  `w(m + δⱼ) ≤ vⱼ w(m)`;
* `Occupation.annihilate_create_sub`: `a(f) a†(g) ψ - a†(g) a(f) ψ = ⟨f, g⟩ ψ`;
* `Occupation.tsum_conj_annihilate_mul`: `⟨a(f) φ, ψ⟩ = ⟨φ, a†(f) ψ⟩`.
-/

open Finsupp
open scoped ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace Occupation

variable {ι : Type*}

variable {g : ι → ℝ}

lemma single_le_iff_ne_zero {n : ι →₀ ℕ} {j : ι} : single j 1 ≤ n ↔ n j ≠ 0 := by
  rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]

lemma sub_single_add {n : ι →₀ ℕ} {j : ι} (h : n j ≠ 0) : n - single j 1 + single j 1 = n :=
  tsub_add_cancel_of_le (single_le_iff_ne_zero.2 h)

/-- The map `(n, j) ↦ (n + δⱼ, j)`. -/
def shiftPair (p : (ι →₀ ℕ) × ι) : (ι →₀ ℕ) × ι := (p.1 + single p.2 1, p.2)

lemma shiftPair_injective : Function.Injective (shiftPair (ι := ι)) := by
  rintro ⟨n, j⟩ ⟨m, k⟩ h
  obtain rfl : j = k := congrArg Prod.snd h
  have h1 : n + single j 1 = m + single j 1 := congrArg Prod.fst h
  exact Prod.ext (add_right_cancel h1) rfl

lemma mem_range_shiftPair {p : (ι →₀ ℕ) × ι} (h : p.1 p.2 ≠ 0) :
    p ∈ Set.range (shiftPair (ι := ι)) :=
  ⟨(p.1 - single p.2 1, p.2), Prod.ext (sub_single_add h) rfl⟩

/-- **Change of variables** `m = n + δⱼ`. -/
theorem tsum_add_single (F : (ι →₀ ℕ) → ι → ℝ≥0∞) (hF : ∀ m j, m j = 0 → F m j = 0) :
    ∑' n, ∑' j, F (n + single j 1) j = ∑' m, ∑' j, F m j := by
  have h1 := shiftPair_injective.tsum_eq (f := fun p : (ι →₀ ℕ) × ι => F p.1 p.2) fun p hp =>
    mem_range_shiftPair fun h => hp (hF _ _ h)
  rw [tsum_prod (f := F)] at h1
  rw [← h1]
  exact (tsum_prod (f := fun (n : ι →₀ ℕ) j => F (n + single j 1) j)).symm

/-- The annihilation operator `a(f)`, on amplitudes. -/
def annihilate (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) : ℂ :=
  ∑' j, conj (f j) * (√((n j : ℝ) + 1) * ψ (n + single j 1))

/-- The creation operator `a†(f)`, on amplitudes. -/
def create (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) : ℂ :=
  ∑ j ∈ n.support, f j * (√(n j : ℝ) * ψ (n - single j 1))

lemma create_eq_sum (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) {n : ι →₀ ℕ} {s : Finset ι}
    (hs : n.support ⊆ s) :
    create f ψ n = ∑ j ∈ s, f j * (√(n j : ℝ) * ψ (n - single j 1)) :=
  Finset.sum_subset hs fun j _ hj => by
    rw [Finsupp.notMem_support_iff.1 hj]
    simp

lemma create_eq_tsum (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) (n : ι →₀ ℕ) :
    create f ψ n = ∑' j, f j * (√(n j : ℝ) * ψ (n - single j 1)) :=
  (tsum_eq_sum fun j hj => by
    rw [Finsupp.notMem_support_iff.1 hj]
    simp).symm

/-! ### Estimates -/

lemma enorm_sqrt_sq {r : ℝ} (hr : 0 ≤ r) : ‖((√r : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hr]

/-- The Cauchy–Schwarz inequality for sums in `[0, ∞]`. -/
lemma sq_tsum_mul_le {β : Type*} (u v : β → ℝ≥0∞) :
    (∑' j, u j * v j) ^ 2 ≤ (∑' j, u j ^ 2) * ∑' j, v j ^ 2 := by
  have key : ∑' j, u j * v j ≤ ((∑' j, u j ^ 2) * ∑' j, v j ^ 2) ^ (1 / 2 : ℝ) := by
    rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_Lp_mul_Lq s u v Real.HolderConjugate.two_two).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [ENNReal.rpow_ofNat]
    gcongr <;> exact sum_le_tsum s
  refine (pow_le_pow_left' key 2).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The bound for `a(f)`.** For a weight `w` with `w(n) ≤ w(n + δⱼ)` and numbers `gⱼ > 0`,
`∑ₙ w(n) |(a(f) ψ)(n)|² ≤ (∑ⱼ |fⱼ|² / gⱼ) ∑ₘ w(m) dΓ(g)(m) |ψ(m)|²`. -/
theorem tsum_annihilate_le (hg : ∀ j, 0 < g j) (w : (ι →₀ ℕ) → ℝ≥0∞)
    (hw : ∀ n j, w n ≤ w (n + single j 1)) (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' n, w n * ‖annihilate f ψ n‖ₑ ^ 2 ≤ (∑' j, ENNReal.ofReal (g j)⁻¹ * ‖f j‖ₑ ^ 2) *
      ∑' m, w m * (ENNReal.ofReal (weight g m) * ‖ψ m‖ₑ ^ 2) := by
  set A := ∑' j, ENNReal.ofReal (g j)⁻¹ * ‖f j‖ₑ ^ 2
  have h1 : ∀ n, ‖annihilate f ψ n‖ₑ ^ 2 ≤
      A * ∑' j, ENNReal.ofReal (((n j : ℝ) + 1) * g j) * ‖ψ (n + single j 1)‖ₑ ^ 2 := fun n => by
    refine (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans ?_
    have h2 : ∀ j, ‖conj (f j) * (√((n j : ℝ) + 1) * ψ (n + single j 1))‖ₑ =
        (‖((√(g j)⁻¹ : ℝ) : ℂ)‖ₑ * ‖f j‖ₑ) *
          (‖((√(((n j : ℝ) + 1) * g j) : ℝ) : ℂ)‖ₑ * ‖ψ (n + single j 1)‖ₑ) := fun j => by
      have h3 : √((n j : ℝ) + 1) = √(g j)⁻¹ * √(((n j : ℝ) + 1) * g j) := by
        rw [← Real.sqrt_mul (inv_nonneg.2 (hg j).le)]
        congr 1
        field_simp [(hg j).ne']
      rw [h3, Complex.ofReal_mul, eNorm_mul, eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
      ring
    simp only [h2]
    refine (sq_tsum_mul_le _ _).trans (le_of_eq ?_)
    simp only [mul_pow, A]
    congr 1
    · exact tsum_congr fun j => by rw [enorm_sqrt_sq (inv_nonneg.2 (hg j).le)]
    · exact tsum_congr fun j => by rw [enorm_sqrt_sq (mul_nonneg (by positivity) (hg j).le)]
  calc ∑' n, w n * ‖annihilate f ψ n‖ₑ ^ 2
      ≤ ∑' n, A * ∑' j, w (n + single j 1) *
          (ENNReal.ofReal (((n + single j 1 : ι →₀ ℕ) j : ℝ) * g j) *
            ‖ψ (n + single j 1)‖ₑ ^ 2) := by
        refine tsum_le_tsum fun n => ?_
        refine (mul_le_mul_right (h1 n) _).trans ?_
        rw [mul_left_comm, ← ENNReal.tsum_mul_left]
        refine mul_le_mul_right (tsum_le_tsum fun j => ?_) _
        have h4 : ((n + single j 1 : ι →₀ ℕ) j : ℝ) = (n j : ℝ) + 1 := by simp
        simp only [h4]
        exact mul_le_mul_left (hw n j) _
    _ = A * ∑' m, ∑' j, w m * (ENNReal.ofReal ((m j : ℝ) * g j) * ‖ψ m‖ₑ ^ 2) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_add_single (fun m j => w m * (ENNReal.ofReal ((m j : ℝ) * g j) * ‖ψ m‖ₑ ^ 2))
          fun m j h => by simp [h]
    _ = _ := by
        congr 1
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        congr 2
        rw [tsum_eq_sum (s := m.support) fun j hj => by
          rw [Finsupp.notMem_support_iff.1 hj]; simp]
        rw [weight_eq_sum_support, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (hg j).le]

/-- **The bound for `a†(f)`.** For a weight `w` with `w(m + δⱼ) ≤ vⱼ w(m)`,
`∑ₙ w(n) |(a†(f) ψ)(n)|² ≤ (∑ⱼ vⱼ |fⱼ|²) ∑ₘ w(m) (N(m) + 1) |ψ(m)|²`, where `N(m) = ∑ⱼ mⱼ`. -/
theorem tsum_create_le (w : (ι →₀ ℕ) → ℝ≥0∞) (v : ι → ℝ≥0∞)
    (hw : ∀ m j, w (m + single j 1) ≤ v j * w m) (f : ι → ℂ) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' n, w n * ‖create f ψ n‖ₑ ^ 2 ≤ (∑' j, v j * ‖f j‖ₑ ^ 2) *
      ∑' m, w m * (((m.degree : ℝ≥0∞) + 1) * ‖ψ m‖ₑ ^ 2) := by
  have h1 : ∀ n : ι →₀ ℕ, ‖create f ψ n‖ₑ ^ 2 ≤ n.degree *
      ∑' j, if n j = 0 then 0 else ‖f j‖ₑ ^ 2 * ‖ψ (n - single j 1)‖ₑ ^ 2 := fun n => by
    rw [create_eq_tsum]
    refine (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans ?_
    have h2 : ∀ j, ‖f j * (√(n j : ℝ) * ψ (n - single j 1))‖ₑ = ‖((√(n j : ℝ) : ℝ) : ℂ)‖ₑ *
        (if n j = 0 then 0 else ‖f j‖ₑ * ‖ψ (n - single j 1)‖ₑ) := fun j => by
      split_ifs with h
      · simp [h]
      · rw [eNorm_mul, eNorm_mul]
        ring
    simp only [h2]
    refine (sq_tsum_mul_le _ _).trans (le_of_eq ?_)
    congr 1
    · simp only [enorm_sqrt_sq (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [tsum_eq_sum (s := n.support) fun j hj => by
        rw [Finsupp.notMem_support_iff.1 hj]; simp]
      rw [Finsupp.degree_apply, Nat.cast_sum]
    · refine tsum_congr fun j => ?_
      split_ifs with h
      · simp
      · rw [mul_pow]
  let F : (ι →₀ ℕ) → ι → ℝ≥0∞ := fun n j =>
    if n j = 0 then 0 else w n * (n.degree * (‖f j‖ₑ ^ 2 * ‖ψ (n - single j 1)‖ₑ ^ 2))
  calc ∑' n, w n * ‖create f ψ n‖ₑ ^ 2 ≤ ∑' n, ∑' j, F n j := by
        refine tsum_le_tsum fun n => (mul_le_mul_right (h1 n) _).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        simp only [F]
        split_ifs <;> simp
    _ = ∑' m, ∑' j, F (m + single j 1) j :=
        (tsum_add_single F fun m j h => by simp only [F, ite_eq_left h]).symm
    _ ≤ ∑' m, ∑' j, v j * ‖f j‖ₑ ^ 2 * (w m * (((m.degree : ℝ≥0∞) + 1) * ‖ψ m‖ₑ ^ 2)) := by
        refine tsum_le_tsum fun m => tsum_le_tsum fun j => ?_
        have h3 : (m + single j 1 : ι →₀ ℕ) j ≠ 0 := by simp
        have h4 : ((m + single j 1).degree : ℝ≥0∞) = m.degree + 1 := by
          rw [map_add, Finsupp.degree_single]
          push_cast
          rfl
        simp only [F, ite_eq_right h3, h4, add_tsub_cancel_right]
        refine (mul_le_mul_left (hw m j) _).trans (le_of_eq ?_)
        ring
    _ = _ := by
        simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

/-! ### Summability -/

/-- `∑ₙ ∑ⱼ (nⱼ + 1) |ψ(n + δⱼ)|² = ∑ₘ N(m) |ψ(m)|²`. -/
lemma tsum_sqrt_mul_add_single (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' n, ∑' j, ‖(√((n j : ℝ) + 1) : ℂ) * ψ (n + single j 1)‖ₑ ^ 2 =
      ∑' m, (m.degree : ℝ≥0∞) * ‖ψ m‖ₑ ^ 2 := by
  have h1 : ∀ (n : ι →₀ ℕ) j, ‖(√((n j : ℝ) + 1) : ℂ) * ψ (n + single j 1)‖ₑ ^ 2 =
      ((n + single j 1 : ι →₀ ℕ) j : ℝ≥0∞) * ‖ψ (n + single j 1)‖ₑ ^ 2 := fun n j => by
    rw [eNorm_mul, mul_pow, enorm_sqrt_sq (by positivity)]
    congr 1
    rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
    simp
  simp only [h1]
  rw [tsum_add_single (fun m j => (m j : ℝ≥0∞) * ‖ψ m‖ₑ ^ 2) fun m j h => by simp [h]]
  refine tsum_congr fun m => ?_
  rw [ENNReal.tsum_mul_right, tsum_eq_sum (s := m.support) fun j hj => by
    rw [Finsupp.notMem_support_iff.1 hj]; simp]
  rw [Finsupp.degree_apply, Nat.cast_sum]

variable {f f' : ι → ℂ} {φ ψ : (ι →₀ ℕ) → ℂ}

lemma summable_of_tsum_enorm_ne_top {β : Type*} {u : β → ℂ} (h : ∑' b, ‖u b‖ₑ ≠ ⊤) :
    Summable u := by
  refine Summable.of_norm ?_
  simpa only [toReal_eNorm] using ENNReal.summable_toReal h

lemma summable_mul_of_sq {β : Type*} {u v : β → ℂ} (hu : ∑' b, ‖u b‖ₑ ^ 2 ≠ ⊤)
    (hv : ∑' b, ‖v b‖ₑ ^ 2 ≠ ⊤) : Summable fun b => u b * v b := by
  refine summable_of_tsum_enorm_ne_top fun htop => ENNReal.mul_ne_top hu hv ?_
  have h := sq_tsum_mul_le (fun b => ‖u b‖ₑ) fun b => ‖v b‖ₑ
  simp only [eNorm_mul] at htop
  rw [htop, ENNReal.top_pow two_ne_zero] at h
  exact top_le_iff.1 h

lemma enorm_conj_sq (f : ι → ℂ) : (fun j => ‖conj (f j)‖ₑ ^ 2) = fun j => ‖f j‖ₑ ^ 2 :=
  funext fun j => by rw [RCLike.eNorm_conj]

/-- The sum that defines `(a(f) ψ)(n)` converges, if `f ∈ ℓ²` and `∑ₘ N(m) |ψ(m)|² < ∞`. -/
lemma summable_annihilate (hf : ∑' j, ‖f j‖ₑ ^ 2 ≠ ⊤)
    (hψ : ∑' m, (m.degree : ℝ≥0∞) * ‖ψ m‖ₑ ^ 2 ≠ ⊤) (n : ι →₀ ℕ) :
    Summable fun j => conj (f j) * (√((n j : ℝ) + 1) * ψ (n + single j 1)) := by
  refine summable_mul_of_sq (by rwa [enorm_conj_sq]) ?_
  rw [← tsum_sqrt_mul_add_single] at hψ
  exact _root_.ne_top_of_tsum_ne_top hψ n

/-! ### Identities -/

/-- **`a†(f)` is the adjoint of `a(f)`**: `⟨a(f) φ, ψ⟩ = ⟨φ, a†(f) ψ⟩`. -/
theorem tsum_conj_annihilate_mul (hf : ∑' j, ‖f j‖ₑ ^ 2 ≠ ⊤)
    (hφ : ∑' m, (m.degree : ℝ≥0∞) * ‖φ m‖ₑ ^ 2 ≠ ⊤) (hψ : ∑' m, ‖ψ m‖ₑ ^ 2 ≠ ⊤) :
    ∑' n, conj (annihilate f φ n) * ψ n = ∑' m, conj (φ m) * create f ψ m := by
  -- both sides are sums over pairs
  let G : (ι →₀ ℕ) × ι → ℂ := fun p =>
    conj (φ p.1) * (f p.2 * (√(p.1 p.2 : ℝ) * ψ (p.1 - single p.2 1)))
  have hG : ∀ p : (ι →₀ ℕ) × ι, G (shiftPair p) =
      conj ((√((p.1 p.2 : ℝ) + 1) : ℂ) * φ (p.1 + single p.2 1)) * (f p.2 * ψ p.1) := by
    rintro ⟨n, j⟩
    simp only [G, shiftPair, add_tsub_cancel_right, map_mul, Complex.conj_ofReal]
    have h1 : ((n + single j 1 : ι →₀ ℕ) j : ℝ) = (n j : ℝ) + 1 := by simp
    rw [h1]
    ring
  have hsupp : Function.support G ⊆ Set.range shiftPair := fun p hp =>
    mem_range_shiftPair fun h => hp (by simp [G, h])
  have hs1 : Summable (G ∘ shiftPair) := by
    simp only [Function.comp_def, hG]
    refine summable_mul_of_sq ?_ ?_
    · simp only [RCLike.eNorm_conj]
      rw [tsum_prod (f := fun (n : ι →₀ ℕ) j =>
        ‖(√((n j : ℝ) + 1) : ℂ) * φ (n + single j 1)‖ₑ ^ 2), tsum_sqrt_mul_add_single]
      exact hφ
    · simp only [eNorm_mul, mul_pow]
      rw [tsum_prod (f := fun (n : ι →₀ ℕ) j => ‖f j‖ₑ ^ 2 * ‖ψ n‖ₑ ^ 2)]
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top hf hψ
  have hs2 : Summable G := (shiftPair_injective.summable_iff fun p hp => by
    by_contra h
    exact hp (hsupp h)).1 hs1
  have h1 : ∑' p, G (shiftPair p) = ∑' p, G p := shiftPair_injective.tsum_eq hsupp
  rw [hs2.tsum_prod] at h1
  have h2 : ∑' p, G (shiftPair p) = ∑' n, ∑' j, G (shiftPair (n, j)) := hs1.tsum_prod
  rw [h2] at h1
  calc _ = ∑' n, ∑' j, G (shiftPair (n, j)) := tsum_congr fun n => by
        rw [annihilate, Complex.conj_tsum, ← tsum_mul_right]
        refine tsum_congr fun j => ?_
        rw [hG]
        simp only [map_mul, Complex.conj_conj]
        ring
    _ = ∑' m, ∑' j, G (m, j) := h1
    _ = _ := tsum_congr fun m => by rw [create_eq_tsum, ← tsum_mul_left]

/-- The commutation relation for one mode `j` of `a(f)`. -/
lemma sqrt_mul_create_add_single (n : ι →₀ ℕ) (j : ι) :
    √((n j : ℝ) + 1) * create f ψ (n + single j 1) =
      ∑ k ∈ n.support, f k * (√(n k : ℝ) *
        (√(((n - single k 1 : ι →₀ ℕ) j : ℝ) + 1) * ψ (n - single k 1 + single j 1))) +
          f j * ψ n := by
  classical
  set s := insert j n.support
  have hs : (n + single j 1).support ⊆ s := fun k hk => by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hk
    by_cases h : j = k
    · exact Finset.mem_insert.2 (.inl h.symm)
    · rw [Finsupp.single_eq_of_ne' h, add_zero] at hk
      exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 hk)
  rw [create_eq_sum f ψ hs, Finset.mul_sum]
  rw [Finset.sum_subset (Finset.subset_insert j n.support) fun k _ hk => by
    rw [Finsupp.notMem_support_iff.1 hk]; simp]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · have h1 : ((n + single j 1 : ι →₀ ℕ) j : ℝ) = (n j : ℝ) + 1 := by simp
    have h2 : (√((n j : ℝ) + 1) : ℂ) * √((n j : ℝ) + 1) = (n j : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    rw [h1, add_tsub_cancel_right]
    by_cases h : n j = 0
    · rw [h] at h2 ⊢
      simp
    · have h3 : (((n - single j 1 : ι →₀ ℕ) j : ℝ) + 1) = n j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)
        exact_mod_cast this
      have h4 : (√(n j : ℝ) : ℂ) * √(n j : ℝ) = n j := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast
        rfl
      rw [h3, sub_single_add h]
      linear_combination (f j * ψ n) * h2 - (f j * ψ n) * h4
  · intro k _ hkj
    have h1 : (n + single j 1 : ι →₀ ℕ) k = n k := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hkj, add_zero]
    have h2 : (n - single k 1 : ι →₀ ℕ) j = n j := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne' hkj, tsub_zero]
    rw [h1, h2]
    by_cases h : n k = 0
    · simp [h]
    · rw [tsub_add_eq_add_tsub (single_le_iff_ne_zero.2 h)]
      ring
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

/-- **The canonical commutation relations** `a(f') a†(f) ψ - a†(f) a(f') ψ = ⟨f', f⟩ ψ`. -/
theorem annihilate_create_sub (hf' : ∑' j, ‖f' j‖ₑ ^ 2 ≠ ⊤) (hf : ∑' j, ‖f j‖ₑ ^ 2 ≠ ⊤)
    (hψ : ∑' m, (m.degree : ℝ≥0∞) * ‖ψ m‖ₑ ^ 2 ≠ ⊤) (n : ι →₀ ℕ) :
    annihilate f' (create f ψ) n - create f (annihilate f' ψ) n =
      (∑' j, conj (f' j) * f j) * ψ n := by
  have hs1 : ∀ k ∈ n.support, Summable fun j => f k * (√(n k : ℝ) *
      (conj (f' j) * (√(((n - single k 1 : ι →₀ ℕ) j : ℝ) + 1) *
        ψ (n - single k 1 + single j 1)))) := fun k _ =>
    ((summable_annihilate hf' hψ (n - single k 1)).mul_left _).mul_left _
  have hs2 : Summable fun j => conj (f' j) * f j :=
    summable_mul_of_sq (by rwa [enorm_conj_sq]) hf
  have h1 : create f (annihilate f' ψ) n = ∑' j, ∑ k ∈ n.support, f k * (√(n k : ℝ) *
      (conj (f' j) * (√(((n - single k 1 : ι →₀ ℕ) j : ℝ) + 1) *
        ψ (n - single k 1 + single j 1)))) := by
    rw [Summable.tsum_finsetSum hs1]
    exact Finset.sum_congr rfl fun k _ => by rw [annihilate, tsum_mul_left, tsum_mul_left]
  rw [h1, sub_eq_iff_eq_add', ← tsum_mul_right, ← (summable_sum hs1).tsum_add (hs2.mul_right _)]
  refine tsum_congr fun j => ?_
  rw [sqrt_mul_create_add_single, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

/-- `dΓ(g) a†(f) ψ - a†(f) dΓ(g) ψ = a†(g f) ψ`. -/
theorem weight_mul_create (n : ι →₀ ℕ) :
    weight g n * create f ψ n - create f (fun m => weight g m * ψ m) n =
      create (fun j => g j * f j) ψ n := by
  rw [create, create, create, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : weight g n = weight g (n - single j 1) + g j := by
    conv_lhs => rw [← sub_single_add (Finsupp.mem_support_iff.1 hj), map_add, weight_single_one]
  rw [h1]
  push_cast
  ring

/-- `a(f) dΓ(g) ψ - dΓ(g) a(f) ψ = a(g f) ψ`. -/
theorem annihilate_weight_mul (hf : ∑' j, ‖f j‖ₑ ^ 2 ≠ ⊤) (hgf : ∑' j, ‖(g j : ℂ) * f j‖ₑ ^ 2 ≠ ⊤)
    (hψ : ∑' m, (m.degree : ℝ≥0∞) * ‖ψ m‖ₑ ^ 2 ≠ ⊤) (n : ι →₀ ℕ) :
    annihilate f (fun m => weight g m * ψ m) n - weight g n * annihilate f ψ n =
      annihilate (fun j => g j * f j) ψ n := by
  have hs1 := (summable_annihilate hf hψ n).mul_left (weight g n : ℂ)
  have hs2 := summable_annihilate hgf hψ n
  rw [sub_eq_iff_eq_add', annihilate, annihilate, annihilate, ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun j => ?_
  rw [map_add, weight_single_one, map_mul, Complex.conj_ofReal]
  push_cast
  ring

end Occupation
