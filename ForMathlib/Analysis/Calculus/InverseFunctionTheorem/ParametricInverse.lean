/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smooth inverses of bijective maps with injective derivative

A `C^n` bijection `f` of a finite-dimensional real normed space with injective derivative
everywhere is a `C^n` diffeomorphism: by the inverse function theorem it is an open map, hence a
homeomorphism, and its inverse is `C^n`. Applied to `(p, x) ↦ (p, f p x)`, this gives inverses of
families `f p` which are jointly `C^n` in the parameter and the point.

A real function with positive derivative which stays a bounded distance from the identity is a
bijection of `ℝ`.

## Main results

* `TauCeti.exists_contDiff_inverse_of_bijective`: smooth inverses of bijections with injective
  derivative.
* `TauCeti.exists_contDiff_parametric_inverse`: jointly smooth inverses of smooth families of
  bijections with injective partial derivative.
* `TauCeti.bijective_of_deriv_pos`: bijectivity of real functions with positive derivative and
  bounded displacement.
-/

public section

open Function Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : WithTop ℕ∞}

/-- **Smooth inverses.** A `C^n` bijection of a finite-dimensional real normed space, `n ≠ 0`,
whose derivative is injective at every point, has a `C^n` inverse. -/
theorem exists_contDiff_inverse_of_bijective {f : E → E} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    (hbij : Bijective f) (hinj : ∀ x, Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ContDiff ℝ n g ∧ LeftInverse g f ∧ RightInverse g f := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set f' : E → E ≃L[ℝ] E := fun x ↦
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : E →ₗ[ℝ] E) (hinj x)).toContinuousLinearEquiv
  have hstrict (x : E) : HasStrictFDerivAt f (f' x : E →L[ℝ] E) x := by
    have h := (hf.contDiffAt (x := x)).hasStrictFDerivAt ((hf.differentiable hn) x).hasFDerivAt hn
    convert h using 1
    ext v
    rfl
  set e : E ≃ₜ E := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hf.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv hstrict)
  refine ⟨e.symm, e.contDiff_symm (fun a ↦ (hstrict a).hasFDerivAt) hf, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact e.symm_apply_apply x
  · exact e.apply_symm_apply y

/-- **Jointly smooth inverses of smooth families.** If `(p, x) ↦ f p x` is `C^n`, `n ≠ 0`, each
`f p` is a bijection of a finite-dimensional real normed space and its derivative is injective
everywhere, then the inverses `g p` of the `f p` are jointly `C^n`. -/
theorem exists_contDiff_parametric_inverse {f : P → E → E} (hf : ContDiff ℝ n (uncurry f))
    (hn : n ≠ 0) (hbij : ∀ p, Bijective (f p)) (hinj : ∀ p x, Injective (fderiv ℝ (f p) x)) :
    ∃ g : P → E → E, ContDiff ℝ n (uncurry g) ∧ (∀ p x, g p (f p x) = x) ∧
      ∀ p y, f p (g p y) = y := by
  set F : P × E → P × E := fun q ↦ (q.1, f q.1 q.2)
  have hF : ContDiff ℝ n F := contDiff_fst.prodMk hf
  have hFbij : Bijective F := by
    refine ⟨fun q q' h ↦ ?_, fun q ↦ ?_⟩
    · have h1 : q.1 = q'.1 := by simpa [F] using congrArg Prod.fst h
      have h2 : f q.1 q.2 = f q'.1 q'.2 := by simpa [F] using congrArg Prod.snd h
      rw [← h1] at h2
      exact Prod.ext h1 ((hbij q.1).1 h2)
    · obtain ⟨x, hx⟩ := (hbij q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  have hFinj (q : P × E) : Injective (fderiv ℝ F q) := by
    obtain ⟨p, x⟩ := q
    have hu : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) (p, x)) (p, x) :=
      ((hf.differentiable hn) _).hasFDerivAt
    have hD : fderiv ℝ F (p, x) =
        (ContinuousLinearMap.fst ℝ P E).prod (fderiv ℝ (uncurry f) (p, x)) :=
      (hasFDerivAt_fst.prodMk hu).fderiv
    -- The partial derivative in the point is the derivative of `f p`.
    have hpart : fderiv ℝ (f p) x =
        (fderiv ℝ (uncurry f) (p, x)).comp (ContinuousLinearMap.inr ℝ P E) := by
      have h := hu.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
      exact h.fderiv
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab ↦ ?_
    rw [hD] at hab
    have ha : a = 0 := congrArg Prod.fst hab
    subst ha
    have hb : fderiv ℝ (f p) x b = 0 := by
      rw [hpart]
      exact congrArg Prod.snd hab
    exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 (hinj p x) b hb)
  obtain ⟨G, hG, hGl, hGr⟩ := exists_contDiff_inverse_of_bijective hF hn hFbij hFinj
  have hG1 (p : P) (y : E) : (G (p, y)).1 = p := congrArg Prod.fst (hGr (p, y))
  refine ⟨fun p y ↦ (G (p, y)).2, contDiff_snd.comp hG, fun p x ↦ ?_, fun p y ↦ ?_⟩
  · exact congrArg Prod.snd (hGl (p, x))
  · have h := congrArg Prod.snd (hGr (p, y))
    simp only [F] at h
    rwa [hG1] at h

/-- The derivative of a real function of a real variable is injective where it is nonzero. -/
theorem injective_fderiv_of_deriv_ne_zero {g : ℝ → ℝ} {x : ℝ} (h : deriv g x ≠ 0) :
    Injective (fderiv ℝ g x) := by
  intro v w hvw
  have hv : fderiv ℝ g x v = v * deriv g x := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hw : fderiv ℝ g x w = w * deriv g x := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hv, hw] at hvw
  exact mul_right_cancel₀ h hvw

/-- **Bijections of the line.** A real function with positive derivative everywhere, which stays
within a bounded distance of the identity, is a bijection of `ℝ`. -/
theorem bijective_of_deriv_pos {g : ℝ → ℝ} (hpos : ∀ x, 0 < deriv g x) {C : ℝ}
    (hC : ∀ x, |g x - x| ≤ C) : Bijective g := by
  have hdiff : Differentiable ℝ g := fun x ↦
    differentiableAt_of_deriv_ne_zero (hpos x).ne'
  refine ⟨(strictMono_of_deriv_pos hpos).injective, fun y ↦ ?_⟩
  have h₁ : g (y - C - 1) ≤ y := by linarith [(abs_le.1 (hC (y - C - 1))).2]
  have h₂ : y ≤ g (y + C + 1) := by linarith [(abs_le.1 (hC (y + C + 1))).1]
  have hle : y - C - 1 ≤ y + C + 1 := by linarith [(abs_nonneg _).trans (hC y)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hdiff.continuous.continuousOn ⟨h₁, h₂⟩
  exact ⟨x, hx⟩

end TauCeti
