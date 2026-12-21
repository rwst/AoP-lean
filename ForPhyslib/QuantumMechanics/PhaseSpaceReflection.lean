/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The reflection about a point of phase space

For a point `(x₀, k₀)` of phase space, the reflection

`(Π ψ)(x) = e^{2i⟨k₀, x - x₀⟩} ψ(2x₀ - x)`

on `L²(ℝᵈ)` (with `ħ = 1`) is a self-adjoint unitary with `Π² = 1`: an observable with the two
values `±1`, `Π = P₊ - P₋` with the projections `P± = (1 ± Π)/2`. Its expectation is the Wigner
function at `(x₀, k₀)` up to the factor `π^{-d}` (`SchwartzEnsembles` and `QuantumEnsembles`).

## Main definitions

* `QuantumMechanics.reflectionL2 x₀ k₀`: the operator `Π` on `L²(ℝᵈ)`.

## Main results

* `QuantumMechanics.norm_reflectionL2`: `‖Π ψ‖ = ‖ψ‖`;
* `QuantumMechanics.isSelfAdjoint_reflectionL2`: `Π† = Π`;
* `QuantumMechanics.reflectionL2_mul_self`: `Π² = 1`;
* `QuantumMechanics.inner_reflectionL2`: `⟨φ, Π ψ⟩ = ∫ conj (φ x) e^{2i⟨k₀, x - x₀⟩} ψ(2x₀ - x) dx`.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace QuantumMechanics

variable {ι : Type*} [Fintype ι] (x₀ k₀ : EuclideanSpace ℝ ι)

/-- The phase `e^{2i⟨k₀, x - x₀⟩}`. -/
def reflPhase (x : EuclideanSpace ℝ ι) : ℂ := Complex.exp (2 * ⟪k₀, x - x₀⟫_ℝ * Complex.I)

lemma norm_reflPhase (x : EuclideanSpace ℝ ι) : ‖reflPhase x₀ k₀ x‖ = 1 := by
  rw [reflPhase, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma reflPhase_sub (x : EuclideanSpace ℝ ι) :
    reflPhase x₀ k₀ ((2 : ℝ) • x₀ - x) = conj (reflPhase x₀ k₀ x) := by
  rw [reflPhase, reflPhase, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have : (2 : ℝ) • x₀ - x - x₀ = -(x - x₀) := by module
  rw [this, inner_neg_right]
  push_cast
  ring

lemma reflPhase_mul_reflPhase_sub (x : EuclideanSpace ℝ ι) :
    reflPhase x₀ k₀ x * reflPhase x₀ k₀ ((2 : ℝ) • x₀ - x) = 1 := by
  rw [reflPhase_sub, RCLike.mul_conj, norm_reflPhase]
  simp

lemma continuous_reflPhase : Continuous (reflPhase x₀ k₀) := by
  unfold reflPhase; fun_prop

/-- The reflection `x ↦ 2x₀ - x`. -/
abbrev reflPoint : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
  MeasurableEquiv.subLeft ((2 : ℝ) • x₀)

lemma reflPoint_apply (x : EuclideanSpace ℝ ι) : reflPoint x₀ x = (2 : ℝ) • x₀ - x := rfl

lemma measurePreserving_reflPoint : MeasurePreserving (reflPoint x₀) :=
  volume.measurePreserving_sub_left _

/-- `x ↦ e^{2i⟨k₀, x - x₀⟩} ψ(2x₀ - x)`. -/
def reflFun (ψ : EuclideanSpace ℝ ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  reflPhase x₀ k₀ x * ψ ((2 : ℝ) • x₀ - x)

local notation "L²" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))

lemma memLp_reflFun (ψ : L²) : MemLp (reflFun x₀ k₀ ψ) 2 := by
  have h := (Lp.memLp ψ).comp_measurePreserving (measurePreserving_reflPoint x₀)
  refine h.congr_norm ?_ (.of_forall fun x => ?_)
  · exact (continuous_reflPhase x₀ k₀).aestronglyMeasurable.mul h.aestronglyMeasurable
  · simp [reflFun, norm_reflPhase, reflPoint_apply]

lemma reflFun_ae_congr {ψ φ : EuclideanSpace ℝ ι → ℂ} (h : ψ =ᵐ[volume] φ) :
    reflFun x₀ k₀ ψ =ᵐ[volume] reflFun x₀ k₀ φ := by
  filter_upwards [(measurePreserving_reflPoint x₀).quasiMeasurePreserving.ae_eq_comp h] with x hx
  simp only [reflFun]
  rw [show ψ ((2 : ℝ) • x₀ - x) = φ ((2 : ℝ) • x₀ - x) from hx]

/-- **The reflection about `(x₀, k₀)`** on `L²(ℝᵈ)`, as a linear map. -/
def reflectionₗ : L² →ₗ[ℂ] L² where
  toFun ψ := (memLp_reflFun x₀ k₀ ψ).toLp
  map_add' ψ φ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_reflFun x₀ k₀ (ψ + φ)),
      MemLp.coeFn_toLp (memLp_reflFun x₀ k₀ ψ), MemLp.coeFn_toLp (memLp_reflFun x₀ k₀ φ),
      Lp.coeFn_add (memLp_reflFun x₀ k₀ ψ).toLp (memLp_reflFun x₀ k₀ φ).toLp,
      reflFun_ae_congr x₀ k₀ (Lp.coeFn_add ψ φ)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5]
    simp only [reflFun, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_reflFun x₀ k₀ (c • ψ)),
      MemLp.coeFn_toLp (memLp_reflFun x₀ k₀ ψ),
      Lp.coeFn_smul c (memLp_reflFun x₀ k₀ ψ).toLp,
      reflFun_ae_congr x₀ k₀ (Lp.coeFn_smul c ψ)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4]
    simp only [reflFun, Pi.smul_apply, smul_eq_mul]
    ring

lemma coeFn_reflectionₗ (ψ : L²) : reflectionₗ x₀ k₀ ψ =ᵐ[volume] reflFun x₀ k₀ ψ :=
  (memLp_reflFun x₀ k₀ ψ).coeFn_toLp

/-- `‖Π ψ‖ = ‖ψ‖`. -/
lemma norm_reflectionₗ (ψ : L²) : ‖reflectionₗ x₀ k₀ ψ‖ = ‖ψ‖ := by
  change ‖(memLp_reflFun x₀ k₀ ψ).toLp‖ = ‖ψ‖
  have h := (Lp.memLp ψ).comp_measurePreserving (measurePreserving_reflPoint x₀)
  rw [Lp.norm_toLp _ (memLp_reflFun x₀ k₀ ψ), Lp.norm_def, eLpNorm_congr_norm_ae
    (memLp_reflFun x₀ k₀ ψ).aestronglyMeasurable h.aestronglyMeasurable
    (.of_forall fun x => by simp [reflFun, norm_reflPhase, reflPoint_apply]),
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) (measurePreserving_reflPoint x₀)]

/-- **The reflection about `(x₀, k₀)`** on `L²(ℝᵈ)`. -/
def reflectionL2 : L² →L[ℂ] L² :=
  (reflectionₗ x₀ k₀).mkContinuous 1 fun ψ => by rw [norm_reflectionₗ, one_mul]

lemma reflectionL2_apply (ψ : L²) : reflectionL2 x₀ k₀ ψ = reflectionₗ x₀ k₀ ψ := rfl

lemma coeFn_reflectionL2 (ψ : L²) : reflectionL2 x₀ k₀ ψ =ᵐ[volume] reflFun x₀ k₀ ψ :=
  coeFn_reflectionₗ x₀ k₀ ψ

/-- `‖Π ψ‖ = ‖ψ‖`. -/
theorem norm_reflectionL2 (ψ : L²) : ‖reflectionL2 x₀ k₀ ψ‖ = ‖ψ‖ := norm_reflectionₗ x₀ k₀ ψ

/-- `⟨φ, Π ψ⟩ = ∫ conj (φ x) e^{2i⟨k₀, x - x₀⟩} ψ(2x₀ - x) dx`. -/
theorem inner_reflectionL2 (φ ψ : L²) :
    ⟪φ, reflectionL2 x₀ k₀ ψ⟫_ℂ = ∫ x, conj (φ x) * reflFun x₀ k₀ ψ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reflectionL2 x₀ k₀ ψ] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- **`Π` is self-adjoint**: `⟨Π φ, ψ⟩ = ⟨φ, Π ψ⟩`. -/
theorem inner_reflectionL2_left (φ ψ : L²) :
    ⟪reflectionL2 x₀ k₀ φ, ψ⟫_ℂ = ⟪φ, reflectionL2 x₀ k₀ ψ⟫_ℂ := by
  rw [← inner_conj_symm, inner_reflectionL2, inner_reflectionL2, ← integral_conj,
    ← (measurePreserving_reflPoint x₀).integral_comp' (fun x => conj (φ x) * reflFun x₀ k₀ ψ x)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [reflFun, reflPoint_apply, map_mul, RCLike.conj_conj, reflPhase_sub, sub_sub_cancel]
  ring

theorem isSelfAdjoint_reflectionL2 : IsSelfAdjoint (reflectionL2 x₀ k₀) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun φ ψ => inner_reflectionL2_left x₀ k₀ φ ψ

/-- **`Π² = 1`.** -/
theorem reflectionL2_mul_self : reflectionL2 x₀ k₀ * reflectionL2 x₀ k₀ = 1 := by
  ext1 ψ
  refine Lp.ext ?_
  rw [mul_apply_eq_comp, one_apply_eq_self]
  filter_upwards [coeFn_reflectionL2 x₀ k₀ (reflectionL2 x₀ k₀ ψ),
    reflFun_ae_congr x₀ k₀ (coeFn_reflectionL2 x₀ k₀ ψ)] with x h1 h2
  rw [h1, h2]
  simp only [reflFun, sub_sub_cancel, ← mul_assoc, reflPhase_mul_reflPhase_sub, one_mul]

/-- A self-adjoint `T` with `T² = 1` has the two values `±1`: `T = P₊ - P₋` with the orthogonal
projections `P± = (1 ± T)/2`, `P₊ + P₋ = 1`. -/
theorem _root_.IsSelfAdjoint.eq_sub_of_mul_self_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hs : IsSelfAdjoint T)
    (h2 : T * T = 1) :
    let P : ℂ → (E →L[ℂ] E) := fun s => (2⁻¹ : ℂ) • (1 + s • T)
    IsSelfAdjoint (P 1) ∧ IsSelfAdjoint (P (-1)) ∧ IsIdempotentElem (P 1) ∧
      IsIdempotentElem (P (-1)) ∧ P 1 + P (-1) = 1 ∧ P 1 - P (-1) = T := by
  intro P
  have hT : ∀ x, T (T x) = x := fun x => by
    rw [← mul_apply_eq_comp, h2, one_apply_eq_self]
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hs
  have hsa : ∀ s : ℝ, IsSelfAdjoint (P s) := fun s =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun φ ψ => by
      simp only [P, ContinuousLinearMap.coe_coe, _root_.smul_apply, _root_.add_apply,
        one_apply_eq_self, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        map_inv₀, map_ofNat, Complex.conj_ofReal]
      rw [← ContinuousLinearMap.coe_coe T, hsym φ ψ, ContinuousLinearMap.coe_coe]
  have hid : ∀ s : ℂ, s * s = 1 → IsIdempotentElem (P s) := fun s hs2 => by
    unfold IsIdempotentElem
    ext1 x
    simp only [P, mul_apply_eq_comp, _root_.smul_apply, _root_.add_apply, one_apply_eq_self,
      map_smul, map_add, hT]
    have e : s • (2⁻¹ : ℂ) • (T x + s • x) = (2⁻¹ : ℂ) • (s • T x + x) := by
      rw [smul_comm s (2⁻¹ : ℂ), smul_add, smul_smul s s, hs2, one_smul]
    rw [e]
    module
  refine ⟨by simpa using hsa 1, by simpa using hsa (-1), hid 1 (one_mul 1),
    hid (-1) (by norm_num), ?_, ?_⟩ <;> ext1 x <;>
    simp only [P, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self] <;>
    module

/-- **`Π` has the two values `±1`**: `Π = P₊ - P₋` with the orthogonal projections
`P± = (1 ± Π)/2`, `P₊ + P₋ = 1`. -/
theorem reflectionL2_eq_sub :
    let P : ℂ → (L² →L[ℂ] L²) := fun s => (2⁻¹ : ℂ) • (1 + s • reflectionL2 x₀ k₀)
    IsSelfAdjoint (P 1) ∧ IsSelfAdjoint (P (-1)) ∧ IsIdempotentElem (P 1) ∧
      IsIdempotentElem (P (-1)) ∧ P 1 + P (-1) = 1 ∧ P 1 - P (-1) = reflectionL2 x₀ k₀ :=
  (isSelfAdjoint_reflectionL2 x₀ k₀).eq_sub_of_mul_self_eq_one (reflectionL2_mul_self x₀ k₀)

end QuantumMechanics
