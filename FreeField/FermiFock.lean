/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.FermiModes
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Fermi statistics: the operators `a(f)` and `a†(f)`

The creation and annihilation operators of a one-particle state `f ∈ ℓ²(ι)` on the Fock space
`ℓ²(Finset ι)` of `FreeField.FermiModes`, with the anticommutation relations.

For a finite combination `f = ∑ⱼ cⱼ eⱼ` of the modes, `a†(f) = ∑ⱼ cⱼ a†ⱼ`. The anticommutation
relations of the modes give `a(f) a†(f) + a†(f) a(f) = ‖f‖²`, so `‖a†(f) ψ‖² + ‖a(f) ψ‖² =
‖f‖² ‖ψ‖²`, and `‖a†(f) Ω‖ = ‖f‖`. So `f ↦ a†(f)` preserves the norm, and it extends to all of
`ℓ²(ι)`. The relations extend by continuity.

Unlike for Bose statistics, the operators are bounded, `‖a†(f)‖ = ‖a(f)‖ = ‖f‖`. They are defined
on all of Fock space, and no smaller space of states is needed to multiply them.

## Main definitions

* `creation f`, `annihilation f`: the operators `a†(f)` and `a(f)`; `creation` is a linear map that
  preserves the norm, from `ℓ²(ι)` to the bounded operators on `ℓ²(Finset ι)`.

## Main results

* `annihilation_mul_creation`, `creation_mul_creation`, `annihilation_mul_annihilation`: **the
  anticommutation relations** `{a(f), a†(g)} = ⟨f, g⟩`, `{a†(f), a†(g)} = 0`, `{a(f), a(g)} = 0`;
* `creation_mul_self`: **the exclusion principle** `a†(f)² = 0`;
* `annihilation_vacuum`: `a(f) Ω = 0`;
* `norm_creation`, `norm_annihilation`, `norm_creation_sq_add`: the norms;
* `inner_creation`: `a(f)` is the adjoint of `a†(f)`;
* `inner_creation_vacuum`: `⟨a†(f) Ω, a†(g) Ω⟩ = ⟨f, g⟩`;
* `field_mul_field`: the anticommutator of two fields `a†(f) + a(g)` is a number;
* `creation_mode`, `annihilation_mode`: for a mode these are `a†ⱼ` and `aⱼ`;
* `creation_apply`: `(a†(f) ψ)(S) = ∑_{j ∈ S} fⱼ ε(j, S) ψ(S \ {j})`.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal lp ComplexConjugate
open ContinuousLinearMap (adjoint)

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField.Fermi

universe u

variable {ι : Type u}

/-! ### Finite combinations of the modes -/

variable (ι) in
/-- The finite combinations `∑ⱼ cⱼ eⱼ` of the modes, as one-particle states. -/
def modeComb : (ι →₀ ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) := Finsupp.linearCombination ℂ fun j => diagonalBasis ι j

lemma modeComb_single (j : ι) (c : ℂ) :
    modeComb ι (Finsupp.single j c) = c • diagonalBasis ι j :=
  Finsupp.linearCombination_single _ _ _

/-- The finite combinations of the modes are dense in `ℓ²(ι)`. -/
lemma denseRange_modeComb : DenseRange (modeComb ι) := by
  have h1 : Dense (LinearMap.range (modeComb ι) : Set ℓ²(ι, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (by
      rw [modeComb, Finsupp.range_linearCombination]
      exact (diagonalBasis ι).dense_span)
  rwa [LinearMap.coe_range] at h1

variable [LinearOrder ι]

/-- The operator `∑ⱼ cⱼ a†ⱼ` of a finite combination of the modes. -/
def raiseComb : (ι →₀ ℂ) →ₗ[ℂ] ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  Finsupp.linearCombination ℂ raise

lemma raiseComb_single (j : ι) (c : ℂ) : raiseComb (Finsupp.single j c) = c • raise j :=
  Finsupp.linearCombination_single _ _ _

lemma adjoint_raiseComb_mul_raiseComb (x y : ι →₀ ℂ) :
    adjoint (raiseComb x) * raiseComb y + raiseComb y * adjoint (raiseComb x) =
      ⟪modeComb ι x, modeComb ι y⟫_ℂ • 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, map_add, map_add, add_mul, mul_add, inner_add_left, add_smul, ← hx, ← hx']
    abel
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [map_add, map_add, mul_add, add_mul, inner_add_right, add_smul, ← hy, ← hy']
      abel
    | single j b =>
      have h1 := orthonormal_iff_ite.1 (diagonalBasis ι).orthonormal i j
      have h2 : (conj a • lower i) * (b • raise j) + (b • raise j) * (conj a • lower i) =
          (conj a * b) • (lower i * raise j + raise j * lower i) := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b, smul_add]
      rw [raiseComb_single, raiseComb_single, modeComb_single, modeComb_single, map_smulₛₗ,
        adjoint_raise, inner_smul_left, inner_smul_right, h1]
      refine h2.trans ?_
      by_cases hij : i = j
      · subst hij
        rw [lower_mul_raise_self, ite_eq_left rfl, mul_one]
      · rw [lower_mul_raise_of_ne hij, ite_eq_right hij, mul_zero, mul_zero, zero_smul]
        module

lemma raiseComb_mul_raiseComb (x y : ι →₀ ℂ) :
    raiseComb x * raiseComb y + raiseComb y * raiseComb x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hx', add_zero]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hy', add_zero]
    | single j b =>
      have h2 : (a • raise i) * (b • raise j) + (b • raise j) * (a • raise i) =
          (a * b) • (raise i * raise j + raise j * raise i) := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b, smul_add]
      rw [raiseComb_single, raiseComb_single]
      refine h2.trans ?_
      rw [raise_mul_raise]
      module

lemma raiseComb_apply_empty (x : ι →₀ ℂ) (ψ : ℓ²(Finset ι, ℂ)) : raiseComb x ψ ∅ = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, add_apply, FunLike.coe_add, Pi.add_apply, hx, hx', add_zero]
  | single j c =>
    rw [raiseComb_single, smul_apply, FunLike.coe_smul, Pi.smul_apply, raise_apply_empty, smul_zero]

lemma adjoint_raiseComb_vacuum (x : ι →₀ ℂ) : adjoint (raiseComb x) (vacuum ι) = 0 := by
  refine ext_inner_right ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, vacuum, inner_diagonalBasis, raiseComb_apply_empty,
    inner_zero_left]

omit [LinearOrder ι] in
/-- If `C† C + C C† = r`, then `‖C ψ‖² + ‖C† ψ‖² = r ‖ψ‖²`. -/
lemma norm_sq_add_norm_sq_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {C : E →L[ℂ] E} {r : ℂ} (h : adjoint C * C + C * adjoint C = r • 1)
    (ψ : E) : ‖C ψ‖ ^ 2 + ‖adjoint C ψ‖ ^ 2 = r.re * ‖ψ‖ ^ 2 := by
  have h1 : ⟪ψ, (adjoint C * C) ψ⟫_ℂ = ⟪C ψ, C ψ⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪ψ, (C * adjoint C) ψ⟫_ℂ = ⟪adjoint C ψ, adjoint C ψ⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
  have h3 : ⟪ψ, (adjoint C * C + C * adjoint C) ψ⟫_ℂ = ⟪ψ, (r • (1 : E →L[ℂ] E)) ψ⟫_ℂ := by rw [h]
  rw [add_apply, inner_add_right, h1, h2, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 := congrArg Complex.re h3
  simpa [← Complex.ofReal_pow] using h4

lemma norm_raiseComb (x : ι →₀ ℂ) : ‖raiseComb x‖ = ‖modeComb ι x‖ := by
  have h1 := adjoint_raiseComb_mul_raiseComb x x
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ ψ, ‖raiseComb x ψ‖ ^ 2 + ‖adjoint (raiseComb x) ψ‖ ^ 2 =
      ‖modeComb ι x‖ ^ 2 * ‖ψ‖ ^ 2 := fun ψ => by
    have h3 := norm_sq_add_norm_sq_adjoint h1 ψ
    simpa [← Complex.ofReal_pow] using h3
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_) ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← h2 ψ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h3 := h2 (vacuum ι)
    rw [adjoint_raiseComb_vacuum, norm_zero, norm_vacuum] at h3
    have h4 : ‖raiseComb x (vacuum ι)‖ = ‖modeComb ι x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h3)
    have h5 := (raiseComb x).le_opNorm (vacuum ι)
    rwa [h4, norm_vacuum, mul_one] at h5

/-! ### The operators `a†(f)` and `a(f)` -/

/-- **The creation operator `a†(f)`** of a one-particle state `f`. It is linear in `f` and
`‖a†(f)‖ = ‖f‖`. -/
def creation : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  raiseComb.extendOfIsometry denseRange_modeComb norm_raiseComb

/-- **The annihilation operator `a(f)`**, the adjoint of `a†(f)`. -/
def annihilation (f : ℓ²(ι, ℂ)) : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) := adjoint (creation f)

lemma creation_modeComb (x : ι →₀ ℂ) : creation (modeComb ι x) = raiseComb x :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- For a mode, `a†(eⱼ)` is the operator `a†ⱼ`. -/
theorem creation_mode (j : ι) : creation (diagonalBasis ι j) = raise j := by
  have h1 := creation_modeComb (Finsupp.single j (1 : ℂ))
  rwa [modeComb_single, raiseComb_single, one_smul, one_smul] at h1

/-- For a mode, `a(eⱼ)` is the operator `aⱼ`. -/
theorem annihilation_mode (j : ι) : annihilation (diagonalBasis ι j) = lower j := by
  rw [annihilation, creation_mode, adjoint_raise]

lemma adjoint_creation (f : ℓ²(ι, ℂ)) : adjoint (creation f) = annihilation f := rfl

lemma adjoint_annihilation (f : ℓ²(ι, ℂ)) : adjoint (annihilation f) = creation f :=
  ContinuousLinearMap.adjoint_adjoint _

/-- `‖a†(f)‖ = ‖f‖`. -/
theorem norm_creation (f : ℓ²(ι, ℂ)) : ‖creation f‖ = ‖f‖ := creation.norm_map f

/-- `‖a(f)‖ = ‖f‖`. -/
theorem norm_annihilation (f : ℓ²(ι, ℂ)) : ‖annihilation f‖ = ‖f‖ := by
  rw [annihilation, LinearIsometryEquiv.norm_map, norm_creation]

lemma continuous_creation :
    Continuous fun f : ℓ²(ι, ℂ) => (creation f : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ)) :=
  creation.continuous

lemma continuous_annihilation :
    Continuous fun f : ℓ²(ι, ℂ) => (annihilation f : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ)) :=
  (LinearIsometryEquiv.continuous (adjoint (𝕜 := ℂ) (E := ℓ²(Finset ι, ℂ))
    (F := ℓ²(Finset ι, ℂ)))).comp creation.continuous

@[simp] lemma annihilation_zero : annihilation (0 : ℓ²(ι, ℂ)) = 0 := by
  rw [annihilation, map_zero, map_zero]

lemma annihilation_add (f g : ℓ²(ι, ℂ)) :
    annihilation (f + g) = annihilation f + annihilation g := by
  rw [annihilation, map_add, map_add]
  rfl

/-- `a(f)` is conjugate-linear in `f`. -/
lemma annihilation_smul (c : ℂ) (f : ℓ²(ι, ℂ)) :
    annihilation (c • f) = conj c • annihilation f := by
  rw [annihilation, map_smul, map_smulₛₗ]
  rfl

/-- **`a(f)` is the adjoint of `a†(f)`.** -/
theorem inner_creation (f : ℓ²(ι, ℂ)) (ψ φ : ℓ²(Finset ι, ℂ)) :
    ⟪creation f ψ, φ⟫_ℂ = ⟪ψ, annihilation f φ⟫_ℂ := by
  rw [annihilation, ContinuousLinearMap.adjoint_inner_right]

theorem inner_annihilation (f : ℓ²(ι, ℂ)) (ψ φ : ℓ²(Finset ι, ℂ)) :
    ⟪annihilation f ψ, φ⟫_ℂ = ⟪ψ, creation f φ⟫_ℂ := by
  rw [annihilation, ContinuousLinearMap.adjoint_inner_left]

/-! ### The anticommutation relations -/

/-- **The anticommutation relations** `a(f) a†(g) + a†(g) a(f) = ⟨f, g⟩`. -/
theorem annihilation_mul_creation (f g : ℓ²(ι, ℂ)) :
    annihilation f * creation g + creation g * annihilation f =
      ⟪f, g⟫_ℂ • (1 : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ)) := by
  refine DenseRange.induction_on₂ (p := fun f g : ℓ²(ι, ℂ) =>
    annihilation f * creation g + creation g * annihilation f =
      ⟪f, g⟫_ℂ • (1 : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ))) denseRange_modeComb
    (isClosed_eq ?_ ?_) (fun x y => ?_) f g
  · exact ((continuous_annihilation.comp continuous_fst).mul
      (continuous_creation.comp continuous_snd)).add
      ((continuous_creation.comp continuous_snd).mul (continuous_annihilation.comp continuous_fst))
  · exact (continuous_inner (𝕜 := ℂ) (E := ℓ²(ι, ℂ))).smul continuous_const
  · simp only [annihilation, creation_modeComb]
    exact adjoint_raiseComb_mul_raiseComb x y

/-- **The creation operators anticommute.** -/
theorem creation_mul_creation (f g : ℓ²(ι, ℂ)) :
    creation f * creation g + creation g * creation f = 0 := by
  refine DenseRange.induction_on₂ (p := fun f g : ℓ²(ι, ℂ) =>
    creation f * creation g + creation g * creation f = 0) denseRange_modeComb
    (isClosed_eq ?_ continuous_const) (fun x y => ?_) f g
  · exact ((continuous_creation.comp continuous_fst).mul
      (continuous_creation.comp continuous_snd)).add
      ((continuous_creation.comp continuous_snd).mul (continuous_creation.comp continuous_fst))
  · simp only [creation_modeComb]
    exact raiseComb_mul_raiseComb x y

/-- **The annihilation operators anticommute.** -/
theorem annihilation_mul_annihilation (f g : ℓ²(ι, ℂ)) :
    annihilation f * annihilation g + annihilation g * annihilation f = 0 := by
  have h0 : ∀ A B : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ),
      adjoint (A * B) = adjoint B * adjoint A := fun A B => ContinuousLinearMap.adjoint_comp A B
  have h1 := congrArg adjoint (creation_mul_creation g f)
  rwa [map_add, h0, h0, map_zero] at h1

/-- **The exclusion principle**: no state has two particles in the same one-particle state. -/
theorem creation_mul_self (f : ℓ²(ι, ℂ)) : creation f * creation f = 0 := by
  have h1 := creation_mul_creation f f
  rw [← two_smul ℂ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

theorem annihilation_mul_self (f : ℓ²(ι, ℂ)) : annihilation f * annihilation f = 0 := by
  have h1 := annihilation_mul_annihilation f f
  rw [← two_smul ℂ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **`a(f) Ω = 0`.** -/
theorem annihilation_vacuum (f : ℓ²(ι, ℂ)) : annihilation f (vacuum ι) = 0 := by
  refine DenseRange.induction_on (p := fun f : ℓ²(ι, ℂ) => annihilation f (vacuum ι) = 0)
    denseRange_modeComb f (isClosed_eq ?_ continuous_const) fun x => ?_
  · exact continuous_annihilation.clm_apply continuous_const
  · simp only [annihilation, creation_modeComb]
    exact adjoint_raiseComb_vacuum x

/-- `‖a†(f) ψ‖² + ‖a(f) ψ‖² = ‖f‖² ‖ψ‖²`. -/
theorem norm_creation_sq_add (f : ℓ²(ι, ℂ)) (ψ : ℓ²(Finset ι, ℂ)) :
    ‖creation f ψ‖ ^ 2 + ‖annihilation f ψ‖ ^ 2 = ‖f‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h1 := annihilation_mul_creation f f
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 := norm_sq_add_norm_sq_adjoint h1 ψ
  rw [adjoint_creation] at h2
  simpa [← Complex.ofReal_pow] using h2

/-- `‖a†(f) Ω‖ = ‖f‖`. -/
theorem norm_creation_vacuum (f : ℓ²(ι, ℂ)) : ‖creation f (vacuum ι)‖ = ‖f‖ := by
  have h1 := norm_creation_sq_add f (vacuum ι)
  rw [annihilation_vacuum, norm_zero, norm_vacuum] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h1)

/-- The one-particle states `a†(f) Ω` have the inner product of the one-particle states. -/
theorem inner_creation_vacuum (f g : ℓ²(ι, ℂ)) :
    ⟪creation f (vacuum ι), creation g (vacuum ι)⟫_ℂ = ⟪f, g⟫_ℂ := by
  have h1 := DFunLike.congr_fun (annihilation_mul_creation f g) (vacuum ι)
  simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, annihilation_vacuum,
    map_zero, add_zero] at h1
  rw [inner_creation, h1, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_vacuum]
  simp

/-- **The anticommutator of two fields is a number.** A field is a sum `a†(f) + a(g)`, and
`{a†(f) + a(g), a†(f') + a(g')} = ⟨g, f'⟩ + ⟨g', f⟩`. -/
theorem field_mul_field (f g f' g' : ℓ²(ι, ℂ)) :
    (creation f + annihilation g) * (creation f' + annihilation g') +
      (creation f' + annihilation g') * (creation f + annihilation g) =
        (⟪g, f'⟫_ℂ + ⟪g', f⟫_ℂ) • (1 : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ)) := by
  have h1 := creation_mul_creation f f'
  have h2 := annihilation_mul_annihilation g g'
  have h3 := annihilation_mul_creation g f'
  have h4 := annihilation_mul_creation g' f
  calc (creation f + annihilation g) * (creation f' + annihilation g') +
        (creation f' + annihilation g') * (creation f + annihilation g)
      = (creation f * creation f' + creation f' * creation f) +
          (annihilation g * annihilation g' + annihilation g' * annihilation g) +
          ((annihilation g * creation f' + creation f' * annihilation g) +
            (annihilation g' * creation f + creation f * annihilation g')) := by
        simp only [add_mul, mul_add]
        abel
    _ = _ := by
        rw [h1, h2, h3, h4, zero_add, zero_add]
        module

/-! ### The amplitudes -/

omit [LinearOrder ι] in
lemma continuous_apply_fock {κ : Type*} (S : κ) : Continuous fun ψ : ℓ²(κ, ℂ) => ψ S := by
  simp only [← inner_diagonalBasis]
  fun_prop

lemma raiseComb_apply (x : ι →₀ ℂ) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    raiseComb x ψ S = ∑ j ∈ S, modeComb ι x j * (sign j S * ψ (S.erase j)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, map_add, add_apply, FunLike.coe_add, Pi.add_apply, hx, hx',
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [FunLike.coe_add, Pi.add_apply, add_mul]
  | single i c =>
    rw [raiseComb_single, modeComb_single, smul_apply, FunLike.coe_smul, Pi.smul_apply, raise_apply,
      smul_eq_mul]
    have h1 : ∀ j, (c • diagonalBasis ι i : ℓ²(ι, ℂ)) j = if j = i then c else 0 := fun j => by
      rw [FunLike.coe_smul, Pi.smul_apply, diagonalBasis_apply, lp.single_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs <;> simp

/-- **`(a†(f) ψ)(S) = ∑_{j ∈ S} fⱼ ε(j, S) ψ(S \ {j})`.** -/
theorem creation_apply (f : ℓ²(ι, ℂ)) (ψ : ℓ²(Finset ι, ℂ)) (S : Finset ι) :
    creation f ψ S = ∑ j ∈ S, f j * (sign j S * ψ (S.erase j)) := by
  refine DenseRange.induction_on (p := fun f : ℓ²(ι, ℂ) =>
    creation f ψ S = ∑ j ∈ S, f j * (sign j S * ψ (S.erase j))) denseRange_modeComb f
    (isClosed_eq ?_ ?_) fun x => ?_
  · exact (continuous_apply_fock S).comp (continuous_creation.clm_apply continuous_const)
  · exact continuous_finsetSum _ fun j _ => (continuous_apply_fock j).mul continuous_const
  · simp only [creation_modeComb]
    exact raiseComb_apply x ψ S

end QuantumEnsembles.FreeField.Fermi
