/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Distribution.SchwartzSpace.UniformFamily
public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction
public import SchwartzEnsembles.QuantumVectorSpace.Schwartz

/-!
# Unitary operators that act on the Schwartz space

A criterion for the assumptions of `ControlledAction` in the case `V = 𝓢(ℝⁿ)`: the unitary operators
`U(g)` map Schwartz functions to Schwartz functions, the seminorms of `U(g) f` are bounded by
seminorms of `f`, uniformly for `g` in a neighborhood of any given point, and `(U(g) f)(x)` is
continuous in `g`.

It covers operators that do not map the defining observables to polynomials of them, such as
multiplications by `e^{iθ(x)}` and changes of the variable `x`.

## Main results

* `exists_continuousLinearMap_of_mem_algebra`: the polynomials of the defining observables are
  continuous on `𝓢(ℝⁿ)`;
* `exists_sup_seminorm_le`: every seminorm of `𝓢(ℝⁿ)` is bounded by `‖C f‖` for one `C ∈ 𝒜`;
* `isControlledAction_schwartz`: the criterion;
* `isControlledAction_phase`: multiplications by `e^{iθ(t, x)}`, where `θ` has temperate growth in
  `t` and `x` together.
-/

open Filter Topology MeasureTheory SchwartzMap QuantumMechanics QuantumVectorSpaces
open SchwartzEnsembles
open scoped InnerProductSpace SchwartzMap

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {n : ℕ} {ħ : ℝ}

set_option hygiene false in
/-- The Schwartz space `𝓢(ℝⁿ)` of complex functions. -/
local notation "𝓢ₙ" => 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

/-- The polynomials of the defining observables are continuous on `𝓢(ℝⁿ)`. -/
lemma exists_continuousLinearMap_of_mem_algebra {A : Module.End ℂ 𝓢ₙ}
    (hA : A ∈ algebra (obsN n ħ)) : ∃ B : 𝓢ₙ →L[ℂ] 𝓢ₙ, ∀ f, B f = A f := by
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨a, rfl⟩ := hA
    cases a with
    | pos i => exact ⟨smulLeftCLM ℂ (coord n i), fun _ => rfl⟩
    | mom i =>
      exact ⟨(-Complex.I * ħ) • LineDeriv.lineDerivOpCLM ℂ 𝓢ₙ (unitVec n i), fun _ => rfl⟩
    | one => exact ⟨1, fun _ => rfl⟩
  | algebraMap r => exact ⟨r • 1, fun _ => rfl⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA'⟩ := hA
    obtain ⟨B', hB'⟩ := hB
    exact ⟨A' + B', fun f => by rw [_root_.add_apply, hA', hB', LinearMap.add_apply]⟩
  | mul A B _ _ hA hB =>
    obtain ⟨A', hA'⟩ := hA
    obtain ⟨B', hB'⟩ := hB
    exact ⟨A'.comp B', fun f => by
      rw [ContinuousLinearMap.comp_apply, hA', hB', mul_apply_eq_comp]⟩

/-- Finitely many seminorms of `f ∈ 𝓢(ℝⁿ)` are bounded by `‖C f‖`, for one polynomial `C` of the
defining observables. -/
lemma exists_sup_seminorm_le (hħ : ħ ≠ 0) (s : Finset (ℕ × ℕ)) :
    ∃ C ∈ algebra (obsN n ħ), ∀ f : 𝓢ₙ,
      s.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ) f ≤
        ‖schwartzInclusion n (C f)‖ := by
  have hT : topology (core (schwartzInclusion n)) (obsN n ħ) =
      (inferInstance : TopologicalSpace 𝓢ₙ) := topology_schwartzN n hħ
  let q := s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ)
  have hq : Continuous q := by
    refine Finset.sup_induction (p := fun q : Seminorm ℂ 𝓢ₙ => Continuous q) continuous_zero
      (fun p hp q hq => ?_) fun m _ => (schwartz_withSeminorms ℂ _ _).continuous_seminorm m
    exact hp.max hq
  obtain ⟨C, hC, hle⟩ := (isStateSpace_schwartz n hħ).exists_norm_bound q (by rw [hT]; exact hq)
  refine ⟨C, hC, fun f => (Seminorm.finset_sup_apply_le (apply_nonneg q f) fun m hm => ?_).trans
    (hle f)⟩
  refine (SchwartzMap.seminorm_le_bound ℝ m.1 m.2 f (apply_nonneg _ f)
    fun x => SchwartzMap.le_seminorm ℂ m.1 m.2 f x).trans ?_
  exact Seminorm.le_def.1 (Finset.le_sup
    (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) hm) f

variable {G : Type*} [TopologicalSpace G]

/-- **A criterion for actions on the Schwartz space.** The unitaries `U(g)` map Schwartz functions
to Schwartz functions, with seminorms that are bounded locally uniformly in `g`, and the values
`(U(g) f)(x)` depend continuously on `g`. -/
theorem isControlledAction_schwartz [FirstCountableTopology G] (hħ : ħ ≠ 0)
    {U : G → L2 (Fin n) ≃ₗᵢ[ℂ] L2 (Fin n)} {L : G → 𝓢ₙ → 𝓢ₙ}
    (hL : ∀ g f, schwartzInclusion n (L g f) = U g (schwartzInclusion n f))
    (hb : ∀ g₀, ∃ S ∈ 𝓝 g₀, IsUniformlyBounded fun g : S => L g.1)
    (hc : ∀ f x, Continuous fun g => L g f x) :
    IsControlledAction (schwartzInclusion n) (obsN n ħ) U where
  continuous_apply f := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    obtain ⟨S, hS, hbS⟩ := hb g₀
    have h1 : Tendsto (fun g : S => (L g.1 f).toLp 2 volume) (comap Subtype.val (𝓝 g₀))
        (𝓝 ((L g₀ f).toLp 2 volume)) :=
      tendsto_toLp_of_isUniformlyBounded (by norm_num) hbS fun x =>
        ((hc f x).tendsto g₀).comp tendsto_comap
    have h2 : Tendsto (fun g => (L g f).toLp 2 volume) (𝓝 g₀) (𝓝 ((L g₀ f).toLp 2 volume)) := by
      rwa [← map_comap_of_mem (m := Subtype.val) (by rwa [Subtype.range_val] : _ ∈ 𝓝 g₀),
        tendsto_map'_iff]
    have h3 : ∀ g, U g (schwartzInclusion n f) = (L g f).toLp 2 volume := fun g => (hL g f).symm
    simpa only [ContinuousAt, h3] using h2
  exists_eq g f := ⟨L g f, hL g f⟩
  exists_norm_le A hA g₀ := by
    obtain ⟨S, hS, hbS⟩ := hb g₀
    obtain ⟨B, hB⟩ := exists_continuousLinearMap_of_mem_algebra hA
    obtain ⟨s, M, hM, h1⟩ := hbS.exists_norm_apply_le
      (((toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).comp B).restrictScalars ℝ)
    obtain ⟨C, hC, h2⟩ := exists_sup_seminorm_le (n := n) hħ s
    refine ⟨C, hC, M, hM, eventually_of_mem hS fun g hg v w hw => ?_⟩
    have hinj : Function.Injective (schwartzInclusion n) :=
      injective_toLp (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) 2 volume
    obtain rfl : w = L g v := hinj (hw.trans (hL g v).symm)
    refine le_trans (le_of_eq ?_) ((h1 ⟨g, hg⟩ v).trans (mul_le_mul_of_nonneg_left (h2 v) hM))
    rw [← hB]
    rfl

/-! ### Multiplications by a phase -/

section Phase

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {θ : P × EuclideanSpace ℝ (Fin n) → ℝ}

lemma hasTemperateGrowth_phase (hθ : θ.HasTemperateGrowth) :
    (fun q => Complex.exp (θ q * Complex.I)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp hθ

/-- Multiplication by `e^{iθ(t, x)}` on the Schwartz space. -/
def phaseCLM (θ : P × EuclideanSpace ℝ (Fin n) → ℝ) (t : P) : 𝓢ₙ →L[ℂ] 𝓢ₙ :=
  smulLeftCLM ℂ fun x => Complex.exp (θ (t, x) * Complex.I)

lemma phaseCLM_apply (hθ : θ.HasTemperateGrowth) (t : P) (f : 𝓢ₙ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseCLM θ t f x = Complex.exp (θ (t, x) * Complex.I) * f x :=
  smulLeftCLM_apply_apply (((hasTemperateGrowth_phase hθ).hasUniformTemperateGrowth_slice
    (T := Unit) (p := fun _ => t) fun _ => le_rfl).hasTemperateGrowth ()) f x

/-- **Multiplications by a phase act on the ensembles over the Schwartz space**: `U(t)` is the
multiplication by `e^{iθ(t, x)}`, where `θ` is any function that has temperate growth in `t` and `x`
together. -/
theorem isControlledAction_phase (hħ : ħ ≠ 0) (hθ : θ.HasTemperateGrowth)
    {U : P → L2 (Fin n) ≃ₗᵢ[ℂ] L2 (Fin n)} (hU : ∀ t (f : L2 (Fin n)),
      U t f =ᵐ[volume] fun x => Complex.exp (θ (t, x) * Complex.I) * f x) :
    IsControlledAction (schwartzInclusion n) (obsN n ħ) U := by
  refine isControlledAction_schwartz (L := fun t f => phaseCLM θ t f) hħ (fun t f => ?_)
    (fun t₀ => ⟨Metric.ball t₀ 1, Metric.ball_mem_nhds t₀ one_pos, ?_⟩) fun f x => ?_
  · refine Lp.ext ?_
    filter_upwards [hU t (f.toLp 2), (phaseCLM θ t f).coeFn_toLp 2 volume,
      f.coeFn_toLp 2 volume] with x h1 h2 h3
    exact (h2.trans (phaseCLM_apply hθ t f x)).trans ((congrArg _ h3.symm).trans h1.symm)
  · refine isUniformlyBounded_smul ((hasTemperateGrowth_phase hθ).hasUniformTemperateGrowth_slice
      (T := Metric.ball t₀ 1) (p := Subtype.val) (R := ‖t₀‖ + 1) fun t => ?_)
      fun t f x => phaseCLM_apply hθ t f x
    exact (norm_lt_of_mem_ball t.2).le.trans_eq (add_comm _ _) |>.trans (by rw [add_comm])
  · simp only [phaseCLM_apply hθ]
    have h1 := hθ.1.continuous
    fun_prop

end Phase

end QuantumEnsembles
