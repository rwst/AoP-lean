/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralMoments
public import QuantumEnsembles.Means
public import QuantumEnsembles.Subspace
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.CayleySpectralData.SpecTheorem
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation

/-!
# Operators are finite spread

Theorem 8 of the note "Statistical quantities and observables" (`book-problems/QM3/QM3-op2.tex`).

**Theorem 8.** Let `F` be a statistical quantity on the ensembles over `V` with the form `b`. The
following are equivalent.

* (a) There is an observable `A` on `V` with `F(ρ) = tr (A ρ)` for all ensembles `ρ`.
* (b) `F` is the mean of a random variable with a finite mean square on every ensemble.
* (c) For every `ψ ∈ V` there is `c_ψ` with `|b(φ, ψ)| ≤ c_ψ ‖φ‖` for all `φ ∈ V`.

In this case every random variable with the mean `F` has a mean square of at least `M_A(ρ)`, and
there is one for which it is equal to `M_A(ρ)` on every `ρ`.

By Theorem 2, `F(ρ) = tr (G C ρ C†)`, and the form is `b(φ, ψ) = ⟨C φ, G C ψ⟩` (`formOf`); it does
not depend on the choice of `C` and `G` (`IsStateSpace.inner_eq_of_eq_trace`).

**(b) ⇒ (c)** follows the note: with `Aₙ = ∫ λ 1_{|λ| ≤ n} dE` of Lemma 6, `Aₙ ψ` converges to a
vector `y` with `‖y‖² ≤ ∫ λ² dμ_ψ` (Eq. (2) of the note), and `⟨φ, Aₙ ψ⟩ → b(φ, ψ)`
(`IsRandomVariable.exists_inner_eq`). The note says "since `⟨ψ, Aₙ ψ⟩ → b(ψ, ψ)`, also
`⟨φ, Aₙ ψ⟩ → b(φ, ψ)`"; this is polarization, and it uses the means on the states `φ ± ψ`,
`φ ± i ψ`, which are finite by assumption. The mean square is used only on `ψ`.

**(c) ⇒ (a)** is the Riesz theorem, as in the note.

**(a) ⇒ (b).** As in the note, the random variable is the distribution of the values of a
self-adjoint extension of `A`; here the larger space is `H ⊕ H`, as the note suggests after the
proof. The extension is the Hermitian dilation `D = [[0, Ā†], [Ā, 0]]` (TauCeti), which is
self-adjoint because `Ā` is closed and densely defined, and the states are `ι ψ = (ψ, ψ) / √2`:
`D ι ψ = ι A ψ` because `A ⊆ Ā ⊆ Ā†`. The spectral theorem is that of PhyslibAlpha, and the mean
and the mean square of the spectral measure are in `ForPhyslib`. On a mixed ensemble the random
variable is `∑ᵢ pᵢ μ_{ψᵢ}` (`ensembleMeasure`).

**The minimal mean square.** On a pure state `ψ` this is (2). The note does not say how it passes
to mixed ensembles. A random variable is only asked to respect finite mixtures, but by Lemma 6
`μ_ρ(B) = tr (E(B) ρ)`, so `μ_ρ = ∑ᵢ pᵢ μ_{ψᵢ}` for every countable decomposition
(`IsRandomVariable.eq_sum_pure`), and the bound adds up.

## Main definitions

* `ensembleMeasure h ν`: `ρ ↦ ∑ᵢ pᵢ ν(ψᵢ)`;
* `formOf j C G`: the form `⟨C φ, G C ψ⟩`;
* `diagEmbedding H`: `ψ ↦ (ψ, ψ) / √2`.

## Main results

* `IsRandomVariable.eq_sum_pure`: random variables respect countable mixtures;
* `IsRandomVariable.exists_inner_eq`: the core of (b) ⇒ (c), with (2);
* `IsObservable.exists_isRandomVariable`: (a) ⇒ (b), with the mean square `M_A(ρ)`;
* `IsObservable.meanSq_le_lintegral`: every random variable with the mean `tr (A ρ)` has a mean
  square of at least `M_A(ρ)`;
* `IsStateSpace.spread_tfae`: **Theorem 8**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces PhyslibAlpha.ProbabilisticTheory
  MeasureTheory
open TraceClass
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-! ### Random variables and decompositions -/

/-- `tr (A ρ) = ∑ᵢ pᵢ ⟨vᵢ, A vᵢ⟩`, in `ℝ≥0∞`, if the terms are nonnegative. -/
lemma IsStateSpace.hasSum_ofReal_trMul (h : IsStateSpace j X) (ρ : Ensembles j X)
    (A : H →L[ℂ] H) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x))
    (hA : ∀ i, 0 ≤ (⟪j (v i), A (j (v i))⟫_ℂ).re) :
    HasSum (fun i => ENNReal.ofReal (p i) * ENNReal.ofReal (⟪j (v i), A (j (v i))⟫_ℂ).re)
      (ENNReal.ofReal (trMul A ρ).re) := by
  have h1 := Complex.hasSum_re (h.hasSum_trMul ρ A hp hdec)
  simp only [Complex.re_ofReal_mul] at h1
  have h0 : ∀ i, 0 ≤ p i * (⟪j (v i), A (j (v i))⟫_ℂ).re := fun i => mul_nonneg (hp i) (hA i)
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 h1.summable]
  simp_rw [← ENNReal.ofReal_mul (hp _)]
  exact CompleteLattice.summable.hasSum

lemma IsStateSpace.re_trMul_nonneg_of (h : IsStateSpace j X) (ρ : Ensembles j X) {A : H →L[ℂ] H}
    (hA : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) : 0 ≤ (trMul A ρ).re := by
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have h1 := Complex.hasSum_re (h.hasSum_trMul ρ A (fun i => (hp i).le) hdec)
  simp only [Complex.re_ofReal_mul] at h1
  exact h1.nonneg fun i => mul_nonneg (hp i).le (hA _)

/-- The measures `∑ᵢ pᵢ ν(vᵢ)` for a decomposition `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` into states of `V`. If
`ν x (B) = ⟨x, E(B) x⟩` for operators `E(B)`, this does not depend on the decomposition
(`ensembleMeasure_eq_sum`). -/
def ensembleMeasure (h : IsStateSpace j X) (ν : H → Measure ℝ) (ρ : Ensembles j X) :
    Measure ℝ :=
  let d := h.exists_decomposition ρ.2
  Measure.sum fun i : d.choose => ENNReal.ofReal (d.choose_spec.choose_spec.choose i) •
    ν (j (d.choose_spec.choose_spec.choose_spec.choose i))

lemma ensembleMeasure_spec (h : IsStateSpace j X) (ν : H → Measure ℝ) (ρ : Ensembles j X) :
    ∃ (κ : Type u) (p : κ → ℝ) (v : κ → V), (∀ i, 0 ≤ p i) ∧
      (∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) ∧
        ensembleMeasure h ν ρ = Measure.sum fun i => ENNReal.ofReal (p i) • ν (j (v i)) := by
  let d := h.exists_decomposition ρ.2
  obtain ⟨-, hp, -, hdec⟩ := d.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, _, fun i => (hp i).le, hdec, rfl⟩

section EnsembleMeasure

variable {E : Set ℝ → H →L[ℂ] H} {ν : H → Measure ℝ}
  (hν : ∀ x B, MeasurableSet B → ν x B = ENNReal.ofReal (⟪x, E B x⟫_ℂ).re)
  (hE0 : ∀ x B, 0 ≤ (⟪x, E B x⟫_ℂ).re)
include hν hE0

theorem ensembleMeasure_apply (h : IsStateSpace j X) (ρ : Ensembles j X) {B : Set ℝ}
    (hB : MeasurableSet B) : ensembleMeasure h ν ρ B = ENNReal.ofReal (trMul (E B) ρ).re := by
  obtain ⟨κ, p, v, hp, hdec, he⟩ := ensembleMeasure_spec h ν ρ
  rw [he, Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul, hν _ _ hB]
  exact (h.hasSum_ofReal_trMul ρ (E B) hp hdec fun i => hE0 _ _).tsum_eq

/-- `μ_ρ = ∑ᵢ pᵢ ν(vᵢ)` for every decomposition `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|`. -/
theorem ensembleMeasure_eq_sum (h : IsStateSpace j X) (ρ : Ensembles j X) {p : κ → ℝ}
    (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) :
    ensembleMeasure h ν ρ = Measure.sum fun i => ENNReal.ofReal (p i) • ν (j (v i)) := by
  ext B hB
  rw [ensembleMeasure_apply hν hE0 h ρ hB, Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul, hν _ _ hB]
  exact (h.hasSum_ofReal_trMul ρ (E B) hp hdec fun i => hE0 _ _).tsum_eq.symm

/-- `ρ ↦ ∑ᵢ pᵢ ν(vᵢ)` is a random variable, if `E(ℝ) = 1`. -/
theorem isRandomVariable_ensembleMeasure (h : IsStateSpace j X) (hE1 : E Set.univ = 1) :
    IsRandomVariable (ensembleMeasure h ν (j := j) (X := X)) := by
  refine ⟨fun ρ => ⟨?_⟩, fun ρ σ τ s h0 h1 hτ => ?_⟩
  · rw [ensembleMeasure_apply hν hE0 h ρ MeasurableSet.univ, hE1, trMul_one, Complex.one_re,
      ENNReal.ofReal_one]
  · ext B hB
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [ensembleMeasure_apply hν hE0 h _ hB, ensembleMeasure_apply hν hE0 h _ hB,
      ensembleMeasure_apply hν hE0 h _ hB, trMul_mix hτ, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ENNReal.ofReal_add (mul_nonneg h0 (h.re_trMul_nonneg_of ρ (hE0 · B)))
        (mul_nonneg (sub_nonneg.2 h1) (h.re_trMul_nonneg_of σ (hE0 · B))),
      ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (sub_nonneg.2 h1)]

end EnsembleMeasure

variable {μ : Ensembles j X → Measure ℝ}

/-- **A random variable respects countable mixtures**: `μ_ρ = ∑ᵢ pᵢ μ_{vᵢ}` for every
decomposition `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` into unit vectors of `V`. This follows from Lemma 6. -/
theorem IsRandomVariable.eq_sum_pure (hμ : IsRandomVariable μ) (h : IsStateSpace j X)
    (ρ : Ensembles j X) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : κ → V} (hv : ∀ i, ‖j (v i)‖ = 1)
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) :
    μ ρ = Measure.sum fun i => ENNReal.ofReal (p i) • μ (Ensembles.pure h (v i) (hv i)) := by
  ext B hB
  have e : ∀ σ : Ensembles j X, μ σ B = ENNReal.ofReal (trMul (effect μ B) σ).re := fun σ => by
    have := hμ.isProbabilityMeasure σ
    rw [hμ.trMul_effect h hB σ, Complex.ofReal_re, ofReal_measureReal]
  rw [e, Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul, e, h.trMul_pure]
  refine (h.hasSum_ofReal_trMul ρ _ hp hdec fun i => ?_).tsum_eq.symm
  rw [← h.trMul_pure _ _ (hv i), hμ.trMul_effect h hB, Complex.ofReal_re]
  exact measureReal_nonneg

/-! ### The truncations `λ 1_{|λ| ≤ n}` -/

lemma measurable_cutoff (n : ℕ) : Measurable ({x : ℝ | |x| ≤ n}.indicator id) :=
  measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)

lemma abs_cutoff_le_nat (n : ℕ) (x : ℝ) : |{x : ℝ | |x| ≤ n}.indicator id x| ≤ n := by
  by_cases hx : |x| ≤ n
  · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ n} from hx)]; exact hx
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ n} from hx), abs_zero]
    exact Nat.cast_nonneg n

lemma abs_cutoff_le (n : ℕ) (x : ℝ) : |{x : ℝ | |x| ≤ n}.indicator id x| ≤ |x| := by
  by_cases hx : |x| ≤ n
  · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ n} from hx)]; rfl
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ n} from hx), abs_zero]
    exact abs_nonneg x

lemma tendsto_cutoff (x : ℝ) :
    Tendsto (fun n : ℕ => {x : ℝ | |x| ≤ n}.indicator id x) atTop (𝓝 x) := by
  refine tendsto_nhds_of_eventually_eq ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ n} from hN.trans (by exact_mod_cast hn)),
    id]

omit [CompleteSpace H] in
/-- A unit vector in the direction of `v`. -/
lemma exists_eq_smul_unit {v : V} (hv : j v ≠ 0) :
    ∃ u : V, ‖j u‖ = 1 ∧ v = ((‖j v‖ : ℝ) : ℂ) • u := by
  have hn : ‖j v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨(((‖j v‖⁻¹ : ℝ) : ℂ)) • v, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]

namespace IsRandomVariable

variable (h : IsStateSpace j X) (hμ : IsRandomVariable μ)
include h hμ

theorem trMul_cutoffOp (n : ℕ) (ρ : Ensembles j X) :
    trMul (cutoffOp μ n) ρ = ∫ x, {x : ℝ | |x| ≤ n}.indicator id x ∂μ ρ :=
  (hμ.integralOp_spec h (measurable_cutoff n) (abs_cutoff_le_nat n)).2 ρ

theorem tendsto_trMul_cutoffOp {ρ : Ensembles j X} (hi : Integrable (fun x => x) (μ ρ)) :
    Tendsto (fun n : ℕ => trMul (cutoffOp μ n) ρ) atTop (𝓝 ((∫ x, x ∂μ ρ : ℝ) : ℂ)) := by
  simp_rw [hμ.trMul_cutoffOp h]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  exact tendsto_integral_of_dominated_convergence (fun x => |x|)
    (fun n => (measurable_cutoff n).aestronglyMeasurable) hi.abs
    (fun n => .of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cutoff_le n x)
    (.of_forall tendsto_cutoff)

variable {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hint : ∀ ρ, Integrable (fun x => x) (μ ρ))
  (hb : ∀ v (hv : ‖j v‖ = 1), b v v = ∫ x, x ∂μ (Ensembles.pure h v hv))
  (hb0 : ∀ v, j v = 0 → b v v = 0)
include hint hb hb0

/-- `⟨v, Aₙ v⟩ → b(v, v)` if the mean is `b(v, v)` on the pure states. -/
theorem tendsto_inner_cutoffOp_self (v : V) :
    Tendsto (fun n : ℕ => ⟪j v, cutoffOp μ n (j v)⟫_ℂ) atTop (𝓝 (b v v)) := by
  rcases eq_or_ne (j v) 0 with h0 | h0
  · simp only [h0, inner_zero_left, hb0 v h0]; exact tendsto_const_nhds
  obtain ⟨u, hu, hvu⟩ := exists_eq_smul_unit h0
  generalize ‖j v‖ = c at hvu
  subst hvu
  have e1 : ∀ n : ℕ, ⟪j ((c : ℂ) • u), cutoffOp μ n (j ((c : ℂ) • u))⟫_ℂ =
      ((c ^ 2 : ℝ) : ℂ) * trMul (cutoffOp μ n) (Ensembles.pure h u hu) := fun n => by
    rw [h.trMul_pure, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  have e2 : b ((c : ℂ) • u) ((c : ℂ) • u) =
      ((c ^ 2 : ℝ) : ℂ) * ((∫ x, x ∂μ (Ensembles.pure h u hu) : ℝ) : ℂ) := by
    rw [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, hb u hu]
    simp only [smul_eq_mul]
    rw [Complex.conj_ofReal]
    push_cast; ring
  simp_rw [e1, e2]
  exact (hμ.tendsto_trMul_cutoffOp h (hint _)).const_mul _

/-- `⟨w, Aₙ v⟩ → b(w, v)`, by polarization. -/
theorem tendsto_inner_cutoffOp (w v : V) :
    Tendsto (fun n : ℕ => ⟪j w, cutoffOp μ n (j v)⟫_ℂ) atTop (𝓝 (b w v)) := by
  let s : ℕ → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := fun n =>
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun w v => ⟪j w, cutoffOp μ n (j v)⟫_ℂ)
      (by intro u v w; simp [inner_add_left]) (by intro c v w; simp [inner_smul_left])
      (by intro u v w; simp [inner_add_right]) (by intro c v w; simp [inner_smul_right])
  have D := fun x => hμ.tendsto_inner_cutoffOp_self h hint hb hb0 x
  have T := ((((D (w + v)).sub (D (w - v))).sub ((D (w + Complex.I • v)).const_mul Complex.I)).add
    ((D (w - Complex.I • v)).const_mul Complex.I)).const_mul (4⁻¹ : ℂ)
  convert T using 1
  · funext n
    have := LinearMap.four_mul_apply_eq (s n) w v
    simp only [s, LinearMap.mk₂'ₛₗ_apply] at this
    rw [← this]; ring
  · rw [← LinearMap.four_mul_apply_eq b w v]; ring_nf

/-- **The core of (b) ⇒ (c) in Theorem 8.** If the mean of `μ` is `b(v, v)` on the pure states
and the mean square on the pure state `w` is finite, then `b(·, w) = ⟨·, y⟩` with
`‖y‖² ≤ ∫ λ² dμ_w`. -/
theorem exists_inner_eq {w : V} (hw : ‖j w‖ = 1)
    (hsq : Integrable (fun x => x ^ 2) (μ (Ensembles.pure h w hw))) :
    ∃ y : H, ‖y‖ ^ 2 ≤ ∫ x, x ^ 2 ∂μ (Ensembles.pure h w hw) ∧ ∀ v, b v w = ⟪j v, y⟫_ℂ := by
  set ν := μ (Ensembles.pure h w hw)
  have := hμ.isProbabilityMeasure (Ensembles.pure h w hw)
  set s := fun n : ℕ => cutoffOp μ n (j w)
  set tail := fun N : ℕ => ∫ x in {x : ℝ | (N : ℝ) < |x|}, x ^ 2 ∂ν
  have hS : ∀ N : ℕ, MeasurableSet {x : ℝ | (N : ℝ) < |x|} := fun N =>
    measurableSet_lt measurable_const continuous_abs.measurable
  have hd : ∀ N m : ℕ, N ≤ m → dist (s N) (s m) ≤ √(tail N) := by
    intro N m hNm
    rw [dist_comm, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    refine (hμ.norm_cutoffOp_sub_sq_le h hNm w hw).trans ?_
    refine setIntegral_mono_set hsq.integrableOn (.of_forall fun x => sq_nonneg x) ?_
    exact .of_forall fun x hx => hx.1
  have htail : Tendsto tail atTop (𝓝 0) := by
    have e : ∀ N : ℕ, tail N = ∫ x, {x : ℝ | (N : ℝ) < |x|}.indicator (fun x => x ^ 2) x ∂ν :=
      fun N => (integral_indicator (hS N)).symm
    rw [show tail = fun N : ℕ => ∫ x, {x : ℝ | (N : ℝ) < |x|}.indicator (fun x => x ^ 2) x ∂ν
      from funext e]
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
      (fun N => ((measurable_id.pow_const 2).indicator (hS N)).aestronglyMeasurable) hsq
      (fun N => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · by_cases hx : x ∈ {x : ℝ | (N : ℝ) < |x|}
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg x
    · refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop N] with n hn
      exact Set.indicator_of_notMem (fun hx : (n : ℝ) < |x| =>
        absurd (hN.trans (by exact_mod_cast hn)) (not_le.2 hx)) _
  have hsqrt : Tendsto (fun N => √(tail N)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp htail
    rwa [Real.sqrt_zero] at this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hd hsqrt)
  refine ⟨y, ?_, fun v => ?_⟩
  · have hle : ∀ n, ‖s n‖ ^ 2 ≤ ∫ x, x ^ 2 ∂ν := fun n => by
      refine (hμ.norm_integralOp_apply_sq_le h (measurable_cutoff n) (abs_cutoff_le_nat n) w
        hw).trans (integral_mono (hμ.integrable ((measurable_cutoff n).pow_const 2)
          (c := (n : ℝ) ^ 2) (fun x => ?_) _) hsq fun x => ?_)
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutoff_le_nat n x) 2
      · exact sq_le_sq.2 (abs_cutoff_le n x)
    exact le_of_tendsto' (((continuous_pow 2).tendsto _).comp ((continuous_norm.tendsto _).comp hy))
      hle
  · exact tendsto_nhds_unique (hμ.tendsto_inner_cutoffOp h hint hb hb0 v w)
      ((tendsto_const_nhds (x := j v)).inner hy)

end IsRandomVariable

/-! ### Forms -/

/-- The form `b(v, w) = ⟨C v, G C w⟩` of the statistical quantity `F(ρ) = tr (G C ρ C†)`. -/
def formOf (j : V →ₗ[ℂ] H) (C : Module.End ℂ V) (G : H →L[ℂ] H) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => ⟪j (C v), G (j (C w))⟫_ℂ)
    (by intro u v w; simp [inner_add_left]) (by intro c v w; simp [inner_smul_left])
    (by intro u v w; simp [inner_add_right]) (by intro c v w; simp [inner_smul_right])

omit [CompleteSpace H] in
lemma formOf_apply (C : Module.End ℂ V) (G : H →L[ℂ] H) (v w : V) :
    formOf j C G v w = ⟪j (C v), G (j (C w))⟫_ℂ := rfl

/-- The form `⟨v, A w⟩` of an operator `A : V → H`. -/
def innerForm (j A : V →ₗ[ℂ] H) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => ⟪j v, A w⟫_ℂ)
    (by intro u v w; simp [inner_add_left]) (by intro c v w; simp [inner_smul_left])
    (by intro u v w; simp [inner_add_right]) (by intro c v w; simp [inner_smul_right])

omit [CompleteSpace H] in
lemma innerForm_apply (A : V →ₗ[ℂ] H) (v w : V) : innerForm j A v w = ⟪j v, A w⟫_ℂ := rfl

lemma IsStateSpace.hasSum_pure (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) (x : H) :
    HasSum (fun _ : Unit => ((1 : ℝ) : ℂ) • Wigner.proj (j v) x)
      ((Ensembles.pure h v hv).1 x) := by
  convert hasSum_unique (fun _ : Unit => Wigner.proj (j v) x) using 1 <;> first | rfl | simp

/-- `F(v) = b(v, v)` on the pure states. -/
lemma IsStateSpace.coe_eq_formOf_pure (h : IsStateSpace j X) {F : Ensembles j X → ℝ}
    {C : Module.End ℂ V} (hC : C ∈ algebra X) {G : H →L[ℂ] H}
    (hFG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1),
      (F ρ : ℂ) = trace _ hT) (v : V) (hv : ‖j v‖ = 1) :
    (F (Ensembles.pure h v hv) : ℂ) = formOf j C G v v := by
  have := h.hasSum_of_eq_trace hC (Ensembles.pure h v hv) (hFG _).choose_spec
    (fun _ => zero_le_one) (h.hasSum_pure v hv)
  rw [formOf_apply]
  simpa using ((hasSum_unique _).unique this).symm

omit [CompleteSpace H] in
lemma IsStateSpace.formOf_eq_zero (h : IsStateSpace j X) {C : Module.End ℂ V}
    (hC : C ∈ algebra X) (G : H →L[ℂ] H) {v : V} (hv : j v = 0) (w : V) :
    formOf j C G w v = 0 := by
  rw [formOf_apply, h.apply_eq_apply hC (hv.trans (map_zero j).symm), map_zero, map_zero, map_zero,
    inner_zero_right]

omit [CompleteSpace H] in
lemma IsStateSpace.ext_inner (h : IsStateSpace j X) {x y : H}
    (hxy : ∀ v, ⟪j v, x⟫_ℂ = ⟪j v, y⟫_ℂ) : x = y :=
  sub_eq_zero.1 (h.denseRange.eq_zero_of_inner_left ℂ fun u => by
    rw [inner_sub_left, ← inner_conj_symm x, hxy u, inner_conj_symm, sub_self])

/-- The expectation of an observable on a pure state. -/
lemma IsObservable.expectation_pure {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) (v : V) (hv : ‖j v‖ = 1) :
    expectation j A (Ensembles.pure h v hv).1 = ⟪j v, A v⟫_ℂ := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
  have := h.hasSum_expectation (Ensembles.pure h v hv).2 hB hAB (fun _ => zero_le_one)
    (h.hasSum_pure v hv)
  simpa using ((hasSum_unique _).unique this).symm

omit [CompleteSpace H] in
lemma IsObservable.ofReal_re_inner {A : V →ₗ[ℂ] H} (hA : IsObservable j A) (v : V) :
    (((⟪j v, A v⟫_ℂ).re : ℝ) : ℂ) = ⟪j v, A v⟫_ℂ := by
  have := hA v v
  rw [← inner_conj_symm (A v)] at this
  exact Complex.conj_eq_iff_re.1 this.symm

omit [CompleteSpace H] in
/-- **The Riesz theorem on `V`**: if `|f v| ≤ c ‖D v‖`, then `f = ⟨y, D ·⟩`. -/
lemma exists_inner_eq_of_norm_le [CompleteSpace H] {D : V →ₗ[ℂ] H} {f : V →ₗ[ℂ] ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ v, ‖f v‖ ≤ c * ‖D v‖) : ∃ y : H, ∀ v, f v = ⟪y, D v⟫_ℂ := by
  obtain ⟨T, -, hT⟩ := LinearMap.exists_continuousLinearMap_comp_eq hc hf
  exact ⟨(InnerProductSpace.toDual ℂ H).symm T, fun v => by
    rw [InnerProductSpace.toDual_symm_apply, hT]⟩

lemma integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsq : Integrable (fun x => x ^ 2) ν) : Integrable (fun x => x) ν :=
  (hsq.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [abs_nonneg x, sq_abs x])

/-! ### Theorem 8 -/

section Spread

variable {F : Ensembles j X → ℝ} {C : Module.End ℂ V} {G : H →L[ℂ] H}

/-- **Theorem 8, (b) ⇒ (c).** If `F` is the mean of a random variable with a finite mean square on
every ensemble, then `|b(v, w)| ≤ c_w ‖v‖`. -/
theorem IsStateSpace.bound_of_isRandomVariable (h : IsStateSpace j X) (hC : C ∈ algebra X)
    (hFG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1),
      (F ρ : ℂ) = trace _ hT) {μ : Ensembles j X → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x ^ 2) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ) (w : V) :
    ∃ c : ℝ, ∀ v, ‖formOf j C G v w‖ ≤ c * ‖j v‖ := by
  have hint : ∀ ρ, Integrable (fun x => x) (μ ρ) := fun ρ => by
    have := hμ.isProbabilityMeasure ρ
    exact integrable_id_of_sq (hm ρ).1
  have hb : ∀ v (hv : ‖j v‖ = 1), formOf j C G v v = ∫ x, x ∂μ (Ensembles.pure h v hv) :=
    fun v hv => by rw [← (hm _).2, h.coe_eq_formOf_pure hC hFG]
  have hb0 : ∀ v, j v = 0 → formOf j C G v v = 0 := fun v hv => h.formOf_eq_zero hC G hv v
  rcases eq_or_ne (j w) 0 with h0 | h0
  · exact ⟨0, fun v => by rw [h.formOf_eq_zero hC G h0, norm_zero, zero_mul]⟩
  obtain ⟨u, hu, hwu⟩ := exists_eq_smul_unit h0
  obtain ⟨y, -, hy⟩ := hμ.exists_inner_eq h hint hb hb0 hu (hm _).1
  have hc0 := norm_nonneg (j w)
  generalize ‖j w‖ = c at hwu hc0
  subst hwu
  refine ⟨c * ‖y‖, fun v => ?_⟩
  rw [LinearMap.map_smul, smul_eq_mul, hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) hc0

/-- **Theorem 8, (c) ⇒ (a).** If `|b(v, w)| ≤ c_w ‖v‖`, then `F(ρ) = tr (A ρ)` with an observable
`A` on `V`. -/
theorem IsStateSpace.exists_isObservable_of_bound (h : IsStateSpace j X) (hC : C ∈ algebra X)
    (hG : IsSelfAdjoint G)
    (hFG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1),
      (F ρ : ℂ) = trace _ hT) (hb : ∀ w, ∃ c : ℝ, ∀ v, ‖formOf j C G v w‖ ≤ c * ‖j v‖) :
    ∃ A : V →ₗ[ℂ] H, IsObservable j A ∧ ∀ ρ : Ensembles j X, (F ρ : ℂ) = expectation j A ρ.1 := by
  have hy : ∀ w, ∃ y : H, ∀ v, ⟪j v, y⟫_ℂ = formOf j C G v w := fun w => by
    obtain ⟨c, hc⟩ := hb w
    let f : V →ₗ[ℂ] ℂ := (innerₛₗ ℂ (G (j (C w)))).comp (j ∘ₗ C)
    have hf : ∀ v, f v = conj (formOf j C G v w) := fun v => by
      rw [formOf_apply, inner_conj_symm]; rfl
    obtain ⟨y, hy⟩ := exists_inner_eq_of_norm_le (D := j) (f := f) (le_max_right c 0) fun v => by
      rw [hf, RCLike.norm_conj]
      exact (hc v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    refine ⟨y, fun v => ?_⟩
    rw [← inner_conj_symm, ← hy v, hf, RCLike.conj_conj]
  choose y hy using hy
  let A : V →ₗ[ℂ] H :=
    { toFun := y
      map_add' := fun w₁ w₂ => h.ext_inner fun v => by
        rw [hy, inner_add_right, hy, hy, map_add]
      map_smul' := fun c w => h.ext_inner fun v => by
        rw [hy, RingHom.id_apply, inner_smul_right, hy, map_smul, smul_eq_mul] }
  have hA : IsObservable j A := fun v w => by
    change ⟪j v, y w⟫_ℂ = ⟪y v, j w⟫_ℂ
    rw [← inner_conj_symm (y v), hy, hy, formOf_apply, formOf_apply, inner_conj_symm,
      ← ContinuousLinearMap.adjoint_inner_left, hG.adjoint_eq]
  refine ⟨A, hA, fun ρ => ?_⟩
  obtain ⟨B, hB, hAB⟩ := hA.exists_norm_le h
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have h1 := h.hasSum_of_eq_trace hC ρ (hFG ρ).choose_spec (fun i => (hp i).le) hdec
  have h2 := h.hasSum_expectation ρ.2 hB hAB (fun i => (hp i).le) hdec
  refine h1.unique (h2.congr_fun fun i => ?_)
  change _ = _ * ⟪j (v i), y (v i)⟫_ℂ
  rw [hy, formOf_apply]

/-- **The minimal mean square.** If `F(ρ) = tr (A ρ)` with an observable `A`, then every random
variable with the mean `F` has the mean square at least `M_A(ρ)` on every ensemble. -/
theorem IsObservable.meanSq_le_lintegral {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) {μ : Ensembles j X → Measure ℝ} (hμ : IsRandomVariable μ)
    (hm : ∀ ρ, Integrable (fun x => x) (μ ρ) ∧ (expectation j A ρ.1).re = ∫ x, x ∂μ ρ)
    (ρ : Ensembles j X) : meanSq j A ρ.1 ≤ ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ := by
  have hB : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A w⟫_ℂ := fun v w => (hA v w).symm
  obtain ⟨κ, _, p, v, hon, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hv : ∀ i, ‖j (v i)‖ = 1 := fun i => hon.1 i
  rw [meanSq_eq_tsum_of_mem (A := A) (A' := A) h.denseRange hB (fun i => (hp i).le) hdec
    fun i _ => rfl]
  rw [hμ.eq_sum_pure h ρ (fun i => (hp i).le) hv hdec, lintegral_sum_measure]
  refine tsum_le_tsum fun i => ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  gcongr
  set ν := μ (Ensembles.pure h (v i) (hv i))
  have := hμ.isProbabilityMeasure (Ensembles.pure h (v i) (hv i))
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν = ⊤
  · rw [hfin]; exact le_top
  have hsq : Integrable (fun x => x ^ 2) ν := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg x)]
    exact lt_top_iff_ne_top.2 hfin
  have hb : ∀ w (hw : ‖j w‖ = 1), innerForm j A w w = ∫ x, x ∂μ (Ensembles.pure h w hw) :=
    fun w hw => by
      rw [← (hm _).2, hA.expectation_pure h w hw, innerForm_apply, hA.ofReal_re_inner]
  have hb0 : ∀ w, j w = 0 → innerForm j A w w = 0 := fun w hw => by
    rw [innerForm_apply, hw, inner_zero_left]
  obtain ⟨y, hy2, hy⟩ := hμ.exists_inner_eq h (fun ρ => (hm ρ).1) hb hb0 (hv i) hsq
  obtain rfl : A (v i) = y := h.ext_inner fun w => by rw [← hy, innerForm_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun x => sq_nonneg x), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hy2

end Spread

/-! ### The dilation -/

section Dilation

open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
  PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure

variable (H) in
/-- The isometry `ψ ↦ (ψ, ψ) / √2` of `H` into `H ⊕ H`. -/
def diagEmbedding : H →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((((√2)⁻¹ : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ H).prod (ContinuousLinearMap.id ℂ H))

omit [CompleteSpace H] in
lemma diagEmbedding_apply (x : H) : diagEmbedding H x =
    WithLp.toLp 2 ((((√2)⁻¹ : ℝ) : ℂ) • x, (((√2)⁻¹ : ℝ) : ℂ) • x) := rfl

omit [CompleteSpace H] in
lemma inner_diagEmbedding (x y : H) :
    ⟪diagEmbedding H x, diagEmbedding H y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [diagEmbedding_apply, diagEmbedding_apply, WithLp.prod_inner_apply]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc, ← Complex.ofReal_mul, this]
  push_cast; ring

omit [CompleteSpace H] in
lemma norm_diagEmbedding (x : H) : ‖diagEmbedding H x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_diagEmbedding, ← norm_eq_sqrt_re_inner]

lemma adjoint_comp_diagEmbedding :
    (ContinuousLinearMap.adjoint (diagEmbedding H)).comp (diagEmbedding H) = 1 := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_diagEmbedding]
  rfl

/-- **Theorem 8, (a) ⇒ (b).** For an observable `A` on `V` there is a random variable with the mean
`tr (A ρ)` and the mean square `M_A(ρ)` on every ensemble. It is the distribution of the values of
the self-adjoint dilation `[[0, Ā†], [Ā, 0]]` on `H ⊕ H` in the state `(ψ, ψ) / √2`. -/
theorem IsObservable.exists_isRandomVariable {A : V →ₗ[ℂ] H} (hA : IsObservable j A)
    (h : IsStateSpace j X) : ∃ μ : Ensembles j X → Measure ℝ, IsRandomVariable μ ∧
      ∀ ρ : Ensembles j X, Integrable (fun x => x ^ 2) (μ ρ) ∧
        ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ρ = meanSq j A ρ.1 ∧
          ∫ x, x ∂μ ρ = (expectation j A ρ.1).re := by
  have hB : ∀ v w, ⟪A v, j w⟫_ℂ = ⟪j v, A w⟫_ℂ := fun v w => (hA v w).symm
  set T := closureOp j A
  have hT : T.IsClosed := isClosed_closureOp h.denseRange hB
  have hd : Dense (T.domain : Set H) := dense_domain_closureOp h.denseRange hB
  set D := T.hermitianDilation
  have hD : IsSelfAdjoint D := LinearPMap.isSelfAdjoint_hermitianDilation hT hd
  set μS := cayleyRealSpectralMeasure D hD
  have hmax : maximalSpectralIntegral μS = D := cayleyRealSpectralMeasure_eq_maximal D hD
  set ι := diagEmbedding H
  have hTle : T ≤ T.adjoint := (isFormalAdjoint_closureOp h.denseRange hB).le_adjoint hd
  -- `D (ι v) = ι (A v)`
  have hDι : ∀ v : V, ∃ hv : ι (j v) ∈ (maximalSpectralIntegral μS).domain,
      maximalSpectralIntegral μS ⟨ι (j v), hv⟩ = ι (A v) := by
    intro v
    rw [hmax]
    obtain ⟨h1, h2⟩ := exists_mem_closureOp h.denseRange hB v
    set c : ℂ := (((√2)⁻¹ : ℝ) : ℂ)
    have hx : c • j v ∈ T.domain := T.domain.smul_mem c h1
    have hy : c • j v ∈ T.adjoint.domain := hTle.1 hx
    have hTx : T ⟨c • j v, hx⟩ = c • A v := by
      rw [← h2, ← LinearPMap.map_smul]; rfl
    have hTy : T.adjoint ⟨c • j v, hy⟩ = c • A v :=
      (hTle.2 (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) rfl).symm.trans hTx
    refine ⟨LinearPMap.mem_hermitianDilation_domain.2 ⟨hx, hy⟩, ?_⟩
    have := LinearPMap.hermitianDilation_apply_toLp (T := T) ⟨_, hx⟩ ⟨_, hy⟩
    rw [hTx, hTy] at this
    exact this
  set E : Set ℝ → H →L[ℂ] H := fun B =>
    (ContinuousLinearMap.adjoint ι).comp ((ContinuousLinearMapWOT.toCLM (μS B)).comp ι)
  set ν : H → Measure ℝ := fun x => μS.diagonalMeasure (ι x)
  have hEx : ∀ x B, ⟪x, E B x⟫_ℂ = ⟪ι x, μS B (ι x)⟫_ℂ := fun x B => by
    simp only [E, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  have hν : ∀ x B, MeasurableSet B → ν x B = ENNReal.ofReal (⟪x, E B x⟫_ℂ).re := fun x B hB => by
    rw [hEx]; exact μS.diagonalMeasure_apply _ _ hB
  have hE0 : ∀ x B, 0 ≤ (⟪x, E B x⟫_ℂ).re := fun x B => by rw [hEx]; exact μS.re_inner_nonneg _ _
  have hE1 : E Set.univ = 1 := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    simp only [E, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      μS.univ]
    rw [show ContinuousLinearMapWOT.toCLM (1 : WithLp 2 (H × H) →WOT[ℂ] WithLp 2 (H × H)) (ι x) =
      ι x from rfl, inner_diagEmbedding]
    rfl
  refine ⟨ensembleMeasure h ν, isRandomVariable_ensembleMeasure hν hE0 h hE1, fun ρ => ?_⟩
  obtain ⟨Bc, hBc, hAB⟩ := hA.exists_norm_le h
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hsum := ensembleMeasure_eq_sum hν hE0 h ρ (fun i => (hp i).le) hdec
  -- the moments on `ν (j v)`
  have hsq1 : ∀ w : V, ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν (j w) = ‖A w‖ₑ ^ 2 := fun w => by
    obtain ⟨hw, hDw⟩ := hDι w
    rw [← maximalSpectralIntegral_norm_sq μS _ hw, hDw, norm_diagEmbedding, ENNReal.ofReal_pow
      (norm_nonneg _), ofReal_norm]
  have hm1 : ∀ w : V, ∫ x, x ∂ν (j w) = (⟪j w, A w⟫_ℂ).re := fun w => by
    obtain ⟨hw, hDw⟩ := hDι w
    rw [← re_inner_maximalSpectralIntegral μS hw, hDw, inner_diagEmbedding]
  have hlin : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ensembleMeasure h ν ρ = meanSq j A ρ.1 := by
    rw [hsum, lintegral_sum_measure, meanSq_eq_tsum_of_mem (A := A) (A' := A) h.denseRange hB
      (fun i => (hp i).le) hdec fun i _ => rfl]
    refine tsum_congr fun i => ?_
    rw [lintegral_smul_measure, smul_eq_mul, hsq1]
  have hfin : meanSq j A ρ.1 ≠ ⊤ :=
    ((meanSq_mono (D := j ∘ₗ Bc) hAB ρ.1).trans_lt
      (lt_top_iff_ne_top.2 (ρ.2.meanSq_ne_top Bc hBc))).ne
  have hsq : Integrable (fun x => x ^ 2) (ensembleMeasure h ν ρ) := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg x), hlin]
    exact lt_top_iff_ne_top.2 hfin
  refine ⟨hsq, hlin, ?_⟩
  have := (isRandomVariable_ensembleMeasure hν hE0 h hE1).isProbabilityMeasure ρ
  have hint := integrable_id_of_sq hsq
  have h2 := Complex.hasSum_re (h.hasSum_expectation ρ.2 hBc hAB (fun i => (hp i).le) hdec)
  simp only [Complex.re_ofReal_mul] at h2
  rw [← h2.tsum_eq, hsum, integral_sum_measure (hsum ▸ hint)]
  refine tsum_congr fun i => ?_
  rw [integral_smul_measure, hm1, ENNReal.toReal_ofReal (hp i).le, smul_eq_mul]

end Dilation

/-- **Theorem 8: operators are finite spread.** Let `F(ρ) = tr (G C ρ C†)` be a statistical
quantity, with the form `b(v, w) = ⟨C v, G C w⟩`. The following are equivalent.

* (a) There is an observable `A` on `V` with `F(ρ) = tr (A ρ)` for all ensembles `ρ`.
* (b) `F` is the mean of a random variable with a finite mean square on every ensemble.
* (c) For every `w ∈ V` there is `c_w` with `|b(v, w)| ≤ c_w ‖v‖` for all `v ∈ V`. -/
theorem IsStateSpace.spread_tfae (h : IsStateSpace j X) {F : Ensembles j X → ℝ}
    {C : Module.End ℂ V} (hC : C ∈ algebra X) {G : H →L[ℂ] H} (hG : IsSelfAdjoint G)
    (hFG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1),
      (F ρ : ℂ) = trace _ hT) :
    [∃ A : V →ₗ[ℂ] H, IsObservable j A ∧ ∀ ρ : Ensembles j X, (F ρ : ℂ) = expectation j A ρ.1,
      ∃ μ : Ensembles j X → Measure ℝ, IsRandomVariable μ ∧
        ∀ ρ, Integrable (fun x => x ^ 2) (μ ρ) ∧ F ρ = ∫ x, x ∂μ ρ,
      ∀ w, ∃ c : ℝ, ∀ v, ‖formOf j C G v w‖ ≤ c * ‖j v‖].TFAE := by
  tfae_have 1 → 2 := fun ⟨A, hA, hFA⟩ => by
    obtain ⟨μ, hμ, hm⟩ := hA.exists_isRandomVariable h
    exact ⟨μ, hμ, fun ρ => ⟨(hm ρ).1, by rw [(hm ρ).2.2, ← hFA ρ, Complex.ofReal_re]⟩⟩
  tfae_have 2 → 3 := fun ⟨μ, hμ, hm⟩ w => h.bound_of_isRandomVariable hC hFG hμ hm w
  tfae_have 3 → 1 := h.exists_isObservable_of_bound hC hG hFG
  tfae_finish

end QuantumEnsembles
