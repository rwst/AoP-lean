/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.MixingContinuity
public import EnsembleSpace.Quantum.Basic
public import ForPhyslib.QuantumMechanics.TraceNorm
import EnsembleSpace.Quantum.MixingDistance
import ForPhyslib.QuantumMechanics.EntropyOfMixing
import ForPhyslib.QuantumMechanics.NoncommutativeScheffe

/-!
# The quantum ensemble space

Theorem 18 (a) of the note on ensemble space completeness (`book-problems/ES4/ES4.tex`), quantum
case: the density operators of finite entropy on a separable complex Hilbert space `E ≠ 0` of any
dimension form an ensemble space. The entropy is `S(ρ) = -tr ρ log ρ`, in nats. The topology `τ_S`
is the coarsest one in which `ρ`, as an element of the trace class with the trace norm, and the
entropy are continuous. It is the topology of the metric `D(ρ, τ) + |S(ρ) - S(τ)|`, where `D` is the
mixing distance.

* **The entropy axioms** are the statements of `ForPhyslib.QuantumMechanics.EntropyOfMixing`,
  in real numbers. Two density operators are orthogonal exactly when `ρ τ = 0`.
* **Mixing is continuous** by the general argument of `EnsembleSpace.MixingContinuity`, which uses
  only the entropy inequalities and the mixing distance.
* **The topology is second countable** because it is already determined by the entropy and by the
  matrix entries `⟨u, ρ v⟩` for `u, v` in a countable dense set: density operators whose matrix
  entries converge to those of a density operator converge in the trace norm (the non-commutative
  Scheffé lemma).

## Main definitions

* `EnsembleSpace.Quantum.vnEntropy`: the von Neumann entropy as a real number.
* `EnsembleSpace.Quantum.instEnsembleSpace`: the ensemble space `DensityOperator E`.
* `EnsembleSpace.Quantum.entropicMetricSpace`: the metric `D + |ΔS|`.

## Main results

* `EnsembleSpace.Quantum.orthogonal_iff`: two density operators are orthogonal exactly when
  `ρ τ = 0`;
* `EnsembleSpace.Quantum.isInducing_inner`: `τ_S` is the coarsest topology in which the entropy and
  the matrix entries are continuous;
* `EnsembleSpace.Quantum.continuous_mixingDistance`: `D` is continuous for `τ_S`;
* `EnsembleSpace.Quantum.entropicMetricSpace_toTopologicalSpace`: `τ_S` is the topology of the
  metric `D + |ΔS|`.
-/

@[expose] public noncomputable section

open Convexity Filter PhyslibAlpha.ProbabilisticTheory QuantumMechanics Real Topology unitInterval
open scoped ENNReal InnerProductSpace

namespace EnsembleSpace.Quantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The entropy -/

/-- The von Neumann entropy `S(ρ) = -tr ρ log ρ`, in nats. -/
def vnEntropy (ρ : DensityOperator E) : ℝ := (vonNeumannEntropy ρ.1).toReal

lemma vnEntropy_nonneg (ρ : DensityOperator E) : 0 ≤ vnEntropy ρ := ENNReal.toReal_nonneg

/-- Mixing density operators, with complex coefficients. -/
lemma val_mix' (p : I) (ρ τ : DensityOperator E) :
    (mix p ρ τ).1 = ((p : ℝ) : ℂ) • ρ.1 + ((1 - p : ℝ) : ℂ) • τ.1 := by
  rw [val_mix, coe_symm_eq, Complex.coe_smul, Complex.coe_smul]

lemma toReal_mul_add_mul (p : I) (ρ τ : DensityOperator E) :
    (ENNReal.ofReal p * vonNeumannEntropy ρ.1 +
      ENNReal.ofReal (1 - p) * vonNeumannEntropy τ.1).toReal =
        p * vnEntropy ρ + σ p * vnEntropy τ := by
  have h₁ := ρ.vonNeumannEntropy_ne_top
  have h₂ := τ.vonNeumannEntropy_ne_top
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2), coe_symm_eq]
  rfl

lemma toReal_mul_add_mul_add (p : I) (ρ τ : DensityOperator E) :
    (ENNReal.ofReal p * vonNeumannEntropy ρ.1 + ENNReal.ofReal (1 - p) * vonNeumannEntropy τ.1 +
      ENNReal.ofReal (binEntropy p)).toReal =
        binEntropy p + p * vnEntropy ρ + σ p * vnEntropy τ := by
  have h₁ := ρ.vonNeumannEntropy_ne_top
  have h₂ := τ.vonNeumannEntropy_ne_top
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), toReal_mul_add_mul,
    ENNReal.toReal_ofReal (binEntropy_nonneg p.2.1 p.2.2)]
  ring

/-- Concavity. -/
lemma vnEntropy_mix_ge (p : I) (ρ τ : DensityOperator E) :
    p * vnEntropy ρ + σ p * vnEntropy τ ≤ vnEntropy (mix p ρ τ) := by
  rw [← toReal_mul_add_mul]
  refine ENNReal.toReal_mono (mix p ρ τ).vonNeumannEntropy_ne_top ?_
  rw [val_mix']
  exact le_vonNeumannEntropy_smul_add_smul ρ.isDensityOperator τ.isDensityOperator p.2.1 p.2.2

/-- Upper variability bound. -/
lemma vnEntropy_mix_le (p : I) (ρ τ : DensityOperator E) :
    vnEntropy (mix p ρ τ) ≤ binEntropy p + p * vnEntropy ρ + σ p * vnEntropy τ := by
  have h₁ := ρ.vonNeumannEntropy_ne_top
  have h₂ := τ.vonNeumannEntropy_ne_top
  rw [← toReal_mul_add_mul_add]
  refine ENNReal.toReal_mono (by finiteness) ?_
  rw [val_mix']
  exact vonNeumannEntropy_smul_add_smul_le ρ.isDensityOperator τ.isDensityOperator p.2.1 p.2.2

/-- Strict concavity. -/
lemma eq_of_vnEntropy_mix_eq (p : I) (ρ τ : DensityOperator E)
    (h : vnEntropy (mix p ρ τ) = p * vnEntropy ρ + σ p * vnEntropy τ) :
    ρ = τ ∨ p = 0 ∨ p = 1 := by
  by_contra! hne
  obtain ⟨hρτ, hp₀, hp₁⟩ := hne
  have h₁ := ρ.vonNeumannEntropy_ne_top
  have h₂ := τ.vonNeumannEntropy_ne_top
  have hS := (mix p ρ τ).vonNeumannEntropy_ne_top
  rw [← toReal_mul_add_mul, vnEntropy, ENNReal.toReal_eq_toReal_iff' hS (by finiteness),
    val_mix'] at h
  rw [val_mix'] at hS
  exact hρτ (DensityOperator.ext ((vonNeumannEntropy_smul_add_smul_eq_iff ρ.isDensityOperator
    τ.isDensityOperator (unitInterval.pos_iff_ne_zero.2 hp₀) (unitInterval.lt_one_iff_ne_one.2 hp₁)
    hS).1 h))

/-- For `p ∈ (0, 1)` the upper variability bound is attained exactly when `ρ τ = 0`. The condition
does not depend on `p`. -/
lemma vnEntropy_mix_eq_upper_iff (p : I) (ρ τ : DensityOperator E) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    vnEntropy (mix p ρ τ) = binEntropy p + p * vnEntropy ρ + σ p * vnEntropy τ ↔
      ρ.1 * τ.1 = 0 := by
  have h₁ := ρ.vonNeumannEntropy_ne_top
  have h₂ := τ.vonNeumannEntropy_ne_top
  have hS := (mix p ρ τ).vonNeumannEntropy_ne_top
  rw [← toReal_mul_add_mul_add, vnEntropy, ENNReal.toReal_eq_toReal_iff' hS (by finiteness),
    val_mix']
  rw [val_mix'] at hS
  exact vonNeumannEntropy_smul_add_smul_eq_add_binEntropy_iff ρ.isDensityOperator
    τ.isDensityOperator hp₀ hp₁ hS

/-- Density operators with `ρ τ = 0` attain the upper variability bound for every `p`. -/
lemma isOrthogonalFor_of_mul_eq_zero {ρ τ : DensityOperator E} (h : ρ.1 * τ.1 = 0) :
    IsOrthogonalFor vnEntropy ρ τ := by
  intro p
  rcases p.2.1.eq_or_lt with hp₀ | hp₀
  · obtain rfl : p = 0 := Subtype.ext hp₀.symm
    simp
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · obtain rfl : p = 1 := Subtype.ext hp₁
    simp
  exact (vnEntropy_mix_eq_upper_iff p ρ τ hp₀ hp₁).2 h

lemma isOrthogonalFor_iff {ρ τ : DensityOperator E} :
    IsOrthogonalFor vnEntropy ρ τ ↔ ρ.1 * τ.1 = 0 := by
  refine ⟨fun h ↦ ?_, isOrthogonalFor_of_mul_eq_zero⟩
  have hh : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  exact (vnEntropy_mix_eq_upper_iff ⟨2⁻¹, by norm_num, by norm_num⟩ ρ τ hh (by norm_num)).1 (h _)

/-- Mixtures preserve orthogonality. -/
lemma isOrthogonalFor_mix_iff' (p : I) (ρ τ υ : DensityOperator E) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    IsOrthogonalFor vnEntropy ρ τ ∧ IsOrthogonalFor vnEntropy ρ υ ↔
      IsOrthogonalFor vnEntropy ρ (mix p τ υ) := by
  rw [isOrthogonalFor_iff, isOrthogonalFor_iff, isOrthogonalFor_iff, val_mix',
    mul_smul_add_smul_eq_zero_iff ρ.isDensityOperator.nonneg τ.isDensityOperator.nonneg
      υ.isDensityOperator.nonneg hp₀ hp₁]

/-! ### The topology `τ_S` -/

/-- A density operator as an element of the trace class, with the trace norm. -/
def DensityOperator.toTraceClass (ρ : DensityOperator E) : TraceClass E :=
  .ofOperator ρ.1 ρ.isDensityOperator.isTraceClass

/-- A density operator in the trace class, together with its entropy. -/
def toProd (ρ : DensityOperator E) : TraceClass E × ℝ := (ρ.toTraceClass, vnEntropy ρ)

/-- The topology `τ_S`: the coarsest one in which the density operator, as an element of the trace
class, and the entropy are continuous. -/
instance : TopologicalSpace (DensityOperator E) := .induced toProd inferInstance

lemma isEmbedding_toProd : IsEmbedding (toProd (E := E)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ DensityOperator.ext (congrArg (fun q ↦ q.1.1) h)⟩

lemma continuous_toTraceClass : Continuous (DensityOperator.toTraceClass (E := E)) :=
  continuous_fst.comp isEmbedding_toProd.continuous

lemma continuous_vnEntropy : Continuous (vnEntropy (E := E)) :=
  continuous_snd.comp isEmbedding_toProd.continuous

/-- The trace distance is half the distance in the trace norm. -/
lemma mixingDistance_eq_norm (ρ τ : DensityOperator E) :
    mixingDistance ρ τ = ‖ρ.toTraceClass - τ.toTraceClass‖ / 2 := by
  rw [mixingDistance_eq_traceDistance, traceDistance, traceENorm_eq_ofReal
    (isTraceClass_sub ρ.isDensityOperator.isTraceClass τ.isDensityOperator.isTraceClass),
    ENNReal.toReal_ofReal (traceNorm_nonneg _ _)]
  rfl

/-- The mixing distance is continuous for `τ_S`. -/
theorem continuous_mixingDistance :
    Continuous fun q : DensityOperator E × DensityOperator E ↦ mixingDistance q.1 q.2 := by
  simp only [mixingDistance_eq_norm]
  exact ((continuous_toTraceClass.comp continuous_fst).sub
    (continuous_toTraceClass.comp continuous_snd)).norm.div_const 2

/-- Convergence of the mixing distance is convergence in the trace norm. -/
lemma tendsto_mixingDistance_iff {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E}
    {ρ : DensityOperator E} :
    Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0) ↔
      Tendsto (fun n ↦ (u n).toTraceClass) l (𝓝 ρ.toTraceClass) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := fun n ↦ (u n).toTraceClass)]
  simp only [mixingDistance_eq_norm]
  exact ⟨fun h ↦ by simpa only [div_mul_cancel₀ _ (two_ne_zero' ℝ), zero_mul] using h.mul_const 2,
    fun h ↦ by simpa only [zero_div] using h.div_const 2⟩

/-- Convergence in `τ_S` is convergence of the mixing distance and of the entropy. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E} {ρ : DensityOperator E} :
    Tendsto u l (𝓝 ρ) ↔ Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0) ∧
      Tendsto (fun n ↦ vnEntropy (u n)) l (𝓝 (vnEntropy ρ)) := by
  rw [isEmbedding_toProd.tendsto_nhds_iff, toProd, nhds_prod_eq, tendsto_prod_iff',
    tendsto_mixingDistance_iff]
  rfl

/-- The neighbourhoods of `ρ` for `τ_S` are those of the metric `D + |ΔS|`. -/
lemma nhds_eq_comap (ρ : DensityOperator E) :
    𝓝 ρ = comap (fun τ ↦ mixingDistance τ ρ + |vnEntropy τ - vnEntropy ρ|) (𝓝 0) := by
  refine le_antisymm (Tendsto.le_comap ?_) (tendsto_id'.1 (tendsto_iff.2 ⟨?_, ?_⟩))
  · have h : Continuous fun τ : DensityOperator E ↦
        mixingDistance τ ρ + |vnEntropy τ - vnEntropy ρ| :=
      (continuous_mixingDistance.comp (continuous_id.prodMk continuous_const)).add
        (continuous_vnEntropy.sub continuous_const).abs
    simpa using h.tendsto ρ
  · exact squeeze_zero (fun _ ↦ mixingDistance_nonneg _ _)
      (fun _ ↦ le_add_of_nonneg_right (abs_nonneg _)) tendsto_comap
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun τ ↦ le_add_of_nonneg_left (mixingDistance_nonneg τ ρ)) tendsto_comap

/-! ### Matrix entries and second countability -/

/-- The mixing distance tends to zero if the matrix entries between vectors of a dense set
converge. -/
lemma tendsto_mixingDistance_of_tendsto_inner {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E}
    {ρ : DensityOperator E} {s : Set E} (hs : Dense s)
    (h : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun n ↦ ⟪x, (u n).1 y⟫_ℂ) l (𝓝 ⟪x, ρ.1 y⟫_ℂ)) :
    Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0) := by
  simp only [mixingDistance_eq_traceDistance, traceDistance]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_traceENorm_of_tendsto_inner_of_dense (fun n ↦ (u n).isDensityOperator)
      ρ.isDensityOperator hs h)).div_const 2

/-- Convergence of the mixing distance is convergence of the trace norm in `[0, ∞]`. -/
lemma tendsto_traceENorm_sub {ι : Type*} {l : Filter ι} {u : ι → DensityOperator E}
    {ρ : DensityOperator E} (h : Tendsto (fun n ↦ mixingDistance (u n) ρ) l (𝓝 0)) :
    Tendsto (fun n ↦ traceENorm ((u n).1 - ρ.1)) l (𝓝 0) := by
  have hD := ENNReal.tendsto_ofReal (h.const_mul 2)
  rw [mul_zero, ENNReal.ofReal_zero] at hD
  refine hD.congr fun n ↦ ?_
  rw [mixingDistance_eq_traceDistance, traceDistance, mul_div_cancel₀ _ (two_ne_zero' ℝ),
    ENNReal.ofReal_toReal (traceENorm_ne_top_iff.2 (isTraceClass_sub
      (u n).isDensityOperator.isTraceClass ρ.isDensityOperator.isTraceClass))]

/-- The matrix entries of the density operator are continuous for `τ_S`. -/
lemma continuous_inner (x y : E) : Continuous fun ρ : DensityOperator E ↦ ⟪x, ρ.1 y⟫_ℂ := by
  refine continuous_iff_continuousAt.2 fun ρ ↦ ?_
  have h : Tendsto (fun τ : DensityOperator E ↦ traceENorm (τ.1 - ρ.1)) (𝓝 ρ) (𝓝 0) :=
    tendsto_traceENorm_sub (tendsto_iff.1 (tendsto_id (x := 𝓝 ρ))).1
  exact ((innerSL ℂ x).continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℂ E y).continuous.tendsto _).comp
      (tendsto_of_tendsto_traceENorm h))

/-- `τ_S` is the coarsest topology in which the entropy and the matrix entries `⟨dᵢ, ρ dⱼ⟩` are
continuous, for any family `d` of vectors with dense range. -/
theorem isInducing_inner {ι : Type*} {d : ι → E} (hd : DenseRange d) :
    IsInducing fun ρ : DensityOperator E ↦
      ((fun q : ι × ι ↦ ⟪d q.1, ρ.1 (d q.2)⟫_ℂ), vnEntropy ρ) := by
  refine isInducing_iff_nhds.2 fun ρ ↦ le_antisymm ?_ ?_
  · exact ((continuous_pi fun q : ι × ι ↦ continuous_inner (d q.1) (d q.2)).prodMk
      continuous_vnEntropy).continuousAt.le_comap
  · have h := tendsto_comap (f := fun τ : DensityOperator E ↦
      ((fun q : ι × ι ↦ ⟪d q.1, τ.1 (d q.2)⟫_ℂ), vnEntropy τ))
      (x := 𝓝 ((fun q : ι × ι ↦ ⟪d q.1, ρ.1 (d q.2)⟫_ℂ), vnEntropy ρ))
    refine tendsto_id'.1 (tendsto_iff.2 ⟨?_, (continuous_snd.tendsto _).comp h⟩)
    refine tendsto_mixingDistance_of_tendsto_inner hd ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (((continuous_apply (i, j)).comp continuous_fst).tendsto _).comp h

instance [TopologicalSpace.SeparableSpace E] : SecondCountableTopology (DensityOperator E) :=
  (isInducing_inner (TopologicalSpace.denseRange_denseSeq E)).secondCountableTopology

/-! ### The ensemble space -/

/-- A pure state `|ψ⟩⟨ψ|`. -/
def pureState (ψ : E) (hψ : ‖ψ‖ = 1) : DensityOperator E :=
  ⟨Wigner.proj ψ, isDensityOperator_proj hψ, by simp [vonNeumannEntropy_proj hψ]⟩

@[simp] lemma vnEntropy_pureState (ψ : E) (hψ : ‖ψ‖ = 1) : vnEntropy (pureState ψ hψ) = 0 := by
  simp [vnEntropy, pureState, vonNeumannEntropy_proj hψ]

instance [Nontrivial E] : Nonempty (DensityOperator E) :=
  let ⟨ψ, hψ⟩ := exists_norm_eq E zero_le_one
  ⟨pureState ψ hψ⟩

/-- **Theorem 18 (a)**, quantum case. The density operators of finite entropy on a separable Hilbert
space `E ≠ 0`, with the topology `τ_S`, form an ensemble space. -/
instance instEnsembleSpace [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    EnsembleSpace (DensityOperator E) :=
  ofNhdsEqComap vnEntropy nhds_eq_comap vnEntropy_mix_ge eq_of_vnEntropy_mix_eq vnEntropy_mix_le
    (fun p ρ τ h₀ h₁ h ↦ isOrthogonalFor_of_mul_eq_zero
      ((vnEntropy_mix_eq_upper_iff p ρ τ h₀ h₁).1 h))
    isOrthogonalFor_mix_iff'

section

variable [TopologicalSpace.SeparableSpace E] [Nontrivial E]

@[simp] lemma entropy_eq_vnEntropy (ρ : DensityOperator E) : entropy ρ = vnEntropy ρ := rfl

/-- Two density operators are orthogonal exactly when `ρ τ = 0`, that is, when their supports are
orthogonal. -/
lemma orthogonal_iff {ρ τ : DensityOperator E} : Orthogonal ρ τ ↔ ρ.1 * τ.1 = 0 :=
  isOrthogonalFor_iff

end

/-! ### `τ_S` is the topology of `D + |ΔS|` -/

variable (E) in
/-- The metric `D(ρ, τ) + |S(ρ) - S(τ)|`. -/
@[implicit_reducible]
def entropicMetricSpace : MetricSpace (DensityOperator E) where
  dist ρ τ := mixingDistance ρ τ + |vnEntropy ρ - vnEntropy τ|
  dist_self ρ := by simp
  dist_comm ρ τ := by rw [mixingDistance_comm, abs_sub_comm]
  dist_triangle ρ τ υ := by
    linarith [mixingDistance_triangle ρ τ υ,
      abs_sub_le (vnEntropy ρ) (vnEntropy τ) (vnEntropy υ)]
  eq_of_dist_eq_zero {ρ τ} h := eq_of_mixingDistance_eq_zero_of_entropy vnEntropy_mix_ge
    vnEntropy_mix_le eq_of_vnEntropy_mix_eq
    ((add_eq_zero_iff_of_nonneg (mixingDistance_nonneg ρ τ) (abs_nonneg _)).1 h).1

variable (E) in
/-- `τ_S` is the topology of the metric `D + |ΔS|`. -/
theorem entropicMetricSpace_toTopologicalSpace :
    (entropicMetricSpace E).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (DensityOperator E)) := by
  refine TopologicalSpace.ext_nhds fun ρ ↦ ?_
  rw [nhds_eq_comap ρ]
  let := entropicMetricSpace E
  exact (nhds_comap_dist ρ).symm

end EnsembleSpace.Quantum
