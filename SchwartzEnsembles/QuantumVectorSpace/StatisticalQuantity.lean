/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.Convex.LinearExtension
public import SchwartzEnsembles.QuantumVectorSpace.Topology

/-!
# The statistical quantities on the ensembles over a quantum vector space

Theorem 2, Corollary 3 and Remark 4 of the note "Statistical quantities and observables"
(`book-problems/QM3/QM3-op2.tex`). A *statistical quantity* is a continuous function on the
ensembles that respects mixing. Let `D(V)` be the ensembles over a quantum vector space `V` and `𝒜`
the algebra of the defining observables.

**Theorem 2.** For a function `F : D(V) → ℝ` that respects mixing the following are equivalent.

* (a) `F` is continuous for `τ_V`.
* (b) There are `C ∈ 𝒜` and `K` with `|F(ρ)| ≤ K M_C(ρ)` for all `ρ`.
* (c) There are `C ∈ 𝒜` and a bounded self-adjoint `G` on `H` with `F(ρ) = tr (G C ρ C†)` for all
  `ρ`.

In this case `F(ρ) = ∑ᵢ pᵢ b(vᵢ, vᵢ)` with `b(v, w) = ⟨C v, G (C w)⟩`, and `F` determines `b`.

**The proofs.** A function that respects mixing extends to a linear functional on all bounded
operators, because the density operators meet every ray from `0` at most once. Then `b(v, w)` is its
value on `|w⟩⟨v|`. For (b) ⇒ (c) the note assumes `‖v‖ ≤ ‖C v‖`; this is not needed. For (a) ⇒ (b)
the note uses a neighbourhood of one ensemble `ρ₀`, and the proof here a sequence of mixtures that
converges to `ρ₀`.

## Main definitions

* `RespectsMixing F`: `F` respects mixing.

## Main results

* `IsStateSpace.statisticalQuantity_tfae`: **Theorem 2**;
* `IsStateSpace.hasSum_of_eq_trace`, `IsStateSpace.inner_eq_of_eq_trace`: the form `b`;
* `IsStateSpace.exists_eq_trace_of_continuous_traceTopology`: **Remark 4**: if `F` is continuous for
  the trace norm, then `F(ρ) = tr (X ρ)` with a bounded `X`;
* `exists_eq_trace_mul`: **Corollary 3**: a function on the density operators of a separable Hilbert
  space that respects mixing and is continuous in trace norm is `tr (X ρ)`, with a bounded
  self-adjoint operator `X`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces ProbabilisticTheory
open TraceClass
open ContinuousLinearMap (posTrace)
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate ComplexStarModule

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {V : Type*} {H : Type u} {ι κ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {X : ι → Module.End ℂ V}

/-- `F` respects mixing: `F(t ρ + (1 - t) σ) = t F(ρ) + (1 - t) F(σ)`. -/
def RespectsMixing (F : Ensembles j X → ℝ) : Prop :=
  ∀ (ρ σ τ : Ensembles j X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    τ.1 = (t : ℂ) • ρ.1 + ((1 - t : ℝ) : ℂ) • σ.1 → F τ = t * F ρ + (1 - t) * F σ

variable {F : Ensembles j X → ℝ}

/-! ### The linear extension -/

/-- A function on the ensembles that respects mixing is the restriction of a linear functional on
the bounded operators. -/
theorem RespectsMixing.exists_linear (hF : RespectsMixing F) (h : IsStateSpace j X) :
    ∃ φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ, ∀ ρ : Ensembles j X, φ ρ.1 = F ρ := by
  classical
  let f : (H →L[ℂ] H) → ℝ := fun ρ => if hρ : IsEnsemble j X ρ then F ⟨ρ, hρ⟩ else 0
  have hf : ∀ ρ : Ensembles j X, f ρ.1 = F ρ := fun ρ => dite_eq_left ρ.2
  obtain ⟨g, hg⟩ := (convex_isEnsemble h).exists_linearMap_eq (f := f)
    (fun ρ hρ σ hσ a b ha hb hab => by
      have h1 := congrArg posTrace hab
      rw [← Complex.coe_smul, ← Complex.coe_smul, ContinuousLinearMap.posTrace_smul ha,
        ContinuousLinearMap.posTrace_smul hb,
        hρ.1.posTrace_eq_one, hσ.1.posTrace_eq_one, mul_one, mul_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff ha hb).1 h1)
    fun ρ hρ σ hσ a b ha hb hab => by
      obtain rfl : b = 1 - a := by linarith
      have hm := convex_isEnsemble h hρ hσ ha hb hab
      refine (hf ⟨_, hm⟩).trans ((hF ⟨ρ, hρ⟩ ⟨σ, hσ⟩ ⟨_, hm⟩ a ha (by linarith) ?_).trans ?_)
      · rw [Complex.coe_smul, Complex.coe_smul]
      · rw [← hf ⟨ρ, hρ⟩, ← hf ⟨σ, hσ⟩]
  let g' : Module.Dual ℝ (H →L[ℂ] H) :=
    { toFun T := g (ℜ T : H →L[ℂ] H)
      map_add' S T := by simp
      map_smul' c T := by simp }
  refine ⟨g'.extendRCLike, fun ρ => ?_⟩
  have hs := ρ.2.1.isSelfAdjoint
  have h1 : g' ρ.1 = F ρ := by
    change g (ℜ ρ.1 : H →L[ℂ] H) = _
    rw [hs.coe_realPart, hg _ ρ.2, hf]
  have h2 : g' ((RCLike.I : ℂ) • ρ.1) = 0 := by
    change g (ℜ ((Complex.I : ℂ) • ρ.1) : H →L[ℂ] H) = _
    rw [realPart_I_smul, hs.imaginaryPart]
    simp
  rw [Module.Dual.extendRCLike_apply, h1, h2]
  simp

/-- `φ(|v⟩⟨v|) = ‖v‖² F(v / ‖v‖)` for `v ∈ V`, if `φ` is linear and extends `F`. -/
lemma IsStateSpace.exists_apply_proj (h : IsStateSpace j X) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hφ : ∀ ρ : Ensembles j X, φ ρ.1 = F ρ) (v : V) : φ (Wigner.proj (j v)) = 0 ∧ j v = 0 ∨
      ∃ ρ : Ensembles j X, φ (Wigner.proj (j v)) = ((‖j v‖ ^ 2 * F ρ : ℝ) : ℂ) ∧
        ∀ A ∈ algebra X, ‖j v‖ ^ 2 * (meanSq j (j ∘ₗ A) ρ.1).toReal = ‖j (A v)‖ ^ 2 := by
  rcases eq_or_ne (j v) 0 with h0 | h0
  · exact .inl ⟨by simp [h0, Wigner.proj], h0⟩
  right
  set c : ℂ := ((‖j v‖⁻¹ : ℝ) : ℂ) with hc
  have hn : ‖j v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hcn : ‖c‖ = ‖j v‖⁻¹ := by rw [hc, Complex.norm_real, norm_inv, norm_norm]
  have h1 : ‖j (c • v)‖ = 1 := by rw [map_smul, norm_smul, hcn, inv_mul_cancel₀ hn]
  have hE := (isEnsemble_proj_iff h h1).2 ⟨_, rfl⟩
  refine ⟨⟨_, hE⟩, ?_, fun A hA => ?_⟩
  · have h2 : Wigner.proj (j v) = ((‖j v‖ ^ 2 : ℝ) : ℂ) • Wigner.proj (j (c • v)) := by
      rw [map_smul, Wigner.proj_smul, hcn, smul_smul, ← Complex.ofReal_mul]
      field_simp
      simp
    rw [h2, map_smul, hφ ⟨_, hE⟩, smul_eq_mul, Complex.ofReal_mul]
  · obtain ⟨B', hB'⟩ := h.exists_formal_adjoint hA
    rw [meanSq_proj h.denseRange hB', enormSq_closureOp h.denseRange hB', LinearMap.comp_apply,
      map_smul, map_smul, ENNReal.toReal_pow, toReal_eNorm, norm_smul, hcn]
    field_simp

/-! ### (b) ⇒ (c) -/

/-- The sum of the terms outside of a finite set. -/
lemma hasSum_ite_mem_zero {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DecidableEq κ] {f : κ → M} {a : M} (hf : HasSum f a) (s : Finset κ) :
    HasSum (fun i => if i ∈ s then 0 else f i) (a - ∑ i ∈ s, f i) := by
  have h1 : HasSum (fun i => if i ∈ s then f i else 0) (∑ i ∈ s, if i ∈ s then f i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at h1
  refine (hf.sub h1).congr_fun fun i => ?_
  split_ifs <;> simp

/-- **The rest of a mixture.** Let `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` be an ensemble over `V`, and
`R = ∑ᵢ qᵢ |vᵢ⟩⟨vᵢ|` with `0 ≤ qᵢ ≤ pᵢ`. If `φ` is linear and extends `F`, and `|F(ρ)| ≤ K M_C(ρ)`
for all `ρ`, then `|φ(R)| ≤ K ∑ᵢ qᵢ ‖C vᵢ‖²`. -/
lemma IsStateSpace.norm_apply_le_tsum (h : IsStateSpace j X) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hφ : ∀ ρ : Ensembles j X, φ ρ.1 = F ρ) {C : Module.End ℂ V} (hC : C ∈ algebra X) {K : ℝ}
    (hK : ∀ ρ : Ensembles j X, |F ρ| ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal) {ρ R : H →L[ℂ] H}
    (hρ : IsEnsemble j X ρ) {p q : κ → ℝ} (hq : ∀ i, 0 ≤ q i) (hqp : ∀ i, q i ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x))
    (hR : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (j (v i)) x) (R x)) :
    ‖φ R‖ ≤ K * ∑' i, q i * ‖j (C (v i))‖ ^ 2 := by
  have hp : ∀ i, 0 ≤ p i := fun i => (hq i).trans (hqp i)
  have hR0 := nonneg_of_hasSum_proj hq hR
  have hs := fun A (hA : A ∈ algebra X) => (h.hasSum_weight_mul_norm_sq hρ hA hp hdec).summable
  have hn : ∀ (A : Module.End ℂ V) i, 0 ≤ q i * ‖j (A (v i))‖ ^ 2 := fun A i =>
    mul_nonneg (hq i) (sq_nonneg _)
  have hsq : ∀ A ∈ algebra X, Summable fun i => q i * ‖j (A (v i))‖ ^ 2 := fun A hA =>
    (hs A hA).of_nonneg_of_le (hn A) fun i => mul_le_mul_of_nonneg_right (hqp i) (sq_nonneg _)
  have hn1 : ∀ i, 0 ≤ q i * ‖j (v i)‖ ^ 2 := hn 1
  have hsq1 : Summable fun i => q i * ‖j (v i)‖ ^ 2 := hsq 1 (one_mem _)
  -- the trace of `R`
  have htr : posTrace R = ∑' i, ENNReal.ofReal (q i) * ‖j (v i)‖ₑ ^ 2 := by
    have h1 := posTrace_conj_eq_tsum hq hR 1
    rwa [one_mul, star_one, mul_one] at h1
  have htr' : posTrace R = ENNReal.ofReal (∑' i, q i * ‖j (v i)‖ ^ 2) := by
    rw [htr, ENNReal.ofReal_tsum_of_nonneg hn1 hsq1]
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_mul (hq i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set c := ∑' i, q i * ‖j (v i)‖ ^ 2
  have hc : 0 ≤ c := tsum_nonneg hn1
  rcases hc.eq_or_lt with h0 | h0
  · -- then every `qᵢ ‖vᵢ‖²` is `0`
    rw [← h0, ENNReal.ofReal_zero, ContinuousLinearMap.posTrace_eq_zero_iff hR0] at htr'
    rw [htr', map_zero, norm_zero]
    have hz : ∀ i, q i * ‖j (C (v i))‖ ^ 2 = 0 := fun i => by
      have h2 : q i * ‖j (v i)‖ ^ 2 ≤ 0 :=
        h0.symm ▸ hsq1.le_tsum i fun k _ => hn1 k
      rcases mul_eq_zero.1 (h2.antisymm (hn1 i)) with h3 | h3
      · rw [h3, zero_mul]
      · have h4 : j (v i) = j 0 := by
          rw [map_zero]; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
        rw [h.apply_eq_apply hC h4, map_zero, map_zero, norm_zero]
        simp
    simp [hz]
  · -- `R / c` is an ensemble
    have hd : IsDensityOperator (((c⁻¹ : ℝ) : ℂ) • R) := isDensityOperator_inv_smul hR0 h0 htr'
    have hq' : ∀ i, 0 ≤ c⁻¹ * q i := fun i => mul_nonneg (inv_nonneg.2 hc) (hq i)
    have hdec' : ∀ x, HasSum (fun i => ((c⁻¹ * q i : ℝ) : ℂ) • Wigner.proj (j (v i)) x)
        ((((c⁻¹ : ℝ) : ℂ) • R) x) := fun x => by
      refine ((hR x).const_smul ((c⁻¹ : ℝ) : ℂ)).congr_fun fun i => ?_
      rw [smul_smul, Complex.ofReal_mul]
    have hE : IsEnsemble j X (((c⁻¹ : ℝ) : ℂ) • R) := ⟨hd, fun A hA => by
      rw [h.meanSq_eq_tsum_of_mem hA hq' hdec' fun _ _ => rfl]
      have h1 := (summable_iff_tsum_ofReal_ne_top (f := fun i => c⁻¹ * q i * ‖j (A (v i))‖ ^ 2)
        fun i => mul_nonneg (hq' i) (sq_nonneg _)).1
          (((hsq A hA).mul_left c⁻¹).congr fun i => (mul_assoc _ _ _).symm)
      refine fun h2 => h1 ((tsum_congr fun i => ?_).trans h2)
      rw [ENNReal.ofReal_mul (hq' i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]⟩
    have h1 := (h.hasSum_weight_mul_norm_sq hE hC hq' hdec').tsum_eq
    simp only [mul_assoc] at h1
    rw [tsum_mul_left] at h1
    have h2 : φ R = ((c * F ⟨_, hE⟩ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← hφ ⟨_, hE⟩, map_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_mul]
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    calc c * |F ⟨_, hE⟩| ≤ c * (K * (c⁻¹ * ∑' i, q i * ‖j (C (v i))‖ ^ 2)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (hK ⟨_, hE⟩) hc
      _ = _ := by field_simp

/-- **(b) ⇒ (c).** If `|F(ρ)| ≤ K M_C(ρ)` for all `ρ`, then `F(ρ) = tr (G C ρ C†)` with a bounded
self-adjoint operator `G`. -/
theorem IsStateSpace.exists_eq_trace_of_le (h : IsStateSpace j X) (hF : RespectsMixing F)
    {C : Module.End ℂ V} (hC : C ∈ algebra X) {K : ℝ}
    (hK : ∀ ρ : Ensembles j X, |F ρ| ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal) :
    ∃ G : H →L[ℂ] H, IsSelfAdjoint G ∧ ∀ ρ : Ensembles j X,
      (F ρ : ℂ) = trace (G * filtered j (j ∘ₗ C) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hC G) := by
  obtain ⟨φ, hφ⟩ := hF.exists_linear h
  -- the form `b(v, w)` is the value on `|w⟩⟨v|`
  let b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => φ (InnerProductSpace.rankOne ℂ (j w) (j v)))
    (by intro u v w; simp) (by intro c v w; simp) (by intro u v w; simp) (by intro c v w; simp)
  have hbv : ∀ v, b v v = φ (Wigner.proj (j v)) := fun v => rfl
  obtain ⟨G, hG, hbG⟩ := LinearMap.exists_isSelfAdjoint_inner_eq (b := b) (D := j ∘ₗ C) (K := K)
    (fun v => by
      rw [hbv]
      rcases h.exists_apply_proj hφ v with ⟨h1, h2⟩ | ⟨ρ, h1, h2⟩
      · rw [LinearMap.comp_apply, h1, h.apply_eq_apply hC (h2.trans (map_zero j).symm)]
        simp
      · rw [LinearMap.comp_apply, h1, ← h2 C hC, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg _), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hK ρ) (sq_nonneg _))
    fun v => by
      rw [hbv]
      rcases h.exists_apply_proj hφ v with ⟨h1, -⟩ | ⟨ρ, h1, -⟩
      · rw [h1, map_zero]
      · rw [h1, Complex.conj_ofReal]
  refine ⟨G, hG, fun ρ => ?_⟩
  obtain ⟨κ, _, p, v, -, hp, -, hdec⟩ := h.exists_decomposition ρ.2
  have hp0 := fun i => (hp i).le
  refine HasSum.unique ?_ (h.hasSum_trace_mul_filtered ρ.2 hC G hp0 hdec)
  -- the values on the partial sums converge, because the rest is small
  have hs := h.hasSum_weight_mul_norm_sq ρ.2 hC hp0 hdec
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s : Finset κ => K * ((meanSq j (j ∘ₗ C) ρ.1).toReal -
      ∑ i ∈ s, p i * ‖j (C (v i))‖ ^ 2)) atTop (𝓝 0) := by
    have h1 := (hs.const_sub (meanSq j (j ∘ₗ C) ρ.1).toReal).const_mul K
    rwa [sub_self, mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
  classical
  set q : κ → ℝ := fun i => if i ∈ s then 0 else p i with hqdef
  have hq : ∀ i, 0 ≤ q i := fun i => by simp only [hqdef]; split_ifs <;> simp [hp0 i]
  have hqp : ∀ i, q i ≤ p i := fun i => by simp only [hqdef]; split_ifs <;> simp [hp0 i]
  set R := ρ.1 - ∑ i ∈ s, (p i : ℂ) • Wigner.proj (j (v i)) with hRdef
  have hR : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (j (v i)) x) (R x) := fun x => by
    have h1 := hasSum_ite_mem_zero (hdec x) s
    rw [hRdef, _root_.sub_apply, _root_.sum_apply]
    refine h1.congr_fun fun i => ?_
    simp only [hqdef]
    split_ifs <;> simp
  have h1 := h.norm_apply_le_tsum hφ hC hK ρ.2 hq hqp hdec hR
  have h2 : ∑' i, q i * ‖j (C (v i))‖ ^ 2 = (meanSq j (j ∘ₗ C) ρ.1).toReal -
      ∑ i ∈ s, p i * ‖j (C (v i))‖ ^ 2 := by
    refine HasSum.tsum_eq ((hasSum_ite_mem_zero hs s).congr_fun fun i => ?_)
    simp only [hqdef]
    split_ifs <;> simp
  rw [← h2, norm_sub_rev]
  refine le_trans (le_of_eq ?_) h1
  rw [hRdef, map_sub, map_sum, hφ]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← hbv, hbG]
  rfl

/-! ### (a) ⇒ (b) -/

/-- The mixture of two ensembles over `V`. -/
def Ensembles.mix (h : IsStateSpace j X) (ρ σ : Ensembles j X) (t : Set.Icc (0 : ℝ) 1) :
    Ensembles j X where
  op := ((t : ℝ) : ℂ) • ρ.1 + ((1 - t : ℝ) : ℂ) • σ.1
  isEnsemble := by
    have h1 := convex_isEnsemble h ρ.2 σ.2 t.2.1 (sub_nonneg.2 t.2.2) (add_sub_cancel _ _)
    rwa [← Complex.coe_smul, ← Complex.coe_smul] at h1

lemma RespectsMixing.map_mix (hF : RespectsMixing F) (h : IsStateSpace j X) (ρ σ : Ensembles j X)
    (t : Set.Icc (0 : ℝ) 1) : F (Ensembles.mix h ρ σ t) = t * F ρ + (1 - t) * F σ :=
  hF ρ σ _ t t.2.1 t.2.2 rfl

/-- **Mixing in a little of ensembles on which `F` is large.** Let `C₀, C₁, … ∈ 𝒜` with
`‖v‖ ≤ ‖Cₙ v‖`. Suppose that `F(tₙ ρₙ + (1 - tₙ) ρ₀) → F(ρ₀)` for all `ρₙ` and `tₙ ∈ [0, 1]` with
`tₙ M_{Cₙ}(ρₙ) ≤ 2⁻ⁿ`. Then `|F(ρ)| ≤ K M_{Cₙ}(ρ)` for some `n` and `K`. -/
theorem IsStateSpace.exists_le_of_tendsto_mix (h : IsStateSpace j X) (hF : RespectsMixing F)
    {C : ℕ → Module.End ℂ V} (hC : ∀ n, C n ∈ algebra X) (hC1 : ∀ n v, ‖j v‖ ≤ ‖j (C n v)‖)
    (ρ₀ : Ensembles j X) (hlim : ∀ (ρ : ℕ → Ensembles j X) (t : ℕ → Set.Icc (0 : ℝ) 1),
      (∀ n, (t n : ℝ) * (meanSq j (j ∘ₗ C n) (ρ n).1).toReal ≤ 2⁻¹ ^ n) →
        Tendsto (fun n => F (Ensembles.mix h (ρ n) ρ₀ (t n))) atTop (𝓝 (F ρ₀))) :
    ∃ (n : ℕ) (K : ℝ), ∀ ρ : Ensembles j X, |F ρ| ≤ K * (meanSq j (j ∘ₗ C n) ρ.1).toReal := by
  by_contra! hcon
  choose ρ hρ using fun n => hcon n (4 ^ n)
  set M : ℕ → ℝ := fun n => (meanSq j (j ∘ₗ C n) (ρ n).1).toReal
  have hM : ∀ n, 1 ≤ M n := fun n => h.one_le_toReal_meanSq (hC n) (hC1 n) (ρ n)
  have hM0 : ∀ n, 0 < M n := fun n => one_pos.trans_le (hM n)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → Set.Icc (0 : ℝ) 1, ∀ n, (t n : ℝ) * M n = 2⁻¹ ^ n := by
    refine ⟨fun n => ⟨2⁻¹ ^ n * (M n)⁻¹, by have := hM0 n; positivity, ?_⟩, fun n => ?_⟩
    · rw [← div_eq_mul_inv, div_le_one (hM0 n)]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (hM n)
    · rw [mul_assoc, inv_mul_cancel₀ (hM0 n).ne', mul_one]
  have h1 := hlim ρ t fun n => (ht n).le
  -- but `tₙ |F(ρₙ)| ≥ 2ⁿ`
  have h2 : ∀ n, (2 : ℝ) ^ n - 2 * |F ρ₀| ≤ |F (Ensembles.mix h (ρ n) ρ₀ (t n))| := fun n => by
    rw [hF.map_mix]
    have ht0 := (t n).2.1
    have ht1 := (t n).2.2
    have h3 : (2 : ℝ) ^ n ≤ t n * |F (ρ n)| := by
      calc (2 : ℝ) ^ n = 4 ^ n * (t n * M n) := by
            rw [ht, ← mul_pow]; norm_num
        _ = t n * (4 ^ n * M n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hρ n).le ht0
    have h4 := abs_sub_abs_le_abs_sub ((t n : ℝ) * F (ρ n)) (-((1 - t n) * F ρ₀))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_mul, abs_of_nonneg ht0,
      abs_of_nonneg (sub_nonneg.2 ht1)] at h4
    nlinarith [abs_nonneg (F ρ₀)]
  have h5 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n - 2 * |F ρ₀|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono h2 h5) _ h1.abs

/-- `‖t ρ + (1 - t) σ - σ‖₁ ≤ 2 t`. -/
lemma Ensembles.traceENorm_mix_sub_le (h : IsStateSpace j X) (ρ σ : Ensembles j X)
    (t : Set.Icc (0 : ℝ) 1) :
    traceENorm ((Ensembles.mix h ρ σ t).1 - σ.1) ≤ ENNReal.ofReal t * 2 := by
  have h1 : (Ensembles.mix h ρ σ t).1 - σ.1 = ((t : ℝ) : ℂ) • (ρ.1 - σ.1) := by
    simp only [Ensembles.mix, Complex.ofReal_sub, Complex.ofReal_one]
    module
  rw [h1, traceENorm_smul _ (isTraceClass_sub ρ.isTraceClass σ.isTraceClass), ← ofReal_norm,
    Complex.norm_of_nonneg t.2.1]
  gcongr
  refine (traceENorm_sub_le_add _ _).trans ?_
  rw [ρ.2.1.traceENorm_eq_one, σ.2.1.traceENorm_eq_one]
  norm_num

/-- `tₙ ρₙ + (1 - tₙ) ρ₀ → ρ₀` in trace norm if `tₙ ≤ 2⁻ⁿ`. -/
lemma Ensembles.tendsto_traceENorm_mix (h : IsStateSpace j X) (ρ : ℕ → Ensembles j X)
    (ρ₀ : Ensembles j X) {t : ℕ → Set.Icc (0 : ℝ) 1} (ht : ∀ n, (t n : ℝ) ≤ 2⁻¹ ^ n) :
    Tendsto (fun n => traceENorm ((Ensembles.mix h (ρ n) ρ₀ (t n)).1 - ρ₀.1)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2⁻¹ ^ n) * 2) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    simpa using ENNReal.Tendsto.mul_const h1 (b := 2) (.inr ENNReal.ofNat_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun n => (Ensembles.traceENorm_mix_sub_le h _ _ _).trans ?_
  gcongr
  exact ht n

namespace IsStateSpace

/-- **(a) ⇒ (b).** A statistical quantity is bounded by a multiple of `M_C`, for some `C ∈ 𝒜`. -/
theorem exists_le_of_continuous (h : IsStateSpace j X) (hF : RespectsMixing F)
    (hc : Continuous F) :
    ∃ C ∈ algebra X, ∃ K : ℝ, ∀ ρ : Ensembles j X, |F ρ| ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal := by
  rcases isEmpty_or_nonempty (Ensembles j X) with he | ⟨⟨ρ₀⟩⟩
  · exact ⟨1, one_mem _, 0, fun ρ => he.elim ρ⟩
  obtain ⟨C, hC, hC0, hmono, hdom⟩ := h.exists_seq_dominating
  have hC1 : ∀ n v, ‖j v‖ ≤ ‖j (C n v)‖ := fun n v => (hC0 v).trans (hmono v (Nat.zero_le n))
  suffices hmain : ∀ (ρ : ℕ → Ensembles j X) (t : ℕ → Set.Icc (0 : ℝ) 1),
      (∀ n, (t n : ℝ) * (meanSq j (j ∘ₗ C n) (ρ n).1).toReal ≤ 2⁻¹ ^ n) →
        Tendsto (fun n => Ensembles.mix h (ρ n) ρ₀ (t n)) atTop (𝓝 ρ₀) by
    obtain ⟨n, K, hK⟩ := h.exists_le_of_tendsto_mix hF hC hC1 ρ₀ fun ρ t ht =>
      (hc.tendsto ρ₀).comp (hmain ρ t ht)
    exact ⟨C n, hC n, K, hK⟩
  intro ρ t ht
  refine Ensembles.tendsto_iff.2 ⟨?_, fun A hA => ?_⟩
  · exact Ensembles.tendsto_traceENorm_mix h ρ ρ₀ fun n =>
      (le_mul_of_one_le_right (t n).2.1 (h.one_le_toReal_meanSq (hC n) (hC1 n) (ρ n))).trans (ht n)
  · -- `M_A` of the mixtures
    obtain ⟨k, c, hc0, hk⟩ := hdom A hA
    set D : Module.End ℂ V → Ensembles j X → ℝ := fun B σ => (meanSq j (j ∘ₗ B) σ.1).toReal
    have hmix : ∀ n, D A (Ensembles.mix h (ρ n) ρ₀ (t n)) - D A ρ₀ =
        t n * D A (ρ n) - t n * D A ρ₀ := fun n => by
      have h1 := congrArg ENNReal.toReal
        (h.meanSq_mix hA (ρ n).2.1 ρ₀.2.1 (t n).2.1 (t n).2.2)
      rw [ENNReal.toReal_add (by have := (ρ n).2.2 A hA; finiteness)
        (by have := ρ₀.2.2 A hA; finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (t n).2.1, ENNReal.toReal_ofReal (sub_nonneg.2 (t n).2.2)] at h1
      change D A (Ensembles.mix h (ρ n) ρ₀ (t n)) = _ at h1
      linear_combination h1
    have hle : ∀ n ≥ k, D A (ρ n) ≤ c ^ 2 * D (C n) (ρ n) := fun n hn => by
      have h1 : meanSq j (j ∘ₗ A) (ρ n).1 ≤ meanSq j (j ∘ₗ ((c : ℂ) • C n)) (ρ n).1 :=
        meanSq_mono (fun v => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, norm_smul,
            Complex.norm_of_nonneg hc0]
          exact (hk v).trans (mul_le_mul_of_nonneg_left (hmono v hn) hc0)) _
      rw [meanSq_smul h (ρ n).2 (hC n), ← ofReal_norm, Complex.norm_of_nonneg hc0,
        ← ENNReal.ofReal_pow hc0] at h1
      have h2 := ENNReal.toReal_mono (by have := (ρ n).2.2 _ (hC n); finiteness) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 : Tendsto (fun n => D A (Ensembles.mix h (ρ n) ρ₀ (t n))) atTop (𝓝 (D A ρ₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n * (c ^ 2 + D A ρ₀)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
          (by norm_num)).mul_const (c ^ 2 + D A ρ₀)
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [eventually_ge_atTop k] with n hn
      have ht0 := (t n).2.1
      have hD0 : 0 ≤ D A ρ₀ := ENNReal.toReal_nonneg
      have hDn : 0 ≤ D A (ρ n) := ENNReal.toReal_nonneg
      have h4 : 1 ≤ D (C n) (ρ n) := h.one_le_toReal_meanSq (hC n) (hC1 n) (ρ n)
      have h5 : (t n : ℝ) * D (C n) (ρ n) ≤ 2⁻¹ ^ n := ht n
      have h6 : (t n : ℝ) ≤ 2⁻¹ ^ n := (le_mul_of_one_le_right ht0 h4).trans h5
      have h7 : (t n : ℝ) * D A (ρ n) ≤ c ^ 2 * 2⁻¹ ^ n := by
        calc (t n : ℝ) * D A (ρ n) ≤ t n * (c ^ 2 * D (C n) (ρ n)) :=
              mul_le_mul_of_nonneg_left (hle n hn) ht0
          _ = c ^ 2 * (t n * D (C n) (ρ n)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg c)
      have h8 : (t n : ℝ) * D A ρ₀ ≤ 2⁻¹ ^ n * D A ρ₀ := mul_le_mul_of_nonneg_right h6 hD0
      rw [hmix, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg ht0 hDn), abs_of_nonneg (mul_nonneg ht0 hD0)]
      linarith
    exact (ENNReal.tendsto_toReal_iff (fun n => (Ensembles.mix h (ρ n) ρ₀ (t n)).2.2 A hA)
      (ρ₀.2.2 A hA)).1 h3

/-- **(c) ⇒ (a).** `ρ ↦ tr (G C ρ C†)` is continuous for `τ_V`. -/
theorem continuous_of_eq_trace (h : IsStateSpace j X) {C : Module.End ℂ V} (hC : C ∈ algebra X)
    {G : H →L[ℂ] H} (hG : ∀ ρ : Ensembles j X,
      (F ρ : ℂ) = trace (G * filtered j (j ∘ₗ C) ρ.1) (h.isTraceClass_mul_filtered ρ.2 hC G)) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro ρ
  have h1 := h.tendsto_traceENorm_filtered hC (tendsto_id (x := 𝓝 ρ))
  rw [← tendsto_ofOperator_iff (fun a => h.isTraceClass_filtered a.2 hC)
    (h.isTraceClass_filtered ρ.2 hC)] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp
    (((tracePairing G).continuous.tendsto _).comp h1)
  have h3 : ∀ σ : Ensembles j X,
      (tracePairing G (ofOperator _ (h.isTraceClass_filtered σ.2 hC))).re = F σ := fun σ => by
    rw [← Complex.ofReal_re (F σ), hG σ]
    rfl
  simp only [Function.comp_def, h3, id] at h2
  exact h2

/-- **Theorem 2: all statistical quantities.** For a function `F` on the ensembles over `V` that
respects mixing the following are equivalent.

* (a) `F` is continuous for `τ_V`.
* (b) There are `C ∈ 𝒜` and `K` with `|F(ρ)| ≤ K M_C(ρ)` for all `ρ`.
* (c) There are `C ∈ 𝒜` and a bounded self-adjoint `G` on `H` with `F(ρ) = tr (G C ρ C†)` for all
  `ρ`. -/
theorem statisticalQuantity_tfae (h : IsStateSpace j X) (hF : RespectsMixing F) :
    [Continuous F,
      ∃ C ∈ algebra X, ∃ K : ℝ, ∀ ρ : Ensembles j X, |F ρ| ≤ K * (meanSq j (j ∘ₗ C) ρ.1).toReal,
      ∃ C ∈ algebra X, ∃ G : H →L[ℂ] H, IsSelfAdjoint G ∧ ∀ ρ : Ensembles j X,
        ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1), (F ρ : ℂ) = trace _ hT].TFAE := by
  tfae_have 1 → 2 := h.exists_le_of_continuous hF
  tfae_have 2 → 3 := fun ⟨C, hC, K, hK⟩ => by
    obtain ⟨G, hG, hFG⟩ := h.exists_eq_trace_of_le hF hC hK
    exact ⟨C, hC, G, hG, fun ρ => ⟨_, hFG ρ⟩⟩
  tfae_have 3 → 1 := fun ⟨C, hC, G, _, hFG⟩ =>
    h.continuous_of_eq_trace hC fun ρ => (hFG ρ).choose_spec
  tfae_finish

/-! ### The form of a statistical quantity -/

/-- **Theorem 2, the form.** If `F(ρ) = tr (G C ρ C†)`, then `F(ρ) = ∑ᵢ pᵢ b(vᵢ, vᵢ)` with
`b(v, w) = ⟨C v, G (C w)⟩`, for every decomposition `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|`. -/
theorem hasSum_of_eq_trace (h : IsStateSpace j X) {C : Module.End ℂ V} (hC : C ∈ algebra X)
    {G : H →L[ℂ] H} (ρ : Ensembles j X) {hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1)}
    (hG : (F ρ : ℂ) = trace _ hT) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ.1 x)) :
    HasSum (fun i => (p i : ℂ) * ⟪j (C (v i)), G (j (C (v i)))⟫_ℂ) (F ρ) :=
  hG ▸ h.hasSum_trace_mul_filtered ρ.2 hC G hp hdec

/-- **Theorem 2: `F` determines `b`.** If `F(ρ) = tr (G C ρ C†) = tr (G' C' ρ C'†)` for all `ρ`,
then `⟨C v, G (C w)⟩ = ⟨C' v, G' (C' w)⟩` for all `v, w ∈ V`. -/
theorem inner_eq_of_eq_trace (h : IsStateSpace j X) {C C' : Module.End ℂ V} (hC : C ∈ algebra X)
    (hC' : C' ∈ algebra X) {G G' : H →L[ℂ] H}
    (hG : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G * filtered j (j ∘ₗ C) ρ.1),
      (F ρ : ℂ) = trace _ hT)
    (hG' : ∀ ρ : Ensembles j X, ∃ hT : IsTraceClass (G' * filtered j (j ∘ₗ C') ρ.1),
      (F ρ : ℂ) = trace _ hT) (v w : V) :
    ⟪j (C v), G (j (C w))⟫_ℂ = ⟪j (C' v), G' (j (C' w))⟫_ℂ := by
  let b : Module.End ℂ V → (H →L[ℂ] H) → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := fun C G =>
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => ⟪j (C v), G (j (C w))⟫_ℂ)
      (by intro u v w; simp [inner_add_left]) (by intro c v w; simp [inner_smul_left])
      (by intro u v w; simp [inner_add_right]) (by intro c v w; simp [inner_smul_right])
  have key : b C G = b C' G' := LinearMap.ext_of_apply_self fun v => by
    change ⟪j (C v), G (j (C v))⟫_ℂ = ⟪j (C' v), G' (j (C' v))⟫_ℂ
    rcases eq_or_ne (j v) 0 with h0 | h0
    · rw [h.apply_eq_apply hC (h0.trans (map_zero j).symm),
        h.apply_eq_apply hC' (h0.trans (map_zero j).symm)]
      simp
    -- the pure state of `v / ‖v‖`, with the weight `‖v‖⁻²`
    have hn : ‖j v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have h1 : ‖j (((‖j v‖⁻¹ : ℝ) : ℂ) • v)‖ = 1 := by
      rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    let ρ : Ensembles j X := ⟨_, (isEnsemble_proj_iff h h1).2 ⟨_, rfl⟩⟩
    have hdec : ∀ x, HasSum (fun _ : Unit => (((‖j v‖⁻¹ ^ 2 : ℝ)) : ℂ) • Wigner.proj (j v) x)
        (ρ.1 x) := fun x => by
      convert hasSum_unique (β := Unit) _
      change Wigner.proj (j (((‖j v‖⁻¹ : ℝ) : ℂ) • v)) x = _
      rw [map_smul, Wigner.proj_smul, Complex.norm_real, norm_inv, norm_norm]
      rfl
    have e1 := h.hasSum_of_eq_trace hC ρ (hG ρ).choose_spec (fun _ => by positivity) hdec
    have e2 := h.hasSum_of_eq_trace hC' ρ (hG' ρ).choose_spec (fun _ => by positivity) hdec
    have e3 := (hasSum_unique _).unique e1 |>.trans ((hasSum_unique _).unique e2).symm
    refine mul_left_cancel₀ ?_ e3
    rw [Complex.ofReal_ne_zero]
    positivity
  exact LinearMap.congr_fun (LinearMap.congr_fun key v) w

/-! ### The topology decides, and the Hilbert space -/

/-- A function that respects mixing and is continuous for trace norm convergence of sequences of
ensembles is `tr (S ρ)` with a bounded self-adjoint operator `S`. -/
theorem exists_eq_trace_of_tendsto (h : IsStateSpace j X) (hF : RespectsMixing F)
    (hc : ∀ (u : ℕ → Ensembles j X) (ρ : Ensembles j X),
      Tendsto (fun n => traceENorm ((u n).1 - ρ.1)) atTop (𝓝 0) →
        Tendsto (fun n => F (u n)) atTop (𝓝 (F ρ))) : ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧
      ∀ ρ : Ensembles j X,
        (F ρ : ℂ) = trace (S * ρ.1) (isTraceClass_mul_left S ρ.isTraceClass) := by
  have hb : ∃ K : ℝ, ∀ ρ : Ensembles j X,
      |F ρ| ≤ K * (meanSq j (j ∘ₗ (1 : Module.End ℂ V)) ρ.1).toReal := by
    rcases isEmpty_or_nonempty (Ensembles j X) with he | ⟨⟨ρ₀⟩⟩
    · exact ⟨0, fun ρ => he.elim ρ⟩
    have h2 := fun ρ : Ensembles j X =>
      h.one_le_toReal_meanSq (C := 1) (one_mem _) (fun _ => le_rfl) ρ
    obtain ⟨n, K, hK⟩ := h.exists_le_of_tendsto_mix hF (C := fun _ => 1) (fun _ => one_mem _)
      (fun _ _ => le_rfl) ρ₀ fun ρ t ht => hc _ _
        (Ensembles.tendsto_traceENorm_mix h ρ ρ₀ fun n =>
          (le_mul_of_one_le_right (t n).2.1 (h2 (ρ n))).trans (ht n))
    exact ⟨K, hK⟩
  obtain ⟨K, hK⟩ := hb
  obtain ⟨S, hS, hFS⟩ := h.exists_eq_trace_of_le hF (one_mem _) hK
  exact ⟨S, hS, fun ρ => (hFS ρ).trans (trace_transport (by rw [h.filtered_one ρ.2]) _)⟩

/-- **Remark 4.** If a function that respects mixing is continuous for the trace norm on the
ensembles over `V`, then it is `tr (S ρ)` with a bounded self-adjoint operator `S`. -/
theorem exists_eq_trace_of_continuous_traceTopology (h : IsStateSpace j X) (hF : RespectsMixing F)
    (hc : Continuous[traceTopology j X, _] F) : ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧
      ∀ ρ : Ensembles j X,
        (F ρ : ℂ) = trace (S * ρ.1) (isTraceClass_mul_left S ρ.isTraceClass) :=
  h.exists_eq_trace_of_tendsto hF fun _ ρ hu =>
    (@Continuous.tendsto _ _ (traceTopology j X) _ F hc ρ).comp
      (Ensembles.tendsto_traceTopology_iff.2 hu)

end IsStateSpace

/-- A separable Hilbert space, without defining observables, is a quantum vector space, and its own
completion. -/
theorem isStateSpace_id [SecondCountableTopology H] :
    IsStateSpace (LinearMap.id : H →ₗ[ℂ] H) (Empty.elim : Empty → Module.End ℂ H) := by
  have hsub : ∀ A : algebra (Empty.elim : Empty → Module.End ℂ H), ∃ c : ℂ, ∀ v, A.1 v = c • v := by
    rintro ⟨A, hA⟩
    rw [algebra, Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hA
    obtain ⟨c, rfl⟩ := hA
    exact ⟨c, fun v => by rw [Module.algebraMap_end_apply]⟩
  have htop : topology (core (LinearMap.id : H →ₗ[ℂ] H)) (Empty.elim : Empty → Module.End ℂ H) =
      (inferInstance : UniformSpace H).toTopologicalSpace := by
    rw [topology_core_eq]
    refine le_antisymm ?_ ?_
    · refine (induced_mono (iInf_le _ (1 : algebra (Empty.elim : Empty → Module.End ℂ H)))).trans ?_
      rw [induced_compose]
      exact (induced_id (t := inferInstance)).le
    · rw [← continuous_iff_le_induced]
      refine continuous_pi fun A => ?_
      obtain ⟨c, hc⟩ := hsub A
      exact (continuous_const_smul c).congr fun v => (hc v).symm
  exact
    { denseRange := Function.surjective_id.denseRange
      inner_obs := fun i => i.elim
      completeSpace := by
        rw [uniformSpace_eq _ _ htop]
        infer_instance
      secondCountableTopology := by
        rw [htop]
        infer_instance }

/-- Without defining observables every density operator is an ensemble. -/
theorem isEnsemble_id_iff [SecondCountableTopology H] {ρ : H →L[ℂ] H} :
    IsEnsemble (LinearMap.id : H →ₗ[ℂ] H) (Empty.elim : Empty → Module.End ℂ H) ρ ↔
      IsDensityOperator ρ := by
  refine ⟨fun h => h.1, fun hρ => ?_⟩
  obtain ⟨κ, _, p, φ, hφ, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  refine ⟨hρ, fun A hA => ?_⟩
  rw [algebra, Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hA
  obtain ⟨c, rfl⟩ := hA
  rw [isStateSpace_id.meanSq_eq_tsum_of_mem (Subalgebra.algebraMap_mem _ c) (fun i => (hp i).le)
    hdec (v := φ) fun _ _ => rfl]
  have h1 : ∀ i, ENNReal.ofReal (p i) * ‖(LinearMap.id : H →ₗ[ℂ] H)
      ((algebraMap ℂ (Module.End ℂ H) c) (φ i))‖ₑ ^ 2 =
        ‖c‖ₑ ^ 2 * (ENNReal.ofReal (p i) * ‖φ i‖ₑ ^ 2) := fun i => by
    rw [LinearMap.id_apply, Module.algebraMap_end_apply, eNorm_smul, mul_pow]
    ring
  rw [tsum_congr h1, ENNReal.tsum_mul_left, tsum_weight_mul_enorm_sq hρ (fun i => (hp i).le) hdec]
  finiteness

/-- **Corollary 3: the conjecture on a Hilbert space.** Let `F` be a function on the density
operators of a separable Hilbert space that respects mixing and is continuous in trace norm. Then there is a
bounded self-adjoint operator `S` with `F(ρ) = tr (S ρ)` for every density operator `ρ`. -/
theorem exists_eq_trace_mul [TopologicalSpace.SeparableSpace H] {F : (H →L[ℂ] H) → ℝ}
    (hF : ∀ ρ σ : H →L[ℂ] H, IsDensityOperator ρ → IsDensityOperator σ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      F ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • σ) = t * F ρ + (1 - t) * F σ)
    (hc : ∀ (u : ℕ → H →L[ℂ] H) (ρ : H →L[ℂ] H), (∀ n, IsDensityOperator (u n)) →
      IsDensityOperator ρ → Tendsto (fun n => traceENorm (u n - ρ)) atTop (𝓝 0) →
        Tendsto (fun n => F (u n)) atTop (𝓝 (F ρ))) :
    ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧ ∀ (ρ : H →L[ℂ] H) (hρ : IsDensityOperator ρ),
      (F ρ : ℂ) = trace (S * ρ) (isTraceClass_mul_left S hρ.isTraceClass) := by
  have := UniformSpace.secondCountable_of_separable H
  have hE := fun ρ : H →L[ℂ] H => isEnsemble_id_iff (ρ := ρ)
  obtain ⟨S, hS, h⟩ := isStateSpace_id.exists_eq_trace_of_tendsto (H := H) (F := fun ρ => F ρ.1)
    (fun ρ σ τ t h0 h1 hτ => by
      change F τ.1 = t * F ρ.1 + (1 - t) * F σ.1
      rw [hτ]
      exact hF _ _ ρ.2.1 σ.2.1 t h0 h1)
    fun u ρ hu => hc _ _ (fun n => (u n).2.1) ρ.2.1 hu
  exact ⟨S, hS, fun ρ hρ => h ⟨ρ, (hE ρ).2 hρ⟩⟩

end QuantumEnsembles
