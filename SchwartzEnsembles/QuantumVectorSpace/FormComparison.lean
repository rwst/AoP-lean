/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.GibbsSum
import Mathlib.Combinatorics.Hall.Basic

/-!
# Counting the states of an observable that lies above another one

Let `N₀ = ∑ₖ ωₖ |bₖ⟩⟨bₖ|` and `N = ∑ᵢ ω'ᵢ |b'ᵢ⟩⟨b'ᵢ|` be two positive observables with discrete
values, and let `N₀ ≤ N` in the sense of quadratic forms: the mean of `N₀` is at most that of `N` in
every state. Then the values of `N` are at least those of `N₀`, counted with their multiplicities.
This is a consequence of the min-max principle. It is proved here from the dimensions of the
subspaces of the states with `N ≤ E`.

It is stated in this form: there is a one-to-one map `φ` from the states `b'ᵢ` to the states `bₖ`
with `ω_{φ(i)} ≤ ω'ᵢ`. So every sum of a decreasing function over the values of `N` is at most the
same sum for `N₀`.

## Main definitions

* `formValue b ω x`: the mean `∑ₖ ωₖ |⟨bₖ, x⟩|²` of `N₀` in `x`, with the value `∞` if the sum
  diverges;
* `FormLE b ω b' ω'`: `N₀ ≤ N`.

## Main results

* `FormLE.exists_injective`: the comparison of the values;
* `FormLE.ncard_le`: there are at most as many states with `N ≤ E` as there are with `N₀ ≤ E`;
* `FormLE.partitionFn_le`: `tr e^{-βN} ≤ tr e^{-βN₀}`;
* `FormLE.summable_inv_pow`: if `tr N₀^{-p}` is finite, so is `tr N^{-p}`;
* `FormLE.energy_le`: the mean of `N₀` is at most that of `N` in every ensemble;
* `formLE_of_forall`: it is enough to compare the means in the states of a space `V` that contains
  the `b'ᵢ`.
-/

open Filter Topology QuantumMechanics
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

variable {H κ κ' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {b : HilbertBasis κ ℂ H} {ω : κ → ℝ} {b' : HilbertBasis κ' ℂ H} {ω' : κ' → ℝ}

/-- The mean `∑ₖ ωₖ |⟨bₖ, x⟩|² ∈ [0, ∞]` of the observable `∑ₖ ωₖ |bₖ⟩⟨bₖ|` in `x`. -/
def formValue (b : HilbertBasis κ ℂ H) (ω : κ → ℝ) (x : H) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (ω k) * ‖⟪b k, x⟫_ℂ‖ₑ ^ 2

/-- `∑ₖ ωₖ |bₖ⟩⟨bₖ| ≤ ∑ᵢ ω'ᵢ |b'ᵢ⟩⟨b'ᵢ|` in the sense of quadratic forms. -/
def FormLE (b : HilbertBasis κ ℂ H) (ω : κ → ℝ) (b' : HilbertBasis κ' ℂ H) (ω' : κ' → ℝ) : Prop :=
  ∀ x, formValue b ω x ≤ formValue b' ω' x

/-- The mean in `∑_{i ∈ s} cᵢ bᵢ`. -/
lemma formValue_sum (b : HilbertBasis κ ℂ H) (ω : κ → ℝ) (s : Finset κ) (c : κ → ℂ) :
    formValue b ω (∑ i ∈ s, c i • b i) = ∑ i ∈ s, ENNReal.ofReal (ω i) * ‖c i‖ₑ ^ 2 := by
  classical
  have h : ∀ k, ⟪b k, ∑ i ∈ s, c i • b i⟫_ℂ = if k ∈ s then c k else 0 := fun k => by
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  rw [formValue, tsum_eq_sum (s := s) fun k hk => by simp [h, hk]]
  exact Finset.sum_congr rfl fun k hk => by rw [h, ite_eq_left hk]

/-- The mean is lower semicontinuous. -/
lemma formValue_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {x : α → H} {y : H}
    (hx : Tendsto x l (𝓝 y)) {C : ℝ≥0∞} (hC : ∀ᶠ a in l, formValue b ω (x a) ≤ C) :
    formValue b ω y ≤ C := by
  rw [formValue, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h : Tendsto (fun a => ∑ k ∈ s, ENNReal.ofReal (ω k) * ‖⟪b k, x a⟫_ℂ‖ₑ ^ 2) l
      (𝓝 (∑ k ∈ s, ENNReal.ofReal (ω k) * ‖⟪b k, y⟫_ℂ‖ₑ ^ 2)) :=
    tendsto_finsetSum s fun k _ => ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_pow 2).tendsto _ |>.comp
        (continuous_eNorm.tendsto _ |>.comp (tendsto_const_nhds.inner hx)))
      (.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto h (hC.mono fun a ha => (sum_le_tsum s).trans ha)

/-- **A criterion for `N₀ ≤ N`.** Let `V` be a space of states on which `N` acts, and which contains
the states `b'ᵢ`. If the mean of `N₀` is at most `⟨v, N v⟩` for every `v ∈ V`, then `N₀ ≤ N`. -/
theorem formLE_of_forall {V : Type*} [AddCommGroup V] [Module ℂ V] {j : V →ₗ[ℂ] H}
    {N : Module.End ℂ V} (hω' : ∀ i, 0 ≤ ω' i) {v : κ' → V} (hv : ∀ i, j (v i) = b' i)
    (hN : ∀ i, j (N (v i)) = (ω' i : ℂ) • b' i)
    (h : ∀ u, formValue b ω (j u) ≤ ENNReal.ofReal (⟪j u, j (N u)⟫_ℂ).re) :
    FormLE b ω b' ω' := by
  classical
  intro x
  have hx := b'.hasSum_repr x
  refine formValue_le_of_tendsto hx (Eventually.of_forall fun s => ?_)
  set c : κ' → ℂ := fun i => b'.repr x i
  have hc : ∀ i, c i = ⟪b' i, x⟫_ℂ := fun i => b'.repr_apply_apply x i
  have h1 : j (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • b' i := by simp [hv]
  have h2 : j (N (∑ i ∈ s, c i • v i)) = ∑ i ∈ s, (c i * ω' i) • b' i := by
    simp only [map_sum, map_smul, hN, smul_smul]
  have h3 : (⟪∑ i ∈ s, c i • b' i, ∑ i ∈ s, (c i * ω' i) • b' i⟫_ℂ).re =
      ∑ i ∈ s, ω' i * ‖c i‖ ^ 2 := by
    rw [b'.orthonormal.inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  have h4 := h (∑ i ∈ s, c i • v i)
  rw [h1, h2, h3, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hω' i) (sq_nonneg _)] at h4
  refine h4.trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_le_tsum s))
  rw [ENNReal.ofReal_mul (hω' i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hc]

namespace FormLE

variable (h : FormLE b ω b' ω')
include h

/-- Finitely many states with `N ≤ E` are not more than all states with `N₀ ≤ E`. -/
theorem card_le {E : ℝ} (hE : 0 ≤ E) (hfin : {k | ω k ≤ E}.Finite) {s : Finset κ'}
    (hs : ∀ i ∈ s, ω' i ≤ E) : s.card ≤ hfin.toFinset.card := by
  classical
  -- the coordinates of the states with `N₀ ≤ E`, on the span of the `b'ᵢ` with `i ∈ s`
  let L : (s → ℂ) →ₗ[ℂ] (hfin.toFinset → ℂ) :=
    LinearMap.pi fun k => (innerSL ℂ (b k)).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ (fun i : s => b' i)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    let c' : κ' → ℂ := fun i => if hi : i ∈ s then c ⟨i, hi⟩ else 0
    set x : H := ∑ i ∈ s, c' i • b' i with hx
    have hx' : Fintype.linearCombination ℂ (fun i : s => b' i) c = x := by
      rw [Fintype.linearCombination_apply, hx, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun i _ => by simp [c']
    have h0 : ∀ k, ω k ≤ E → ⟪b k, x⟫_ℂ = 0 := fun k hk => by
      have := congrFun hc ⟨k, hfin.mem_toFinset.2 hk⟩
      rwa [← hx']
    have hx0 : x ≠ 0 := by
      intro h1
      refine hne (funext fun i => ?_)
      have h2 : ⟪b' i, x⟫_ℂ = c i := by
        rw [hx, inner_sum, Finset.sum_eq_single i.1]
        · simp [inner_smul_right, c', b'.orthonormal.1 i.1]
        · intro l _ hl
          rw [inner_smul_right, b'.orthonormal.2 (Ne.symm hl), mul_zero]
        · exact fun hi => absurd i.2 hi
      rw [← h2, h1, inner_zero_right]
      rfl
    -- the mean of `N` in `x` is at most `E ‖x‖²`
    have h1 : formValue b' ω' x ≤ ENNReal.ofReal E * ‖x‖ₑ ^ 2 := by
      rw [← tsum_enorm_inner_sq b' x, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun i => ?_
      by_cases hi : i ∈ s
      · gcongr
        exact hs i hi
      · have : ⟪b' i, x⟫_ℂ = 0 := by
          rw [hx, inner_sum]
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [inner_smul_right, b'.orthonormal.2 (fun h : i = l => hi (h.symm ▸ hl)), mul_zero]
        simp [this]
    -- the mean of `N₀` in `x` is larger than `E ‖x‖²`
    have h2 : ENNReal.ofReal E * ‖x‖ₑ ^ 2 < formValue b ω x := by
      rw [← tsum_enorm_inner_sq b x, ← ENNReal.tsum_mul_left]
      obtain ⟨k, hk⟩ : ∃ k, ⟪b k, x⟫_ℂ ≠ 0 := by
        by_contra! hall
        refine hx0 (eNorm_eq_zero.1 ?_)
        have := tsum_enorm_inner_sq b x
        simp_rw [hall] at this
        simpa using this.symm
      refine ENNReal.tsum_lt_tsum (i := k) ?_ (fun l => ?_) ?_
      · rw [ENNReal.tsum_mul_left, tsum_enorm_inner_sq]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      · by_cases hl : ω l ≤ E
        · simp [h0 l hl]
        · gcongr
          exact (not_le.1 hl).le
      · have hk' : E < ω k := not_le.1 fun hle => hk (h0 k hle)
        refine (ENNReal.mul_lt_mul_iff_left (by simpa using hk)
          (ENNReal.pow_ne_top eNorm_ne_top)).2 ?_
        exact (ENNReal.ofReal_lt_ofReal_iff (hE.trans_lt hk')).2 hk'
    exact absurd ((h x).trans h1) (not_le.2 h2)
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa using this

/-- **The values of `N` are at least those of `N₀`**, counted with their multiplicities. -/
theorem exists_injective (hω' : ∀ i, 0 ≤ ω' i) (hfin : ∀ E, {k | ω k ≤ E}.Finite) :
    ∃ φ : κ' → κ, Function.Injective φ ∧ ∀ i, ω (φ i) ≤ ω' i := by
  classical
  obtain ⟨φ, hφ, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun i => (hfin (ω' i)).toFinset).1 fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨i, hi, hmax⟩ := s.exists_max_image ω' hs
      exact (h.card_le (hω' i) (hfin _) hmax).trans
        (Finset.card_le_card
          (Finset.subset_biUnion_of_mem (fun i => (hfin (ω' i)).toFinset) hi))
  exact ⟨φ, hφ, fun i => by simpa using hmem i⟩

/-- There are at most as many states with `N ≤ E` as there are with `N₀ ≤ E`. -/
theorem ncard_le (hω' : ∀ i, 0 ≤ ω' i) (hfin : ∀ E, {k | ω k ≤ E}.Finite) (E : ℝ) :
    {i | ω' i ≤ E}.Finite ∧ {i | ω' i ≤ E}.ncard ≤ {k | ω k ≤ E}.ncard := by
  obtain ⟨φ, hφ, hle⟩ := h.exists_injective hω' hfin
  have hm : Set.MapsTo φ {i | ω' i ≤ E} {k | ω k ≤ E} := fun i hi => (hle i).trans hi
  exact ⟨(hfin E).of_injOn hm hφ.injOn, Set.ncard_le_ncard_of_injOn φ hm hφ.injOn (hfin E)⟩

/-- A sum of a decreasing function over the values of `N` is at most the sum for `N₀`. -/
theorem tsum_le (hω' : ∀ i, 0 ≤ ω' i) (hfin : ∀ E, {k | ω k ≤ E}.Finite) {f : ℝ → ℝ≥0∞}
    (hf : ∀ k y, ω k ≤ y → f y ≤ f (ω k)) : ∑' i, f (ω' i) ≤ ∑' k, f (ω k) := by
  obtain ⟨φ, hφ, hle⟩ := h.exists_injective hω' hfin
  exact (tsum_le_tsum fun i => hf _ _ (hle i)).trans
    (tsum_comp_le_tsum_of_injective hφ fun k => f (ω k))

/-- `tr e^{-βN} ≤ tr e^{-βN₀}`. -/
theorem partitionFn_le (hω' : ∀ i, 0 ≤ ω' i) (hfin : ∀ E, {k | ω k ≤ E}.Finite) {β : ℝ}
    (hβ : 0 ≤ β) : partitionFn ω' β ≤ partitionFn ω β :=
  h.tsum_le hω' hfin (f := fun y => ENNReal.ofReal (Real.exp (-(β * y)))) fun k y hy => by gcongr

/-- If `tr N₀^{-p}` is finite, so is `tr N^{-p}`. -/
theorem summable_inv_pow (hω : ∀ k, 0 < ω k) (hω' : ∀ i, 0 ≤ ω' i)
    (hfin : ∀ E, {k | ω k ≤ E}.Finite) {p : ℕ} (hp : Summable fun k => (ω k ^ p)⁻¹) :
    Summable fun i => (ω' i ^ p)⁻¹ := by
  obtain ⟨φ, hφ, hle⟩ := h.exists_injective hω' hfin
  refine (hp.comp_injective hφ).of_nonneg_of_le (fun i => by have := hω' i; positivity) fun i => ?_
  have := hω (φ i)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ this.le (hle i) p)

/-- The mean of `N₀` is at most that of `N` in every ensemble. -/
theorem energy_le [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOperator ρ) :
    energy b ω ρ ≤ energy b' ω' ρ := by
  obtain ⟨ι, _, p, φ, -, hp, -, hdec⟩ := hρ.exists_spectral_decomposition
  rw [energy_eq_tsum (fun i => (hp i).le) hdec, energy_eq_tsum (fun i => (hp i).le) hdec]
  exact tsum_le_tsum fun i => mul_le_mul_right (h (φ i)) _

end FormLE

end QuantumEnsembles
