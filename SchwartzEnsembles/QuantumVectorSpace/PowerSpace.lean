/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.LinearPMapEigenbasis
public import SchwartzEnsembles.QuantumVectorSpace.Ensemble
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# The quantum vector space of a single observable

Let `T` be a closed symmetric operator on a separable Hilbert space `H`. This file constructs the
quantum vector space `V` with the single defining observable `T`: the vectors in the domain of `Tᵏ`
for every `k`, with the semi-norms `‖Tᵏ v‖`. The spaces of Examples 7 and 12 of the note "Ensembles
for quantum vector spaces" (`book-problems/QM3/QM3-op1.tex`) are of this kind.

An element of `V` is given here by the sequence `v, T v, T² v, …`. So `V` is a closed subspace of
the space `ℕ → H` of all sequences (`powerSpace T`), the topology is that of pointwise convergence,
and `T` acts as the shift. This makes completeness and second countability evident.

## Main results

* `range_powerInclusion`: `V` is the intersection of the domains of the `Tᵏ`;
* `isStateSpace_powerSpace`: `V` is a quantum vector space, if it is dense in `H`;
* `denseRange_powerInclusion`: this is the case if `T` has a Hilbert basis of eigenvectors;
* `isEnsemble_singleton_iff`: for a single observable `N`, a mixture `∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` is an ensemble
  over `V` iff `∑ᵢ pᵢ ‖Nᵏ vᵢ‖² < ∞` for every `k`;
* `exists_powerInclusion_eq_apply`: for orthonormal `vᵢ` the weaker condition
  `∑ᵢ pᵢ² ‖Nᵏ vᵢ‖² < ∞` is enough for `ρ(H) ⊆ V`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The space of the sequences `v, T v, T² v, …`. -/
def powerSpace (T : H →ₗ.[ℂ] H) : Submodule ℂ (ℕ → H) where
  carrier := {x | ∀ i, (x i, x (i + 1)) ∈ T.graph}
  add_mem' hx hy i := T.graph.add_mem (hx i) (hy i)
  zero_mem' _ := T.graph.zero_mem
  smul_mem' c _ hx i := T.graph.smul_mem c (hx i)

/-- The inclusion `V → H`, which takes the sequence `v, T v, …` to `v`. -/
def powerInclusion (T : H →ₗ.[ℂ] H) : powerSpace T →ₗ[ℂ] H :=
  LinearMap.proj 0 ∘ₗ (powerSpace T).subtype

/-- The operator `T` on `V`, the shift of the sequence. -/
def powerShift (T : H →ₗ.[ℂ] H) : Module.End ℂ (powerSpace T) where
  toFun x := ⟨fun i => x.1 (i + 1), fun i => x.2 (i + 1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {T : H →ₗ.[ℂ] H}

lemma powerInclusion_apply (x : powerSpace T) : powerInclusion T x = x.1 0 := rfl

lemma powerInclusion_pow (k : ℕ) (x : powerSpace T) :
    powerInclusion T ((powerShift T ^ k) x) = x.1 k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    rfl

/-- `T` on `V` is the restriction of the operator `T`. -/
lemma powerShift_mem_graph (x : powerSpace T) :
    (powerInclusion T x, powerInclusion T (powerShift T x)) ∈ T.graph := x.2 0

/-- **`V` consists of the vectors in the domain of `Tᵏ` for every `k`.** -/
theorem range_powerInclusion (v : H) :
    (∃ x, powerInclusion T x = v) ↔ ∀ k, v ∈ LinearPMap.domainPow T k := by
  constructor
  · rintro ⟨x, rfl⟩ k
    have key : ∀ k i, x.1 i ∈ LinearPMap.domainPow T k := fun k => by
      induction k with
      | zero => exact fun i => by simp
      | succ k ih =>
        intro i
        obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (x.2 i)
        simp only at hy hy'
        rw [← hy]
        exact LinearPMap.mem_domainPow_succ.2 ⟨y.2, hy'.symm ▸ ih (i + 1)⟩
    exact key k 0
  · intro hv
    have hstep : ∀ w : {w : H // ∀ k, w ∈ LinearPMap.domainPow T k},
        ∃ w' : {w : H // ∀ k, w ∈ LinearPMap.domainPow T k}, (w.1, w'.1) ∈ T.graph := by
      rintro ⟨w, hw⟩
      have h1 : w ∈ T.domain := by simpa using hw 1
      refine ⟨⟨T ⟨w, h1⟩, fun k => ?_⟩, (LinearPMap.mem_graph_iff _).2 ⟨⟨w, h1⟩, rfl, rfl⟩⟩
      exact (LinearPMap.mem_domainPow_succ.1 (hw (k + 1))).2
    choose s hs using hstep
    let x : ℕ → {w : H // ∀ k, w ∈ LinearPMap.domainPow T k} := fun i =>
      Nat.rec ⟨v, hv⟩ (fun _ => s) i
    exact ⟨⟨fun i => (x i).1, fun i => hs (x i)⟩, rfl⟩

lemma isClosed_powerSpace (hT : T.IsClosed) : IsClosed (powerSpace T : Set (ℕ → H)) := by
  have h1 : (powerSpace T : Set (ℕ → H)) =
      ⋂ i, (fun x : ℕ → H => (x i, x (i + 1))) ⁻¹' (T.graph : Set (H × H)) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [h1]
  exact isClosed_iInter fun i => IsClosed.preimage (by fun_prop) hT

lemma pow_mem_algebra {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Module.End ℂ V) (k : ℕ) :
    N ^ k ∈ algebra fun _ : Unit => N :=
  Subalgebra.pow_mem _ (Algebra.subset_adjoin (s := Set.range fun _ : Unit => N) ⟨(), rfl⟩) k

/-- The topology of `V` is that of pointwise convergence of the sequences `v, T v, T² v, …`. -/
lemma topology_powerSpace :
    topology (core (powerInclusion T)) (fun _ : Unit => powerShift T) =
      instTopologicalSpaceSubtype := by
  rw [topology_core_eq]
  refine le_antisymm ?_ ?_
  · let g : (algebra (fun _ : Unit => powerShift T) → H) → ℕ → H :=
      fun F k => F ⟨_, pow_mem_algebra (powerShift T) k⟩
    have hg : Continuous g := continuous_pi fun k => continuous_apply _
    have h1 : ((↑) : powerSpace T → ℕ → H) = g ∘ evalAlgebra (powerInclusion T)
        (fun _ : Unit => powerShift T) :=
      funext fun x => funext fun k => (powerInclusion_pow k x).symm
    change _ ≤ TopologicalSpace.induced ((↑) : powerSpace T → ℕ → H) inferInstance
    rw [h1, ← induced_compose]
    exact induced_mono (continuous_iff_le_induced.1 hg)
  · refine continuous_iff_le_induced.1 (continuous_pi ?_)
    rintro ⟨A, hA⟩
    have hval : Continuous ((↑) : powerSpace T → ℕ → H) := continuous_subtypeVal
    have hj : Continuous (powerInclusion T) := (continuous_apply 0).comp hval
    refine hj.comp ?_
    change Continuous A
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨_, rfl⟩ := hA
      exact Continuous.subtype_mk (continuous_pi fun i =>
        (continuous_apply (i + 1)).comp hval) _
    | algebraMap r =>
      have h2 : ⇑((algebraMap ℂ (Module.End ℂ (powerSpace T))) r) = fun x => r • x :=
        funext fun x => by rw [Module.algebraMap_end_apply]
      rw [h2]
      exact continuous_const_smul r
    | add A B _ _ hA hB => exact hA.add hB
    | mul A B _ _ hA hB => exact hA.comp hB

/-- **The quantum vector space of a single observable.** Let `T` be a closed symmetric operator on a
separable Hilbert space, such that the vectors in the domain of all powers of `T` are dense. Then
these vectors form a quantum vector space with the defining observable `T`, with Hilbert completion
`H`. -/
theorem isStateSpace_powerSpace [CompleteSpace H] [SecondCountableTopology H] (hT : T.IsClosed)
    (hsymm : T.IsFormalAdjoint T) (hd : DenseRange (powerInclusion T)) :
    IsStateSpace (powerInclusion T) fun _ : Unit => powerShift T where
  denseRange := hd
  inner_obs _ v w := by
    obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph v)
    obtain ⟨b, hb, hb'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph w)
    simp only at ha ha' hb hb'
    rw [← ha, ← ha', ← hb, ← hb']
    exact hsymm a b
  completeSpace := by
    have h1 : CompleteSpace (powerSpace T) := (isClosed_powerSpace hT).completeSpace_coe
    have h2 : IsUniformAddGroup (powerSpace T) := .comap (powerSpace T).subtype
    rwa [uniformSpace_eq _ _ topology_powerSpace]
  secondCountableTopology := by
    rw [topology_powerSpace]
    exact TopologicalSpace.Subtype.secondCountableTopology (powerSpace T : Set (ℕ → H))

/-! ### Operators with an eigenbasis -/

section Eigenbasis

variable {κ : Type*} {b : HilbertBasis κ ℂ H} {ν : κ → ℝ} (hb : T.IsEigenbasis b ν)

include hb

/-- An eigenvector of `T` is in the domain of all powers of `T`. -/
lemma exists_powerInclusion_eq_eigenvector (i : κ) : ∃ x, powerInclusion T x = b i ∧
    ∀ k, powerInclusion T ((powerShift T ^ k) x) = (ν i : ℂ) ^ k • b i := by
  refine ⟨⟨fun k => (ν i : ℂ) ^ k • b i, fun k => ?_⟩, ?_, fun k => powerInclusion_pow k _⟩
  · have h1 := T.graph.smul_mem ((ν i : ℂ) ^ k) (hb i)
    rw [Prod.smul_mk, smul_smul] at h1
    change (_, (ν i : ℂ) ^ (k + 1) • b i) ∈ _
    rw [pow_succ]
    exact h1
  · change (ν i : ℂ) ^ 0 • b i = b i
    rw [pow_zero, one_smul]

/-- If `T` has an eigenbasis, the vectors in the domain of all powers of `T` are dense. -/
lemma denseRange_powerInclusion : DenseRange (powerInclusion T) := by
  have h1 : Submodule.span ℂ (Set.range b) ≤ LinearMap.range (powerInclusion T) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx, -⟩ := exists_powerInclusion_eq_eigenvector hb i
    exact ⟨x, hx⟩
  have h2 := b.dense_span
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h2
  exact h2.mono h1

end Eigenbasis

/-! ### Ensembles for a single observable -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {j : V →ₗ[ℂ] H} {N : Module.End ℂ V}

/-- The elements of the algebra of a single observable are its polynomials. -/
lemma mem_algebra_singleton {A : Module.End ℂ V} :
    A ∈ algebra (fun _ : Unit => N) ↔ ∃ q : Polynomial ℂ, Polynomial.aeval N q = A := by
  have h1 : algebra (fun _ : Unit => N) = Algebra.adjoin ℂ {N} := by
    change Algebra.adjoin ℂ _ = _
    rw [Set.range_const]
  rw [h1, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]

lemma norm_aeval_le (q : Polynomial ℂ) (v : V) : ‖j (Polynomial.aeval N q v)‖ ≤
    ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ * ‖j ((N ^ k) v)‖ := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [LinearMap.smul_apply, map_smul, norm_smul]

variable [CompleteSpace H] {κ : Type*} {p : κ → ℝ} {ρ : H →L[ℂ] H}

/-- **The ensembles for a single observable** `N`: a mixture `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` of states of `V`
is an ensemble over `V` iff the mean of `N²ᵏ` is finite for every `k`. -/
theorem isEnsemble_singleton_iff (h : IsStateSpace j fun _ : Unit => N) (hρ : IsDensityOperator ρ)
    (hp : ∀ i, 0 ≤ p i) {v : κ → V}
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (j (v i)) x) (ρ x)) :
    IsEnsemble j (fun _ : Unit => N) ρ ↔
      ∀ k : ℕ, ∑' i, ENNReal.ofReal (p i) * ‖j ((N ^ k) (v i))‖ₑ ^ 2 ≠ ⊤ := by
  have hN := pow_mem_algebra N
  constructor
  · intro hE k
    rw [← h.meanSq_eq_tsum_of_mem (hN k) hp hdec fun _ _ => rfl]
    exact hE.2 _ (hN k)
  intro hk
  refine ⟨hρ, fun A hA => ?_⟩
  rw [h.meanSq_eq_tsum_of_mem hA hp hdec fun _ _ => rfl]
  obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hA
  set s := Finset.range (q.natDegree + 1)
  have h1 : ∀ i, ‖j (Polynomial.aeval N q (v i))‖ₑ ^ 2 ≤
      ∑ k ∈ s, s.card * ‖q.coeff k‖ₑ ^ 2 * ‖j ((N ^ k) (v i))‖ₑ ^ 2 := fun i => by
    have h2 : ‖j (Polynomial.aeval N q (v i))‖ ^ 2 ≤
        ∑ k ∈ s, s.card * ‖q.coeff k‖ ^ 2 * ‖j ((N ^ k) (v i))‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_aeval_le q (v i)) 2).trans ?_
      refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm] at h3
    refine h3.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun i => mul_le_mul_right (h1 i) _)
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine ENNReal.sum_ne_top.2 fun k _ => ?_
  have h4 : ∀ i, ENNReal.ofReal (p i) * (s.card * ‖q.coeff k‖ₑ ^ 2 * ‖j ((N ^ k) (v i))‖ₑ ^ 2) =
      s.card * ‖q.coeff k‖ₑ ^ 2 * (ENNReal.ofReal (p i) * ‖j ((N ^ k) (v i))‖ₑ ^ 2) := fun i => by
    ring
  simp_rw [h4]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top eNorm_ne_top)) (hk k)

/-- **A condition for `ρ(H) ⊆ V`.** Let `ρ = ∑ᵢ pᵢ |vᵢ⟩⟨vᵢ|` with orthonormal `vᵢ ∈ V`. If
`∑ᵢ pᵢ² ‖Tᵏ vᵢ‖² < ∞` for every `k`, then `ρ` maps `H` into `V`. -/
theorem exists_powerInclusion_eq_apply (hT : T.IsClosed) {v : κ → powerSpace T}
    (hv : Orthonormal ℂ fun i => powerInclusion T (v i))
    (hdec : ∀ x, HasSum (fun i => (p i : ℂ) • Wigner.proj (powerInclusion T (v i)) x) (ρ x))
    (hs : ∀ k : ℕ, Summable fun i =>
      p i ^ 2 * ‖powerInclusion T ((powerShift T ^ k) (v i))‖ ^ 2) (ψ : H) :
    ∃ x, powerInclusion T x = ρ ψ := by
  set c : κ → ℂ := fun i => (p i : ℂ) * ⟪powerInclusion T (v i), ψ⟫_ℂ
  have hsum : ∀ k, Summable fun i => c i • (v i).1 k := fun k => by
    have h1 := (hv.inner_products_summable (x := ψ)).add (hs k)
    refine Summable.of_norm_bounded h1 fun i => ?_
    rw [powerInclusion_pow, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := two_mul_le_add_sq ‖⟪powerInclusion T (v i), ψ⟫_ℂ‖ (|p i| * ‖(v i).1 k‖)
    have h3 : 0 ≤ ‖⟪powerInclusion T (v i), ψ⟫_ℂ‖ * (|p i| * ‖(v i).1 k‖) := by positivity
    rw [mul_pow, sq_abs] at h2
    calc _ = ‖⟪powerInclusion T (v i), ψ⟫_ℂ‖ * (|p i| * ‖(v i).1 k‖) := by ring
      _ ≤ _ := by linarith
  refine ⟨⟨fun k => ∑' i, c i • (v i).1 k, fun k => ?_⟩, ?_⟩
  · refine hT.mem_of_tendsto ((hsum k).hasSum.prodMk (hsum (k + 1)).hasSum) (.of_forall fun s => ?_)
    have h1 := Submodule.sum_mem T.graph fun i (_ : i ∈ s) => T.graph.smul_mem (c i) ((v i).2 k)
    have h2 : ∑ i ∈ s, c i • ((v i).1 k, (v i).1 (k + 1)) =
        (∑ i ∈ s, c i • (v i).1 k, ∑ i ∈ s, c i • (v i).1 (k + 1)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    exact h2 ▸ h1
  · refine (hsum 0).hasSum.unique ((hdec ψ).congr_fun fun i => ?_)
    rw [Wigner.proj_apply, smul_smul]
    rfl

end QuantumEnsembles
