/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.QuantumVectorSpace.PowerSpace
public import SchwartzEnsembles.QuantumVectorSpace.Transport

/-!
# A positive observable with few smooth states has discrete values

Let `S` be a closed symmetric operator with an eigenbasis, such that `S†S` has finitely many
eigenvalues `≤ L` for every `L`. An example is the oscillator `h`. Let `T ≥ 0` be self-adjoint, and
let every state on which all powers of `T` are finite be one on which all powers of `S` are finite.
Then `T` has a basis of eigenstates, and for every `L` finitely many independent ones with values
`≤ L`. So in Proposition 8 (3) and Proposition 18 (4) of the note "The free massive scalar field as
a quantum vector space" (`book-problems/QF1/QF1.tex`) the operator `h'` always has discrete values.

**The proof.** By the closed graph theorem `S` is bounded by a polynomial of `T` on these states. So
`S (1 + T²)⁻ᵐ` is bounded for some `m`, and `(1 + T²)⁻ᵐ` is compact. Then `(1 + T²)⁻¹` is compact
too.

## Main results

* `IsSelfAdjoint.exists_isEigenbasis_of_powerSpace`: the statement above.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace QuantumEnsembles

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T S : H →ₗ.[ℂ] H}

/-- `(1 + T²)⁻¹` on the states on which all powers of `T` are finite. -/
def resolventShift (hT : IsSelfAdjoint T) (x : powerSpace T) : powerSpace T :=
  ⟨fun k => T.regularization 1 (x.1 k), fun k => hT.regularization_mem_graph one_pos (x.2 k)⟩

lemma powerInclusion_resolventShift_iterate (hT : IsSelfAdjoint T) (m : ℕ) (x : powerSpace T) :
    powerInclusion T ((resolventShift hT)^[m] x) =
      (T.regularization 1 ^ m : H →L[ℂ] H) (powerInclusion T x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    change T.regularization 1 (powerInclusion T _) = _
    rw [ih]
    rfl

/-- `‖Tⁱ (1 + T²)⁻ᵐ x‖ ≤ ‖x‖` for `i ≤ m`. -/
lemma norm_resolventShift_iterate_le (hT : IsSelfAdjoint T) (x : powerSpace T) (m : ℕ) :
    ∀ i ≤ m, ‖((resolventShift hT)^[m] x).1 i‖ ≤ ‖powerInclusion T x‖ := by
  have hA : ∀ z, ‖T.approx 1 z‖ ≤ ‖z‖ := fun z => by
    have h1 := hT.isClosed.norm_regularization_sq_add one_pos z
    have h2 := (RCLike.re_le_norm ⟪z, T.regularization 1 z⟫_ℂ).trans (norm_inner_le_norm _ _)
    have h3 := mul_le_mul_of_nonneg_left (hT.isClosed.norm_regularization_apply_le one_pos z)
      (norm_nonneg z)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖T.regularization 1 z‖]
  induction m with
  | zero => exact fun i hi => by rw [Nat.le_zero.1 hi]; rfl
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    set y := (resolventShift hT)^[m] x
    rcases i with _ | i
    · exact (hT.isClosed.norm_regularization_apply_le one_pos _).trans (ih 0 (Nat.zero_le _))
    · change ‖T.regularization 1 (y.1 (i + 1))‖ ≤ _
      rw [← hT.approx_eq_regularization one_pos (y.2 i)]
      exact (hA _).trans (ih i (by omega))

/-- **The values of `T` are discrete.** -/
theorem _root_.IsSelfAdjoint.exists_isEigenbasis_of_powerSpace [SecondCountableTopology H]
    (hT : IsSelfAdjoint T) (hpos : ∀ x : T.domain, 0 ≤ (⟪(x : H), T x⟫_ℂ).re)
    (hd : DenseRange (powerInclusion T)) (hSc : S.IsClosed) (hSs : S.IsFormalAdjoint S)
    (hSd : DenseRange (powerInclusion S)) {κ : Type*} {b : HilbertBasis κ ℂ H} {ω : κ → ℝ}
    (hS : S.IsGramEigenbasis b ω) (hfin : ∀ L : ℝ, {k | ω k ≤ L}.Finite)
    (hle : ∀ x : powerSpace T, ∃ y : powerSpace S, powerInclusion S y = powerInclusion T x) :
    ∃ (w : Set H) (e : HilbertBasis w ℂ H) (ν : w → ℝ), (∀ k, 0 ≤ ν k) ∧ T.IsEigenbasis e ν ∧
      ∀ L : ℝ, {k | ν k ≤ L}.Finite := by
  have hVS := isStateSpace_powerSpace hSc hSs hSd
  have hVT := isStateSpace_powerSpace hT.isClosed hT.isFormalAdjoint hd
  -- the closed graph theorem
  choose J hJ using hle
  have hinj : Function.Injective (powerInclusion S) := by
    intro x y hxy
    refine Subtype.ext (funext fun k => ?_)
    induction k with
    | zero => exact hxy
    | succ k ih =>
      obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff _).1 (x.2 k)
      obtain ⟨c, hc, hc'⟩ := (LinearPMap.mem_graph_iff _).1 (y.2 k)
      simp only at ha ha' hc hc'
      rw [← ha', ← hc', Subtype.ext (ha.trans (ih.trans hc.symm))]
  let J' : powerSpace T →ₗ[ℂ] powerSpace S :=
    { toFun := J
      map_add' := fun f g => hinj (by simp only [hJ, map_add])
      map_smul' := fun c f => hinj (by simp only [hJ, map_smul, RingHom.id_apply]) }
  obtain ⟨B, hB, hBle⟩ := hVS.exists_norm_le_of_intertwine hVT (.id ℂ H) (S := J') hJ
    (A := powerShift S) (Algebra.subset_adjoin ⟨(), rfl⟩)
  obtain ⟨q, rfl⟩ := mem_algebra_singleton.1 hB
  set m := q.natDegree
  -- a bound for `S` in terms of the powers of `T`
  have h1 : ∀ (x : powerSpace T) (M : ℝ), (∀ i ≤ m, ‖x.1 i‖ ≤ M) →
      S.enormSq (powerInclusion T x) ≤
        ENNReal.ofReal (((∑ k ∈ Finset.range (m + 1), ‖q.coeff k‖) * M) ^ 2) := fun x M hM => by
    have h2 : ‖powerInclusion S (powerShift S (J x))‖ ≤
        (∑ k ∈ Finset.range (m + 1), ‖q.coeff k‖) * M := by
      refine (hBle x).trans ((norm_aeval_le q x).trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [powerInclusion_pow]
      exact hM k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff _).1 (powerShift_mem_graph (J x))
    simp only at ha ha'
    rw [← hJ, ← ha, LinearPMap.enormSq_of_mem a.2, Subtype.coe_eta, ha', ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  set K := ∑ k ∈ Finset.range (m + 1), ‖q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : ∀ (x : powerSpace T) (M : ℝ), (∀ i ≤ m, ‖x.1 i‖ ≤ M) → powerInclusion T x ∈
      {x : H | ‖x‖ ≤ (K + 1) * M ∧ S.enormSq x ≤ ENNReal.ofReal (((K + 1) * M) ^ 2)} :=
    fun x M hM => by
      have h3 : ‖powerInclusion T x‖ ≤ M := hM 0 (Nat.zero_le _)
      have h4 : 0 ≤ M := (norm_nonneg _).trans h3
      refine ⟨h3.trans (by nlinarith), (h1 x M hM).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      gcongr
      linarith
  -- `(1 + T²)⁻ᵐ` is compact
  have hR : IsCompactOperator (T.regularization 1 ^ m : H →L[ℂ] H) := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      ((T.regularization 1 ^ m : H →L[ℂ] H) : H →ₗ[ℂ] H) one_pos).2 ?_
    refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
    refine (hS.totallyBounded hfin ((K + 1) * 2)).closure.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h3 : x ∈ closure (Metric.ball 0 2 ∩ Set.range (powerInclusion T)) :=
      hd.open_subset_closure_inter Metric.isOpen_ball
        (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    refine closure_mono ?_ (image_closure_subset_closure_image
      (T.regularization 1 ^ m : H →L[ℂ] H).continuous ⟨x, h3, rfl⟩)
    rintro _ ⟨_, ⟨hy, ⟨y, rfl⟩⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [← powerInclusion_resolventShift_iterate hT]
    exact h2 _ 2 fun i hi => (norm_resolventShift_iterate_le hT y m i hi).trans hy.le
  obtain ⟨w, e, ν, hν, he⟩ := hT.exists_isEigenbasis one_pos hpos
    (ContinuousLinearMap.isCompactOperator_of_pow
      (hT.isClosed.isSymmetric_regularization one_pos) hR)
  refine ⟨w, e, ν, hν, he, fun L => ?_⟩
  -- the eigenstates with values `≤ L` are in a totally bounded set
  have h3 : ∀ k ∈ {k | ν k ≤ L}, e k ∈ {x : H | ‖x‖ ≤ (K + 1) * (1 + |L|) ^ m ∧
      S.enormSq x ≤ ENNReal.ofReal (((K + 1) * (1 + |L|) ^ m) ^ 2)} := fun k hk => by
    obtain ⟨x, hx, hxk⟩ := exists_powerInclusion_eq_eigenvector he k
    rw [← hx]
    refine h2 x _ fun i hi => ?_
    rw [← powerInclusion_pow, hxk, norm_smul, e.orthonormal.1, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (hν k)]
    have h4 : ν k ≤ 1 + |L| := (show ν k ≤ L from hk).trans ((le_abs_self L).trans (by linarith))
    exact (pow_le_pow_left₀ (hν k) h4 i).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg L]) hi)
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (hS.totallyBounded hfin ((K + 1) * (1 + |L|) ^ m)) (1 / 2) (by norm_num)
  have h5 : ∀ k ∈ {k | ν k ≤ L}, ∃ y ∈ t, dist (e k) y < 1 / 2 := fun k hk => by
    obtain ⟨y, hy, hky⟩ := Set.mem_iUnion₂.1 (hcov (h3 k hk))
    exact ⟨y, hy, hky⟩
  choose! g hg hg' using h5
  refine Set.Finite.of_injOn (f := g) hg (fun k hk l hl hkl => ?_) ht
  by_contra hne
  have h6 : dist (e k) (e l) < 1 := by
    have h7 := dist_triangle_right (e k) (e l) (g k)
    have h8 := hg' l hl
    rw [← hkl] at h8
    linarith [hg' k hk]
  have h7 : ‖e k - e l‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, e.orthonormal.1, e.orthonormal.1, e.orthonormal.2 hne]
    norm_num
  rw [dist_eq_norm] at h6
  nlinarith [norm_nonneg (e k - e l)]

end QuantumEnsembles
