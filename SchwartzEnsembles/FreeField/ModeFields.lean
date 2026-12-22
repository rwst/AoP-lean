/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.DiscreteClassical.InfiniteEntropy
public import SchwartzEnsembles.FreeField.FieldsAlone
public import SchwartzEnsembles.FreeField.ModeSpace
public import SchwartzEnsembles.QuantumVectorSpace.ControlledAction
public import SchwartzEnsembles.QuantumVectorSpace.EntireVectors

/-!
# One particle in an unknown mode

Proposition 4 of the note "The free massive scalar field as a quantum vector space"
(`book-problems/QF1/QF1.tex`). Let `V₀` be the completion of the states with finitely many particles
in finitely many modes, in the topology of the polynomials of the fields `Φⱼ`, `Πⱼ`
(`SchwartzEnsembles.FreeField.ModeSpace`).

1. `V₀` is a quantum vector space, its defining observables are the fields over the finite linear
   combinations of the modes, and the field translations act on it. So the assumptions of
   Corollary 3 are satisfied by an example.
2. Let `vⱼ` be the state of one particle in the mode `j`. If the polynomial `A` contains only modes
   of the finite set `J`, then `‖A vⱼ‖ = ‖A Ω‖` for `j ∉ J`.
3. Every mixture `∑ⱼ qⱼ |vⱼ⟩⟨vⱼ|` is an ensemble over `V₀`, for arbitrary weights `qⱼ`. Its entropy
   is `-∑ⱼ qⱼ log qⱼ`, and it is infinite for `qⱼ ∝ 1 / (j log² j)`.

**The translations.** The power series of `e^{t Φ(z)/(iħ)}` converges on the states with finitely
many particles, since `‖Φ(z) ψ‖ ≤ K √(M + 1) ‖ψ‖` if `ψ` contains at most `M` particles. So the
theorem of `SchwartzEnsembles.QuantumVectorSpace.EntireVectors` applies. The note uses the Schwartz
functions of one variable instead.

**The proof of (2).** `vⱼ = a†ⱼ Ω`, and `aⱼ`, `a†ⱼ` commute with `A` if `j ∉ J`. So `A vⱼ = a†ⱼ A Ω`
and `aⱼ A Ω = 0`, and `‖a†ⱼ χ‖ = ‖χ‖` if `aⱼ χ = 0`.

## Main definitions

* `modeGroup hħ z`: the unitary group `e^{t Φ(z)/(iħ)}`;
* `fieldsIn ħ J`: the polynomials of the `Φⱼ`, `Πⱼ` with `j ∈ J`.

## Main results

* `modeGroup_mul_modeGroup`: the Weyl relations on Fock space;
* `isControlledAction_modeGroup`: the field translations act continuously on the ensembles;
* `isFieldSystem_mode`: **Proposition 4 (1)**, the fields over the finite combinations of the modes
  and their translations;
* `norm_apply_oneParticle`: **Proposition 4 (2)**;
* `isEnsemble_oneParticleMixture`, `entropy_oneParticleMixture`, `entropy_oneParticleMixture_logSq`:
  **Proposition 4 (3)**;
* `not_entropyCondition_mode`: the entropy condition fails for `V₀`, from Corollary 3. The
  consequences are in `lost_of_not_entropyCondition`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp Complex
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {ħ : ℝ}

/-! ### At most `M` particles -/

variable (ι) in
/-- The states of `V₀` with at most `M` particles. -/
def atMost (M : ℕ) : Set (modeSpace ι) := {ψ | ∀ n, ψ.1 n ≠ 0 → n.degree ≤ M}

lemma lowerFun_support {j : ι} {ψ : (ι →₀ ℕ) → ℂ} {n : ι →₀ ℕ} (h : lowerFun j ψ n ≠ 0) :
    ψ (n + single j 1) ≠ 0 := right_ne_zero_of_mul h

lemma raiseFun_support {j : ι} {ψ : (ι →₀ ℕ) → ℂ} {n : ι →₀ ℕ} (h : raiseFun j ψ n ≠ 0) :
    ∃ m, n = m + single j 1 ∧ ψ m ≠ 0 := by
  have h0 : n j ≠ 0 := fun h0 => h (raiseFun_eq_zero h0 ψ)
  exact ⟨n - single j 1, (sub_single_add h0).symm, right_ne_zero_of_mul h⟩

lemma degree_add_single (n : ι →₀ ℕ) (j : ι) : (n + single j 1).degree = n.degree + 1 := by
  rw [map_add, degree_single]

lemma norm_le_of_enorm_sq_le {ψ φ : modeSpace ι} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑' n, ‖φ.1 n‖ₑ ^ 2 ≤ ∑' n, ENNReal.ofReal c * ‖ψ.1 n‖ₑ ^ 2) :
    ‖modeIncl ι φ‖ ≤ √c * ‖modeIncl ι ψ‖ := by
  rw [ENNReal.tsum_mul_left, ← enorm_modeIncl_sq, ← enorm_modeIncl_sq, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt hc]

lemma natCast_add_one_eq_ofReal (k : ℕ) : (k : ℝ≥0∞) + 1 = ENNReal.ofReal ((k : ℝ) + 1) := by
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- `‖aⱼ ψ‖ ≤ √(M + 1) ‖ψ‖` for at most `M` particles. -/
lemma lowerMode_atMost (j : ι) {M : ℕ} {ψ : modeSpace ι} (hψ : ψ ∈ atMost ι M) :
    lowerMode j ψ ∈ atMost ι (M + 1) ∧
      ‖modeIncl ι (lowerMode j ψ)‖ ≤ √((M : ℝ) + 1) * ‖modeIncl ι ψ‖ := by
  refine ⟨fun n hn => ?_, norm_le_of_enorm_sq_le (by positivity) ?_⟩
  · have h1 := hψ _ (lowerFun_support hn)
    rw [degree_add_single] at h1
    omega
  · have h1 := tsum_lowerFun_le j ψ.1 (fun _ => 1) (fun _ => ENNReal.ofReal ((M : ℝ) + 1))
      fun n hn => by
        have h2 := hψ _ hn
        have h3 := le_degree j (n + single j 1)
        rw [Finsupp.add_apply, single_eq_same] at h3
        rw [one_mul, natCast_add_one_eq_ofReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : ((n j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h3.trans h2
        push_cast at h4
        linarith
    simp only [one_mul] at h1
    exact h1

/-- `‖a†ⱼ ψ‖ ≤ √(M + 1) ‖ψ‖` for at most `M` particles. -/
lemma raiseMode_atMost (j : ι) {M : ℕ} {ψ : modeSpace ι} (hψ : ψ ∈ atMost ι M) :
    raiseMode j ψ ∈ atMost ι (M + 1) ∧
      ‖modeIncl ι (raiseMode j ψ)‖ ≤ √((M : ℝ) + 1) * ‖modeIncl ι ψ‖ := by
  refine ⟨fun n hn => ?_, norm_le_of_enorm_sq_le (by positivity) ?_⟩
  · obtain ⟨m, rfl, hm⟩ := raiseFun_support hn
    rw [degree_add_single]
    exact Nat.succ_le_succ (hψ m hm)
  · have h1 := tsum_raiseFun_le j ψ.1 (fun _ => 1) (fun _ => ENNReal.ofReal ((M : ℝ) + 1))
      fun n hn => by
        rw [one_mul, natCast_add_one_eq_ofReal]
        refine ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _)
        exact_mod_cast (le_degree j n).trans (hψ n hn)
    simp only [one_mul] at h1
    exact h1

lemma atMost_add {M : ℕ} {ψ φ : modeSpace ι} (hψ : ψ ∈ atMost ι M) (hφ : φ ∈ atMost ι M) :
    ψ + φ ∈ atMost ι M := fun n hn => by
  by_cases h : ψ.1 n = 0
  · refine hφ n fun h' => hn ?_
    change ψ.1 n + φ.1 n = 0
    rw [h, h', add_zero]
  · exact hψ n h

lemma atMost_smul {M : ℕ} (c : ℂ) {ψ : modeSpace ι} (hψ : ψ ∈ atMost ι M) :
    c • ψ ∈ atMost ι M := fun n hn => hψ n (right_ne_zero_of_mul (a := c) hn)

/-- `‖Φ(z) ψ‖ ≤ K √(M + 1) ‖ψ‖` for at most `M` particles, with a number `K` that depends on `z`. -/
lemma exists_modeField_atMost (ħ : ℝ) (z : ι →₀ ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ),
    ∀ ψ ∈ atMost ι M, modeField ħ z ψ ∈ atMost ι (M + 1) ∧
      ‖modeIncl ι (modeField ħ z ψ)‖ ≤ K * √((M : ℝ) + 1) * ‖modeIncl ι ψ‖ := by
  induction z using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, le_rfl, fun M ψ _ => ?_⟩
    rw [map_zero, LinearMap.zero_apply]
    exact ⟨fun n hn => (hn rfl).elim, by simp⟩
  | add z w hz hw =>
    obtain ⟨K, hK, h⟩ := hz
    obtain ⟨L, hL, h'⟩ := hw
    refine ⟨K + L, by positivity, fun M ψ hψ => ?_⟩
    rw [map_add, LinearMap.add_apply]
    refine ⟨atMost_add (h M ψ hψ).1 (h' M ψ hψ).1, ?_⟩
    rw [map_add, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h M ψ hψ).2 (h' M ψ hψ).2)
  | single j c =>
    refine ⟨√(ħ / 2) * (‖c‖ + ‖c‖), by positivity, fun M ψ hψ => ?_⟩
    obtain ⟨h1, h2⟩ := lowerMode_atMost j hψ
    obtain ⟨h3, h4⟩ := raiseMode_atMost j hψ
    rw [modeField_single, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply]
    refine ⟨atMost_smul _ (atMost_add (atMost_smul _ h1) (atMost_smul _ h3)), ?_⟩
    rw [map_smul, norm_smul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), map_add, map_smul,
      map_smul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.sqrt_nonneg _)
    rw [norm_smul, norm_smul, RCLike.norm_conj, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))

/-- The fields map the states with finitely many particles in finitely many modes to such states. -/
lemma modeField_mem_modeFinite (z : ι →₀ ℂ) {ψ : modeSpace ι} (hψ : ψ ∈ modeFinite ι) :
    modeField ħ z ψ ∈ modeFinite ι := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add z w hz hw => rw [map_add, LinearMap.add_apply]; exact add_mem hz hw
  | single j c =>
    have h1 : lowerMode j ψ ∈ modeFinite ι := by
      refine (Set.Finite.preimage (add_left_injective (single j 1)).injOn hψ).subset fun n hn => ?_
      exact lowerFun_support hn
    have h2 : raiseMode j ψ ∈ modeFinite ι := by
      refine (Set.Finite.image (· + single j 1) hψ).subset fun n hn => ?_
      obtain ⟨m, hm, hm'⟩ := raiseFun_support hn
      exact ⟨m, hm', hm.symm⟩
    rw [modeField_single]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))

lemma exists_mem_atMost {ψ : modeSpace ι} (hψ : ψ ∈ modeFinite ι) : ∃ M, ψ ∈ atMost ι M := by
  refine ⟨hψ.toFinset.sup degree, fun n hn => ?_⟩
  exact Finset.le_sup (f := degree) (hψ.mem_toFinset.2 hn)

/-! ### The field translations -/

variable [Countable ι]

/-- The power series of the field translations converge on the states with finitely many particles
in finitely many modes. -/
theorem isEntireDomain_mode (hħ : 0 < ħ) (z : ι →₀ ℂ) :
    IsEntireDomain (modeIncl ι) (modeField (ι := ι) ħ) (modeField ħ z) (modeFinite ι) where
  obs_mem _ _ hψ := modeField_mem_modeFinite _ hψ
  gen_mem _ hψ := modeField_mem_modeFinite _ hψ
  exists_seq ψ := by
    obtain ⟨u, hu, hlim⟩ := exists_seq_modeFinite ħ ψ
    refine ⟨u, hu, fun A hA => hlim A ?_⟩
    exact Algebra.adjoin_le (S := algebra (modeObs ι ħ))
      (by rintro _ ⟨w, rfl⟩; exact modeField_mem_algebra hħ w) hA
  summable ψ hψ r hr := by
    obtain ⟨K, hK, h⟩ := exists_modeField_atMost ħ z
    obtain ⟨M, hM⟩ := exists_mem_atMost hψ
    exact summable_of_norm_apply_le hK h hM hr

lemma exists_modeGroup (hħ : 0 < ħ) (z : ι →₀ ℂ) :
    ∃ U : StronglyContinuousUnitaryGroup ℓ²(ι →₀ ℕ, ℂ),
      IsGeneratedOn ħ (modeIncl ι) (modeField ħ z) U ∧ ∀ (w : ι →₀ ℂ) t ψ χ,
        modeIncl ι χ = U t (modeIncl ι ψ) → modeIncl ι (modeField ħ w χ) =
          U t (modeIncl ι (modeField ħ w ψ)) +
            ((t * symplForm w z : ℝ) : ℂ) • U t (modeIncl ι ψ) := by
  obtain ⟨U, hU, h⟩ := (isEntireDomain_mode hħ z).exists_isGeneratedOn
    (c := fun w => I * ħ * symplForm w z) (fun w => modeField_mul_modeField hħ.le w z)
    (isStateSpace_modeField hħ) hħ.ne' (Algebra.subset_adjoin ⟨z, rfl⟩) (inner_modeField ħ z)
  refine ⟨U, hU, fun w t ψ χ hχ => (h w t ψ χ hχ).trans ?_⟩
  congr 2
  have h1 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  push_cast
  field_simp

/-- **The field translations** `e^{t Φ(z)/(iħ)}`, for finite combinations of the modes. -/
def modeGroup (hħ : 0 < ħ) (z : ι →₀ ℂ) : StronglyContinuousUnitaryGroup ℓ²(ι →₀ ℕ, ℂ) :=
  (exists_modeGroup hħ z).choose

/-- **The translations act on `V₀`**: they map `V₀` to itself, and `Φ(z)` generates them. -/
theorem isGeneratedOn_modeGroup (hħ : 0 < ħ) (z : ι →₀ ℂ) :
    IsGeneratedOn ħ (modeIncl ι) (modeField ħ z) (modeGroup hħ z) :=
  (exists_modeGroup hħ z).choose_spec.1

/-- **The translations shift the fields**: `Φ(w) U ψ = U Φ(w) ψ + t σ(w, z) U ψ` for
`U = e^{t Φ(z)/(iħ)}`. -/
theorem modeField_modeGroup (hħ : 0 < ħ) (z w : ι →₀ ℂ) (t : ℝ) {ψ χ : modeSpace ι}
    (hχ : modeIncl ι χ = modeGroup hħ z t (modeIncl ι ψ)) : modeIncl ι (modeField ħ w χ) =
      modeGroup hħ z t (modeIncl ι (modeField ħ w ψ)) +
        ((t * symplForm w z : ℝ) : ℂ) • modeGroup hħ z t (modeIncl ι ψ) :=
  (exists_modeGroup hħ z).choose_spec.2 w t ψ χ hχ

/-- **The translations act continuously on the ensembles over `V₀`**: they satisfy the assumptions
of `ControlledAction`, because they shift the fields by numbers. -/
theorem isControlledAction_modeGroup (hħ : 0 < ħ) (z : ι →₀ ℂ) :
    IsControlledAction (modeIncl ι) (modeObs ι ħ) (groupEquiv (modeGroup hħ z)) := by
  have hF : ∀ (w : ι →₀ ℂ), modeField ħ w ∈ algebra (modeObs ι ħ) →
      ∃ F : ℝ → Module.End ℂ (modeSpace ι), IsControlled (modeIncl ι) (modeObs ι ħ) F ∧
        ∀ t ψ χ, modeIncl ι χ = groupEquiv (modeGroup hħ z) t (modeIncl ι ψ) →
          modeIncl ι (modeField ħ w χ) =
            groupEquiv (modeGroup hħ z) t (modeIncl ι (F t ψ)) := fun w hw => by
    refine ⟨fun t => (1 : ℂ) • modeField ħ w + ((t * symplForm w z : ℝ) : ℂ) • 1,
      (isControlled_smul hw continuous_const).add (isStateSpace_mode hħ)
        (isControlled_smul (one_mem _) (by fun_prop)), fun t ψ χ hχ => ?_⟩
    rw [modeField_modeGroup hħ z w t hχ, one_smul, LinearMap.add_apply, map_add, map_add,
      LinearMap.smul_apply, map_smul, map_smul]
    rfl
  refine .of_exists_eq (isStateSpace_mode hħ) (fun ψ => (modeGroup hħ z).continuous_apply _)
    (fun t ψ => (isGeneratedOn_modeGroup hħ z).exists_eq t ψ) fun a => ?_
  cases a with
  | field j => exact hF _ (Algebra.subset_adjoin ⟨.field j, rfl⟩)
  | momentum j => exact hF _ (Algebra.subset_adjoin ⟨.momentum j, rfl⟩)
  | one => exact ⟨fun _ => (1 : ℂ) • 1, isControlled_smul (one_mem _) continuous_const,
      fun t ψ χ hχ => by simpa [modeObs] using hχ⟩

/-- Every field `Φ(z)`, with finitely many modes, is a generator on `V₀`. -/
theorem isSelfAdjoint_modeField (hħ : 0 < ħ) (z : ι →₀ ℂ) :
    IsSelfAdjoint (closureOp (modeIncl ι) (modeIncl ι ∘ₗ modeField ħ z)) :=
  (isGeneratedOn_modeGroup hħ z).isSelfAdjoint hħ.ne' denseRange_modeIncl

/-- **The Weyl relations on Fock space**: `e^{s Φ(z)/(iħ)} e^{t Φ(w)/(iħ)}
= e^{s t σ(z, w)/(iħ)} e^{t Φ(w)/(iħ)} e^{s Φ(z)/(iħ)}`. -/
theorem modeGroup_mul_modeGroup (hħ : 0 < ħ) (z w : ι →₀ ℂ) (s t : ℝ) :
    modeGroup hħ z s * modeGroup hħ w t =
      cexp ((I * ħ)⁻¹ * (s * (t * symplForm z w) : ℝ)) • (modeGroup hħ w t * modeGroup hħ z s) :=
  (isGeneratedOn_modeGroup hħ w).mul_eq_smul_mul hħ.ne' denseRange_modeIncl
    (isGeneratedOn_modeGroup hħ z) (fun t _ _ h => modeField_modeGroup hħ w z t h) s t

/-! ### The fields over the finite combinations of the modes -/

omit [Countable ι] in
/-- The finite combinations `f = ∑ⱼ fⱼ eⱼ` of the modes, multiplied by a complex number `c`. -/
def complexify (c : ℂ) : (ι →₀ ℝ) →ₗ[ℝ] ι →₀ ℂ :=
  Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton ℝ ℂ c)

omit [Countable ι] in
lemma complexify_apply (c : ℂ) (f : ι →₀ ℝ) (j : ι) : complexify c f j = f j * c := by
  rw [complexify, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    LinearMap.toSpanSingleton_apply, Complex.real_smul]

/-- The inner product `(f, g) = ∑ⱼ fⱼ gⱼ`. -/
def dotForm : (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun j => LinearMap.mk₂ ℝ (fun (c : ℝ) (g : ι →₀ ℝ) => c * g j)
    (fun c d g => add_mul c d _) (fun r c g => mul_assoc r c _)
    (fun c g g' => by rw [Finsupp.add_apply, mul_add])
    (fun r c g => by rw [Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])

omit [Countable ι] in
lemma dotForm_apply (f g : ι →₀ ℝ) : dotForm f g = f.sum fun j c => c * g j := by
  rw [dotForm, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

omit [Countable ι] in
lemma dotForm_comm (f g : ι →₀ ℝ) : dotForm f g = dotForm g f := by
  classical
  rw [dotForm_apply, dotForm_apply, Finsupp.sum_of_support_subset f
    (Finset.subset_union_left (s₂ := g.support)) _ (by simp),
    Finsupp.sum_of_support_subset g (Finset.subset_union_right (s₁ := f.support)) _ (by simp)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Countable ι] in
lemma dotForm_self_ne_zero {f : ι →₀ ℝ} (hf : f ≠ 0) : dotForm f f ≠ 0 := by
  rw [dotForm_apply]
  refine (Finset.sum_pos (fun j hj => ?_) (support_nonempty_iff.2 hf)).ne'
  exact mul_self_pos.2 (mem_support_iff.1 hj)

omit [Countable ι] in
/-- `σ(c f, d g) = Im (conj c d) (f, g)`. -/
lemma symplForm_complexify (c d : ℂ) (f g : ι →₀ ℝ) :
    symplForm (complexify c f) (complexify d g) = (conj c * d).im * dotForm f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [map_add, map_add, LinearMap.add_apply, hf, hf', map_add, LinearMap.add_apply, mul_add]
  | single j r =>
    have h1 : complexify c (single j r) = single j ((r : ℂ) * c) := by
      rw [complexify, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        LinearMap.toSpanSingleton_apply, Complex.real_smul]
    rw [h1, symplForm_single_left, complexify_apply, dotForm_apply,
      Finsupp.sum_single_index (zero_mul _), map_mul, conj_ofReal]
    have h2 : (r : ℂ) * conj c * (g j * d) = ((r * g j : ℝ) : ℂ) * (conj c * d) := by
      push_cast
      ring
    rw [h2, im_ofReal_mul]
    ring

variable (ι) in
/-- The fields `Φ(f) = ∑ⱼ fⱼ Φⱼ`. -/
def realField (ħ : ℝ) : (ι →₀ ℝ) →ₗ[ℝ] Module.End ℂ (modeSpace ι) := modeField ħ ∘ₗ complexify 1

variable (ι) in
/-- The fields `Π(f) = ∑ⱼ fⱼ Πⱼ`. -/
def realMomentum (ħ : ℝ) : (ι →₀ ℝ) →ₗ[ℝ] Module.End ℂ (modeSpace ι) :=
  modeField ħ ∘ₗ complexify I

/-- **Proposition 4 (1): the field translations act on `V₀`.** The defining observables of `V₀` are
the fields over the finite linear combinations of the modes, in the sense of Corollary 3. -/
theorem isFieldSystem_mode (hħ : 0 < ħ) : IsFieldSystem ħ (modeIncl ι) dotForm (realField ι ħ)
    (realMomentum ι ħ) (fun f => modeGroup hħ (complexify 1 f))
      fun f => modeGroup hħ (complexify I f) where
  field f := isGeneratedOn_modeGroup hħ _
  momentum f := isGeneratedOn_modeGroup hħ _
  field_comm f g s t := by
    rw [modeGroup_mul_modeGroup, symplForm_complexify]
    simp
  momentum_comm f g s t := by
    rw [modeGroup_mul_modeGroup, symplForm_complexify]
    simp
  weyl f g s t := by
    rw [modeGroup_mul_modeGroup, symplForm_complexify]
    simp

omit [Countable ι] in
/-- The defining observables of `V₀` are polynomials of the fields `Φ(f)` and `Π(f)`. -/
lemma modeObs_mem_adjoin (i : ModeIndex ι) : modeObs ι ħ i ∈
    Algebra.adjoin ℂ (Set.range (realField ι ħ) ∪ Set.range (realMomentum ι ħ)) := by
  have h1 : ∀ (c : ℂ) (j : ι), complexify c (single j 1) = single j c := fun c j => by
    rw [complexify, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      LinearMap.toSpanSingleton_apply, one_smul]
  cases i with
  | field j =>
    refine Algebra.subset_adjoin (.inl ⟨single j 1, ?_⟩)
    rw [realField, LinearMap.comp_apply, h1]
    rfl
  | momentum j =>
    refine Algebra.subset_adjoin (.inr ⟨single j 1, ?_⟩)
    rw [realMomentum, LinearMap.comp_apply, h1]
    rfl
  | one => exact one_mem _

/-- **The entropy condition fails for `V₀`**, by Corollary 3. -/
theorem not_entropyCondition_mode [Infinite ι] (hħ : 0 < ħ) :
    ¬ EntropyCondition (modeIncl ι) (modeObs ι ħ) := by
  have : Nontrivial ℓ²(ι →₀ ℕ, ℂ) := ⟨_, 0, (diagonalBasis (ι →₀ ℕ)).orthonormal.ne_zero 0⟩
  refine (isFieldSystem_mode hħ).not_entropyCondition hħ.ne' denseRange_modeIncl ?_ dotForm_comm
    (fun f hf => dotForm_self_ne_zero hf) modeObs_mem_adjoin
  intro h
  have h1 := (Finsupp.basisSingleOne (R := ℝ) (ι := ι)).linearIndependent.finite
  exact not_finite ι

/-! ### One particle in the mode `j` -/

omit [Countable ι]

variable (ι) in
/-- The state `vⱼ = a†ⱼ Ω` of one particle in the mode `j`. -/
def oneParticle (j : ι) : modeSpace ι := raiseMode j (modeOcc ι 0)

/-- The vacuum contains no particle. -/
lemma lowerMode_vacuum (j : ι) : lowerMode j (modeOcc ι 0) = 0 := by
  refine Subtype.ext (funext fun n => ?_)
  have h1 : n + single j 1 ≠ 0 := fun h => by simpa using DFunLike.congr_fun h j
  change lowerFun j (modeOcc ι 0).1 n = 0
  rw [lowerFun_apply]
  exact mul_eq_zero_of_right _ (diagonalBasis_apply_of_ne h1)

lemma diagonalBasis_apply_self {κ : Type*} (n : κ) : (diagonalBasis κ n : κ → ℂ) n = 1 := by
  rw [← inner_diagonalBasis, inner_self_eq_norm_sq_to_K, (diagonalBasis κ).orthonormal.1 n]
  simp

/-- `vⱼ` is the state with the occupation number `δⱼ`. -/
lemma oneParticle_eq (j : ι) : oneParticle ι j = modeOcc ι (single j 1) := by
  refine Subtype.ext (funext fun n => ?_)
  change raiseFun j (modeOcc ι 0).1 n = (diagonalBasis (ι →₀ ℕ) (single j 1) : (ι →₀ ℕ) → ℂ) n
  by_cases hn : n = single j 1
  · subst hn
    have h1 := raiseFun_add_single j (modeOcc ι 0).1 0
    rw [zero_add] at h1
    rw [h1, diagonalBasis_apply_self]
    change _ * (diagonalBasis (ι →₀ ℕ) 0 : (ι →₀ ℕ) → ℂ) 0 = 1
    rw [diagonalBasis_apply_self]
    simp
  · rw [diagonalBasis_apply_of_ne hn]
    by_contra h
    obtain ⟨m, rfl, hm⟩ := raiseFun_support h
    refine hm (diagonalBasis_apply_of_ne ?_)
    rintro rfl
    exact hn (zero_add _)

/-- The states `vⱼ` are orthonormal. -/
theorem orthonormal_oneParticle : Orthonormal ℂ fun j => modeIncl ι (oneParticle ι j) := by
  have h1 : (fun j => modeIncl ι (oneParticle ι j)) =
      diagonalBasis (ι →₀ ℕ) ∘ fun j => single j 1 :=
    funext fun j => by rw [oneParticle_eq]; rfl
  rw [h1]
  exact (diagonalBasis (ι →₀ ℕ)).orthonormal.comp _ (single_left_injective one_ne_zero)

/-- **The polynomials that contain only modes of `J`**: the algebra generated by the `Φₖ` and `Πₖ`
with `k ∈ J`, and `I`. -/
def fieldsIn (ħ : ℝ) (J : Finset ι) : Subalgebra ℂ (Module.End ℂ (modeSpace ι)) :=
  Algebra.adjoin ℂ {A | ∃ k ∈ J, A = modeField ħ (single k 1) ∨ A = modeField ħ (single k I)}

/-- Every polynomial of the fields contains finitely many modes. -/
theorem exists_mem_fieldsIn {A : Module.End ℂ (modeSpace ι)} (hA : A ∈ algebra (modeObs ι ħ)) :
    ∃ J, A ∈ fieldsIn ħ J := by
  classical
  have hmono : ∀ {J K : Finset ι}, J ⊆ K → fieldsIn ħ J ≤ fieldsIn ħ K := fun h =>
    Algebra.adjoin_mono fun _ ⟨k, hk, h'⟩ => ⟨k, h hk, h'⟩
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    cases i with
    | field j => exact ⟨{j}, Algebra.subset_adjoin ⟨j, Finset.mem_singleton_self j, .inl rfl⟩⟩
    | momentum j => exact ⟨{j}, Algebra.subset_adjoin ⟨j, Finset.mem_singleton_self j, .inr rfl⟩⟩
    | one => exact ⟨∅, one_mem _⟩
  | algebraMap r => exact ⟨∅, Subalgebra.algebraMap_mem _ _⟩
  | add A B _ _ hA hB =>
    obtain ⟨J, hJ⟩ := hA
    obtain ⟨K, hK⟩ := hB
    exact ⟨J ∪ K, add_mem (hmono Finset.subset_union_left hJ) (hmono Finset.subset_union_right hK)⟩
  | mul A B _ _ hA hB =>
    obtain ⟨J, hJ⟩ := hA
    obtain ⟨K, hK⟩ := hB
    exact ⟨J ∪ K, mul_mem (hmono Finset.subset_union_left hJ) (hmono Finset.subset_union_right hK)⟩

private lemma commute_combination {W : Type*} [AddCommGroup W] [Module ℂ W]
    {a b c : Module.End ℂ W} (s p q : ℂ) (ha : Commute a c) (hb : Commute b c) :
    Commute (s • (p • a + q • b)) c :=
  ((ha.smul_left p).add_left (hb.smul_left q)).smul_left s

private lemma commute_of_sub_eq {W : Type*} [AddCommGroup W] [Module ℂ W] {a b : Module.End ℂ W}
    (h : a * b - b * a = (0 : ℂ) • 1) : Commute a b := by
  rw [zero_smul, sub_eq_zero] at h
  exact h

/-- A polynomial that contains only modes of `J` commutes with `aⱼ` and `a†ⱼ` for `j ∉ J`. -/
lemma commute_of_mem_fieldsIn {J : Finset ι} {A : Module.End ℂ (modeSpace ι)}
    (hA : A ∈ fieldsIn ħ J) {j : ι} (hj : j ∉ J) :
    Commute A (lowerMode j) ∧ Commute A (raiseMode j) := by
  classical
  have hsingle : ∀ k ∈ J, ∀ c : ℂ, Commute (modeField ħ (single k c)) (lowerMode j) ∧
      Commute (modeField ħ (single k c)) (raiseMode j) := fun k hk c => by
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    have h1 := lowerMode_mul_raiseMode (ι := ι) k j
    have h2 := lowerMode_mul_raiseMode (ι := ι) j k
    rw [ite_eq_right hkj] at h1
    rw [ite_eq_right hkj.symm] at h2
    rw [modeField_single]
    exact ⟨commute_combination _ _ _ (lowerMode_comm k j) (commute_of_sub_eq h2).symm,
      commute_combination _ _ _ (commute_of_sub_eq h1) (raiseMode_comm k j)⟩
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨k, hk, rfl | rfl⟩ := hA
    · exact hsingle k hk 1
    · exact hsingle k hk I
  | algebraMap r => exact ⟨Algebra.commute_algebraMap_left r _, Algebra.commute_algebraMap_left r _⟩
  | add A B _ _ hA hB => exact ⟨hA.1.add_left hB.1, hA.2.add_left hB.2⟩
  | mul A B _ _ hA hB => exact ⟨hA.1.mul_left hB.1, hA.2.mul_left hB.2⟩

/-- `‖a†ⱼ χ‖ = ‖χ‖` if `χ` contains no particle in the mode `j`. -/
lemma norm_raiseMode_of_lowerMode_eq_zero {j : ι} {χ : modeSpace ι} (h : lowerMode j χ = 0) :
    ‖modeIncl ι (raiseMode j χ)‖ = ‖modeIncl ι χ‖ := by
  classical
  have h1 : lowerMode j (raiseMode j χ) = χ := by
    refine Subtype.ext (funext fun n => ?_)
    have h2 : raiseFun j (lowerFun j χ.1) n = 0 := by
      have h3 : lowerFun j χ.1 = 0 := congrArg Subtype.val h
      rw [h3, map_zero]
      rfl
    rw [raiseFun_mul_lowerFun] at h2
    change lowerFun j (raiseFun j χ.1) n = χ.1 n
    rw [lowerFun_mul_raiseFun, add_mul, h2, zero_add, one_mul]
  have h2 : ⟪modeIncl ι (raiseMode j χ), modeIncl ι (raiseMode j χ)⟫_ℂ =
      ⟪modeIncl ι χ, modeIncl ι χ⟫_ℂ := by
    rw [inner_raiseMode, h1]
  simp only [inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖modeIncl ι (raiseMode j χ)‖ ^ 2 = ‖modeIncl ι χ‖ ^ 2 := by exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- **Proposition 4 (2): the fields of the modes in `J` do not see a particle in another mode.** If
the polynomial `A` contains only modes of `J`, then `‖A vⱼ‖ = ‖A Ω‖` for `j ∉ J`. -/
theorem norm_apply_oneParticle {J : Finset ι} {A : Module.End ℂ (modeSpace ι)}
    (hA : A ∈ fieldsIn ħ J) {j : ι} (hj : j ∉ J) :
    ‖modeIncl ι (A (oneParticle ι j))‖ = ‖modeIncl ι (A (modeOcc ι 0))‖ := by
  obtain ⟨h1, h2⟩ := commute_of_mem_fieldsIn hA hj
  have h3 : A (oneParticle ι j) = raiseMode j (A (modeOcc ι 0)) :=
    LinearMap.congr_fun h2.eq (modeOcc ι 0)
  have h4 : lowerMode j (A (modeOcc ι 0)) = 0 := by
    refine (LinearMap.congr_fun h1.eq (modeOcc ι 0)).symm.trans ?_
    rw [mul_apply_eq_comp, lowerMode_vacuum, map_zero]
  rw [h3, norm_raiseMode_of_lowerMode_eq_zero h4]

/-- So `‖A vⱼ‖` is bounded in `j`, for every polynomial `A` of the fields. -/
theorem exists_norm_apply_oneParticle_le {A : Module.End ℂ (modeSpace ι)}
    (hA : A ∈ algebra (modeObs ι ħ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖modeIncl ι (A (oneParticle ι j))‖ ≤ C := by
  obtain ⟨J, hJ⟩ := exists_mem_fieldsIn hA
  have h0 : 0 ≤ ∑ k ∈ J, ‖modeIncl ι (A (oneParticle ι k))‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨‖modeIncl ι (A (modeOcc ι 0))‖ + ∑ k ∈ J, ‖modeIncl ι (A (oneParticle ι k))‖,
    by positivity, fun j => ?_⟩
  by_cases hj : j ∈ J
  · have h1 := Finset.single_le_sum (f := fun k => ‖modeIncl ι (A (oneParticle ι k))‖)
      (fun _ _ => norm_nonneg _) hj
    linarith [norm_nonneg (modeIncl ι (A (modeOcc ι 0)))]
  · rw [norm_apply_oneParticle hJ hj]
    linarith

/-! ### One particle in an unknown mode -/

section Mixture

variable {κ : Type*} {f : κ → ι} {q : κ → ℝ}

variable (ι) in
/-- **One particle, in the mode `f i` with probability `q i`.** -/
def oneParticleMixture (f : κ → ι) (q : κ → ℝ) : ℓ²(ι →₀ ℕ, ℂ) →L[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  ∑' i, (q i : ℂ) • Wigner.proj (modeIncl ι (oneParticle ι (f i)))

variable [Countable ι]

/-- **Proposition 4 (3): `∑ⱼ qⱼ |vⱼ⟩⟨vⱼ|` is an ensemble over `V₀` for arbitrary weights `qⱼ`.** -/
theorem isEnsemble_oneParticleMixture (hħ : 0 < ħ) (hf : Function.Injective f) (hq : ∀ i, 0 ≤ q i)
    (hq1 : HasSum q 1) : IsEnsemble (modeIncl ι) (modeObs ι ħ) (oneParticleMixture ι f q) := by
  have hon := (orthonormal_oneParticle (ι := ι)).comp f hf
  refine ⟨isDensityOperator_tsum_smul_proj hon hq hq1, fun A hA => ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_apply_oneParticle_le hA
  have hdec : ∀ x, HasSum (fun i => (q i : ℂ) • Wigner.proj (modeIncl ι (oneParticle ι (f i))) x)
      (oneParticleMixture ι f q x) := fun x =>
    (summable_smul_proj hon hq1.summable).hasSum.mapL
      (ContinuousLinearMap.apply ℂ ℓ²(ι →₀ ℕ, ℂ) x)
  rw [(isStateSpace_mode hħ).meanSq_eq_tsum_of_mem hA hq hdec fun _ _ => rfl]
  refine ne_top_of_le_ne_top (b := ∑' i, ENNReal.ofReal (q i) * ENNReal.ofReal C ^ 2) ?_
    (tsum_le_tsum fun i => ?_)
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top ((summable_iff_tsum_ofReal_ne_top hq).1 hq1.summable)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  · rw [← ofReal_norm]
    gcongr
    exact hb _

omit [Countable ι] in
/-- **Its entropy is `-∑ⱼ qⱼ log qⱼ`.** -/
theorem entropy_oneParticleMixture (hf : Function.Injective f) (hq : ∀ i, 0 ≤ q i)
    (hq1 : HasSum q 1) : vonNeumannEntropy (oneParticleMixture ι f q) =
      ∑' i, ENNReal.ofReal (Real.negMulLog (q i)) :=
  vonNeumannEntropy_tsum_smul_proj ((orthonormal_oneParticle (ι := ι)).comp f hf) hq hq1

omit [Countable ι] in
/-- **It is infinite for `qⱼ` proportional to `1 / (j log² j)`**, `j ≥ 2`. The modes are numbered by
an injective map `f : ℕ → ι`, with the weight `c / ((i + 2) log² (i + 2))` for the mode `f i`. -/
theorem entropy_oneParticleMixture_logSq {f : ℕ → ι} (hf : Function.Injective f) :
    vonNeumannEntropy (oneParticleMixture ι f EnsembleSpace.Weights.logSq) = ⊤ := by
  have hq : ∀ i, 0 ≤ EnsembleSpace.Weights.logSq i := fun i =>
    (EnsembleSpace.Weights.logSq.pos i).le
  have hq1 := EnsembleSpace.Weights.logSq.hasSum
  rw [entropy_oneParticleMixture hf hq hq1]
  by_contra h
  refine EnsembleSpace.Weights.not_summable_negMulLog_logSq
    ((summable_iff_tsum_ofReal_ne_top fun i => Real.negMulLog_nonneg (hq i) ?_).2 h)
  exact le_hasSum hq1 i fun k _ => hq k

/-- **One particle in an unknown mode can have infinite entropy**, although the means of all
polynomials of the fields are finite. -/
theorem exists_oneParticleMixture_entropy_eq_top [Infinite ι] (hħ : 0 < ħ) :
    ∃ (f : ℕ → ι) (q : ℕ → ℝ), Function.Injective f ∧ (∀ i, 0 < q i) ∧ HasSum q 1 ∧
      IsEnsemble (modeIncl ι) (modeObs ι ħ) (oneParticleMixture ι f q) ∧
        vonNeumannEntropy (oneParticleMixture ι f q) = ⊤ := by
  have hf := (Infinite.natEmbedding ι).injective
  exact ⟨Infinite.natEmbedding ι, EnsembleSpace.Weights.logSq, hf, EnsembleSpace.Weights.logSq.pos,
    EnsembleSpace.Weights.logSq.hasSum, isEnsemble_oneParticleMixture hħ hf
      (fun i => (EnsembleSpace.Weights.logSq.pos i).le) EnsembleSpace.Weights.logSq.hasSum,
    entropy_oneParticleMixture_logSq hf⟩

end Mixture

end QuantumEnsembles.FreeField
