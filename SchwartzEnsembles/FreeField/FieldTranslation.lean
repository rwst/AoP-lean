/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.GammaBounds
public import SchwartzEnsembles.FreeField.WhiteNoiseStates

/-!
# The free scalar field: field translations

The operators `W(f) = e^{a†(f) - a(f)}` of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`), which add a classical field to the quantum field, in the mode
model of `SchwartzEnsembles.FreeField.Basic`. The vacuum becomes the coherent state of `f`, and
`W(f)† aⱼ W(f) = aⱼ + fⱼ`.

**The construction.** `W(f)` is determined by these two properties: it maps the product state
`a†(g₁) ⋯ a†(gₙ) Ω` to

`(a†(g₁) - ⟨f, g₁⟩) ⋯ (a†(gₙ) - ⟨f, gₙ⟩) ψ_f`,

where `ψ_f` is the coherent state. The shifted operators have the same commutators and `ψ_f` is the
vacuum for the shifted annihilation operators, so the inner products do not change, and the map
extends to an isometry of Fock space. That it is the exponential of `a†(f) - a(f)` is proved in
`FieldTranslationSeries`.

As for `Γ(u)`, the one-particle state `f` is any element of `ℓ²(ι)`, and the relations hold on the
space `NumberSpace ι` of the states on which all powers of the number of particles are finite.

## Main definitions

* `coherentN f`: the coherent state of `f`;
* `weylIso f`: the isometry `W(f)`; `weyl f`: the unitary operator;
* `weylN f`: `W(f)` as a map of `NumberSpace ι` to itself.

## Main results

* `lower_weylIso`, `weylN_annihilation`, `weylN_creation`: **Theorem 10 (2)**, the first part:
  `aⱼ W(f) = W(f) (aⱼ + fⱼ)`, and the same for `a†`;
* `weylIso_mul_weylIso`: **the Weyl relations** `W(f) W(g) = e^{-i Im ⟨f, g⟩} W(f + g)`;
* `weyl_symm`: `W(f)† = W(-f)`;
* `continuous_weylIso`: `f ↦ W(f) ψ` is continuous for every state `ψ` of the field;
* `gamma_weylIso`: `Γ(u) W(f) = W(u f) Γ(u)`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u v

variable {ι : Type u} {κ : Type v}

/-! ### The coherent state -/

instance : IsBoundedBelowOne fun _ : ι => (2 : ℝ) := ⟨2, one_lt_two, fun _ => le_rfl⟩

lemma exists_coherentN (f : ℓ²(ι, ℂ)) : ∃ ψ : NumberSpace ι, coeff ψ = coherentAmp f := by
  have h1 : ∃ g : OneParticle fun _ : ι => (2 : ℝ), coeff g = f := by
    rw [exists_coeff_eq_iff_pow fun _ => zero_le_two]
    intro k
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memℓp_two_iff.1 (lp.memℓp f))
  obtain ⟨ψ, hψ⟩ := (exists_fock_coherent_iff (h := fun _ : ι => (2 : ℝ)) f).2 h1
  exact ⟨toNumber _ ψ, by rw [← hψ]; exact funext (coeff_diagonalMap _ ψ)⟩

/-- **The coherent state of `f`**, with the amplitudes `e^{-‖f‖²/2} ∏ⱼ fⱼ^{nⱼ} / √(nⱼ!)`. -/
def coherentN (f : ℓ²(ι, ℂ)) : NumberSpace ι := (exists_coherentN f).choose

lemma coeff_coherentN (f : ℓ²(ι, ℂ)) : coeff (coherentN f) = coherentAmp f :=
  (exists_coherentN f).choose_spec

lemma summable_norm_sq (f : ℓ²(ι, ℂ)) : Summable fun j => ‖f j‖ ^ 2 := by
  have h1 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at h1
  simpa using h1

lemma norm_sq_eq_tsum (f : ℓ²(ι, ℂ)) : ‖f‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using h1

lemma coherentAmp_eq (f : ℓ²(ι, ℂ)) (n : ι →₀ ℕ) :
    coherentAmp f n = ((Real.exp (-‖f‖ ^ 2 / 2) : ℝ) : ℂ) *
      n.prod fun j k => f j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [coherentAmp, norm_sq_eq_tsum, neg_div]

/-- The amplitude of the vacuum in the coherent state is `e^{-‖f‖²/2}`. -/
lemma coherentAmp_zero_right (f : ℓ²(ι, ℂ)) :
    coherentAmp f 0 = ((Real.exp (-‖f‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [coherentAmp_eq, prod_zero_index, mul_one]

/-- The coherent state is normalized. -/
lemma inner_coherentN (f : ℓ²(ι, ℂ)) :
    ⟪inclN ι (coherentN f), inclN ι (coherentN f)⟫_ℂ = 1 := by
  have h1 := tsum_prodValue_mul_coherentAmp (h := fun _ : ι => (1 : ℝ)) f 0
    (by simpa using summable_norm_sq f)
  simp only [mul_zero, pow_zero, one_mul, ENNReal.ofReal_one, sub_self, Real.exp_zero] at h1
  have h2 : ‖inclN ι (coherentN f)‖ₑ ^ 2 = 1 := by
    rw [enorm_sq_eq_tsum, ← h1]
    refine tsum_congr fun n => ?_
    rw [← coeff_coherentN]
    rfl
  rw [enorm_sq_eq_ofReal, ENNReal.ofReal_eq_one] at h2
  rw [inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ 2).symm.trans ((congrArg Complex.ofReal h2).trans Complex.ofReal_one)

/-- `a(e) ψ_f = ⟨e, f⟩ ψ_f`. -/
lemma annihilation_coherentN (e : OneState ι) (f : ℓ²(ι, ℂ)) :
    annihilation e (coherentN f) = ⟪diagonalInclusion _ e, f⟫_ℂ • coherentN f := by
  ext n
  rw [coeff_annihilation_eq, coeff_smul, lp.inner_eq_tsum, ← tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [coeff_coherentN, sqrt_mul_coherentAmp, ← mul_assoc, RCLike.inner_apply']
  rfl

/-! ### The images of the product states -/

/-- The state `(a†(g₁) - ⟨f, g₁⟩) ⋯ (a†(gₙ) - ⟨f, gₙ⟩) ψ_f`. -/
def shiftedState (f : ℓ²(ι, ℂ)) : List (OneState ι) → NumberSpace ι
  | [] => coherentN f
  | g :: l => creation g (shiftedState f l) - ⟪f, diagonalInclusion _ g⟫_ℂ • shiftedState f l

lemma annihilation_shiftedState (e : OneState ι) (f : ℓ²(ι, ℂ)) (l : List (OneState ι)) :
    annihilation e (shiftedState f l) = ⟪diagonalInclusion _ e, f⟫_ℂ • shiftedState f l +
      ((contract e l).map fun p => p.1 • shiftedState f p.2).sum := by
  induction l with
  | nil => simp [shiftedState, contract, annihilation_coherentN]
  | cons g l ih =>
    have h1 := LinearMap.congr_fun (annihilation_mul_creation e g) (shiftedState f l)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    have h2 : (((contract e l).map fun p => (p.1, g :: p.2)).map
        fun p => p.1 • shiftedState f p.2).sum =
          creation g ((contract e l).map fun p => p.1 • shiftedState f p.2).sum -
            ⟪f, diagonalInclusion _ g⟫_ℂ • ((contract e l).map fun p =>
              p.1 • shiftedState f p.2).sum := by
      generalize contract e l = c
      induction c with
      | nil => simp
      | cons p c ihc =>
        simp only [List.map_cons, List.sum_cons, ihc, map_add, map_smul, smul_add, shiftedState,
          smul_sub]
        module
    rw [shiftedState, map_sub, map_smul, eq_add_of_sub_eq h1, ih, contract, List.map_cons,
      List.sum_cons, h2, map_add, map_smul]
    module

/-- **The inner products of the shifted states** are those of the product states. -/
theorem inner_shiftedState (f : ℓ²(ι, ℂ)) (l l' : List (OneState ι)) :
    ⟪inclN ι (shiftedState f l), inclN ι (shiftedState f l')⟫_ℂ =
      ⟪inclN ι (prodState _ l), inclN ι (prodState _ l')⟫_ℂ := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact (inner_coherentN f).trans inner_vacuum.symm
    | cons g l =>
      rw [prodState, inner_vacuum_prodState_cons, shiftedState, shiftedState, map_sub, map_smul,
        inner_sub_right, inner_smul_right, ← inner_annihilation, annihilation_coherentN, map_smul,
        inner_smul_left, inner_conj_symm, sub_self]
  | cons g l ih =>
    rw [shiftedState, prodState, map_sub, map_smul, inner_sub_left, inner_smul_left,
      inner_creation, inner_creation, annihilation_shiftedState, annihilation_prodState, map_add,
      map_smul, inner_add_right, inner_smul_right, inner_conj_symm, add_sub_cancel_left,
      map_list_sum, map_list_sum]
    generalize contract g l' = c
    induction c with
    | nil => simp
    | cons p c ihc =>
      simp only [List.map_cons, List.sum_cons, inner_add_right, ihc, map_smul, inner_smul_right, ih]

/-! ### The operator `W(f)` -/

/-- The combinations of the shifted states. -/
def shiftedComb (f : ℓ²(ι, ℂ)) : (List (OneState ι) →₀ ℂ) →ₗ[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  Finsupp.linearCombination ℂ fun l => inclN ι (shiftedState f l)

lemma norm_shiftedComb (f : ℓ²(ι, ℂ)) (x : List (OneState ι) →₀ ℂ) :
    ‖shiftedComb f x‖ = ‖prodComb _ x‖ := by
  have h1 : ⟪shiftedComb f x, shiftedComb f x⟫_ℂ = ⟪prodComb _ x, prodComb _ x⟫_ℂ := by
    simp only [shiftedComb, prodComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, inner_shiftedState]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- **The field translation `W(f)`**, as an isometry of Fock space. The unitary operator is
`weyl f`. -/
def weylIso (f : ℓ²(ι, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(ι →₀ ℕ, ℂ) :=
  (shiftedComb f).extendOfIsometry (denseRange_prodComb _) (norm_shiftedComb f)

/-- `W(f) a†(g₁) ⋯ a†(gₙ) Ω = (a†(g₁) - ⟨f, g₁⟩) ⋯ (a†(gₙ) - ⟨f, gₙ⟩) ψ_f`. -/
theorem weylIso_prodState (f : ℓ²(ι, ℂ)) (l : List (OneState ι)) :
    weylIso f (inclN ι (prodState _ l)) = inclN ι (shiftedState f l) := by
  have h1 : weylIso f (prodComb _ (Finsupp.single l 1)) = shiftedComb f (Finsupp.single l 1) :=
    LinearMap.extendOfIsometry_eq _ _ _ _
  rw [prodComb_single, one_smul] at h1
  rw [h1, shiftedComb, Finsupp.linearCombination_single, one_smul]

/-- **`W(f) Ω` is the coherent state of `f`.** -/
theorem weylIso_vacuum (f : ℓ²(ι, ℂ)) :
    weylIso f (inclN ι (occ _ 0)) = inclN ι (coherentN f) := weylIso_prodState f []

lemma continuous_coord (n : ι →₀ ℕ) : Continuous fun x : ℓ²(ι →₀ ℕ, ℂ) => x n := by
  simp only [← inner_diagonalBasis]
  fun_prop

/-- Two linear functionals that are continuous on `V` are equal if they agree on the product states.
-/
lemma fock_ext [Countable ι] {h : ι → ℝ} [IsBoundedBelow h] {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [T2Space E] {S T : FockSpace h →ₗ[ℂ] E}
    (hS : letI := fockTopology h; Continuous S) (hT : letI := fockTopology h; Continuous T)
    (hST : ∀ l, S (prodState h l) = T (prodState h l)) : S = T := by
  refine LinearMap.ext fun ψ => ?_
  have h1 : ∀ s : Finset (ι →₀ ℕ), S (∑ n ∈ s, coeff ψ n • occ h n) =
      T (∑ n ∈ s, coeff ψ n • occ h n) := fun s => by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState h n
    rw [hc, map_smul, map_smul, map_smul, map_smul, hST]
  have h2 := tendsto_sum_basisState (a := fockValue h) fockValue_nonneg ψ
  have h3 := (@Continuous.tendsto _ _ (_) (_) _ hS ψ).comp h2
  have h4 := (@Continuous.tendsto _ _ (_) (_) _ hT ψ).comp h2
  exact tendsto_nhds_unique h3 (h4.congr fun s => (h1 s).symm)

lemma continuous_inclN [Countable ι] :
    letI := fockTopology fun _ : ι => (1 : ℝ); Continuous (inclN ι) := by
  let := fockTopology fun _ : ι => (1 : ℝ)
  exact continuous_iff_continuousAt.2 fun ψ =>
    tendsto_topology_iff.1 (@tendsto_id _ (𝓝 ψ)) 1 (one_mem _)

/-- `aⱼ`, followed by the amplitude at `n`, as a linear functional on Fock space. -/
def lowerCoord (j : ι) (n : ι →₀ ℕ) : ℓ²(ι →₀ ℕ, ℂ) →ₗ[ℂ] ℂ where
  toFun x := lower j x n
  map_add' x y := by simp only [lower, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c x := by
    simp only [lower, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma continuous_lowerCoord (j : ι) (n : ι →₀ ℕ) : Continuous (lowerCoord j n) :=
  (continuous_coord _).const_mul _

/-- The amplitude at `n`, as a linear functional on Fock space. -/
def coordL (n : ι →₀ ℕ) : ℓ²(ι →₀ ℕ, ℂ) →ₗ[ℂ] ℂ where
  toFun x := x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`aⱼ W(f) ψ = W(f) (aⱼ + fⱼ) ψ`**, for every state `ψ` on which the powers of the number of
particles are finite. -/
theorem lower_weylIso [Countable ι] (f : ℓ²(ι, ℂ)) (j : ι) (ψ : NumberSpace ι) :
    lower j (weylIso f (inclN ι ψ)) =
      weylIso f (inclN ι (annihilation (mode _ j) ψ + f j • ψ)) := by
  refine funext fun n => ?_
  let := fockTopology fun _ : ι => (1 : ℝ)
  let W := (weylIso f).toLinearMap ∘ₗ inclN ι
  have hW : Continuous W := (weylIso f).continuous.comp continuous_inclN
  have h1 : lowerCoord j n ∘ₗ W = coordL n ∘ₗ (W ∘ₗ annihilation (mode _ j) + f j • W) := by
    refine fock_ext ((continuous_lowerCoord j n).comp hW) ((continuous_coord n).comp
      ((hW.comp (continuous_annihilation (mode _ j))).add
        (hW.const_smul (f j))) : Continuous fun ψ => coordL n
          (W (annihilation (mode _ j) ψ) + f j • W ψ)) fun l => ?_
    have h2 : ⟪diagonalInclusion _ (mode (fun _ : ι => (1 : ℝ)) j), f⟫_ℂ = f j := by
      rw [diagonalInclusion_basisState, inner_diagonalBasis]
    have h3 : W (annihilation (mode _ j) (prodState _ l)) + f j • W (prodState _ l) =
        inclN ι (annihilation (mode _ j) (shiftedState f l)) := by
      change weylIso f (inclN ι (annihilation (mode _ j) (prodState _ l))) +
        f j • weylIso f (inclN ι (prodState _ l)) = _
      rw [annihilation_shiftedState, annihilation_prodState, h2, map_add, map_smul,
        weylIso_prodState, add_comm]
      congr 1
      generalize contract (mode (fun _ : ι => (1 : ℝ)) j) l = c
      induction c with
      | nil => simp
      | cons p c ihc =>
        simp only [List.map_cons, List.sum_cons, map_add, map_smul, weylIso_prodState, ihc]
    change lower j (weylIso f (inclN ι (prodState _ l))) n =
      (W (annihilation (mode _ j) (prodState _ l)) + f j • W (prodState _ l)) n
    rw [h3, weylIso_prodState]
    exact (coeff_annihilation_mode j _ n).symm
  refine (LinearMap.congr_fun h1 ψ).trans ?_
  change (weylIso f (inclN ι (annihilation (mode _ j) ψ)) + f j • weylIso f (inclN ι ψ)) n = _
  rw [map_add, map_smul, map_add, map_smul]

/-! ### `W(f)` on the states with finite powers of the number of particles -/

section Bounds

variable {h : ι → ℝ}

/-- `∑ⱼ wⱼⁱ⁺¹ ⟨aⱼ ψ, dΓ(w)ˡ aⱼ ψ⟩ ≤ ⟨ψ, dΓ(w)ⁱ⁺ˡ⁺¹ ψ⟩`. -/
lemma tsum_sumPow_lower_le (hh : ∀ j, 0 ≤ h j) (i l : ℕ) (ψ : (ι →₀ ℕ) → ℂ) :
    ∑' j, ENNReal.ofReal (h j ^ (i + 1)) * sumPow h l (lower j ψ) ≤ sumPow h (i + l + 1) ψ := by
  rw [sumPow_succ hh]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i' => ((i + l).choose i' : ℝ≥0∞) *
    ∑' j, ENNReal.ofReal (h j ^ (i' + 1)) * sumPow h (i + l - i') (lower j ψ))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : i < i + l + 1)))
  rw [Nat.add_sub_cancel_left]
  refine le_mul_of_one_le_left zero_le ?_
  exact_mod_cast Nat.choose_pos (Nat.le_add_right i l)

lemma enorm_add_sq_le (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h1 : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h1

lemma sumPow_add_smul_le (l : ℕ) (c : ℂ) (φ ψ : (ι →₀ ℕ) → ℂ) :
    sumPow h l (fun n => φ n + c * ψ n) ≤ 2 * (sumPow h l φ + ‖c‖ₑ ^ 2 * sumPow h l ψ) := by
  rw [sumPow, sumPow, sumPow, ← ENNReal.tsum_mul_left, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  calc _ ≤ ENNReal.ofReal (weight h n ^ l) * (2 * (‖φ n‖ₑ ^ 2 + ‖c * ψ n‖ₑ ^ 2)) :=
        mul_le_mul_right (enorm_add_sq_le _ _) _
    _ = _ := by rw [eNorm_mul]; ring

/-- **The bound for the powers of `D` after a field translation**: if `∑ⱼ hⱼⁱ |fⱼ|² ≤ M` for
`i ≤ K`, then `⟨W(f) ψ, Dᴷ W(f) ψ⟩ ≤ A ∑_{i ≤ K} ⟨ψ, Dⁱ ψ⟩`, where `A` depends only on `K` and `M`.
-/
theorem exists_sumPow_weylIso_le [Countable ι] (hh : ∀ j, 0 ≤ h j) {M : ℝ≥0∞} (hM : M ≠ ⊤) (K : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : ℓ²(ι, ℂ),
      (∀ i ≤ K, ∑' j, ENNReal.ofReal (h j ^ i) * ‖f j‖ₑ ^ 2 ≤ M) → ∀ ψ : NumberSpace ι,
        sumPow h K (weylIso f (inclN ι ψ)) ≤
          A * ∑ i ∈ Finset.range (K + 1), sumPow h i (coeff ψ) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    rcases K with _ | K
    · refine ⟨1, ENNReal.one_ne_top, fun f _ ψ => le_of_eq ?_⟩
      rw [one_mul, Finset.sum_range_one, sumPow_zero, sumPow_zero, ← enorm_sq_eq_tsum,
        enorm_sq_eq_ofReal, (weylIso f).norm_map, ← enorm_sq_eq_ofReal, enorm_sq_eq_tsum]
      rfl
    have ih' : ∀ i : ℕ, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : ℓ²(ι, ℂ),
        (∀ i ≤ K, ∑' j, ENNReal.ofReal (h j ^ i) * ‖f j‖ₑ ^ 2 ≤ M) → ∀ ψ : NumberSpace ι,
          sumPow h (K - i) (weylIso f (inclN ι ψ)) ≤
            A * ∑ l ∈ Finset.range (K - i + 1), sumPow h l (coeff ψ) := fun i => by
      obtain ⟨A, hA, h1⟩ := ih (K - i) (by omega)
      exact ⟨A, hA, fun f hf => h1 f fun i' hi' => hf i' (by omega)⟩
    choose A hA hle using ih'
    refine ⟨∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ≥0∞) * (A i * ((K + 1 : ℕ) * (2 * (1 + M)))),
      ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (by finiteness)
        (ENNReal.mul_ne_top (hA i) (by finiteness)), fun f hf ψ => ?_⟩
    set Q := ∑ i ∈ Finset.range (K + 1 + 1), sumPow h i (coeff ψ)
    have hQ : ∀ i ≤ K + 1, sumPow h i (coeff ψ) ≤ Q := fun i hi =>
      Finset.single_le_sum (f := fun i => sumPow h i (coeff ψ)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    rw [sumPow_succ hh, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    -- the term with `l`
    have h1 : ∀ l ∈ Finset.range (K - i + 1), ∑' j, ENNReal.ofReal (h j ^ (i + 1)) *
        sumPow h l (coeff (annihilation (mode _ j) ψ + f j • ψ)) ≤ 2 * (1 + M) * Q := fun l hl => by
      have hl' : l ≤ K - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      calc _ ≤ ∑' j, ENNReal.ofReal (h j ^ (i + 1)) * (2 * (sumPow h l (lower j (coeff ψ)) +
              ‖f j‖ₑ ^ 2 * sumPow h l (coeff ψ))) := by
            refine tsum_le_tsum fun j => mul_le_mul_right ?_ _
            have h2 : coeff (annihilation (mode _ j) ψ + f j • ψ) =
                fun n => lower j (coeff ψ) n + f j * coeff ψ n := funext fun n => by
              rw [coeff_add, coeff_smul, coeff_annihilation_mode]
              rfl
            rw [h2]
            exact sumPow_add_smul_le l (f j) _ _
        _ = 2 * (∑' j, ENNReal.ofReal (h j ^ (i + 1)) * sumPow h l (lower j (coeff ψ)) +
              (∑' j, ENNReal.ofReal (h j ^ (i + 1)) * ‖f j‖ₑ ^ 2) * sumPow h l (coeff ψ)) := by
            rw [← ENNReal.tsum_mul_right, ← _root_.tsum_add, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun j => by ring
        _ ≤ 2 * (Q + M * Q) := by
            gcongr
            · exact (tsum_sumPow_lower_le hh i l _).trans (hQ _ (by omega))
            · exact hf (i + 1) (by omega)
            · exact hQ l (by omega)
        _ = _ := by ring
    calc ∑' j, ENNReal.ofReal (h j ^ (i + 1)) *
          sumPow h (K - i) (lower j (weylIso f (inclN ι ψ)))
        ≤ ∑' j, ENNReal.ofReal (h j ^ (i + 1)) * (A i * ∑ l ∈ Finset.range (K - i + 1),
            sumPow h l (coeff (annihilation (mode _ j) ψ + f j • ψ))) := by
          refine tsum_le_tsum fun j => mul_le_mul_right ?_ _
          rw [lower_weylIso]
          exact hle i f (fun i' hi' => hf i' (by omega)) _
      _ = A i * ∑ l ∈ Finset.range (K - i + 1), ∑' j, ENNReal.ofReal (h j ^ (i + 1)) *
            sumPow h l (coeff (annihilation (mode _ j) ψ + f j • ψ)) := by
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
            ← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ A i * ∑ _l ∈ Finset.range (K - i + 1), 2 * (1 + M) * Q := by
          gcongr with l hl
          exact h1 l hl
      _ ≤ A i * ((K + 1 : ℕ) * (2 * (1 + M) * Q)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          omega
      _ = _ := by ring

variable [IsBoundedBelow h]

/-- `W(f)` maps `V` to `V`, if all powers of `h` are finite on `f`. -/
theorem exists_fock_weylIso [Countable ι] (f : OneParticle h) (ψ : FockSpace h) :
    ∃ φ : FockSpace h, incl h φ = weylIso (diagonalInclusion h f) (incl h ψ) := by
  have hh : ∀ j, 0 ≤ h j := fun j => (pos h j).le
  have hP : ∀ i, sumPow h i (coeff ψ) ≠ ⊤ := fun i => by
    refine ne_top_of_le_ne_top (powerSum_ne_top fockValue_nonneg ψ i) (tsum_le_tsum fun n => ?_)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 := fockValue_nonneg (h := h) n
    calc fockValue h n ^ i ≤ (1 + fockValue h n) ^ i := pow_le_pow_left₀ h1 (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hF : ∀ i, ∑' j, ENNReal.ofReal (h j ^ i) * ‖coeff f j‖ₑ ^ 2 ≠ ⊤ := fun i => by
    refine ne_top_of_le_ne_top (powerSum_ne_top hh f i) (tsum_le_tsum fun j => ?_)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc h j ^ i ≤ (1 + h j) ^ i := pow_le_pow_left₀ (hh j) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [hh j]) (by omega)
  obtain ⟨φ, hφ⟩ := (exists_fockSpace_iff (h := h)
      (weylIso (diagonalInclusion h f) (incl h ψ))).2 fun k => by
    obtain ⟨A, hA, h1⟩ := exists_sumPow_weylIso_le hh
      (M := ∑ i ∈ Finset.range (2 * k + 1), ∑' j, ENNReal.ofReal (h j ^ i) * ‖coeff f j‖ₑ ^ 2)
      (ENNReal.sum_ne_top.2 fun i _ => hF i) (2 * k)
    have h2 := h1 (diagonalInclusion h f) (fun i hi => Finset.single_le_sum
      (f := fun i => ∑' j, ENNReal.ofReal (h j ^ i) * ‖coeff f j‖ₑ ^ 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))) (toNumber h ψ)
    rw [show inclN ι (toNumber h ψ) = incl h ψ from diagonalInclusion_diagonalMap _ ψ,
      show coeff (toNumber h ψ) = coeff ψ from funext (coeff_diagonalMap _ ψ)] at h2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hA (ENNReal.sum_ne_top.2 fun i _ => hP i)) h2
  exact ⟨φ, lp.ext hφ⟩

end Bounds

lemma injective_diagonalInclusion {β : Type*} (a : β → ℝ) :
    Function.Injective (diagonalInclusion a) := fun x y hxy => by
  ext i
  exact congrArg (fun z : ℓ²(β, ℂ) => z i) hxy

/-- A bounded operator that maps one space of a diagonal observable to another, as a map of these
spaces. -/
def restrictMap {β : Type u} {γ : Type v} {a : β → ℝ} {b : γ → ℝ}
    (T : ℓ²(β, ℂ) →ₗᵢ[ℂ] ℓ²(γ, ℂ)) (hT : ∀ x : diagonalSpace a, ∃ y : diagonalSpace b,
      diagonalInclusion b y = T (diagonalInclusion a x)) :
    diagonalSpace a →ₗ[ℂ] diagonalSpace b where
  toFun x := (hT x).choose
  map_add' x y := injective_diagonalInclusion b ((hT _).choose_spec.trans (by
    rw [map_add, map_add, map_add, (hT x).choose_spec, (hT y).choose_spec]))
  map_smul' c x := injective_diagonalInclusion b ((hT _).choose_spec.trans (by
    rw [RingHom.id_apply, map_smul, map_smul, map_smul, (hT x).choose_spec]))

lemma diagonalInclusion_restrictMap {β : Type u} {γ : Type v} {a : β → ℝ} {b : γ → ℝ}
    (T : ℓ²(β, ℂ) →ₗᵢ[ℂ] ℓ²(γ, ℂ)) (hT : ∀ x : diagonalSpace a, ∃ y : diagonalSpace b,
      diagonalInclusion b y = T (diagonalInclusion a x)) (x : diagonalSpace a) :
    diagonalInclusion b (restrictMap T hT x) = T (diagonalInclusion a x) := (hT x).choose_spec

variable [Countable ι]

lemma exists_number_weylIso (f : ℓ²(ι, ℂ)) (ψ : NumberSpace ι) :
    ∃ φ : NumberSpace ι, inclN ι φ = weylIso f (inclN ι ψ) := by
  have h1 := exists_fock_weylIso (toOne f) ψ
  rwa [diagonalInclusion_toOne] at h1

/-- `W(f)` as a map of `NumberSpace ι` to itself. -/
def weylN (f : ℓ²(ι, ℂ)) : Module.End ℂ (NumberSpace ι) :=
  restrictMap (weylIso f) (exists_number_weylIso f)

lemma inclN_weylN (f : ℓ²(ι, ℂ)) (ψ : NumberSpace ι) :
    inclN ι (weylN f ψ) = weylIso f (inclN ι ψ) := diagonalInclusion_restrictMap _ _ ψ

lemma weylN_prodState (f : ℓ²(ι, ℂ)) (l : List (OneState ι)) :
    weylN f (prodState _ l) = shiftedState f l :=
  injective_diagonalInclusion _ ((inclN_weylN f _).trans (weylIso_prodState f l))

lemma continuous_coord_weylN (f : ℓ²(ι, ℂ)) (n : ι →₀ ℕ) :
    letI := fockTopology fun _ : ι => (1 : ℝ); Continuous fun ψ => coeff (weylN f ψ) n := by
  let := fockTopology fun _ : ι => (1 : ℝ)
  have h1 : (fun ψ => coeff (weylN f ψ) n) = fun ψ => weylIso f (inclN ι ψ) n :=
    funext fun ψ => congrArg (fun x : ℓ²(ι →₀ ℕ, ℂ) => x n) (inclN_weylN f ψ)
  rw [h1]
  exact (continuous_coord n).comp ((weylIso f).continuous.comp continuous_inclN)

/-- The amplitude at `n`, as a linear functional on `NumberSpace ι`. -/
def coordN (n : ι →₀ ℕ) : NumberSpace ι →ₗ[ℂ] ℂ := coordL n ∘ₗ inclN ι

omit [Countable ι] in
lemma coordN_apply (n : ι →₀ ℕ) (ψ : NumberSpace ι) : coordN n ψ = coeff ψ n := rfl

/-- **`W(f) a†(g) = (a†(g) - ⟨f, g⟩) W(f)`.** -/
theorem weylN_creation (f : ℓ²(ι, ℂ)) (g : OneState ι) (ψ : NumberSpace ι) :
    weylN f (creation g ψ) =
      creation g (weylN f ψ) - ⟪f, diagonalInclusion _ g⟫_ℂ • weylN f ψ := by
  classical
  ext n
  let := fockTopology fun _ : ι => (1 : ℝ)
  have h1 : coordN n ∘ₗ weylN f ∘ₗ creation g =
      coordN n ∘ₗ (creation g - ⟪f, diagonalInclusion _ g⟫_ℂ • 1) ∘ₗ weylN f := by
    refine fock_ext ((continuous_coord_weylN f n).comp (continuous_creation g)) ?_ fun l => ?_
    · have h2 : ⇑(coordN n ∘ₗ (creation g - ⟪f, diagonalInclusion _ g⟫_ℂ • 1) ∘ₗ weylN f) =
          fun ψ => ∑ j ∈ n.support, coeff g j * (√(n j : ℝ) * coeff (weylN f ψ) (n - single j 1)) -
            ⟪f, diagonalInclusion _ g⟫_ℂ * coeff (weylN f ψ) n := funext fun ψ => by
        change coeff (creation g (weylN f ψ) - ⟪f, diagonalInclusion _ g⟫_ℂ • weylN f ψ) n = _
        rw [coeff_sub, coeff_smul, coeff_creation_eq]
      rw [h2]
      exact (continuous_finsetSum _ fun j _ =>
        ((continuous_coord_weylN f _).const_mul _).const_mul _).sub
          ((continuous_coord_weylN f n).const_mul _)
    · change coordN n (weylN f (prodState _ (g :: l))) =
        coordN n (creation g (weylN f (prodState _ l)) -
          ⟪f, diagonalInclusion _ g⟫_ℂ • weylN f (prodState _ l))
      rw [weylN_prodState, weylN_prodState, shiftedState]
  exact LinearMap.congr_fun h1 ψ

/-- **`a(g) W(f) = W(f) (a(g) + ⟨g, f⟩)`.** -/
theorem weylN_annihilation (f : ℓ²(ι, ℂ)) (g : OneState ι) (ψ : NumberSpace ι) :
    annihilation g (weylN f ψ) =
      weylN f (annihilation g ψ) + ⟪diagonalInclusion _ g, f⟫_ℂ • weylN f ψ := by
  -- the inner products of both sides with `χ` are continuous, and agree on the product states
  let := fockTopology fun _ : ι => (1 : ℝ)
  have h0 : ∀ ψ χ : NumberSpace ι, ⟪inclN ι χ, inclN ι (annihilation g (weylN f ψ))⟫_ℂ =
      ⟪inclN ι (creation g χ), weylIso f (inclN ι ψ)⟫_ℂ := fun ψ χ => by
    rw [← inclN_weylN, inner_creation]
  have hW : Continuous fun ψ => weylIso f (inclN ι ψ) :=
    (weylIso f).continuous.comp continuous_inclN
  refine injective_diagonalInclusion _ ((denseRange_diagonalInclusion
    (a := fockValue fun _ : ι => (1 : ℝ))).eq_of_inner_right ℂ fun χ => ?_)
  let S : NumberSpace ι →ₗ[ℂ] ℂ := (innerSL ℂ (inclN ι χ)).toLinearMap ∘ₗ inclN ι ∘ₗ
    annihilation g ∘ₗ weylN f
  let T : NumberSpace ι →ₗ[ℂ] ℂ := (innerSL ℂ (inclN ι χ)).toLinearMap ∘ₗ inclN ι ∘ₗ
    (weylN f ∘ₗ annihilation g + ⟪diagonalInclusion _ g, f⟫_ℂ • weylN f)
  have hST : S = T := by
    refine fock_ext ?_ ?_ fun l => ?_
    · have h1 : ⇑S = fun ψ => ⟪inclN ι (creation g χ), weylIso f (inclN ι ψ)⟫_ℂ :=
        funext fun ψ => h0 ψ χ
      rw [h1]
      exact (innerSL ℂ _).continuous.comp hW
    · have h1 : ⇑T = fun ψ => ⟪inclN ι χ, weylIso f (inclN ι (annihilation g ψ)) +
          ⟪diagonalInclusion _ g, f⟫_ℂ • weylIso f (inclN ι ψ)⟫_ℂ := funext fun ψ => by
        change ⟪inclN ι χ, inclN ι (weylN f (annihilation g ψ) +
          ⟪diagonalInclusion _ g, f⟫_ℂ • weylN f ψ)⟫_ℂ = _
        rw [map_add, map_smul, inclN_weylN, inclN_weylN]
      rw [h1]
      exact (innerSL ℂ _).continuous.comp ((hW.comp (continuous_annihilation g)).add
        (hW.const_smul (⟪diagonalInclusion _ g, f⟫_ℂ)))
    · have h1 : annihilation g (weylN f (prodState _ l)) =
          weylN f (annihilation g (prodState _ l)) +
            ⟪diagonalInclusion _ g, f⟫_ℂ • weylN f (prodState _ l) := by
        rw [weylN_prodState, annihilation_shiftedState, annihilation_prodState, add_comm]
        congr 1
        generalize contract g l = c
        induction c with
        | nil => simp
        | cons p c ihc =>
          simp only [List.map_cons, List.sum_cons, map_add, map_smul, weylN_prodState, ihc]
      exact congrArg (fun x => ⟪inclN ι χ, inclN ι x⟫_ℂ) h1
  exact LinearMap.congr_fun hST ψ

/-! ### The Weyl relations -/

omit [Countable ι] in
/-- **The coherent state is determined by `aⱼ χ = fⱼ χ` up to a factor.** -/
lemma eq_smul_of_lower {f : ℓ²(ι, ℂ)} {χ : (ι →₀ ℕ) → ℂ} (hχ : ∀ j n, lower j χ n = f j * χ n)
    (n : ι →₀ ℕ) : χ n = χ 0 / coherentAmp f 0 * coherentAmp f n := by
  have h0 : coherentAmp f 0 ≠ 0 := by
    rw [coherentAmp_zero_right]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine induction_add_single_one
    (P := fun n => χ n = χ 0 / coherentAmp f 0 * coherentAmp f n) n ?_ fun n j ih => ?_
  · rw [div_mul_cancel₀ _ h0]
  · have h1 : ((√((n j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    refine mul_left_cancel₀ h1 ((hχ j n).trans ?_)
    rw [ih, mul_left_comm, ← mul_left_comm (χ 0 / coherentAmp f 0), sqrt_mul_coherentAmp]

lemma weylN_vacuum (f : ℓ²(ι, ℂ)) : weylN f (occ _ 0) = coherentN f := weylN_prodState f []

/-- `W(f) ψ_g` is a multiple of `ψ_{f+g}`. -/
lemma weylN_coherentN (f g : ℓ²(ι, ℂ)) : weylN f (coherentN g) =
    (coeff (weylN f (coherentN g)) 0 / coherentAmp (f + g) 0) • coherentN (f + g) := by
  ext n
  rw [coeff_smul, coeff_coherentN]
  refine eq_smul_of_lower (fun j n => ?_) n
  have h1 : ∀ e : ℓ²(ι, ℂ), ⟪diagonalInclusion _ (mode (fun _ : ι => (1 : ℝ)) j), e⟫_ℂ = e j :=
    fun e => by rw [diagonalInclusion_basisState, inner_diagonalBasis]
  have h2 := weylN_annihilation f (mode _ j) (coherentN g)
  rw [annihilation_coherentN, map_smul, ← add_smul, h1, h1] at h2
  have h3 := congrArg (fun ψ => coeff ψ n) h2
  simp only [coeff_annihilation_mode, coeff_smul] at h3
  refine h3.trans ?_
  rw [lp.coeFn_add, Pi.add_apply, add_comm]

/-- `W(f) W(g)` is a multiple of `W(f + g)`. -/
lemma weylIso_weylIso_aux (f g : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    weylIso f (weylIso g x) =
      (coeff (weylN f (coherentN g)) 0 / coherentAmp (f + g) 0) • weylIso (f + g) x := by
  set c := coeff (weylN f (coherentN g)) 0 / coherentAmp (f + g) 0
  have h1 : (weylIso f).toContinuousLinearMap ∘L (weylIso g).toContinuousLinearMap =
      c • (weylIso (f + g)).toContinuousLinearMap := by
    refine eq_of_prodState (fun _ => (1 : ℝ)) fun l => ?_
    have h2 : weylN f (weylN g (prodState _ l)) = c • weylN (f + g) (prodState _ l) := by
      induction l with
      | nil => rw [prodState, weylN_vacuum, weylN_vacuum, weylN_coherentN]
      | cons e l ih =>
        rw [prodState, weylN_creation, weylN_creation, map_sub, map_smul, weylN_creation, ih,
          map_smul, inner_add_left]
        module
    have h3 := congrArg (inclN ι) h2
    rwa [map_smul, inclN_weylN, inclN_weylN, inclN_weylN] at h3
  exact DFunLike.congr_fun h1 x

omit [Countable ι] in
@[simp] lemma weylIso_zero (x : ℓ²(ι →₀ ℕ, ℂ)) : weylIso 0 x = x := by
  classical
  have h1 : (weylIso (0 : ℓ²(ι, ℂ))).toContinuousLinearMap = .id ℂ _ := by
    refine eq_of_prodState (fun _ => (1 : ℝ)) fun l => (weylIso_prodState 0 l).trans ?_
    change _ = inclN ι (prodState _ l)
    congr 1
    induction l with
    | nil =>
      ext n
      rw [shiftedState, prodState, coeff_coherentN, coeff_basisState, coherentAmp_eq]
      split_ifs with hn
      · simp [hn]
      · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
        rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj), mul_zero]
        rw [lp.coeFn_zero, Pi.zero_apply, zero_pow hj, zero_div]
    | cons e l ih => rw [shiftedState, prodState, ih, inner_zero_left, zero_smul, sub_zero]
  exact DFunLike.congr_fun h1 x

omit [Countable ι] in
lemma coherentAmp_ne_zero (f : ℓ²(ι, ℂ)) : coherentAmp f 0 ≠ 0 := by
  rw [coherentAmp_zero_right]
  exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

omit [Countable ι] in
lemma coeff_zero_eq_inner (ψ : NumberSpace ι) : coeff ψ 0 = ⟪inclN ι (occ _ 0), inclN ι ψ⟫_ℂ := by
  rw [diagonalInclusion_basisState, inner_diagonalBasis]
  rfl

/-- `W(f) W(-f) = 1`. -/
theorem weylIso_weylIso_neg (f : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    weylIso f (weylIso (-f) x) = x := by
  have h1 := weylIso_weylIso_aux f (-f)
  set μ := coeff (weylN f (coherentN (-f))) 0 / coherentAmp (f + -f) 0
  simp only [add_neg_cancel, weylIso_zero] at h1
  -- the amplitude of the vacuum in `W(f) Ω`, computed in two ways
  have h2 : coeff (coherentN f) 0 = μ * coeff (coherentN f) 0 := by
    have h3 : ⟪weylIso f (weylIso (-f) (inclN ι (occ _ 0))), weylIso f (inclN ι (occ _ 0))⟫_ℂ =
        ⟪inclN ι (coherentN (-f)), inclN ι (occ _ 0)⟫_ℂ := by
      rw [(weylIso f).inner_map_map, weylIso_vacuum]
    rw [h1, inner_smul_left, weylIso_vacuum, ← coeff_zero_eq_inner, ← inner_conj_symm,
      ← coeff_zero_eq_inner, coeff_coherentN, coeff_coherentN, coherentAmp_zero_right,
      coherentAmp_zero_right, norm_neg, Complex.conj_ofReal] at h3
    have h4 := congrArg conj h3
    rw [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h4
    rw [coeff_coherentN, coherentAmp_zero_right, h4]
  have h3 : μ = 1 := by
    rw [coeff_coherentN] at h2
    have h4 := coherentAmp_ne_zero f
    exact (mul_right_cancel₀ h4 ((one_mul _).trans h2)).symm
  rw [h1, h3, one_smul]

omit [Countable ι] in
/-- **The inner product of two coherent states**: `⟨ψ_f, ψ_g⟩ = e^{-(‖f‖² + ‖g‖²)/2 + ⟨f, g⟩}`. -/
theorem inner_coherentN_coherentN (f g : ℓ²(ι, ℂ)) :
    ⟪inclN ι (coherentN f), inclN ι (coherentN g)⟫_ℂ =
      ((Real.exp (-(‖f‖ ^ 2 + ‖g‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp ⟪f, g⟫_ℂ := by
  have hs : Summable fun j => ‖conj (f j) * g j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_norm_sq f).add (summable_norm_sq g))
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖f j‖ - ‖g j‖), sq_nonneg (‖f j‖), sq_nonneg (‖g j‖)]
  have h1 := Complex.hasSum_finsupp_prod_pow_div_factorial hs
  have h2 : ∑' j, conj (f j) * g j = ⟪f, g⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact tsum_congr fun j => (RCLike.inner_apply' _ _).symm
  rw [h2] at h1
  rw [inner_eq_tsum, ← h1.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff_coherentN, coeff_coherentN, coherentAmp_eq, coherentAmp_eq, map_mul,
    Complex.conj_ofReal]
  have h3 : -(‖f‖ ^ 2 + ‖g‖ ^ 2) / 2 = -‖f‖ ^ 2 / 2 + -‖g‖ ^ 2 / 2 := by ring
  have h4 : conj (n.prod fun j k => f j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ)) *
      (n.prod fun j k => g j ^ k / ((√(k.factorial : ℝ) : ℝ) : ℂ)) =
        n.prod fun j k => (conj (f j) * g j) ^ k / (k.factorial : ℂ) := by
    rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h5 : ((√((n j).factorial : ℝ) : ℝ) : ℂ) * ((√((n j).factorial : ℝ) : ℝ) : ℂ) =
        ((n j).factorial : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm, h5, mul_pow]
  rw [h3, Real.exp_add, ← h4]
  push_cast
  ring

/-- **The Weyl relations**: `W(f) W(g) = e^{-i Im ⟨f, g⟩} W(f + g)`. -/
theorem weylIso_mul_weylIso (f g : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    weylIso f (weylIso g x) =
      Complex.exp (-((⟪f, g⟫_ℂ).im * Complex.I)) • weylIso (f + g) x := by
  rw [weylIso_weylIso_aux]
  congr 1
  have h1 : coeff (weylN f (coherentN g)) 0 =
      ⟪inclN ι (coherentN (-f)), inclN ι (coherentN g)⟫_ℂ := by
    rw [coeff_zero_eq_inner, inclN_weylN, ← (weylIso f).inner_map_map (inclN ι (coherentN (-f))),
      ← weylIso_vacuum (-f), weylIso_weylIso_neg]
  have h2 : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + 2 * (⟪f, g⟫_ℂ).re + ‖g‖ ^ 2 := by
    have h3 := norm_add_sq (𝕜 := ℂ) f g
    exact h3
  rw [h1, inner_coherentN_coherentN, coherentAmp_zero_right, h2, norm_neg, inner_neg_left,
    Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  push_cast
  nth_rewrite 1 [← Complex.re_add_im ⟪f, g⟫_ℂ]
  ring

/-- `W(-f) W(f) = 1`. -/
theorem weylIso_neg_weylIso (f : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    weylIso (-f) (weylIso f x) = x := by
  have h1 := weylIso_weylIso_neg (-f) x
  rwa [neg_neg] at h1

/-- **The unitary operator `W(f)`.** -/
def weyl (f : ℓ²(ι, ℂ)) : ℓ²(ι →₀ ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι →₀ ℕ, ℂ) where
  toLinearEquiv := LinearEquiv.ofLinearMap (weylIso f).toLinearMap (weylIso (-f)).toLinearMap
    (LinearMap.ext fun x => weylIso_weylIso_neg f x)
    (LinearMap.ext fun x => weylIso_neg_weylIso f x)
  norm_map' := (weylIso f).norm_map

lemma weyl_apply (f : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) : weyl f x = weylIso f x := rfl

/-- **`W(f)† = W(-f)`.** -/
theorem weyl_symm (f : ℓ²(ι, ℂ)) : (weyl f).symm = weyl (-f) := LinearIsometryEquiv.ext fun _ => rfl

/-! ### Continuity in `f` -/

omit [Countable ι] in
lemma continuous_coherentAmp (n : ι →₀ ℕ) :
    Continuous fun f : ℓ²(ι, ℂ) => coherentAmp f n := by
  simp only [coherentAmp_eq, Finsupp.prod]
  have h1 : ∀ j, Continuous fun f : ℓ²(ι, ℂ) => f j := fun j => by
    simp only [← inner_diagonalBasis]
    fun_prop
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun j _ => ?_)
  exact ((h1 j).pow _).div_const _

omit [Countable ι] in
lemma continuous_coeff_shiftedState (l : List (OneState ι)) (n : ι →₀ ℕ) :
    Continuous fun f : ℓ²(ι, ℂ) => coeff (shiftedState f l) n := by
  induction l generalizing n with
  | nil =>
    simp only [shiftedState, coeff_coherentN]
    exact continuous_coherentAmp n
  | cons g l ih =>
    simp only [shiftedState, coeff_sub, coeff_smul, coeff_creation_eq]
    refine (continuous_finsetSum _ fun j _ => ((ih _).const_mul _).const_mul _).sub
      (Continuous.mul ?_ (ih n))
    fun_prop

/-- A family of isometries that is continuous on the vectors of a Hilbert basis is continuous on
every vector. -/
lemma continuous_isometry_of_basis {β H H' G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [TopologicalSpace G] (b : HilbertBasis β ℂ H)
    {U : G → H →ₗᵢ[ℂ] H'} (hU : ∀ i, Continuous fun g => U g (b i)) (x : H) :
    Continuous fun g => U g x := by
  let S : Submodule ℂ H :=
    { carrier := {x | Continuous fun g => U g x}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact hx.add hy
      zero_mem' := by simpa using continuous_const
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
        exact hx.const_smul c }
  have hS : IsClosed (S : Set H) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine TendstoUniformly.continuous (F := fun n g => U g (y n)) (p := atTop) ?_
      (Frequently.of_forall hy)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn g
    rwa [(U g).dist_map, dist_comm]
  have h1 : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hU i))
      hS
  rw [b.dense_span] at h1
  exact h1 trivial

/-- **`f ↦ W(f) ψ` is continuous** for every state `ψ` of the field, in the norms. -/
theorem continuous_weylIso (x : ℓ²(ι →₀ ℕ, ℂ)) :
    Continuous fun f : ℓ²(ι, ℂ) => weylIso f x := by
  refine continuous_isometry_of_basis (diagonalBasis (ι →₀ ℕ)) (fun n => ?_) x
  set δ := diagonalBasis (ι →₀ ℕ) n
  have hδ : ‖δ‖ = 1 := (diagonalBasis (ι →₀ ℕ)).orthonormal.1 n
  -- the amplitude `(W(f) δₙ)(n)` is continuous
  have h1 : Continuous fun f : ℓ²(ι, ℂ) => ⟪δ, weylIso f δ⟫_ℂ := by
    obtain ⟨c, l, hc⟩ := exists_occ_eq_smul_prodState (fun _ : ι => (1 : ℝ)) n
    have h2 : ∀ f : ℓ²(ι, ℂ), ⟪δ, weylIso f δ⟫_ℂ = c * coeff (shiftedState f l) n := fun f => by
      have h3 : δ = c • inclN ι (prodState _ l) := by
        rw [← map_smul, ← hc, diagonalInclusion_basisState]
      rw [inner_diagonalBasis, h3, map_smul, weylIso_prodState]
      rfl
    simp only [h2]
    exact (continuous_coeff_shiftedState l n).const_mul c
  refine continuous_iff_continuousAt.2 fun f => ?_
  -- `‖W(g) δ - W(f) δ‖ ≤ ‖W(g - f) δ - δ‖ + |c - 1|`, where `c` is the phase in the Weyl relation
  let c : ℓ²(ι, ℂ) → ℂ := fun e => Complex.exp (-((⟪f, e⟫_ℂ).im * Complex.I))
  have hc : Continuous c := by
    have := Complex.continuous_im
    fun_prop
  have hc1 : ∀ e, ‖c e‖ = 1 := fun e => by
    change ‖Complex.exp (-(((⟪f, e⟫_ℂ).im : ℂ) * Complex.I))‖ = 1
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h2 : ∀ g, ‖weylIso g δ - weylIso f δ‖ ≤
      √(2 - 2 * (⟪δ, weylIso (g - f) δ⟫_ℂ).re) + ‖c (g - f) - 1‖ := fun g => by
    have h3 := weylIso_mul_weylIso f (g - f) δ
    rw [add_sub_cancel] at h3
    have h4 : ‖weylIso g δ - weylIso f δ‖ = ‖weylIso (g - f) δ - c (g - f) • δ‖ := by
      rw [← (weylIso f).norm_map (weylIso (g - f) δ - _), map_sub, map_smul, h3, ← smul_sub,
        norm_smul]
      change _ = ‖c (g - f)‖ * _
      rw [hc1, one_mul]
    have h5 : ‖weylIso (g - f) δ - δ‖ ≤ √(2 - 2 * (⟪δ, weylIso (g - f) δ⟫_ℂ).re) := by
      refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
      rw [@norm_sub_sq ℂ, (weylIso (g - f)).norm_map, hδ, ← inner_re_symm]
      change _ - 2 * (⟪δ, weylIso (g - f) δ⟫_ℂ).re + _ = _
      ring
    rw [h4]
    calc _ = ‖(weylIso (g - f) δ - δ) - (c (g - f) - 1) • δ‖ := by congr 1; module
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h5 (by rw [norm_smul, hδ, mul_one])
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h2 ?_)
  have h3 : Continuous fun g : ℓ²(ι, ℂ) =>
      √(2 - 2 * (⟪δ, weylIso (g - f) δ⟫_ℂ).re) + ‖c (g - f) - 1‖ := by
    have h4 : Continuous fun g : ℓ²(ι, ℂ) => g - f := by fun_prop
    have h5 := Complex.continuous_re.comp (h1.comp h4)
    exact (Real.continuous_sqrt.comp (continuous_const.sub (h5.const_mul 2))).add
      (((hc.comp h4).sub continuous_const).norm)
  have h4 := h3.tendsto f
  have h5 : √(2 - 2 * (⟪δ, weylIso (f - f) δ⟫_ℂ).re) + ‖c (f - f) - 1‖ = 0 := by
    have h6 : c 0 = 1 := by simp [c]
    rw [sub_self, weylIso_zero, h6, sub_self, norm_zero, inner_self_eq_norm_sq_to_K, hδ]
    simp
  rwa [h5] at h4

/-! ### Transformations of the one-particle states -/

section Gamma

variable [Countable κ]

lemma exists_number_gamma (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (ψ : NumberSpace ι) :
    ∃ φ : NumberSpace κ, inclN κ φ = gamma u (inclN ι ψ) :=
  MapsOneParticle.exists_fock (fun f => ⟨toOne (u (diagonalInclusion _ f)),
    diagonalInclusion_toOne _⟩) ψ

/-- `Γ(u)` as a map of the states on which the powers of the number of particles are finite. -/
def gammaN (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) : NumberSpace ι →ₗ[ℂ] NumberSpace κ :=
  restrictMap (gamma u) (exists_number_gamma u)

lemma inclN_gammaN (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (ψ : NumberSpace ι) :
    inclN κ (gammaN u ψ) = gamma u (inclN ι ψ) := diagonalInclusion_restrictMap _ _ ψ

/-- **`Γ(u) a†(g) = a†(u g) Γ(u)`.** -/
theorem gammaN_creation (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (g : OneState ι) (ψ : NumberSpace ι) :
    gammaN u (creation g ψ) = creation (liftOne u g) (gammaN u ψ) := by
  classical
  have h0 : ∀ l, gammaN u (prodState _ l) = prodState _ (l.map (liftOne u)) := fun l =>
    injective_diagonalInclusion _ ((inclN_gammaN u _).trans (gamma_prodState_one u l))
  let := fockTopology fun _ : ι => (1 : ℝ)
  have hW : ∀ n, Continuous fun ψ => coeff (gammaN u ψ) n := fun n => by
    have h1 : (fun ψ => coeff (gammaN u ψ) n) = fun ψ => gamma u (inclN ι ψ) n :=
      funext fun ψ => congrArg (fun x : ℓ²(κ →₀ ℕ, ℂ) => x n) (inclN_gammaN u ψ)
    rw [h1]
    exact (continuous_coord n).comp ((gamma u).continuous.comp continuous_inclN)
  ext n
  have h1 : coordN n ∘ₗ gammaN u ∘ₗ creation g =
      coordN n ∘ₗ creation (liftOne u g) ∘ₗ gammaN u := by
    refine fock_ext ((hW n).comp (continuous_creation g)) ?_ fun l => ?_
    · have h2 : ⇑(coordN n ∘ₗ creation (liftOne u g) ∘ₗ gammaN u) = fun ψ => ∑ j ∈ n.support,
          coeff (liftOne u g) j * (√(n j : ℝ) * coeff (gammaN u ψ) (n - single j 1)) :=
        funext fun ψ => coeff_creation_eq _ _ _
      rw [h2]
      exact continuous_finsetSum _ fun j _ => ((hW _).const_mul _).const_mul _
    · change coordN n (gammaN u (prodState _ (g :: l))) =
        coordN n (creation (liftOne u g) (gammaN u (prodState _ l)))
      rw [h0, h0, List.map_cons, prodState]
  exact LinearMap.congr_fun h1 ψ

/-- `Γ(u) ψ_f = ψ_{u f}`: a coherent state remains one. -/
theorem gammaN_coherentN (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ)) :
    gammaN u (coherentN f) = coherentN (u f) := by
  ext n
  have h1 : ∀ j n, lower j (coeff (gammaN u (coherentN f))) n =
      u f j * coeff (gammaN u (coherentN f)) n := fun j n => by
    have h2 := congrFun (lower_gamma u j (coherentN f)) n
    rw [annihilation_coherentN, diagonalInclusion_toOne, ContinuousLinearMap.adjoint_inner_left,
      map_smul, map_smul, ← inclN_gammaN] at h2
    refine h2.trans ?_
    change ⟪diagonalBasis κ j, u f⟫_ℂ * _ = _
    rw [inner_diagonalBasis]
    rfl
  have h2 : coeff (gammaN u (coherentN f)) 0 = coherentAmp (u f) 0 := by
    have h3 := gamma_vacuum u
    rw [← diagonalInclusion_basisState (a := fockValue fun _ : ι => (1 : ℝ)),
      ← diagonalInclusion_basisState (a := fockValue fun _ : κ => (1 : ℝ))] at h3
    rw [coeff_zero_eq_inner, inclN_gammaN, ← h3, (gamma u).inner_map_map, ← coeff_zero_eq_inner,
      coeff_coherentN, coherentAmp_zero_right, coherentAmp_zero_right, u.norm_map]
  rw [eq_smul_of_lower h1 n, h2, div_self (coherentAmp_ne_zero _), one_mul, coeff_coherentN]

/-- **`Γ(u) W(f) = W(u f) Γ(u)`.** So the evolution of a classical field on top of a state of the
quantum field is that of the classical field alone. -/
theorem gamma_weylIso (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (f : ℓ²(ι, ℂ)) (x : ℓ²(ι →₀ ℕ, ℂ)) :
    gamma u (weylIso f x) = weylIso (u f) (gamma u x) := by
  have h1 : (gamma u).toContinuousLinearMap ∘L (weylIso f).toContinuousLinearMap =
      (weylIso (u f)).toContinuousLinearMap ∘L (gamma u).toContinuousLinearMap := by
    refine eq_of_prodState (fun _ => (1 : ℝ)) fun l => ?_
    change gamma u (weylIso f (inclN ι _)) = weylIso (u f) (gamma u (inclN ι _))
    rw [weylIso_prodState, gamma_prodState_one, weylIso_prodState, ← inclN_gammaN]
    congr 1
    induction l with
    | nil => exact gammaN_coherentN u f
    | cons g l ih =>
      rw [shiftedState, List.map_cons, shiftedState, map_sub, map_smul, gammaN_creation, ih,
        liftOne, diagonalInclusion_toOne, u.inner_map_map]
  exact DFunLike.congr_fun h1 x

end Gamma

end QuantumEnsembles.FreeField
