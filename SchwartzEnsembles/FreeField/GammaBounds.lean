/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Analysis.InnerProductSpace.l2Interpolation
public import SchwartzEnsembles.FreeField.SecondQuantization
public import SchwartzEnsembles.FreeField.WhiteNoise
public import SchwartzEnsembles.QuantumVectorSpace.Transport

/-!
# The free scalar field: `Γ(u)` on `V` and on the white noise space

Lemma 1 and Theorem 2 of the note "The dynamics of the free massive scalar field"
(`book-problems/QF1/QF1-op1.tex`) in the mode model. Let `u` be an isometry of the one-particle
states with

`‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` for `f ∈ 𝒮`. (Eq. (1))

Then `‖D'ᵏ Γ(u) ψ‖ ≤ C ‖dΓ(h^{m/k})ᵏ ψ‖ ≤ C ‖Dᵐ ψ‖` for `ψ ∈ V` (Eq. (2)), and
`‖G'ᵏ Γ(u) ψ‖ ≤ ‖Gᵐ⁺ˢ ψ‖` for `ψ ∈ V_G`, if `cˢ ≥ C` and `h ≥ c`. Here `𝒮` is `OneParticle h`. The
number of particles is not limited, and the constant is that of one particle.

The one-particle observables before and after `Γ(u)` may be different, `h` and `h'`. For `u = 1`, in
the basis of the eigenstates of `h'`, this compares the spaces `V` that belong to `h` and to `h'`.

**The proof.** The note writes a state with `n` particles as a function of `n` momenta, and applies
`u` to one particle after the other. Here the bounds are proved by induction on the power of `D`, or
on the number of particles, with `aⱼ Γ(u) = Γ(u) a(u† eⱼ)`. For fixed `n` the numbers
`vⱼ = (aⱼ ψ)(n)` form a one-particle state, and `(a(u† eⱼ) ψ)(n) = (u v)ⱼ`. So the bound for one
particle can be used for `v`.

## Main definitions

* `MapsOneParticle h h' u`: `u` maps `𝒮` to `𝒮`;
* `OneParticleBound h h' u k m C`: the bound (1).

## Main results

* `tsum_rpow_oneParticle_le`: **Lemma 1**, the interpolation of the bound for one particle;
* `sumPow_gamma_le`, `norm_fockOp_pow_gamma_le`: **Theorem 2 (1)**, Eq. (2);
* `norm_prodOp_pow_gamma_le`: **Theorem 2 (2)**, the bound on `V_G`;
* `MapsOneParticle.exists_oneParticleBound`: Eq. (1) holds if `u` maps `𝒮` to `𝒮`;
* `gamma_mapsTo_fock_iff`, `gamma_mapsTo_whiteNoise_iff`: **Theorem 2**, `Γ(u)` maps `V` to `V`, and
  `V_G` to `V_G`, if and only if `u` maps `𝒮` to `𝒮`.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u v

variable {ι : Type u} {κ : Type v}

/-! ### Induction on the power of `D`, or on the number of particles -/

/-- The amplitudes of `a(f) ψ` in terms of the one-particle state `j ↦ (aⱼ ψ)(n)`. -/
lemma annihilation_adjoint_eq (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) (ψ : NumberSpace ι) (n : ι →₀ ℕ) :
    ∃ v : ℓ²(ι, ℂ), (∀ i, v i = lower i (coeff ψ) n) ∧ ∀ j, coeff (annihilation (toOne
      (ContinuousLinearMap.adjoint u.toContinuousLinearMap (diagonalBasis κ j))) ψ) n = u v j := by
  have h1 : Memℓp (fun i => lower i (coeff ψ) n) 2 := by
    refine memℓp_two_iff.2 ?_
    have h2 := tsum_degree_ne_top ψ
    rw [← tsum_sqrt_mul_add_single] at h2
    exact _root_.ne_top_of_tsum_ne_top h2 n
  refine ⟨⟨_, h1⟩, fun i => rfl, fun j => ?_⟩
  set v : ℓ²(ι, ℂ) := ⟨_, h1⟩
  have h2 : u v j = ⟪ContinuousLinearMap.adjoint u.toContinuousLinearMap (diagonalBasis κ j), v⟫_ℂ
      := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_diagonalBasis]
    rfl
  rw [h2, coeff_annihilation_eq, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [coeff_toOne, RCLike.inner_apply']
  rfl

/-- The step of the induction: a bound for one particle, used for the states `j ↦ (aⱼ ψ)(n)`. -/
lemma tsum_annihilation_adjoint_le (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) {b : κ → ℝ≥0∞} {a : ι → ℝ≥0∞}
    {C : ℝ≥0∞} (hu : ∀ f, ∑' j, b j * ‖u f j‖ₑ ^ 2 ≤ C * ∑' i, a i * ‖f i‖ₑ ^ 2)
    (F : (ι →₀ ℕ) → ℝ≥0∞) (ψ : NumberSpace ι) :
    ∑' j, b j * ∑' n, F n * ‖coeff (annihilation (toOne (ContinuousLinearMap.adjoint
      u.toContinuousLinearMap (diagonalBasis κ j))) ψ) n‖ₑ ^ 2 ≤
        C * ∑' i, a i * ∑' n, F n * ‖lower i (coeff ψ) n‖ₑ ^ 2 := by
  have key : ∀ {β : Type _} (w : β → ℝ≥0∞) (x : β → (ι →₀ ℕ) → ℂ),
      ∑' j, w j * ∑' n, F n * ‖x j n‖ₑ ^ 2 = ∑' n, F n * ∑' j, w j * ‖x j n‖ₑ ^ 2 := fun w x => by
    simp only [← ENNReal.tsum_mul_left]
    rw [_root_.tsum_comm]
    exact tsum_congr fun n => tsum_congr fun j => by ring
  have key' : ∑' i, a i * ∑' n, F n * ‖lower i (coeff ψ) n‖ₑ ^ 2 =
      ∑' n, F n * ∑' i, a i * ‖lower i (coeff ψ) n‖ₑ ^ 2 := by
    simp only [← ENNReal.tsum_mul_left]
    rw [_root_.tsum_comm]
    exact tsum_congr fun n => tsum_congr fun j => by ring
  rw [key, key', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  obtain ⟨v, hv, hv'⟩ := annihilation_adjoint_eq u ψ n
  simp only [hv', ← hv]
  exact (mul_le_mul_right (hu v) _).trans_eq (by ring)

variable [Countable ι] (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) {w : ι → ℝ} {w' : κ → ℝ}

/-- **The bound for the powers of `D`.** If `∑ⱼ w'ⱼˢ |(u f)ⱼ|² ≤ cˢ ∑ᵢ wᵢˢ |fᵢ|²` for `s = 1, …, K`,
then `⟨Γ(u) ψ, dΓ(w')ᴷ Γ(u) ψ⟩ ≤ cᴷ ⟨ψ, dΓ(w)ᴷ ψ⟩`. -/
theorem sumPow_gamma_le (hw : ∀ i, 0 ≤ w i) (hw' : ∀ j, 0 ≤ w' j) {c : ℝ≥0∞} {K : ℕ}
    (hu : ∀ s, 1 ≤ s → s ≤ K → ∀ f, ∑' j, ENNReal.ofReal (w' j ^ s) * ‖u f j‖ₑ ^ 2 ≤
      c ^ s * ∑' i, ENNReal.ofReal (w i ^ s) * ‖f i‖ₑ ^ 2) (ψ : NumberSpace ι) :
    sumPow w' K (gamma u (inclN ι ψ)) ≤ c ^ K * sumPow w K (coeff ψ) := by
  induction K using Nat.strong_induction_on generalizing ψ with
  | _ K ih =>
    rcases K with _ | K
    · rw [sumPow_zero, sumPow_zero, pow_zero, one_mul, ← enorm_sq_eq_tsum]
      refine le_of_eq ?_
      rw [enorm_sq_eq_ofReal, (gamma u).norm_map, ← enorm_sq_eq_ofReal, enorm_sq_eq_tsum]
      rfl
    · rw [sumPow_succ hw', sumPow_succ hw, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      set A : κ → NumberSpace ι := fun j => annihilation (toOne (ContinuousLinearMap.adjoint
        u.toContinuousLinearMap (diagonalBasis κ j))) ψ
      have h1 : ∀ j, sumPow w' (K - i) (lower j (gamma u (inclN ι ψ))) ≤
          c ^ (K - i) * sumPow w (K - i) (coeff (A j)) := fun j => by
        rw [lower_gamma]
        exact ih (K - i) (by omega) (fun s hs hs' => hu s hs (by omega)) (A j)
      have h2 := tsum_annihilation_adjoint_le u (hu (i + 1) (by omega) (by omega))
        (fun n => ENNReal.ofReal (weight w n ^ (K - i))) ψ
      calc (K.choose i : ℝ≥0∞) * ∑' j, ENNReal.ofReal (w' j ^ (i + 1)) *
            sumPow w' (K - i) (lower j (gamma u (inclN ι ψ)))
          ≤ (K.choose i : ℝ≥0∞) * ∑' j, ENNReal.ofReal (w' j ^ (i + 1)) *
              (c ^ (K - i) * sumPow w (K - i) (coeff (A j))) := by
            gcongr with j
            exact h1 j
        _ = c ^ (K - i) * ((K.choose i : ℝ≥0∞) * ∑' j, ENNReal.ofReal (w' j ^ (i + 1)) *
              sumPow w (K - i) (coeff (A j))) := by
            simp only [mul_left_comm _ (c ^ (K - i)) _, ENNReal.tsum_mul_left]
        _ ≤ c ^ (K - i) * ((K.choose i : ℝ≥0∞) * (c ^ (i + 1) *
              ∑' j, ENNReal.ofReal (w j ^ (i + 1)) * sumPow w (K - i) (lower j (coeff ψ)))) := by
            gcongr
            exact h2
        _ = _ := by
            have h3 : c ^ (K + 1) = c ^ (K - i) * c ^ (i + 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [h3]
            ring

/-- **The bound for `Γ(w)`**, for the part of `ψ` with `N` particles. If
`∑ⱼ w'ⱼ |(u f)ⱼ|² ≤ ∑ᵢ wᵢ |fᵢ|²`, then `⟨Γ(u) ψ, Γ(w') Γ(u) ψ⟩ ≤ ⟨ψ, Γ(w) ψ⟩`. -/
theorem sumProd_gamma_le (hw : ∀ i, 0 ≤ w i) (hw' : ∀ j, 0 ≤ w' j)
    (hu : ∀ f, ∑' j, ENNReal.ofReal (w' j) * ‖u f j‖ₑ ^ 2 ≤
      ∑' i, ENNReal.ofReal (w i) * ‖f i‖ₑ ^ 2) (N : ℕ) (ψ : NumberSpace ι) :
    sumProd w' N (gamma u (inclN ι ψ)) ≤ sumProd w N (coeff ψ) := by
  induction N generalizing ψ with
  | zero =>
    have h1 : gamma u (inclN ι ψ) 0 = coeff ψ 0 := by
      rw [← inner_diagonalBasis, ← gamma_vacuum u, (gamma u).inner_map_map, inner_diagonalBasis]
      rfl
    rw [sumProd_zero, sumProd_zero, h1]
  | succ N ih =>
    have h2 := tsum_annihilation_adjoint_le (C := 1) u (fun f => (hu f).trans_eq (one_mul _).symm)
      (fun n => if n.degree = N then ENNReal.ofReal (n.prod fun j k => w j ^ k) else 0) ψ
    rw [one_mul] at h2
    have h3 : ((N : ℝ≥0∞) + 1) * sumProd w' (N + 1) (gamma u (inclN ι ψ)) ≤
        ((N : ℝ≥0∞) + 1) * sumProd w (N + 1) (coeff ψ) := by
      rw [sumProd_succ hw', sumProd_succ hw]
      refine le_trans (tsum_le_tsum fun j => mul_le_mul_right ?_ _) h2
      rw [lower_gamma]
      exact ih _
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).1 h3

/-! ### Lemma 1: interpolation of the bound for one particle -/

section Bounds

variable {h : ι → ℝ} [IsBoundedBelow h] {h' : κ → ℝ} [IsBoundedBelow h']

omit [Countable ι] in
/-- **Lemma 1 of the note.** If `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` for the one-particle states `f` on which all
powers of `h` are finite, then `‖h'^{θk} u f‖ ≤ C^θ ‖h^{θm} f‖` for `0 ≤ θ ≤ 1`, and for all
one-particle states `f`. -/
theorem tsum_rpow_oneParticle_le {C : ℝ} (hC : 0 ≤ C) {k m : ℝ}
    (hu : ∀ f : OneParticle h, ∑' j, ENNReal.ofReal (h' j ^ (2 * k)) *
      ‖u (diagonalInclusion h f) j‖ₑ ^ 2 ≤
        ENNReal.ofReal (C ^ 2) * ∑' i, ENNReal.ofReal (h i ^ (2 * m)) * ‖coeff f i‖ₑ ^ 2)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ℓ²(ι, ℂ)) :
    ∑' j, ENNReal.ofReal (h' j ^ (2 * k * θ)) * ‖u f j‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ (2 * θ)) * ∑' i, ENNReal.ofReal (h i ^ (2 * m * θ)) * ‖f i‖ₑ ^ 2 := by
  classical
  have h2 : ‖u.toContinuousLinearMap‖ ≤ 1 := u.norm_toContinuousLinearMap_le
  have hsq : ∀ (x r : ℝ), 0 < x → (x ^ r) ^ 2 = x ^ (2 * r) := fun x r hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm]
    norm_num
  have hrw : ∀ (x r : ℝ), 0 < x → (x ^ r) ^ (2 * θ) = x ^ (2 * r * θ) := fun x r hx => by
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
  have h3 := lp.tsum_rpow_mul_le_of_tsum_sq_mul_le (T := u.toContinuousLinearMap) h2
    (a := fun i => h i ^ m) (b := fun j => h' j ^ k) (fun i => Real.rpow_pos_of_pos (pos h i) _)
    (fun j => Real.rpow_pos_of_pos (pos h' j) _) hC (fun s g => ?_) h0 h1 f
  · simp only [hrw _ _ (pos h _), hrw _ _ (pos h' _)] at h3
    exact h3
  · let g' : OneParticle h := ∑ i ∈ s, g i • mode h i
    have h4 : diagonalInclusion h g' = lp.ofFinset s g := by
      rw [map_sum, lp.ofFinset]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, diagonalInclusion_basisState, diagonalBasis_apply, ← lp.single_smul,
        smul_eq_mul, mul_one]
    have h5 := hu g'
    rw [h4] at h5
    simp only [hsq _ _ (pos h _), hsq _ _ (pos h' _)]
    refine h5.trans (le_of_eq ?_)
    congr 1
    have h6 : ∀ i, coeff g' i = if i ∈ s then g i else 0 := fun i => by
      rw [← lp.ofFinset_apply, ← h4]
      rfl
    rw [tsum_eq_sum (s := s) fun i hi => by rw [h6, ite_eq_right hi]; simp]
    exact Finset.sum_congr rfl fun i hi => by rw [h6, ite_eq_left hi]

/-! ### Theorem 2 (1): the bound on `V` -/

omit [Countable ι] in
/-- `V` is contained in the space of the states on which all powers of the number of particles are
finite. -/
lemma isPowerBounded_one (h : ι → ℝ) [IsBoundedBelow h] :
    IsPowerBounded (fockValue fun _ : ι => (1 : ℝ)) (fockValue h) where
  nonneg_left := fockValue_nonneg
  nonneg_right := fockValue_nonneg
  exists_le := by
    obtain ⟨C, hC, hn⟩ := (isFieldBound_fockValue (h := h)).exists_degree_le
    refine ⟨C, 1, hC, fun n => ?_⟩
    have h1 : fockValue (fun _ : ι => (1 : ℝ)) n = n.degree := by
      rw [fockValue, weight_eq_sum_support, degree_apply, Nat.cast_sum]
      simp
    rw [h1, pow_one, add_comm]
    exact hn n

/-- The inclusion of `V` in the space of the states on which all powers of the number of particles
are finite. -/
abbrev toNumber (h : ι → ℝ) [IsBoundedBelow h] : FockSpace h →ₗ[ℂ] NumberSpace ι :=
  diagonalMap (isPowerBounded_one h)

/-- **Theorem 2 (1) of the note**, the first inequality of Eq. (2), in terms of the squares: if
`‖h'^{K/2} u f‖ ≤ C ‖hᵐ f‖` for `f ∈ 𝒮`, then
`⟨Γ(u) ψ, D'ᴷ Γ(u) ψ⟩ ≤ C² ⟨ψ, dΓ(h^{2m/K})ᴷ ψ⟩` for `ψ ∈ V`. -/
theorem sumPow_gamma_le_rpow {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 0 < K) {m : ℝ}
    (hu : ∀ f : OneParticle h, ∑' j, ENNReal.ofReal (h' j ^ (2 * (K / 2 : ℝ))) *
      ‖u (diagonalInclusion h f) j‖ₑ ^ 2 ≤
        ENNReal.ofReal (C ^ 2) * ∑' i, ENNReal.ofReal (h i ^ (2 * m)) * ‖coeff f i‖ₑ ^ 2)
    (ψ : FockSpace h) :
    sumPow h' K (gamma u (incl h ψ)) ≤
      ENNReal.ofReal (C ^ 2) * sumPow (fun i => h i ^ (2 * m / K)) K (coeff ψ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := sumPow_gamma_le (w' := h') (w := fun i => h i ^ (2 * m / K)) u
    (fun i => Real.rpow_nonneg (pos h i).le _) (fun j => (pos h' j).le)
    (c := ENNReal.ofReal (C ^ (2 / K : ℝ))) (K := K) (fun s hs hs' f => ?_) (toNumber h ψ)
  · have h2 : ENNReal.ofReal (C ^ (2 / K : ℝ)) ^ K = ENNReal.ofReal (C ^ 2) := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hC _), ← Real.rpow_natCast, ← Real.rpow_mul hC,
        div_mul_cancel₀ _ hK'.ne']
      norm_num
    rw [h2] at h1
    have h3 : coeff (toNumber h ψ) = coeff ψ := funext (coeff_diagonalMap _ ψ)
    rwa [h3, show inclN ι (toNumber h ψ) = incl h ψ from diagonalInclusion_diagonalMap _ ψ] at h1
  · have hs0 : (s : ℝ) / K ≤ 1 := (div_le_one hK').2 (by exact_mod_cast hs')
    have h4 := tsum_rpow_oneParticle_le u hC hu (θ := s / K) (by positivity) hs0 f
    refine le_of_eq_of_le ?_ (h4.trans (le_of_eq ?_))
    · refine tsum_congr fun j => ?_
      rw [← Real.rpow_natCast]
      congr 3
      field_simp
    · congr 1
      · rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hC _), ← Real.rpow_natCast, ← Real.rpow_mul hC]
        congr 2
        ring
      · refine tsum_congr fun i => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (pos h i).le]
        congr 3
        ring

omit [Countable ι] in
/-- `∑ᵢ hᵢʳ nᵢ ≤ (∑ᵢ hᵢ nᵢ)ʳ` for `r ≥ 1`. -/
lemma weight_rpow_le {r : ℝ} (hr : 1 ≤ r) (n : ι →₀ ℕ) :
    weight (fun i => h i ^ r) n ≤ fockValue h n ^ r := by
  refine induction_add_single_one (P := fun n => weight (fun i => h i ^ r) n ≤ fockValue h n ^ r) n
    ?_ fun n j ih => ?_
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [map_add, weight_single_one, fockValue, map_add, weight_single_one]
    exact (add_le_add_left ih _).trans
      (Real.add_rpow_le_rpow_add (fockValue_nonneg n) (pos h j).le hr)

omit [Countable ι] [IsBoundedBelow h] in
/-- `‖Dᵏ ψ‖² = ∑ₙ D(n)²ᵏ |ψ(n)|²`, for a diagonal observable with values `a n ≥ 0`. -/
lemma enorm_sq_diagonalOp_pow {β : Type*} {a : β → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ)
    (x : diagonalSpace a) : ‖diagonalInclusion a ((diagonalOp a ^ k) x)‖ₑ ^ 2 =
      ∑' i, ENNReal.ofReal (a i ^ (2 * k)) * ‖coeff x i‖ₑ ^ 2 := by
  have h1 : ∀ i, coeff ((diagonalOp a ^ k) x) i = (a i : ℂ) ^ k * coeff x i := fun i => by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, coeff_diagonalOp, pow_succ, mul_assoc]
  rw [enorm_sq_eq_tsum]
  refine tsum_congr fun i => ?_
  change ‖coeff _ i‖ₑ ^ 2 = _
  rw [h1, eNorm_mul, eNorm_pow, mul_pow, ← pow_mul, mul_comm k 2, ENNReal.ofReal_pow (ha i),
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (ha i)]

/-- `u` maps `𝒮` to `𝒮`: the one-particle states on which all powers of `h` are finite to those on
which all powers of `h'` are finite. -/
def MapsOneParticle (h : ι → ℝ) (h' : κ → ℝ) (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)) : Prop :=
  ∀ f : OneParticle h, ∃ f' : OneParticle h', diagonalInclusion h' f' = u (diagonalInclusion h f)

/-- **Eq. (1) of the note**: `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` for `f ∈ 𝒮`. -/
def OneParticleBound (h : ι → ℝ) (h' : κ → ℝ) (u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ))
    (k m : ℕ) (C : ℝ) : Prop :=
  ∀ (f : OneParticle h) (f' : OneParticle h'), diagonalInclusion h' f' = u (diagonalInclusion h f) →
    ‖diagonalInclusion h' ((diagonalOp h' ^ k) f')‖ ≤
      C * ‖diagonalInclusion h ((diagonalOp h ^ m) f)‖

variable {u}

omit [Countable ι] in
lemma OneParticleBound.tsum_le {k m : ℕ} {C : ℝ} (hu : MapsOneParticle h h' u)
    (hb : OneParticleBound h h' u k m C) (f : OneParticle h) :
    ∑' j, ENNReal.ofReal (h' j ^ (2 * k)) * ‖u (diagonalInclusion h f) j‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ 2) * ∑' i, ENNReal.ofReal (h i ^ (2 * m)) * ‖coeff f i‖ₑ ^ 2 := by
  obtain ⟨f', hf'⟩ := hu f
  rw [← hf', ← enorm_sq_diagonalOp_pow fun i => (pos h i).le]
  refine (enorm_sq_diagonalOp_pow (fun j => (pos h' j).le) k f').symm.trans_le ?_
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb f f' hf') 2)

/-- Eq. (2), for the sums over the occupation numbers. -/
lemma OneParticleBound.tsum_gamma_le {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (hu : MapsOneParticle h h' u) (hb : OneParticleBound h h' u k m C) (ψ : FockSpace h) :
    ∑' n, ENNReal.ofReal (fockValue h' n ^ (2 * k)) * ‖gamma u (incl h ψ) n‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ 2) *
        ∑' n, ENNReal.ofReal (fockValue h n ^ (2 * m)) * ‖coeff ψ n‖ₑ ^ 2 := by
  have h1 := sumPow_gamma_le_rpow u hC (K := 2 * k) (by omega) (m := m) (h := h) (h' := h')
    (fun f => ?_) ψ
  · refine h1.trans (mul_le_mul_right (tsum_le_tsum fun n => ?_) _)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ 2 * m / (2 * k : ℕ) := by
      push_cast
      rw [le_div_iff₀ (by positivity)]
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm
      linarith
    refine (pow_le_pow_left₀ (weight_nonneg (fun i => Real.rpow_nonneg (pos h i).le _) n)
      (weight_rpow_le h2 n) _).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (fockValue_nonneg n), ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  · have h3 := hb.tsum_le hu f
    have h4 : (2 : ℝ) * (((2 * k : ℕ) : ℝ) / 2) = ((2 * k : ℕ) : ℝ) := by ring
    have h5 : (2 : ℝ) * m = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    simp only [h4, h5, Real.rpow_natCast]
    exact h3

/-- **Theorem 2 (1) of the note**, Eq. (2): if `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` for `f ∈ 𝒮` and
`1 ≤ k ≤ m`, then `‖D'ᵏ Γ(u) ψ‖ ≤ C ‖Dᵐ ψ‖` for `ψ ∈ V`, with the same `C`. -/
theorem norm_fockOp_pow_gamma_le {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (hu : MapsOneParticle h h' u) (hb : OneParticleBound h h' u k m C) {ψ : FockSpace h}
    {φ : FockSpace h'} (hφ : incl h' φ = gamma u (incl h ψ)) :
    ‖incl h' ((fockOp h' ^ k) φ)‖ ≤ C * ‖incl h ((fockOp h ^ m) ψ)‖ := by
  have h1 := hb.tsum_gamma_le hk hkm hC hu ψ
  rw [← hφ, ← enorm_sq_diagonalOp_pow fockValue_nonneg] at h1
  have h2 := (enorm_sq_diagonalOp_pow (a := fockValue h') fockValue_nonneg k φ).trans_le h1
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at h2
  exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h2) (by positivity)

/-! ### Eq. (1) holds if `u` maps `𝒮` to `𝒮` -/

omit [Countable ι] in
/-- `(1 + h)ᵏ` is bounded by a multiple of `hᵐ`, for `m ≥ k`. -/
lemma exists_norm_one_add_pow_le (h : ι → ℝ) [IsBoundedBelow h] {k m : ℕ} (hkm : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OneParticle h, ‖diagonalInclusion h (((1 + diagonalOp h) ^ k) f)‖ ≤
      C * ‖diagonalInclusion h ((diagonalOp h ^ m) f)‖ := by
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelow h).out
  refine ⟨(1 + c⁻¹) ^ m, by positivity, fun f => ?_⟩
  refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_) (by positivity)
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← enorm_sq_eq_ofReal, ← enorm_sq_eq_ofReal,
    enorm_sq_one_add_pow fun i => (pos h i).le, enorm_sq_diagonalOp_pow fun i => (pos h i).le,
    powerSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h0 := pos h i
  have h1 : 1 + h i ≤ (1 + c⁻¹) * h i := by
    have h2 : 1 ≤ c⁻¹ * h i := by rw [le_inv_mul_iff₀ hc, mul_one]; exact hj i
    linarith
  calc (1 + h i) ^ (2 * k) ≤ (1 + h i) ^ (2 * m) :=
        pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ ((1 + c⁻¹) * h i) ^ (2 * m) := pow_le_pow_left₀ (by linarith) h1 _
    _ = _ := by rw [mul_pow]; ring

omit [IsBoundedBelow h'] in
/-- **Eq. (1) of the note holds if `u` maps `𝒮` to `𝒮`**: for every `k` there are `m ≥ k` and `C`
with `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖`. The note uses the closed graph theorem. Here it follows from
`IsStateSpace.exists_norm_le_of_intertwine`. -/
theorem MapsOneParticle.exists_oneParticleBound [Countable κ]
    (hu : MapsOneParticle h h' u) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), k ≤ m ∧ 0 ≤ C ∧ OneParticleBound h h' u k m C := by
  choose T hT using hu
  have hinj : Function.Injective (diagonalInclusion h') := fun x y hxy => by
    ext i
    exact congrArg (fun z : ℓ²(κ, ℂ) => z i) hxy
  let T' : OneParticle h →ₗ[ℂ] OneParticle h' :=
    { toFun := T
      map_add' := fun f g => hinj (by simp only [hT, map_add])
      map_smul' := fun c f => hinj (by simp only [hT, map_smul, RingHom.id_apply]) }
  have hS := isStateSpace_diagonal (a := h)
  have hA : diagonalOp h' ∈ algebra fun _ : Unit => diagonalOp h' :=
    Algebra.subset_adjoin ⟨(), rfl⟩
  obtain ⟨B, hB, hB'⟩ := isStateSpace_diagonal.exists_norm_le_of_intertwine hS
    u.toContinuousLinearMap (S := T') hT (pow_mem hA k)
  obtain ⟨m, D, hD, hm⟩ := (isFullGenerator_diagonal fun i => (pos h i).le).exists_norm_le_pow hS hB
  obtain ⟨C, hC, hC'⟩ := exists_norm_one_add_pow_le h (le_max_left m k)
  refine ⟨max m k, D * C, le_max_right _ _, by positivity, fun f f' hf' => ?_⟩
  have h1 : f' = T f := hinj (hf'.trans (hT f).symm)
  rw [h1, mul_assoc]
  exact (hB' f).trans ((hm f).trans (mul_le_mul_of_nonneg_left (hC' f) hD.le))

/-! ### Theorem 2 (1) and (2): the spaces -/

omit [Countable ι] in
/-- The amplitude of one particle in the mode `j`. -/
lemma prodState_singleton_apply (f : OneParticle h) (j : ι) :
    coeff (prodState h [f]) (single j 1) = coeff f j := by
  classical
  rw [prodState, prodState, coeff_creation_eq, support_single _ one_ne_zero, Finset.sum_singleton,
    coeff_basisState]
  simp

omit [Countable ι] in
/-- If `Γ(u)` maps the states of one particle in `V` to `V`, then `u` maps `𝒮` to `𝒮`. -/
lemma mapsOneParticle_of_gamma
    (hu : ∀ f : OneParticle h, ∃ φ : FockSpace h', incl h' φ = gamma u (incl h (prodState h [f]))) :
    MapsOneParticle h h' u := fun f => by
  classical
  obtain ⟨φ, hφ⟩ := hu f
  have h1 : ∀ j, coeff φ (single j 1) = u (diagonalInclusion h f) j := fun j => by
    have h2 := gamma_prodState_one u [toOne (diagonalInclusion h f)]
    have h3 := inclN_prodState [f]
    simp only [List.map_cons, List.map_nil] at h2 h3
    rw [← h3, h2] at hφ
    refine (congrArg (fun x : ℓ²(κ →₀ ℕ, ℂ) => x (single j 1)) hφ).trans ?_
    refine (prodState_singleton_apply _ j).trans ?_
    rw [liftOne, coeff_toOne, diagonalInclusion_toOne]
  refine ⟨mk (fun j => (pos h' j).le) (u (diagonalInclusion h f)) fun k => ?_,
    lp.ext (funext fun j => coeff_mk _ _ _ j)⟩
  have hinj : Function.Injective fun j : κ => single j (1 : ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  have h4 := tsum_comp_le_tsum_of_injective hinj fun n =>
    ENNReal.ofReal ((1 + fockValue h' n) ^ (2 * k)) * ‖coeff φ n‖ₑ ^ 2
  refine ne_top_of_le_ne_top (powerSum_ne_top fockValue_nonneg φ k) (le_of_eq_of_le ?_ h4)
  refine tsum_congr fun j => ?_
  rw [h1, fockValue, weight_single_one]

/-- `Γ(u)` maps `V` to `V`, if `u` maps `𝒮` to `𝒮`. -/
theorem MapsOneParticle.exists_fock [Countable κ] (hu : MapsOneParticle h h' u) (ψ : FockSpace h) :
    ∃ φ : FockSpace h', incl h' φ = gamma u (incl h ψ) := by
  obtain ⟨φ, hφ⟩ := (exists_fockSpace_iff (h := h') (gamma u (incl h ψ))).2 fun k => by
    obtain ⟨m, C, hkm, hC, hb⟩ := hu.exists_oneParticleBound (k + 1)
    have h0 : ∑' n, ‖gamma u (incl h ψ) n‖ₑ ^ 2 ≠ ⊤ := memℓp_two_iff.1 (lp.memℓp _)
    have h1 := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((exists_fockSpace_iff _).1 ⟨ψ, rfl⟩ m)) (hb.tsum_gamma_le k.succ_pos hkm hC hu ψ)
    have h2 := ENNReal.add_ne_top.2 ⟨h0, h1⟩
    rw [← _root_.tsum_add] at h2
    refine ne_top_of_le_ne_top h2 (tsum_le_tsum fun n => ?_)
    -- `xᵏ ≤ 1 + xᵏ⁺¹`
    rw [← one_add_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (pow_nonneg (fockValue_nonneg n) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (fockValue h' n) 1 with h3 | h3
    · exact (pow_le_one₀ (fockValue_nonneg n) h3).trans
        (le_add_of_nonneg_right (pow_nonneg (fockValue_nonneg n) _))
    · exact (pow_le_pow_right₀ h3 (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨φ, lp.ext hφ⟩

/-- **Theorem 2 (1) of the note: `Γ(u)` maps `V` to `V` if and only if `u` maps `𝒮` to `𝒮`.** -/
theorem gamma_mapsTo_fock_iff [Countable κ] :
    (∀ ψ : FockSpace h, ∃ φ : FockSpace h', incl h' φ = gamma u (incl h ψ)) ↔
      MapsOneParticle h h' u :=
  ⟨fun hu => mapsOneParticle_of_gamma fun _ => hu _, fun hu => hu.exists_fock⟩

end Bounds

/-! ### The white noise space -/

section WhiteNoise

variable {h : ι → ℝ} [IsBoundedBelowOne h] {h' : κ → ℝ} [IsBoundedBelowOne h']
  {u : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)}

omit [Countable ι] [IsBoundedBelowOne h'] in
/-- For `h ≥ c` and `cˢ ≥ C`, the bound `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` gives `‖h'ᵏ u f‖ ≤ ‖hᵐ⁺ˢ f‖`. -/
lemma OneParticleBound.of_le_pow {k m s : ℕ} {C c : ℝ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j)
    (hs : C ≤ c ^ s) (hb : OneParticleBound h h' u k m C) :
    OneParticleBound h h' u k (m + s) 1 := fun f f' hf' => by
  refine (hb f f' hf').trans ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_)
  rw [one_mul]
  refine le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_) (norm_nonneg _)
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← enorm_sq_eq_ofReal, ← enorm_sq_eq_ofReal,
    enorm_sq_diagonalOp_pow fun i => (pos h i).le, enorm_sq_diagonalOp_pow fun i => (pos h i).le,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : (c ^ s) ^ 2 ≤ (h i ^ s) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hc _) (pow_le_pow_left₀ hc (hj i) _) 2
  calc (c ^ s) ^ 2 * h i ^ (2 * m) ≤ (h i ^ s) ^ 2 * h i ^ (2 * m) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (pos h i).le _)
    _ = _ := by ring

omit [Countable ι] [IsBoundedBelowOne h] in
/-- `⟨φ, G^r φ⟩` as a sum over the numbers of particles. -/
lemma tsum_prodValue_pow (r : ℕ) (φ : (ι →₀ ℕ) → ℂ) :
    ∑' n, ENNReal.ofReal (prodValue h n ^ r) * ‖φ n‖ₑ ^ 2 =
      ∑' N, sumProd (fun j => h j ^ r) N φ := by
  rw [tsum_sumProd]
  refine tsum_congr fun n => ?_
  congr 2
  rw [prodValue, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => pow_right_comm _ _ _

/-- The bound on `V_G`, for the sums over the occupation numbers. -/
lemma OneParticleBound.tsum_gamma_prod_le {k m : ℕ} (hu : MapsOneParticle h h' u)
    (hb : OneParticleBound h h' u k m 1) (ψ : WhiteNoiseSpace h) :
    ∑' n, ENNReal.ofReal (prodValue h' n ^ (2 * k)) * ‖gamma u (inclG h ψ) n‖ₑ ^ 2 ≤
      ∑' n, ENNReal.ofReal (prodValue h n ^ (2 * m)) * ‖coeff ψ n‖ₑ ^ 2 := by
  have h1 : ∀ f : ℓ²(ι, ℂ), ∑' j, ENNReal.ofReal (h' j ^ (2 * k)) * ‖u f j‖ₑ ^ 2 ≤
      ∑' i, ENNReal.ofReal (h i ^ (2 * m)) * ‖f i‖ₑ ^ 2 := fun f => by
    have h2 := tsum_rpow_oneParticle_le (h := h) (h' := h') u zero_le_one (k := k) (m := m)
      (fun f => ?_) zero_le_one le_rfl f
    · simpa only [one_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_one,
        ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, Real.rpow_natCast] using h2
    · have h3 := hb.tsum_le hu f
      simpa only [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, Real.rpow_natCast] using h3
  have h4 : inclG h ψ = inclN ι (toNumber h (toFock h ψ)) := by
    rw [diagonalInclusion_diagonalMap, diagonalInclusion_diagonalMap]
  have h5 : coeff ψ = coeff (toNumber h (toFock h ψ)) := funext fun n => by
    rw [coeff_diagonalMap, coeff_diagonalMap]
  rw [tsum_prodValue_pow, tsum_prodValue_pow, h4, h5]
  exact tsum_le_tsum fun N => sumProd_gamma_le u (fun i => pow_nonneg (pos h i).le _)
    (fun j => pow_nonneg (pos h' j).le _) h1 N _

/-- **Theorem 2 (2) of the note**: if `‖h'ᵏ u f‖ ≤ C ‖hᵐ f‖` for `f ∈ 𝒮`, and `h ≥ c` and `cˢ ≥ C`,
then `‖G'ᵏ Γ(u) ψ‖ ≤ ‖Gᵐ⁺ˢ ψ‖` for `ψ ∈ V_G`. In the note `c = 3`. -/
theorem norm_prodOp_pow_gamma_le {k m s : ℕ} {C c : ℝ} (hc : 0 ≤ c) (hj : ∀ j, c ≤ h j)
    (hs : C ≤ c ^ s) (hu : MapsOneParticle h h' u) (hb : OneParticleBound h h' u k m C)
    {ψ : WhiteNoiseSpace h} {φ : WhiteNoiseSpace h'} (hφ : inclG h' φ = gamma u (inclG h ψ)) :
    ‖inclG h' ((prodOp h' ^ k) φ)‖ ≤ ‖inclG h ((prodOp h ^ (m + s)) ψ)‖ := by
  have h1 := (hb.of_le_pow hc hj hs).tsum_gamma_prod_le hu ψ
  rw [← hφ, ← enorm_sq_diagonalOp_pow prodValue_nonneg] at h1
  have h2 := (enorm_sq_diagonalOp_pow (a := prodValue h') prodValue_nonneg k φ).trans_le h1
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal] at h2
  exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h2) (norm_nonneg _)

omit [Countable ι] in
lemma exists_le_pow (h : ι → ℝ) [IsBoundedBelowOne h] (C : ℝ) :
    ∃ (c : ℝ) (s : ℕ), 0 ≤ c ∧ (∀ j, c ≤ h j) ∧ C ≤ c ^ s := by
  obtain ⟨c, hc, hj⟩ := (inferInstance : IsBoundedBelowOne h).out
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C hc
  exact ⟨c, s, by linarith, hj, hs.le⟩

/-- `Γ(u)` maps `V_G` to `V_G`, if `u` maps `𝒮` to `𝒮`. -/
theorem MapsOneParticle.exists_whiteNoise [Countable κ] (hu : MapsOneParticle h h' u)
    (ψ : WhiteNoiseSpace h) :
    ∃ φ : WhiteNoiseSpace h', inclG h' φ = gamma u (inclG h ψ) := by
  obtain ⟨φ, hφ⟩ := (exists_whiteNoise_iff (h := h') (gamma u (inclG h ψ))).2 fun k => by
    obtain ⟨m, C, -, -, hb⟩ := hu.exists_oneParticleBound k
    obtain ⟨c, s, hc, hj, hs⟩ := exists_le_pow h C
    exact ne_top_of_le_ne_top ((exists_whiteNoise_iff _).1 ⟨ψ, rfl⟩ (m + s))
      ((hb.of_le_pow hc hj hs).tsum_gamma_prod_le hu ψ)
  exact ⟨φ, lp.ext hφ⟩

/-- **Theorem 2 (2) of the note: `Γ(u)` maps `V_G` to `V_G` if and only if `u` maps `𝒮` to `𝒮`.** -/
theorem gamma_mapsTo_whiteNoise_iff [Countable κ] :
    (∀ ψ : WhiteNoiseSpace h, ∃ φ : WhiteNoiseSpace h', inclG h' φ = gamma u (inclG h ψ)) ↔
      MapsOneParticle h h' u := by
  refine ⟨fun hu => mapsOneParticle_of_gamma fun f => ?_, fun hu => hu.exists_whiteNoise⟩
  obtain ⟨ψ, hψ⟩ := (exists_whiteNoise_iff_exists_fock (h := h) (N := 1)
    (φ := coeff (prodState h [f])) fun n hn => coeff_prodState_eq_zero _
      (by rw [List.length_singleton]; omega)).2 ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := hu ψ
  refine ⟨toFock h' φ, ?_⟩
  rw [diagonalInclusion_diagonalMap, hφ]
  congr 1
  exact lp.ext hψ

end WhiteNoise

end QuantumEnsembles.FreeField
