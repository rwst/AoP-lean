/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.EnergyAlone
public import SchwartzEnsembles.FreeField.OneBodyUnitary

/-!
# Inequalities between sums over all particles

Let `b` and `b'` be observables of one particle with `0 ≤ b ≤ b'` that commute. Then
`‖dΓ(b)ᵏ ψ‖ ≤ ‖dΓ(b')ᵏ ψ‖` for the sums over all particles. For functions of the momenta this is the
inequality `(∑ᵢ b(pᵢ))ᵏ ≤ (∑ᵢ b'(pᵢ))ᵏ`. It is used for the space of the energy in section 9 of the
note "The free massive scalar field: time evolution and changes of frame"
(`book-problems/QF1/QF1-op1.tex`), with `b = 1` and with the energy of a particle in
another inertial frame.

**The proof** does not use functions of the momenta. For every occupation number `n` the amplitudes
`(aⱼ ψ)(n)`, `j = 1, 2, …`, are those of a one-particle state, `removeOne ψ n`. This gives
`⟨φ, dΓ(b) ψ⟩ = ∑ₙ ⟨removeOne φ n, b removeOne ψ n⟩`, so `dΓ(b) ≥ 0` if `b ≥ 0`. If `b = s²`, then
`⟨dΓ(s²) ψ, dΓ(d) ψ⟩ = ∑ⱼ ⟨a(s eⱼ) ψ, dΓ(d) a(s eⱼ) ψ⟩ + ⟨ψ, dΓ(s d s) ψ⟩`, and both terms are
positive, if `d ≥ 0` commutes with `s`.

## Main results

* `hasSum_inner_annihilation`: `∑ⱼ ⟨a(s eⱼ) φ, a(t eⱼ) ψ⟩ = ⟨φ, dΓ(s t) ψ⟩`;
* `inner_dGamma_nonneg`: `dΓ(b) ≥ 0`, if `b ≥ 0`;
* `inner_dGamma_dGamma_nonneg`: `Re ⟨dΓ(s²) ψ, dΓ(d) ψ⟩ ≥ 0`, if `d ≥ 0` commutes
  with `s`;
* `norm_dGamma_pow_le`: the inequality above.
-/

open QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

open Occupation diagonalSpace

universe u

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h]

/-- The operator `b` is symmetric on the one-particle states. -/
def IsSymmetricOneBody (b : Module.End ℂ (OneParticle h)) : Prop :=
  ∀ f g, ⟪diagonalInclusion h (b f), diagonalInclusion h g⟫_ℂ =
    ⟪diagonalInclusion h f, diagonalInclusion h (b g)⟫_ℂ

omit [IsBoundedBelow h] in
lemma isSymmetricOneBody_one : IsSymmetricOneBody (1 : Module.End ℂ (OneParticle h)) :=
  fun _ _ => rfl

/-! ### To remove one particle -/

/-- `∑ₙ ∑ⱼ (1 + hⱼ)²ᵏ |(aⱼ ψ)(n)|²` is finite. -/
lemma tsum_powerSum_lower_ne_top (ψ : FockSpace h) (k : ℕ) :
    ∑' n, powerSum h k (fun j => lower j (coeff ψ) n) ≠ ⊤ := by
  have hw : ∀ j, 0 ≤ (1 + h j) ^ (2 * k) := fun j => by have := pos h j; positivity
  have h1 := tsum_weight_mul hw (fun _ => 1) (coeff ψ)
  simp only [one_mul] at h1
  have h2 : ∑' n, powerSum h k (fun j => lower j (coeff ψ) n) =
      ∑' j, ENNReal.ofReal ((1 + h j) ^ (2 * k)) * ∑' n, ‖lower j (coeff ψ) n‖ₑ ^ 2 := by
    simp only [powerSum, ← ENNReal.tsum_mul_left]
    exact _root_.tsum_comm
  obtain ⟨C, -, hC⟩ := (isFieldBound_fockValue (h := h)).exists_tsum_degree_le
  have h3 := hC k (coeff ψ)
  rw [h2, ← h1]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (powerSum_ne_top fockValue_nonneg ψ (k + 1))) (le_trans (tsum_le_tsum fun n => ?_) h3)
  have h4 : weight (fun j => (1 + h j) ^ (2 * k)) n ≤ n.degree * (1 + fockValue h n) ^ (2 * k) := by
    rw [weight_eq_sum_support, degree_apply, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h5 := pos h j
    refine pow_le_pow_left₀ (by positivity) (add_le_add_right ?_ 1) _
    have h6 := le_fockValue_add_single (h := h) (n - single j 1) j
    rwa [sub_single_add (mem_support_iff.1 hj)] at h6
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_right_comm, mul_comm]
  gcongr
  exact le_self_add

/-- **The one-particle state with the amplitudes `(aⱼ ψ)(n)`**, for a fixed occupation number `n` of
the other particles. -/
def removeOne (n : ι →₀ ℕ) : FockSpace h →ₗ[ℂ] OneParticle h where
  toFun ψ := mk (fun j => (pos h j).le) (fun j => lower j (coeff ψ) n) fun k =>
    _root_.ne_top_of_tsum_ne_top (tsum_powerSum_lower_ne_top ψ k) n
  map_add' ψ φ := by
    ext j
    rw [coeff_add, coeff_mk, coeff_mk, coeff_mk, lower, lower, lower, coeff_add, mul_add]
  map_smul' c ψ := by
    ext j
    rw [RingHom.id_apply, coeff_smul, coeff_mk, coeff_mk, lower, lower, coeff_smul]
    ring

lemma coeff_removeOne (n : ι →₀ ℕ) (ψ : FockSpace h) (j : ι) :
    coeff (removeOne n ψ) j = lower j (coeff ψ) n := by
  simp only [removeOne, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- `(a(f) ψ)(n) = ⟨f, removeOne n ψ⟩`. -/
lemma coeff_annihilation_eq_inner (f : OneParticle h) (ψ : FockSpace h) (n : ι →₀ ℕ) :
    coeff (annihilation f ψ) n =
      ⟪diagonalInclusion h f, diagonalInclusion h (removeOne n ψ)⟫_ℂ := by
  rw [inner_eq_tsum, coeff_annihilation_eq]
  exact tsum_congr fun j => by rw [coeff_removeOne, lower]

variable {b s t d : Module.End ℂ (OneParticle h)}

lemma tsum_enorm_removeOne_ne_top (hb : IsBoundedOneBody b) (ψ : FockSpace h) :
    ∑' p : (ι →₀ ℕ) × ι, ‖coeff (b (removeOne p.1 ψ)) p.2‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨m, C, hC⟩ := hb 0
  rw [tsum_prod (f := fun n j => ‖coeff (b (removeOne n ψ)) j‖ₑ ^ 2)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (tsum_powerSum_lower_ne_top ψ m)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  refine le_trans (le_of_eq ?_) ((hC (removeOne n ψ)).trans (le_of_eq ?_))
  · simp [powerSum]
  · congr 2
    exact funext fun j => coeff_removeOne n ψ j

/-- The amplitudes of all the states `b (removeOne n ψ)`, as one vector. -/
def pairVec (b : Module.End ℂ (OneParticle h)) (hb : IsBoundedOneBody b) (ψ : FockSpace h) :
    ℓ²((ι →₀ ℕ) × ι, ℂ) :=
  ⟨fun p => coeff (b (removeOne p.1 ψ)) p.2, memℓp_two_iff.2 (tsum_enorm_removeOne_ne_top hb ψ)⟩

lemma hasSum_inner_pairVec (hs : IsBoundedOneBody s) (ht : IsBoundedOneBody t) (φ ψ : FockSpace h) :
    HasSum (fun p : (ι →₀ ℕ) × ι =>
      conj (coeff (s (removeOne p.1 φ)) p.2) * coeff (t (removeOne p.1 ψ)) p.2)
        ⟪pairVec s hs φ, pairVec t ht ψ⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (pairVec s hs φ) (pairVec t ht ψ)).congr_fun fun _ =>
    (RCLike.inner_apply' _ _).symm

/-- `⟨…⟩ = ∑ₙ ⟨s removeOne n φ, t removeOne n ψ⟩`. -/
lemma hasSum_inner_removeOne (hs : IsBoundedOneBody s) (ht : IsBoundedOneBody t)
    (φ ψ : FockSpace h) : HasSum (fun n => ⟪diagonalInclusion h (s (removeOne n φ)),
      diagonalInclusion h (t (removeOne n ψ))⟫_ℂ) ⟪pairVec s hs φ, pairVec t ht ψ⟫_ℂ := by
  have h1 := hasSum_inner_pairVec hs ht φ ψ
  refine h1.prod_fiberwise fun n => ?_
  rw [inner_eq_tsum]
  exact (h1.summable.prod_factor n).hasSum

variable [IsPowerSummable h] [Countable ι]

/-- `(dΓ(b) ψ)(m) = ∑ⱼ √mⱼ (b removeOne (m - δⱼ) ψ)ⱼ`. -/
lemma coeff_dGamma_eq_sum (hb : IsBoundedOneBody b) (ψ : FockSpace h) (m : ι →₀ ℕ) :
    coeff (dGamma b hb ψ) m =
      ∑ i ∈ m.support, (√(m i : ℝ) : ℂ) * coeff (b (removeOne (m - single i 1) ψ)) i := by
  rw [coeff_dGamma]
  have h1 : ∀ i ∈ m.support, HasSum (fun j => (√(m i : ℝ) : ℂ) *
      (lower j (coeff ψ) (m - single i 1) * coeff (b (mode h j)) i))
        ((√(m i : ℝ) : ℂ) * coeff (b (removeOne (m - single i 1) ψ)) i) := fun i _ => by
    have h2 := hasSum_coeff_oneBody hb (removeOne (m - single i 1) ψ) i
    simp only [coeff_removeOne] at h2
    exact h2.mul_left _
  refine Eq.trans (tsum_congr fun j => ?_) (hasSum_sum h1).tsum_eq
  rw [oneBodyTerm, create]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `⟨φ, dΓ(b) ψ⟩ = ∑ₙ ⟨removeOne n φ, b removeOne n ψ⟩`, in terms of the vectors of all pairs. -/
lemma inner_pairVec_one (hb : IsBoundedOneBody b) (φ ψ : FockSpace h) :
    ⟪pairVec 1 isBoundedOneBody_one φ, pairVec b hb ψ⟫_ℂ =
      ⟪incl h φ, incl h (dGamma b hb ψ)⟫_ℂ := by
  let F : (ι →₀ ℕ) × ι → ℂ := fun p =>
    conj (coeff φ p.1) * ((√(p.1 p.2 : ℝ) : ℂ) * coeff (b (removeOne (p.1 - single p.2 1) ψ)) p.2)
  have h1 : HasSum F ⟪pairVec 1 isBoundedOneBody_one φ, pairVec b hb ψ⟫_ℂ := by
    refine (shiftPair_injective.hasSum_iff (f := F) fun p hp => ?_).1
      ((hasSum_inner_pairVec isBoundedOneBody_one hb φ ψ).congr_fun fun p => ?_)
    · have h2 : p.1 p.2 = 0 := by
        by_contra h2
        exact hp (mem_range_shiftPair h2)
      simp [F, h2]
    · obtain ⟨n, j⟩ := p
      simp only [F, Function.comp_apply, shiftPair, add_tsub_cancel_right, one_apply_eq_self,
        coeff_removeOne, lower, map_mul, Complex.conj_ofReal, Finsupp.add_apply, single_eq_same]
      push_cast
      ring
  have h2 : HasSum (fun m => conj (coeff φ m) * coeff (dGamma b hb ψ) m)
      ⟪pairVec 1 isBoundedOneBody_one φ, pairVec b hb ψ⟫_ℂ := by
    refine h1.prod_fiberwise fun m => ?_
    rw [coeff_dGamma_eq_sum, Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      simp [F, Finsupp.notMem_support_iff.1 hi]
  rw [inner_eq_tsum, h2.tsum_eq]

/-- **`∑ⱼ ⟨a(s eⱼ) φ, a(t eⱼ) ψ⟩ = ⟨φ, dΓ(s t) ψ⟩`** for symmetric `s` and `t`. -/
theorem hasSum_inner_annihilation (hs : IsSymmetricOneBody s) (ht : IsSymmetricOneBody t)
    (hst : IsBoundedOneBody (s * t)) (φ ψ : FockSpace h) :
    HasSum (fun j => ⟪incl h (annihilation (s (mode h j)) φ),
      incl h (annihilation (t (mode h j)) ψ)⟫_ℂ) ⟪incl h φ, incl h (dGamma (s * t) hst ψ)⟫_ℂ := by
  classical
  have hs' := isBoundedOneBody_of_inner hs
  have ht' := isBoundedOneBody_of_inner ht
  -- `(s f)ⱼ = ⟨s eⱼ, f⟩`
  have key : ∀ {b : Module.End ℂ (OneParticle h)}, IsSymmetricOneBody b → ∀ n (χ : FockSpace h) j,
      coeff (b (removeOne n χ)) j = coeff (annihilation (b (mode h j)) χ) n :=
    fun {b} hb n χ j => by
      rw [coeff_annihilation_eq_inner, hb, diagonalInclusion_basisState, inner_diagonalBasis]
      rfl
  have h1 := hasSum_inner_pairVec hs' ht' φ ψ
  have h2 : HasSum (fun j => ⟪incl h (annihilation (s (mode h j)) φ),
      incl h (annihilation (t (mode h j)) ψ)⟫_ℂ) ⟪pairVec s hs' φ, pairVec t ht' ψ⟫_ℂ := by
    have h3 := (Equiv.prodComm ι (ι →₀ ℕ)).hasSum_iff.2 h1
    refine h3.prod_fiberwise fun j => ?_
    rw [inner_eq_tsum]
    have h4 := (h3.summable.prod_factor j).hasSum
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, key hs, key ht] at h4 ⊢
    exact h4
  have h3 : ⟪pairVec s hs' φ, pairVec t ht' ψ⟫_ℂ = ⟪incl h φ, incl h (dGamma (s * t) hst ψ)⟫_ℂ := by
    rw [← inner_pairVec_one]
    refine (hasSum_inner_removeOne hs' ht' φ ψ).unique
      ((hasSum_inner_removeOne isBoundedOneBody_one hst φ ψ).congr_fun fun n => ?_)
    rw [hs]
    rfl
  rwa [h3] at h2

/-! ### The inequalities -/

/-- **`dΓ(d) ≥ 0`, if `d ≥ 0`.** -/
theorem inner_dGamma_nonneg (hd : IsBoundedOneBody d)
    (hpos : ∀ f, 0 ≤ (⟪diagonalInclusion h f, diagonalInclusion h (d f)⟫_ℂ).re) (ψ : FockSpace h) :
    0 ≤ (⟪incl h ψ, incl h (dGamma d hd ψ)⟫_ℂ).re := by
  rw [← inner_pairVec_one]
  exact ((hasSum_inner_removeOne isBoundedOneBody_one hd ψ ψ).mapL Complex.reCLM).nonneg
    fun n => hpos _

/-- **`Re ⟨dΓ(s²) ψ, dΓ(d) ψ⟩ ≥ 0`, if `d ≥ 0` commutes with `s`.** -/
theorem inner_dGamma_dGamma_nonneg (hs : IsSymmetricOneBody s) (hd : IsSymmetricOneBody d)
    (hsd : Commute s d)
    (hpos : ∀ f, 0 ≤ (⟪diagonalInclusion h f, diagonalInclusion h (d f)⟫_ℂ).re)
    (hss : IsBoundedOneBody (s * s)) (hd' : IsBoundedOneBody d) (ψ : FockSpace h) :
    0 ≤ (⟪incl h (dGamma (s * s) hss ψ), incl h (dGamma d hd' ψ)⟫_ℂ).re := by
  have hsym : ∀ {b c : Module.End ℂ (OneParticle h)}, IsSymmetricOneBody b → IsSymmetricOneBody c →
      ∀ f g, ⟪diagonalInclusion h ((c * b) f), diagonalInclusion h g⟫_ℂ =
        ⟪diagonalInclusion h f, diagonalInclusion h ((b * c) g)⟫_ℂ := fun hb hc f g => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hc, hb]
  have hds : IsSymmetricOneBody (d * s) := fun f g => by rw [hsym hs hd, hsd.eq]
  have hsds : IsSymmetricOneBody (s * (d * s)) := fun f g => by
    simp only [mul_apply_eq_comp]
    rw [hs, hd, hs]
  have hsds' := isBoundedOneBody_of_inner hsds
  rw [inner_dGamma hss hss (hsym hs hs)]
  -- the sum over the modes, before and after the commutation
  have h1 := hasSum_inner_annihilation hs hs hss ψ (dGamma d hd' ψ)
  have hsum : ∀ j, ⟪incl h (annihilation (s (mode h j)) ψ),
      incl h (annihilation (s (mode h j)) (dGamma d hd' ψ))⟫_ℂ =
        ⟪incl h (annihilation (s (mode h j)) ψ),
          incl h (dGamma d hd' (annihilation (s (mode h j)) ψ))⟫_ℂ +
        ⟪incl h (annihilation (s (mode h j)) ψ),
          incl h (annihilation ((d * s) (mode h j)) ψ)⟫_ℂ := fun j => by
    have h2 := LinearMap.congr_fun (annihilation_mul_dGamma hd' hd (s (mode h j))) ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h2
    rw [eq_add_of_sub_eq h2, map_add, inner_add_right, add_comm]
    rfl
  -- the second term is `⟨ψ, dΓ(s d s) ψ⟩`
  have h3 : HasSum (fun j => ⟪incl h (annihilation (s (mode h j)) ψ),
      incl h (annihilation ((d * s) (mode h j)) ψ)⟫_ℂ)
        ⟪incl h ψ, incl h (dGamma (s * (d * s)) hsds' ψ)⟫_ℂ :=
    hasSum_inner_annihilation hs hds hsds' ψ ψ
  have h4 := (h1.sub h3).mapL Complex.reCLM
  have h5 := h4.nonneg fun j => by
    rw [hsum, add_sub_cancel_right]
    exact inner_dGamma_nonneg hd' hpos _
  have h6 := inner_dGamma_nonneg hsds' (fun f => by
    simp only [mul_apply_eq_comp]
    rw [← hs]
    exact hpos _) ψ
  simp only [Complex.reCLM_apply, Complex.sub_re] at h5
  linarith

/-- `dΓ(b)` and `dΓ(b')` commute, if `b` and `b'` do. -/
theorem commute_dGamma {b' : Module.End ℂ (OneParticle h)} (hb : IsBoundedOneBody b)
    (hb' : IsBoundedOneBody b') (hbb' : Commute b b') :
    Commute (dGamma b hb) (dGamma b' hb') := by
  let := fockTopology h
  refine end_eq_of_prodState ((continuous_dGamma hb).comp (continuous_dGamma hb'))
    ((continuous_dGamma hb').comp (continuous_dGamma hb)) fun l => ?_
  induction l with
  | nil => simp only [mul_apply_eq_comp, prodState, dGamma_vacuum, map_zero]
  | cons f l ih =>
    have h1 := fun g ψ => LinearMap.congr_fun (dGamma_mul_creation hb g) ψ
    have h2 := fun g ψ => LinearMap.congr_fun (dGamma_mul_creation hb' g) ψ
    have h3 := LinearMap.congr_fun hbb'.eq f
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_eq_iff_eq_add] at h1 h2 h3 ih ⊢
    rw [prodState, h1, h2, map_add, map_add, h1, h1, h2, h2, h3, ih]
    abel

/-- **The inequality `‖dΓ(s²)ᵏ ψ‖ ≤ ‖dΓ(b)ᵏ ψ‖`**, if `d = b - s² ≥ 0` commutes with `s`. -/
theorem norm_dGamma_pow_le (hs : IsSymmetricOneBody s) (hd : IsSymmetricOneBody d)
    (hsd : Commute s d)
    (hpos : ∀ f, 0 ≤ (⟪diagonalInclusion h f, diagonalInclusion h (d f)⟫_ℂ).re)
    (hss : IsBoundedOneBody (s * s)) (hb : IsBoundedOneBody b) (hbd : b = s * s + d)
    (k : ℕ) (ψ : FockSpace h) :
    ‖incl h ((dGamma (s * s) hss ^ k) ψ)‖ ≤ ‖incl h ((dGamma b hb ^ k) ψ)‖ := by
  have hd' := isBoundedOneBody_of_inner hd
  have hc : Commute (s * s) b := by
    rw [hbd]
    exact (Commute.refl _).add_right (hsd.mul_left hsd)
  have h1 : dGamma b hb = dGamma (s * s) hss + dGamma d hd' := by
    have h2 := dGamma_smul_add_smul hss hd' hb (s := 1) (t := 1) (by rw [one_smul, one_smul, hbd])
    rwa [one_smul, one_smul] at h2
  have h2 : ∀ ψ, ‖incl h (dGamma (s * s) hss ψ)‖ ≤ ‖incl h (dGamma b hb ψ)‖ := fun ψ => by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h3 := norm_add_sq (𝕜 := ℂ) (incl h (dGamma (s * s) hss ψ)) (incl h (dGamma d hd' ψ))
    rw [h1, LinearMap.add_apply, map_add, h3]
    have h4 := inner_dGamma_dGamma_nonneg hs hd hsd hpos hss hd' ψ
    have h5 := sq_nonneg ‖incl h (dGamma d hd' ψ)‖
    change _ ≤ _ + 2 * (⟪incl h (dGamma (s * s) hss ψ), incl h (dGamma d hd' ψ)⟫_ℂ).re + _
    linarith
  induction k generalizing ψ with
  | zero => exact le_rfl
  | succ k ih =>
    have h3 := ((commute_dGamma hss hb hc).pow_left k).eq
    calc _ = ‖incl h ((dGamma (s * s) hss ^ k) (dGamma (s * s) hss ψ))‖ := by
          rw [pow_succ, mul_apply_eq_comp]
      _ = ‖incl h (dGamma (s * s) hss ((dGamma (s * s) hss ^ k) ψ))‖ := by
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
      _ ≤ ‖incl h (dGamma b hb ((dGamma (s * s) hss ^ k) ψ))‖ := h2 _
      _ = ‖incl h ((dGamma (s * s) hss ^ k) (dGamma b hb ψ))‖ := by
          rw [← mul_apply_eq_comp, ← h3, mul_apply_eq_comp]
      _ ≤ _ := by
          rw [pow_succ, mul_apply_eq_comp]
          exact ih _

end QuantumEnsembles.FreeField
