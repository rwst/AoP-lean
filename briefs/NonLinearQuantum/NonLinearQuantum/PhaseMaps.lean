/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import NonLinearQuantum.Theorem4
public import ForPhyslib.QuantumMechanics.Wigner.Theorem

/-!
# Non-linear representations: phase maps

The proof that the brief's `m` preserves the Born rule uses only that `m` multiplies each vector
by a nonzero scalar. This module makes that remark precise and places `m` among all such maps.

* `born_of_smul`, `fsDist_of_smul`  every map that multiplies each vector by a nonzero scalar
  preserves the Born rule and the Fubini–Study distance;
* `phaseMap ψ`  for `ψ : ℙ ℂ E → ℂ`, the map `x ↦ ψ([x]) x`, `0 ↦ 0`;
* `bijective_phaseMap_iff`  `phaseMap ψ` is bijective if and only if `ψ` vanishes nowhere, and then
  its inverse is `phaseMap ψ⁻¹` (`phaseMap_inv_phaseMap`);
* `exists_eq_phaseMap_iff`  the maps that commute with scalars and send every nonzero vector into
  its own ray are exactly the `phaseMap ψ` with `ψ` nowhere zero;
* `nlMap_eq_phaseMap`  `m` is `phaseMap` of `[x] ↦ exp (iθ p(v | x))`;
* `isQuantumRep_phaseMap`  for `ψ` of modulus one, `phaseMap ψ` is a representation in the sense
  of Theorem 4, with the density operators unchanged;
* `IsQuantumRep.exists_unitary_or_antiunitary`  conversely, by Wigner's theorem, every
  representation of a finite-dimensional `E` on itself agrees on unit vectors with a unitary or an
  anti-unitary up to a phase that may depend on the vector. So phase maps, composed with unitaries
  and anti-unitaries, are all the representations of `E` on itself.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open QuantumMechanics QuantumMechanics.Wigner Complex

@[expose] public noncomputable section

namespace NonLinearQuantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### Maps into the own ray -/

lemma fsDist_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (x y : E) :
    fsDist (c • x) (d • y) = fsDist x y := by
  simp only [fsDist, inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj, norm_smul]
  congr 1
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hd' : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [show ‖d‖ * (‖c‖ * ‖inner ℂ x y‖) = (‖c‖ * ‖d‖) * ‖inner ℂ x y‖ by ring,
    show ‖c‖ * ‖x‖ * (‖d‖ * ‖y‖) = (‖c‖ * ‖d‖) * (‖x‖ * ‖y‖) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc' hd')]

/-- A map that multiplies each vector by a nonzero scalar preserves the Born rule. -/
theorem born_of_smul {f : E → E} (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ f x = c • x) (x y : E) :
    born (f x) (f y) = born x y := by
  obtain ⟨c, hc, hx⟩ := hf x
  obtain ⟨d, hd, hy⟩ := hf y
  rw [hx, hy, born_smul hc hd]

/-- A map that multiplies each vector by a nonzero scalar preserves the Fubini–Study distance. -/
theorem fsDist_of_smul {f : E → E} (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ f x = c • x) (x y : E) :
    fsDist (f x) (f y) = fsDist x y := by
  obtain ⟨c, hc, hx⟩ := hf x
  obtain ⟨d, hd, hy⟩ := hf y
  rw [hx, hy, fsDist_smul hc hd]

/-- Such a map keeps every state and every pair of states apart. -/
theorem sameState_iff_of_smul {f : E → E} (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ f x = c • x) (x y : E) :
    SameState (f x) (f y) ↔ SameState x y := by
  obtain ⟨c, hc, hx⟩ := hf x
  obtain ⟨d, hd, hy⟩ := hf y
  rw [hx, hy]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨d⁻¹ * a * c, mul_ne_zero (mul_ne_zero (inv_ne_zero hd) ha) hc, ?_⟩
    rw [mul_assoc, mul_smul, ← smul_smul a, ← h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨d * a * c⁻¹, mul_ne_zero (mul_ne_zero hd ha) (inv_ne_zero hc), ?_⟩
    rw [smul_smul, smul_smul, mul_assoc (d * a), inv_mul_cancel₀ hc, mul_one]

/-! ### Phase maps -/

lemma mk_smul {c : ℂ} (hc : c ≠ 0) {x : E} (hx : x ≠ 0) :
    Projectivization.mk ℂ (c • x) (smul_ne_zero hc hx) = Projectivization.mk ℂ x hx :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, rfl⟩

open Classical in
/-- `x ↦ ψ([x]) x`, and `0 ↦ 0`. -/
def phaseMap (ψ : ℙ ℂ E → ℂ) (x : E) : E :=
  if hx : x = 0 then 0 else ψ (Projectivization.mk ℂ x hx) • x

variable {ψ : ℙ ℂ E → ℂ}

@[simp] lemma phaseMap_zero : phaseMap ψ 0 = 0 := by simp [phaseMap]

lemma phaseMap_of_ne {x : E} (hx : x ≠ 0) :
    phaseMap ψ x = ψ (Projectivization.mk ℂ x hx) • x := by
  simp [phaseMap, hx]

lemma exists_phaseMap_eq_smul (hψ : ∀ p, ψ p ≠ 0) (x : E) :
    ∃ c : ℂ, c ≠ 0 ∧ phaseMap ψ x = c • x := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, by simp [hx]⟩
  · exact ⟨_, hψ _, phaseMap_of_ne hx⟩

/-- Phase maps commute with scalars. -/
theorem phaseMap_smul (k : ℂ) (x : E) : phaseMap ψ (k • x) = k • phaseMap ψ x := by
  by_cases hk : k = 0
  · simp [hk]
  by_cases hx : x = 0
  · simp [hx]
  rw [phaseMap_of_ne (smul_ne_zero hk hx), phaseMap_of_ne hx, mk_smul hk hx, smul_comm]

lemma phaseMap_ne_zero (hψ : ∀ p, ψ p ≠ 0) {x : E} (hx : x ≠ 0) : phaseMap ψ x ≠ 0 := by
  rw [phaseMap_of_ne hx]
  exact smul_ne_zero (hψ _) hx

lemma mk_phaseMap (hψ : ∀ p, ψ p ≠ 0) {x : E} (hx : x ≠ 0) :
    Projectivization.mk ℂ (phaseMap ψ x) (phaseMap_ne_zero hψ hx) = Projectivization.mk ℂ x hx := by
  simp only [phaseMap_of_ne hx]
  exact mk_smul (hψ _) hx

theorem phaseMap_inv_phaseMap (hψ : ∀ p, ψ p ≠ 0) (x : E) :
    phaseMap (fun p => (ψ p)⁻¹) (phaseMap ψ x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [phaseMap_of_ne (phaseMap_ne_zero hψ hx), mk_phaseMap hψ hx, phaseMap_of_ne hx, smul_smul,
    inv_mul_cancel₀ (hψ _), one_smul]

/-- A phase map is bijective exactly when `ψ` vanishes nowhere; its inverse is `phaseMap ψ⁻¹`. -/
theorem bijective_phaseMap_iff : Function.Bijective (phaseMap ψ) ↔ ∀ p, ψ p ≠ 0 := by
  constructor
  · intro h p hp
    have hrep := p.rep_ne_zero
    have : phaseMap ψ p.rep = phaseMap ψ 0 := by
      rw [phaseMap_of_ne hrep, Projectivization.mk_rep, hp, zero_smul, phaseMap_zero]
    exact hrep (h.1 this)
  · intro hψ
    have hψ' : ∀ p, (ψ p)⁻¹ ≠ 0 := fun p => inv_ne_zero (hψ p)
    refine ⟨Function.LeftInverse.injective (g := phaseMap fun p => (ψ p)⁻¹)
      (phaseMap_inv_phaseMap hψ), Function.RightInverse.surjective
      (g := phaseMap fun p => (ψ p)⁻¹) fun x => ?_⟩
    simpa only [inv_inv] using phaseMap_inv_phaseMap hψ' x

/-- The maps that commute with scalars and send every nonzero vector into its own ray are exactly
the phase maps `x ↦ ψ([x]) x` with `ψ` nowhere zero. -/
theorem exists_eq_phaseMap_iff {f : E → E} :
    ((∀ (k : ℂ) x, f (k • x) = k • f x) ∧ ∀ x, x ≠ 0 → SameState x (f x)) ↔
      ∃ ψ : ℙ ℂ E → ℂ, (∀ p, ψ p ≠ 0) ∧ f = phaseMap ψ := by
  constructor
  · rintro ⟨hsmul, hray⟩
    choose ψ hψ hψf using fun p : ℙ ℂ E => hray p.rep p.rep_ne_zero
    refine ⟨ψ, hψ, funext fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, phaseMap_zero]
      simpa using hsmul 0 0
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
    have h := hψf (Projectivization.mk ℂ x hx)
    rw [← ha, Units.smul_def, hsmul, smul_comm] at h
    rw [phaseMap_of_ne hx]
    exact smul_right_injective E a.ne_zero h
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨phaseMap_smul, fun x hx => ⟨_, hψ _, phaseMap_of_ne hx⟩⟩

variable (v : E) (θ : ℝ)

/-- The brief's `m` is the phase map of `[x] ↦ exp (iθ p(v | x))`. -/
theorem nlMap_eq_phaseMap : nlMap v θ = phaseMap fun p => phase v θ p.rep := by
  funext x
  by_cases hx : x = 0
  · simp [hx, nlMap]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  rw [phaseMap_of_ne hx, ← ha, Units.smul_def, phase_smul v a.ne_zero, nlMap]

/-! ### Phase maps as representations -/

lemma proj_smul {c : ℂ} (hc : ‖c‖ = 1) (x : E) : proj (c • x) = proj x := by
  ext y
  have h : (starRingEnd ℂ) c * c = 1 := by
    rw [conj_mul', hc]
    simp
  simp only [proj_apply, inner_smul_left, smul_smul]
  rw [mul_comm _ c, ← mul_assoc, mul_comm c, h, one_mul]

lemma exists_phaseMap_eq_smul_norm (hψ : ∀ p, ‖ψ p‖ = 1) (x : E) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ phaseMap ψ x = c • x := by
  by_cases hx : x = 0
  · exact ⟨1, norm_one, by simp [hx]⟩
  · exact ⟨_, hψ _, phaseMap_of_ne hx⟩

/-- For `ψ` of modulus one, `phaseMap ψ` is a representation in the sense of Theorem 4, with the
density operators unchanged. -/
theorem isQuantumRep_phaseMap [CompleteSpace E] (hψ : ∀ p, ‖ψ p‖ = 1) :
    IsQuantumRep (phaseMap ψ) := by
  have hψ0 : ∀ p, ψ p ≠ 0 := fun p h => by simpa [h] using hψ p
  have hs := exists_phaseMap_eq_smul hψ0
  refine ⟨bijective_phaseMap_iff.mpr hψ0, sameState_iff_of_smul hs, fun x => ?_,
    born_of_smul hs, ⟨LinearEquiv.refl ℝ _, fun _ => Iff.rfl, fun x _ => ?_, fun _ _ => rfl⟩⟩
  · obtain ⟨c, hc, h⟩ := exists_phaseMap_eq_smul_norm hψ x
    rw [h, norm_smul, hc, one_mul]
  · obtain ⟨c, hc, h⟩ := exists_phaseMap_eq_smul_norm hψ x
    rw [h, proj_smul hc]
    rfl

/-! ### Every representation of `E` on itself, by Wigner's theorem -/

/-- By Wigner's theorem, a map of a finite-dimensional `E` that preserves norms and the Born rule
agrees on unit vectors with a unitary or an anti-unitary, up to a phase that may depend on the
vector. -/
theorem exists_unitary_or_antiunitary_of_born [FiniteDimensional ℂ E] {f : E → E}
    (hnorm : ∀ x, ‖f x‖ = ‖x‖) (hborn : ∀ x y, born (f x) (f y) = born x y) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, ‖x‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • U x) ∨
      (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x, ‖x‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • U x) := by
  refine wigner fun x y hx hy => ?_
  have h := hborn x y
  simp only [born, hnorm, hx, hy, one_pow, mul_one, div_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Every representation of a finite-dimensional `E` on itself agrees on unit vectors with a
unitary or an anti-unitary, up to a phase that may depend on the vector. -/
theorem IsQuantumRep.exists_unitary_or_antiunitary [CompleteSpace E] [FiniteDimensional ℂ E]
    {f : E → E}
    (hf : IsQuantumRep f) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, ‖x‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • U x) ∨
      (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x, ‖x‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • U x) :=
  exists_unitary_or_antiunitary_of_born hf.norm_map hf.born_map

end NonLinearQuantum
