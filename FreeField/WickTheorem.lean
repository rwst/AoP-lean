/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import FreeField.FermiFock
public import FreeField.SecondQuantization
public import FreeField.WickPairing

/-!
# The vacuum expectation values of a free field are sums over pairings

A free field is a sum `φ(x) = B(x) + A(x)` of a creation part and an annihilation part. The
mean in the vacuum of a product of fields is

`⟨Ω, φ(z₀) ⋯ φ(z_{n-1}) Ω⟩ = ∑_P η^{cross P} ∏_{(a, b) ∈ P, a < b} K(z_a, z_b)`,

the sum over the pairings `P` of the `n` factors, with `η = 1` for Bose and `η = -1` for Fermi
statistics. Here `K(x, y) = ⟨Ω, φ(x) φ(y) Ω⟩`, and `cross P` is the number of crossing pairs. The
right side is `QFT.wickPairingSum η K n z` of the library on axiomatic quantum field theory (see
`lakefile.toml`).

The formula is proved once, for both signs, from the relations that the two kinds of operators
have in common (`WickRelations`): a vector `Ω` and a linear form `ω` (the mean in the vacuum) with
`ω(Ω) = 1`, and operators `A(x)`, `B(x)` with

`A(x) Ω = 0`, `ω(B(x) ψ) = 0`, `A(x) B(y) = η B(y) A(x) + K(x, y)`, `A(x) A(y) = η A(y) A(x)`.

No relation between two creation parts is needed. The proof moves the annihilation part of the
first field to the right until it meets the vacuum. This gives the expansion with respect to the
partner of the first field, which is the expansion `wickPairingSum_succ_succ` of the sum over the
pairings.

The relations hold for the operators `a(g)`, `a†(f)` on the space `V` of the Bose Fock space with
`η = 1`, and for the bounded operators `a(g)`, `a†(f)` on the Fermi Fock space with `η = -1`. In
both cases the label is a pair `x = (f, g)` of one-particle states, `φ(x) = a†(f) + a(g)`, and
`K((f, g), (f', g')) = ⟨g, f'⟩`.

## Main definitions

* `WickRelations η Ω ω A B K`: the relations above;
* `vacuumMean h`: the mean `ψ ↦ ⟨Ω, ψ⟩` in the vacuum on the space `V` of the Bose Fock space.

## Main results

* `WickRelations.annihilate_prod`: `A(x) φ(z₀) ⋯ φ(zₙ) Ω` as a sum over the factor that is removed;
* `WickRelations.mean_prod`: **the vacuum expectation values are sums over pairings**;
* `WickRelations.mean_two`: `ω(φ(x) φ(y) Ω) = K(x, y)`;
* `WickRelations.comap`, `WickRelations.smul`: the relations for the fields `φ(u(y))` with a map
  `u` of the labels, and for the fields `a(x) φ(x)` with numbers `a(x)`;
* `wickRelations`, `inner_vacuum_prod`: the relations and the formula for Bose statistics;
* `Fermi.wickRelations`, `Fermi.inner_vacuum_prod`: the same for Fermi statistics.
-/

open QFT
open scoped InnerProductSpace lp

@[expose] public noncomputable section

namespace QuantumEnsembles.FreeField

universe u

/-! ### The formula from the relations -/

section Abstract

variable {M X : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The relations behind the pairing formula**, for the sign `η`: a vector `Ω`, a linear form
`ω` with `ω(Ω) = 1`, annihilation parts `A(x)` and creation parts `B(x)` of the fields, and the
numbers `K(x, y)`. -/
structure WickRelations (η : ℂ) (Ω : M) (ω : M →ₗ[ℂ] ℂ) (A B : X → Module.End ℂ M)
    (K : X → X → ℂ) : Prop where
  /-- The vacuum has the mean 1. -/
  mean_vacuum : ω Ω = 1
  /-- The annihilation parts give 0 on the vacuum. -/
  annihilate_vacuum : ∀ x, A x Ω = 0
  /-- A vector `B(x) ψ` has the mean 0. -/
  mean_create : ∀ x ψ, ω (B x ψ) = 0
  /-- `A(x) B(y) = η B(y) A(x) + K(x, y)`. -/
  annihilate_create : ∀ x y ψ, A x (B y ψ) = η • B y (A x ψ) + K x y • ψ
  /-- `A(x) A(y) = η A(y) A(x)`. -/
  annihilate_annihilate : ∀ x y ψ, A x (A y ψ) = η • A y (A x ψ)

namespace WickRelations

variable {η : ℂ} {Ω : M} {ω : M →ₗ[ℂ] ℂ} {A B : X → Module.End ℂ M} {K : X → X → ℂ}

/-- `A(x) φ(y) = η φ(y) A(x) + K(x, y)`. -/
lemma annihilate_field (h : WickRelations η Ω ω A B K) (x y : X) (ψ : M) :
    A x ((B y + A y) ψ) = η • (B y + A y) (A x ψ) + K x y • ψ := by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h.annihilate_create,
    h.annihilate_annihilate, smul_add]
  abel

/-- `A(x) φ(z₀) ⋯ φ(zₙ) Ω = ∑ⱼ ηʲ K(x, zⱼ) φ(z₀) ⋯ φ(zₙ) Ω`, without the factor `φ(zⱼ)` in the
`j`-th term. -/
theorem annihilate_prod (h : WickRelations η Ω ω A B K) (x : X) :
    ∀ (n : ℕ) (z : Fin (n + 1) → X), A x ((List.ofFn fun i => B (z i) + A (z i)).prod Ω) =
      ∑ j : Fin (n + 1), (η ^ (j : ℕ) * K x (z j)) •
        (List.ofFn fun i : Fin n => B (z (j.succAbove i)) + A (z (j.succAbove i))).prod Ω
  | 0, z => by
    have h1 : (List.ofFn fun i : Fin 1 => B (z i) + A (z i)).prod = B (z 0) + A (z 0) := by
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [h1, h.annihilate_field, h.annihilate_vacuum, map_zero, smul_zero, zero_add,
      Fin.sum_univ_one, List.ofFn_zero, List.prod_nil, one_apply_eq_self, Fin.val_zero,
      pow_zero, one_mul]
  | n + 1, z => by
    have h1 : (List.ofFn fun i : Fin (n + 2) => B (z i) + A (z i)).prod Ω =
        (B (z 0) + A (z 0)) ((List.ofFn fun i : Fin (n + 1) =>
          B (z i.succ) + A (z i.succ)).prod Ω) := by
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    have h2 : ∀ j : Fin (n + 1), (List.ofFn fun i : Fin (n + 1) =>
        B (z (j.succ.succAbove i)) + A (z (j.succ.succAbove i))).prod Ω =
          (B (z 0) + A (z 0)) ((List.ofFn fun i : Fin n =>
            B (z (j.succAbove i).succ) + A (z (j.succAbove i).succ)).prod Ω) := fun j => by
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
    rw [Fin.sum_univ_succ, h1, h.annihilate_field, annihilate_prod h x n fun i => z i.succ,
      map_sum, Finset.smul_sum]
    refine (add_comm _ _).trans ?_
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2, map_smul, smul_smul, Fin.val_succ, pow_succ]
      congr 1
      ring

/-- The mean of a product of `n + 2` fields, by the partner `j + 1` of the first field. -/
theorem mean_prod_succ_succ (h : WickRelations η Ω ω A B K) (n : ℕ) (z : Fin (n + 2) → X) :
    ω ((List.ofFn fun i => B (z i) + A (z i)).prod Ω) =
      ∑ j : Fin (n + 1), η ^ (j : ℕ) * K (z 0) (z j.succ) *
        ω ((List.ofFn fun i : Fin n => B (z (skip j i)) + A (z (skip j i))).prod Ω) := by
  rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, LinearMap.add_apply, map_add,
    h.mean_create, zero_add, h.annihilate_prod (z 0) n fun i => z i.succ, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- **The vacuum expectation values are sums over pairings**: for `η = ±1`,
`ω(φ(z₀) ⋯ φ(z_{n-1}) Ω) = ∑_P η^{cross P} ∏_{(a, b) ∈ P, a < b} K(z_a, z_b)`. -/
theorem mean_prod (hη : η = 1 ∨ η = -1) (h : WickRelations η Ω ω A B K) :
    ∀ (n : ℕ) (z : Fin n → X),
      ω ((List.ofFn fun i => B (z i) + A (z i)).prod Ω) = wickPairingSum η K n z
  | 0, z => by
    rw [List.ofFn_zero, List.prod_nil, one_apply_eq_self, h.mean_vacuum, wickPairingSum_zero]
  | 1, z => by
    rw [wickPairingSum_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      LinearMap.add_apply, map_add, h.mean_create, h.annihilate_vacuum, map_zero, add_zero]
  | n + 2, z => by
    rw [h.mean_prod_succ_succ, wickPairingSum_succ_succ hη]
    exact Finset.sum_congr rfl fun j _ => by rw [mean_prod hη h n fun i => z (skip j i)]

/-- The mean of the product of two fields is `K(x, y)`. -/
theorem mean_two (h : WickRelations η Ω ω A B K) (x y : X) :
    ω ((B x + A x) ((B y + A y) Ω)) = K x y := by
  rw [LinearMap.add_apply, map_add, h.mean_create, zero_add, h.annihilate_field,
    h.annihilate_vacuum, map_zero, smul_zero, zero_add, map_smul, h.mean_vacuum, smul_eq_mul,
    mul_one]

/-- The relations for the fields `φ(u(y))`, for a map `u` of the labels. -/
theorem comap {Y : Type*} (h : WickRelations η Ω ω A B K) (u : Y → X) :
    WickRelations η Ω ω (fun y => A (u y)) (fun y => B (u y)) fun y y' => K (u y) (u y') where
  mean_vacuum := h.mean_vacuum
  annihilate_vacuum y := h.annihilate_vacuum (u y)
  mean_create y := h.mean_create (u y)
  annihilate_create y y' := h.annihilate_create (u y) (u y')
  annihilate_annihilate y y' := h.annihilate_annihilate (u y) (u y')

/-- The relations for the fields `a(x) φ(x)` with numbers `a(x)`. -/
theorem smul (h : WickRelations η Ω ω A B K) (a : X → ℂ) :
    WickRelations η Ω ω (fun x => a x • A x) (fun x => a x • B x)
      fun x y => a x * a y * K x y where
  mean_vacuum := h.mean_vacuum
  annihilate_vacuum x := by rw [LinearMap.smul_apply, h.annihilate_vacuum, smul_zero]
  mean_create x ψ := by rw [LinearMap.smul_apply, map_smul, h.mean_create, smul_zero]
  annihilate_create x y ψ := by
    simp only [LinearMap.smul_apply, map_smul, h.annihilate_create]
    module
  annihilate_annihilate x y ψ := by
    simp only [LinearMap.smul_apply, map_smul, h.annihilate_annihilate x y]
    module

end WickRelations

end Abstract

/-! ### Bose statistics -/

section Bose

open diagonalSpace

variable {ι : Type u} {h : ι → ℝ} [IsBoundedBelow h]

variable (h) in
/-- The mean in the vacuum, `ψ ↦ ⟨Ω, ψ⟩`, on the space `V`. -/
def vacuumMean : FockSpace h →ₗ[ℂ] ℂ := (innerSL ℂ (incl h (occ h 0))).toLinearMap ∘ₗ incl h

omit [IsBoundedBelow h] in
lemma vacuumMean_apply (ψ : FockSpace h) :
    vacuumMean h ψ = ⟪incl h (occ h 0), incl h ψ⟫_ℂ := rfl

/-- **The relations for Bose statistics**, `η = 1`: the fields `a†(f) + a(g)` on `V`, with
`K((f, g), (f', g')) = ⟨g, f'⟩`. -/
theorem wickRelations : WickRelations 1 (occ h 0) (vacuumMean h)
    (fun x : OneParticle h × OneParticle h => annihilation x.2) (fun x => creation x.1)
    fun x y => ⟪diagonalInclusion h x.2, diagonalInclusion h y.1⟫_ℂ where
  mean_vacuum := inner_vacuum
  annihilate_vacuum x := annihilation_occ_zero x.2
  mean_create x ψ := by
    rw [vacuumMean_apply, ← inner_annihilation, annihilation_occ_zero, map_zero, inner_zero_left]
  annihilate_create x y ψ := by
    have h1 := LinearMap.congr_fun (annihilation_mul_creation x.2 y.1) ψ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    rw [one_smul]
    exact sub_eq_iff_eq_add'.1 h1
  annihilate_annihilate x y ψ := by
    rw [one_smul]
    exact LinearMap.congr_fun (annihilation_mul_annihilation x.2 y.2) ψ

/-- **The vacuum expectation values of the Bose fields `a†(fᵢ) + a(gᵢ)`** are the sums over the
pairings of products of the numbers `⟨gᵢ, fⱼ⟩`, `i < j`. -/
theorem inner_vacuum_prod (n : ℕ) (f g : Fin n → OneParticle h) :
    ⟪incl h (occ h 0),
        incl h ((List.ofFn fun i => creation (f i) + annihilation (g i)).prod (occ h 0))⟫_ℂ =
      wickPairingSum 1 (fun x y : OneParticle h × OneParticle h =>
        ⟪diagonalInclusion h x.2, diagonalInclusion h y.1⟫_ℂ) n fun i => (f i, g i) :=
  wickRelations.mean_prod (.inl rfl) n fun i => (f i, g i)

end Bose

/-! ### Fermi statistics -/

namespace Fermi

variable {ι : Type u} [LinearOrder ι]

/-- **The relations for Fermi statistics**, `η = -1`: the fields `a†(f) + a(g)` on Fock space,
with `K((f, g), (f', g')) = ⟨g, f'⟩`. -/
theorem wickRelations : WickRelations (-1) (vacuum ι) (innerSL ℂ (vacuum ι)).toLinearMap
    (fun x : ℓ²(ι, ℂ) × ℓ²(ι, ℂ) => (annihilation x.2).toLinearMap)
    (fun x => (creation x.1).toLinearMap) fun x y => ⟪x.2, y.1⟫_ℂ where
  mean_vacuum := by
    change ⟪vacuum ι, vacuum ι⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, norm_vacuum]
    simp
  annihilate_vacuum x := annihilation_vacuum x.2
  mean_create x ψ := by
    change ⟪vacuum ι, creation x.1 ψ⟫_ℂ = 0
    rw [← inner_annihilation, annihilation_vacuum, inner_zero_left]
  annihilate_create x y ψ := by
    have h1 := DFunLike.congr_fun (annihilation_mul_creation x.2 y.1) ψ
    simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self] at h1
    change annihilation x.2 (creation y.1 ψ) =
      (-1 : ℂ) • creation y.1 (annihilation x.2 ψ) + ⟪x.2, y.1⟫_ℂ • ψ
    rw [← h1]
    module
  annihilate_annihilate x y ψ := by
    have h1 := DFunLike.congr_fun (annihilation_mul_annihilation x.2 y.2) ψ
    simp only [add_apply, mul_apply_eq_comp, zero_apply] at h1
    change annihilation x.2 (annihilation y.2 ψ) =
      (-1 : ℂ) • annihilation y.2 (annihilation x.2 ψ)
    rw [eq_neg_of_add_eq_zero_left h1]
    module

/-- A product of bounded operators, applied to a vector, as a product of linear maps. -/
lemma prod_toLinearMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (n : ℕ) (T : Fin n → E →L[ℂ] E) (v : E),
      (List.ofFn fun i => (T i).toLinearMap).prod v = (List.ofFn T).prod v
  | 0, T, v => by
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, List.prod_nil]
    rfl
  | n + 1, T, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      prod_toLinearMap_apply n fun i => T i.succ]
    rfl

/-- **The vacuum expectation values of the Fermi fields `a†(fᵢ) + a(gᵢ)`** are the sums over the
pairings of products of the numbers `⟨gᵢ, fⱼ⟩`, `i < j`, with the sign `-1` for every crossing. -/
theorem inner_vacuum_prod (n : ℕ) (f g : Fin n → ℓ²(ι, ℂ)) :
    ⟪vacuum ι, (List.ofFn fun i => creation (f i) + annihilation (g i)).prod (vacuum ι)⟫_ℂ =
      wickPairingSum (-1) (fun x y : ℓ²(ι, ℂ) × ℓ²(ι, ℂ) => ⟪x.2, y.1⟫_ℂ) n
        fun i => (f i, g i) := by
  rw [← prod_toLinearMap_apply]
  exact wickRelations.mean_prod (.inr rfl) n fun i => (f i, g i)

end Fermi

end QuantumEnsembles.FreeField
