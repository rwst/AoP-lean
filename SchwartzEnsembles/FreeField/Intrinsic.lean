/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import SchwartzEnsembles.FreeField.GammaBounds
public import SchwartzEnsembles.QuantumVectorSpace.DiscreteSpectrum

/-!
# The free scalar field: `V` and `V_G` depend only on the one-particle states

Proposition 8 (3) and Proposition 18 (4) of the note "The free massive scalar field as a quantum
vector space" (`book-problems/QF1/QF1.tex`), in the mode model. Let `h' ≥ c' > 0` be a self-adjoint
operator on the one-particle states, such that `𝒮` is the set of the states on which all powers of
`h'` are finite. Then `V` is also the set of the states of the field on which all powers of
`D' = dΓ(h')` are finite, with the same topology. If `c' > 1`, the same holds for the white noise
space `V_G` and `G' = Γ(h')`.

**Discrete values.** If `h` has finitely many independent states with values `≤ L`, for every `L`,
then so does `h'`: this follows from the assumption on `𝒮` (`exists_isEigenbasis_of_oneParticle`).
So `h'` has a basis of eigenstates `e'ₖ` with values `h'ₖ`, and `D'` and `G'` have the values
`∑ₖ nₖ h'ₖ` and `∏ₖ h'ₖ^{nₖ}` on the states with `nₖ` particles in the modes `e'ₖ`. The amplitudes
of `ψ` in these states are those of `Γ(u) ψ`, where `u` maps a one-particle state to its amplitudes
in the basis `e'ₖ`.

## Main results

* `exists_isEigenbasis_of_oneParticle`: `h'` has a basis of eigenstates and discrete values;
* `IsStateSpace.exists_equiv_of_intertwine`: two quantum vector spaces with the same states have the
  same topology;
* `exists_fock_iff_of_isEigenbasis`, `exists_fockEquiv_of_isEigenbasis`: **Proposition 8 (3)**, for
  the states and for the topology;
* `exists_whiteNoise_iff_of_isEigenbasis`, `exists_whiteNoiseEquiv_of_isEigenbasis`:
  **Proposition 18 (4)**.
-/

open Filter Topology QuantumMechanics QuantumVectorSpaces Finsupp
open scoped InnerProductSpace ENNReal lp ComplexConjugate

@[expose] public noncomputable section

namespace QuantumEnsembles

/-! ### Quantum vector spaces with the same states -/

section Intertwine

universe u v

variable {V V' : Type*} {H : Type u} {H' : Type v} {ι ι' : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup V'] [Module ℂ V']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {j : V →ₗ[ℂ] H} {j' : V' →ₗ[ℂ] H'}
  {X : ι → Module.End ℂ V} {X' : ι' → Module.End ℂ V'}

/-- A linear map of quantum vector spaces that is given by a bounded operator of the Hilbert spaces
is continuous. -/
theorem IsStateSpace.continuous_of_intertwine (h : IsStateSpace j X) (h' : IsStateSpace j' X')
    (T : H' →L[ℂ] H) {S : V' →ₗ[ℂ] V} (hS : ∀ v, j (S v) = T (j' v)) :
    Continuous[topology (core j') X', topology (core j) X] S := by
  let := topology (core j) X
  let := topology (core j') X'
  refine WithSeminorms.continuous_of_isBounded (QuantumVectorSpaces.withSeminorms (core j') X')
    (QuantumVectorSpaces.withSeminorms (core j) X) S fun A => ?_
  obtain ⟨B, hB, hb⟩ := h.exists_norm_le_of_intertwine h' T hS A.2
  refine ⟨{⟨B, hB⟩}, 1, fun v => ?_⟩
  rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily_core_apply,
    seminormFamily_core_apply]
  exact hb v

/-- **Two quantum vector spaces with the same states have the same topology.** Let a unitary
operator `U` map the states of `V` to those of `V'`, and `U⁻¹` map the states of `V'` to those of
`V`. Then `U` gives a linear homeomorphism of `V` and `V'`. -/
theorem IsStateSpace.exists_equiv_of_intertwine (h : IsStateSpace j X) (h' : IsStateSpace j' X')
    (hj : Function.Injective j) (hj' : Function.Injective j') (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ v, ∃ w, j' w = U (j v)) (hU' : ∀ w, ∃ v, j v = U.symm (j' w)) :
    ∃ S : V ≃ₗ[ℂ] V', (∀ v, j' (S v) = U (j v)) ∧
      Continuous[topology (core j) X, topology (core j') X'] S ∧
      Continuous[topology (core j') X', topology (core j) X] S.symm := by
  choose f hf using hU
  choose g hg using hU'
  let F : V →ₗ[ℂ] V' :=
    { toFun := f
      map_add' := fun a b => hj' (by simp only [hf, map_add])
      map_smul' := fun c a => hj' (by simp only [hf, map_smul, RingHom.id_apply]) }
  let G : V' →ₗ[ℂ] V :=
    { toFun := g
      map_add' := fun a b => hj (by simp only [hg, map_add])
      map_smul' := fun c a => hj (by simp only [hg, map_smul, RingHom.id_apply]) }
  refine ⟨LinearEquiv.ofLinearMap F G
    (LinearMap.ext fun w => hj' ((hf _).trans (by rw [show G w = g w from rfl, hg]; simp)))
    (LinearMap.ext fun v => hj ((hg _).trans (by rw [show F v = f v from rfl, hf]; simp))), hf,
    h'.continuous_of_intertwine h (U : H →L[ℂ] H') (S := F) hf,
    h.continuous_of_intertwine h' (U.symm : H' →L[ℂ] H) (S := G) hg⟩

end Intertwine

lemma diagonalInclusion_injective {κ : Type*} {a : κ → ℝ} :
    Function.Injective (diagonalInclusion a) := fun x y hxy => by
  ext i
  exact congrArg (fun z : ℓ²(κ, ℂ) => z i) hxy

/-! ### Operators with an eigenbasis, in terms of the amplitudes -/

section Eigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →ₗ.[ℂ] H} {κ : Type*} {e : HilbertBasis κ ℂ H} {ν : κ → ℝ}

/-- `T x = y` in terms of the amplitudes in an eigenbasis. -/
lemma mem_graph_iff_of_isEigenbasis (hT : IsSelfAdjoint T) (he : T.IsEigenbasis e ν) {x y : H} :
    (x, y) ∈ T.graph ↔ ∀ k, e.repr y k = ν k * e.repr x k := by
  simp only [e.repr_apply_apply]
  constructor
  · intro h k
    have h1 := hT.inner_eq_of_mem_graph (he k) h
    rw [h1, inner_smul_left, RCLike.conj_ofReal]
    rfl
  · intro h
    refine hT.mem_graph_of_inner_eq fun z => ?_
    rw [← e.tsum_inner_mul_inner, ← e.tsum_inner_mul_inner]
    refine tsum_congr fun k => ?_
    have h1 : ⟪e k, T z⟫_ℂ = ⟪(ν k : ℂ) • e k, (z : H)⟫_ℂ :=
      hT.inner_eq_of_mem_graph (he k) ((LinearPMap.mem_graph_iff _).2 ⟨z, rfl, rfl⟩)
    rw [h1, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm y, h, map_mul, inner_conj_symm,
      Complex.conj_ofReal]
    ring

/-- The states on which all powers of `T` are finite, in terms of the amplitudes in an eigenbasis:
`∑ₖ νₖ²ⁱ |⟨eₖ, x⟩|² < ∞` for every `i`. -/
theorem exists_powerInclusion_iff_of_isEigenbasis (hT : IsSelfAdjoint T)
    (he : T.IsEigenbasis e ν) (x : H) : (∃ y : powerSpace T, powerInclusion T y = x) ↔
      ∃ f : diagonalSpace ν, diagonalInclusion ν f = e.repr x := by
  have key : ∀ x y : H, (x, y) ∈ T.graph ↔ (e.repr x, e.repr y) ∈
      (lp.diagonal ν : ℓ²(κ, ℂ) →ₗ.[ℂ] ℓ²(κ, ℂ)).graph := fun x y => by
    rw [mem_graph_iff_of_isEigenbasis hT he, mem_graph_iff_of_isEigenbasis
      (lp.isSelfAdjoint_diagonal _) (isEigenbasis_diagonal (a := ν))]
    rfl
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨fun k => e.repr (y.1 k), fun k => (key _ _).1 (y.2 k)⟩, rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun k => e.repr.symm (f.1 k), fun k => (key _ _).2 ?_⟩, ?_⟩
    · simpa only [LinearIsometryEquiv.apply_symm_apply] using f.2 k
    · exact (e.repr.symm_apply_eq).2 hf

end Eigenbasis

namespace FreeField

universe u v

variable {ι : Type u} {κ : Type v} [Countable ι] [Countable κ]

/-! ### The one-particle operator `h'` -/

/-- `h'` is a self-adjoint operator on the one-particle states, and `𝒮` is the set of the states on
which all powers of `h'` are finite. -/
structure IsOneParticleOperator (h : ι → ℝ) (T : ℓ²(ι, ℂ) →ₗ.[ℂ] ℓ²(ι, ℂ)) : Prop where
  isSelfAdjoint : IsSelfAdjoint T
  exists_iff (f : ℓ²(ι, ℂ)) :
    (∃ x : powerSpace T, powerInclusion T x = f) ↔ ∃ x : OneParticle h, diagonalInclusion h x = f

variable {h : ι → ℝ} {T : ℓ²(ι, ℂ) →ₗ.[ℂ] ℓ²(ι, ℂ)}

omit [Countable ι] in
lemma isGramEigenbasis_diagonal (h : ι → ℝ) : (lp.diagonal h : ℓ²(ι, ℂ) →ₗ.[ℂ] ℓ²(ι, ℂ)
    ).IsGramEigenbasis (diagonalBasis ι) fun i => h i ^ 2 := by
  have hT := lp.isSelfAdjoint_diagonal (𝕜 := ℂ) h
  choose v hv hv' using fun i => (LinearPMap.mem_graph_iff _).1 (isEigenbasis_diagonal (a := h) i)
  refine hT.isClosed.isGramEigenbasis hv fun k y => ?_
  have h1 : ⟪diagonalBasis ι k, lp.diagonal h y⟫_ℂ =
      ⟪(h k : ℂ) • diagonalBasis ι k, (y : ℓ²(ι, ℂ))⟫_ℂ :=
    hT.inner_eq_of_mem_graph (isEigenbasis_diagonal (a := h) k)
      ((LinearPMap.mem_graph_iff _).2 ⟨y, rfl, rfl⟩)
  simp only at hv'
  rw [hv', inner_smul_left, h1, inner_smul_left]
  change (starRingEnd ℂ) (h k : ℂ) * ((starRingEnd ℂ) (h k : ℂ) * ⟪diagonalBasis ι k, _⟫_ℂ) =
    ((h k ^ 2 : ℝ) : ℂ) * ⟪diagonalBasis ι k, _⟫_ℂ
  rw [Complex.conj_ofReal]
  push_cast
  ring

/-- **`h'` has discrete values.** If `h' ≥ c'` is as in Proposition 8 (3), and `h` has finitely many
independent states with values `≤ L` for every `L`, then `h'` has a basis of eigenstates, with
values `≥ c'`, and also finitely many of them with values `≤ L`. -/
theorem IsOneParticleOperator.exists_isEigenbasis (hT : IsOneParticleOperator h T)
    (hfin : ∀ L : ℝ, {i | h i ≤ L}.Finite) {c' : ℝ} (hc : 0 ≤ c')
    (hpos : ∀ x : T.domain, c' * ‖(x : ℓ²(ι, ℂ))‖ ^ 2 ≤ (⟪(x : ℓ²(ι, ℂ)), T x⟫_ℂ).re) :
    ∃ (w : Set ℓ²(ι, ℂ)) (e : HilbertBasis w ℂ ℓ²(ι, ℂ)) (ν : w → ℝ), Countable w ∧
      (∀ k, c' ≤ ν k) ∧ T.IsEigenbasis e ν ∧ ∀ L : ℝ, {k | ν k ≤ L}.Finite := by
  have := UniformSpace.secondCountable_of_separable ℓ²(ι, ℂ)
  have hS := lp.isSelfAdjoint_diagonal (𝕜 := ℂ) h
  have hd : DenseRange (powerInclusion T) := by
    have h1 : Set.range (powerInclusion T) = Set.range (diagonalInclusion h) :=
      Set.ext hT.exists_iff
    rw [DenseRange, h1]
    exact denseRange_diagonalInclusion
  obtain ⟨w, e, ν, -, he, hν⟩ := hT.isSelfAdjoint.exists_isEigenbasis_of_powerSpace
    (fun x => (by positivity : 0 ≤ c' * ‖(x : ℓ²(ι, ℂ))‖ ^ 2).trans (hpos x)) hd hS.isClosed
    hS.isFormalAdjoint denseRange_diagonalInclusion (isGramEigenbasis_diagonal h)
    (fun L => (hfin (|L| + 1)).subset fun i hi => by
      have h1 : h i ^ 2 ≤ L := hi
      change h i ≤ |L| + 1
      nlinarith [le_abs_self L, abs_nonneg L, sq_nonneg (h i - 1)])
    fun x => (hT.exists_iff _).1 ⟨x, rfl⟩
  refine ⟨w, e, ν, ?_, fun k => ?_, he, hν⟩
  · have h1 : (⋃ n : ℕ, {k | ν k ≤ n}) = Set.univ := Set.eq_univ_of_forall fun k =>
      Set.mem_iUnion.2 (exists_nat_ge (ν k))
    exact Set.countable_univ_iff.1 (h1 ▸ Set.countable_iUnion fun n => (hν n).countable)
  · obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 (he k)
    simp only at hx hx'
    have h1 := hpos x
    rw [hx', hx, e.orthonormal.1, one_pow, mul_one, inner_smul_right, inner_self_eq_norm_sq_to_K,
      e.orthonormal.1] at h1
    simpa using h1

/-! ### Proposition 8 (3) and Proposition 18 (4) -/

variable {e : HilbertBasis κ ℂ ℓ²(ι, ℂ)} {ν : κ → ℝ}

omit [Countable ι] [Countable κ] in
/-- The amplitudes in the basis of the eigenstates of `h'`: `𝒮` is mapped to the states on which all
powers of `h'` are finite. -/
lemma IsOneParticleOperator.mapsOneParticle (hT : IsOneParticleOperator h T)
    (he : T.IsEigenbasis e ν) : MapsOneParticle h ν e.repr.toLinearIsometry := fun f =>
  (exists_powerInclusion_iff_of_isEigenbasis hT.isSelfAdjoint he _).1 ((hT.exists_iff _).2 ⟨f, rfl⟩)

omit [Countable ι] [Countable κ] in
lemma IsOneParticleOperator.mapsOneParticle_symm (hT : IsOneParticleOperator h T)
    (he : T.IsEigenbasis e ν) : MapsOneParticle ν h e.repr.symm.toLinearIsometry := fun f =>
  (hT.exists_iff _).1 ((exists_powerInclusion_iff_of_isEigenbasis hT.isSelfAdjoint he _).2
    ⟨f, (e.repr.apply_symm_apply _).symm⟩)

section Fock

variable [IsBoundedBelow h] [IsBoundedBelow ν]

/-- `V` for `h` is mapped to `V` for `h'` by a unitary operator `Γ(u)`, if `u` and `u⁻¹` map the
one-particle states with finite powers of `h` and `h'` to each other. -/
theorem exists_fockEquiv {u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)}
    (hu : MapsOneParticle h ν u.toLinearIsometry)
    (hu' : MapsOneParticle ν h u.symm.toLinearIsometry) :
    ∃ S : FockSpace h ≃ₗ[ℂ] FockSpace ν, (∀ ψ, incl ν (S ψ) = gammaEquiv u (incl h ψ)) ∧
      Continuous[fockTopology h, fockTopology ν] S ∧
      Continuous[fockTopology ν, fockTopology h] S.symm :=
  isStateSpace_diagonal.exists_equiv_of_intertwine isStateSpace_diagonal
    diagonalInclusion_injective diagonalInclusion_injective (gammaEquiv u) hu.exists_fock
    hu'.exists_fock

/-- **Proposition 8 (3), the states.** Let `h'` be as in the proposition, with the eigenstates `e'ₖ`
and the values `νₖ`. Then `ψ` is in `V` if and only if all powers of `D' = dΓ(h')` are finite on it:
`∑ₙ (∑ₖ nₖ νₖ)²ⁱ |⟨n|Γ(u) ψ⟩|² < ∞` for every `i`, where `⟨n|Γ(u) ψ⟩` is the amplitude of `ψ` for
`nₖ` particles in the modes `e'ₖ`. -/
theorem exists_fock_iff_of_isEigenbasis (hT : IsOneParticleOperator h T) (he : T.IsEigenbasis e ν)
    (ψ : ℓ²(ι →₀ ℕ, ℂ)) : (∃ φ : FockSpace h, incl h φ = ψ) ↔ ∀ i : ℕ,
      ∑' n, ENNReal.ofReal (fockValue ν n ^ (2 * i)) * ‖gammaEquiv e.repr ψ n‖ₑ ^ 2 ≠ ⊤ := by
  rw [← exists_fockSpace_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨χ, hχ⟩ := (hT.mapsOneParticle he).exists_fock φ
    exact ⟨χ, congrArg (fun z : ℓ²(κ →₀ ℕ, ℂ) => (z : (κ →₀ ℕ) → ℂ)) hχ⟩
  · rintro ⟨χ, hχ⟩
    obtain ⟨φ, hφ⟩ := (hT.mapsOneParticle_symm he).exists_fock χ
    refine ⟨φ, hφ.trans ?_⟩
    rw [show incl ν χ = gammaEquiv e.repr ψ from lp.ext hχ]
    exact (gammaEquiv e.repr).symm_apply_apply ψ

/-- **Proposition 8 (3), the topology**: the powers of `1 + D'` generate the topology of `V`. -/
theorem exists_fockEquiv_of_isEigenbasis (hT : IsOneParticleOperator h T)
    (he : T.IsEigenbasis e ν) :
    ∃ S : FockSpace h ≃ₗ[ℂ] FockSpace ν,
      (∀ ψ, incl ν (S ψ) = gammaEquiv e.repr (incl h ψ)) ∧
      Continuous[fockTopology h, fockTopology ν] S ∧
      Continuous[fockTopology ν, fockTopology h] S.symm :=
  exists_fockEquiv (hT.mapsOneParticle he) (hT.mapsOneParticle_symm he)

end Fock

section WhiteNoise

variable [IsBoundedBelowOne h] [IsBoundedBelowOne ν]

/-- `V_G` for `h` is mapped to `V_G` for `h'` by a unitary operator `Γ(u)`, if `u` and `u⁻¹` map the
one-particle states with finite powers of `h` and `h'` to each other. -/
theorem exists_whiteNoiseEquiv {u : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ)}
    (hu : MapsOneParticle h ν u.toLinearIsometry)
    (hu' : MapsOneParticle ν h u.symm.toLinearIsometry) :
    ∃ S : WhiteNoiseSpace h ≃ₗ[ℂ] WhiteNoiseSpace ν,
      (∀ ψ, inclG ν (S ψ) = gammaEquiv u (inclG h ψ)) ∧
      Continuous[whiteNoiseTopology h, whiteNoiseTopology ν] S ∧
      Continuous[whiteNoiseTopology ν, whiteNoiseTopology h] S.symm :=
  isStateSpace_diagonal.exists_equiv_of_intertwine isStateSpace_diagonal
    diagonalInclusion_injective diagonalInclusion_injective (gammaEquiv u) hu.exists_whiteNoise
    hu'.exists_whiteNoise

/-- **Proposition 18 (4), the states.** Let `h'` be as in the proposition, with the eigenstates
`e'ₖ` and the values `νₖ`. Then `ψ` is in `V_G` if and only if all powers of `G' = Γ(h')` are finite
on it: `∑ₙ (∏ₖ νₖ^{nₖ})²ⁱ |⟨n|Γ(u) ψ⟩|² < ∞` for every `i`. -/
theorem exists_whiteNoise_iff_of_isEigenbasis (hT : IsOneParticleOperator h T)
    (he : T.IsEigenbasis e ν) (ψ : ℓ²(ι →₀ ℕ, ℂ)) :
    (∃ φ : WhiteNoiseSpace h, inclG h φ = ψ) ↔ ∀ i : ℕ,
      ∑' n, ENNReal.ofReal (prodValue ν n ^ (2 * i)) * ‖gammaEquiv e.repr ψ n‖ₑ ^ 2 ≠ ⊤ := by
  rw [← exists_whiteNoise_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨χ, hχ⟩ := (hT.mapsOneParticle he).exists_whiteNoise φ
    exact ⟨χ, congrArg (fun z : ℓ²(κ →₀ ℕ, ℂ) => (z : (κ →₀ ℕ) → ℂ)) hχ⟩
  · rintro ⟨χ, hχ⟩
    obtain ⟨φ, hφ⟩ := (hT.mapsOneParticle_symm he).exists_whiteNoise χ
    refine ⟨φ, hφ.trans ?_⟩
    rw [show inclG ν χ = gammaEquiv e.repr ψ from lp.ext hχ]
    exact (gammaEquiv e.repr).symm_apply_apply ψ

/-- **Proposition 18 (4), the topology**: the powers of `G'` generate the topology of `V_G`. -/
theorem exists_whiteNoiseEquiv_of_isEigenbasis (hT : IsOneParticleOperator h T)
    (he : T.IsEigenbasis e ν) :
    ∃ S : WhiteNoiseSpace h ≃ₗ[ℂ] WhiteNoiseSpace ν,
      (∀ ψ, inclG ν (S ψ) = gammaEquiv e.repr (inclG h ψ)) ∧
      Continuous[whiteNoiseTopology h, whiteNoiseTopology ν] S ∧
      Continuous[whiteNoiseTopology ν, whiteNoiseTopology h] S.symm :=
  exists_whiteNoiseEquiv (hT.mapsOneParticle he) (hT.mapsOneParticle_symm he)

end WhiteNoise

end FreeField

end QuantumEnsembles
