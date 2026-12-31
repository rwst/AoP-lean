/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForPhyslib.QuantumMechanics.Operators.Laplacian
import ForMathlib.Analysis.Distribution.SchwartzSpace.Hardy
import ForMathlib.Analysis.InnerProductSpace.KatoRellich

/-!
# The Coulomb Hamiltonian is self-adjoint

Let `V` be a real inner product space of dimension `d ≥ 3`, `c > 0` and `k` real. The operator
`-c Δ - k/‖x‖` on `L²(V)` is self-adjoint on the domain of the Laplacian (Kato 1951). The proof is
the usual one: Hardy's inequality bounds the potential relative to `-c Δ` with an arbitrarily small
constant, and the Kato–Rellich theorem applies. The hydrogen atom has `d = 3`, `c = ħ²/2m` and
`k = e²/4πε₀`.

`V` is any space, so the results hold for `EuclideanSpace ℝ (Fin d)` and for Physlib's `Space d`.

## Main definitions

* `QuantumMechanics.Coulomb.potential V k`: multiplication by `-k/‖x‖`, on its maximal domain.
* `QuantumMechanics.Coulomb.hamiltonian V c k`: the operator `-c Δ - k/‖x‖`.

## Main results

* `QuantumMechanics.Coulomb.isSelfAdjoint_hamiltonian`: it is self-adjoint for `d ≥ 3`.
* `QuantumMechanics.Coulomb.domain_hamiltonian`: its domain is that of the Laplacian.
* `QuantumMechanics.Coulomb.exists_schwartz_tendsto_hamiltonian`: the Schwartz functions are a core.
* `QuantumMechanics.Coulomb.le_re_inner_hamiltonian`: for `d = 3` it is bounded below by `-k²/(4c)`.
* `QuantumMechanics.Coulomb.re_inner_negLaplacian_le`: for `d = 3` the energy bounds the kinetic
  energy, `p² ≤ 4m (H + m k²/ħ²)`.

## References

* T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*, Trans. Amer. Math.
  Soc. 70 (1951) 195–211.
-/

open MeasureTheory SchwartzMap Filter Topology MeasureTheory.L2
open scoped Laplacian InnerProductSpace LinearPMap

@[expose] public noncomputable section

namespace QuantumMechanics.Coulomb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Coulomb potential `-k / ‖x‖` on its maximal domain. -/
def potential (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (k : ℝ) :
    Lp ℂ 2 (volume : Measure V) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure V) :=
  mulOp fun x : V => -k * ‖x‖⁻¹

/-- The Coulomb potential is self-adjoint. -/
theorem isSelfAdjoint_potential (k : ℝ) : IsSelfAdjoint (potential V k) :=
  isSelfAdjoint_mulOp (by fun_prop)

/-- Schwartz functions are in the domain of the potential for `d ≥ 3`, by Hardy's inequality. -/
theorem potential_toLp (hd : 3 ≤ Module.finrank ℝ V) (k : ℝ) (f : 𝓢(V, ℂ)) :
    ∃ h : f.toLp 2 volume ∈ (potential V k).domain,
      ‖potential V k ⟨f.toLp 2 volume, h⟩‖ ^ 2 ≤ 4 * k ^ 2 * -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  obtain ⟨hi, hle⟩ := hardy_inequality hd f
  have hd' : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hd
  set a : ℝ := ((Module.finrank ℝ V : ℝ) - 2) / 2
  have ha : 1 / 2 ≤ a := by simp only [a]; linarith
  have hE := neg_integral_inner_laplacian_nonneg f
  have hi' : Integrable fun x : V => (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2 := by
    refine (hi.const_mul (a ^ 2)⁻¹).congr (.of_forall fun x => ?_)
    have : a ≠ 0 := by linarith
    field_simp
  have h4 : ∫ x : V, (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2 ≤ 4 * -∫ x, ⟪f x, Δ f x⟫_ℝ := by
    simp_rw [mul_assoc, integral_const_mul] at hle
    have h0 : 0 ≤ ∫ x : V, (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2 := integral_nonneg fun x => by positivity
    have : 1 / 4 ≤ a ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this h0]
  have hsq (x : V) : ‖((-k * ‖x‖⁻¹ : ℝ) : ℂ) * f x‖ ^ 2 = k ^ 2 * ((‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hm : MemLp (fun x : V => ((-k * ‖x‖⁻¹ : ℝ) : ℂ) * f x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2 ((hi'.const_mul (k ^ 2)).congr
      (.of_forall fun x => (hsq x).symm))
    exact (by fun_prop : Measurable fun x : V => ((-k * ‖x‖⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul
      (by fun_prop)
  have h : f.toLp 2 volume ∈ (potential V k).domain := by
    refine hm.ae_eq ?_
    filter_upwards [coeFn_toLp f two_ne_zero volume] with x hx
    rw [hx]
  refine ⟨h, ?_⟩
  rw [norm_sq_eq_integral]
  have e : ∫ x, ‖potential V k ⟨f.toLp 2 volume, h⟩ x‖ ^ 2 =
      k ^ 2 * ∫ x : V, (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp (fun x : V => -k * ‖x‖⁻¹) ⟨f.toLp 2 volume, h⟩,
      coeFn_toLp f two_ne_zero volume] with x h1 h2
    rw [← hsq, ← h2]
    exact congrArg (‖·‖ ^ 2) h1
  rw [e]
  nlinarith [sq_nonneg k]

/-- The domain of `-c Δ` is in that of the potential, and there are Schwartz functions that converge
in the graphs of both operators. -/
theorem exists_schwartz_tendsto (hd : 3 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c) (k : ℝ)
    (f : (negLaplacian V c).domain) :
    ∃ hf : (f : Lp ℂ 2 (volume : Measure V)) ∈ (potential V k).domain,
    ∃ s : ℕ → 𝓢(V, ℂ), ∃ hs : ∀ n, (s n).toLp 2 volume ∈ (potential V k).domain,
      Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 (f : Lp ℂ 2 (volume : Measure V))) ∧
      Tendsto (fun n => (-c • Δ (s n)).toLp 2 volume) atTop (𝓝 (negLaplacian V c f)) ∧
      Tendsto (fun n => potential V k ⟨_, hs n⟩) atTop (𝓝 (potential V k ⟨f, hf⟩)) := by
  obtain ⟨s, h1, h2⟩ := exists_schwartz_tendsto_negLaplacian hc f
  have hs (n) := (potential_toLp hd k (s n)).1
  set C : ℝ := 4 * k ^ 2 / c
  have hC : 0 ≤ C := by positivity
  have hb (n m : ℕ) : dist (potential V k ⟨_, hs n⟩) (potential V k ⟨_, hs m⟩) ≤
      (C + 1) * (dist ((s n).toLp 2 volume) ((s m).toLp 2 volume) +
        dist ((-c • Δ (s n)).toLp 2 volume) ((-c • Δ (s m)).toLp 2 volume)) := by
    obtain ⟨hnm, hle⟩ := potential_toLp hd k (s n - s m)
    have e0 : (s n - s m).toLp 2 volume = (s n).toLp 2 volume - (s m).toLp 2 volume :=
      (toLpCLM ℂ ℂ 2 volume).map_sub (s n) (s m)
    have e1 : potential V k ⟨_, hs n⟩ - potential V k ⟨_, hs m⟩ = potential V k ⟨_, hnm⟩ := by
      rw [← LinearPMap.map_sub]
      exact congrArg (potential V k) (Subtype.ext e0.symm)
    have e2 : (-c • Δ (s n - s m)).toLp 2 volume =
        (-c • Δ (s n)).toLp 2 volume - (-c • Δ (s m)).toLp 2 volume := by
      rw [show -c • Δ (s n - s m) = -c • Δ (s n) - -c • Δ (s m) by
        rw [← smul_sub]; congr 1; exact (LineDeriv.laplacianCLM ℝ V 𝓢(V, ℂ)).map_sub _ _]
      exact (toLpCLM ℂ ℂ 2 volume).map_sub _ _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, ← e0, ← e2]
    set A := ‖(s n - s m).toLp 2 volume‖
    set B := ‖(-c • Δ (s n - s m)).toLp 2 volume‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have h3 : c * -∫ x, ⟪(s n - s m) x, Δ (s n - s m) x⟫_ℝ ≤ A * B := by
      rw [← re_inner_toLp_neg_smul_laplacian]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h4 : ‖potential V k ⟨_, hnm⟩‖ ^ 2 ≤ C * (A * B) := by
      refine hle.trans ?_
      calc _ = C * (c * -∫ x, ⟪(s n - s m) x, Δ (s n - s m) x⟫_ℝ) := by simp only [C]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hC
    refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
    nlinarith [mul_nonneg hA hB, mul_nonneg hC (mul_nonneg hA hB), sq_nonneg (A - B),
      mul_nonneg (mul_nonneg hC hC) (mul_nonneg hA hB), sq_nonneg A, sq_nonneg B,
      mul_nonneg hC (sq_nonneg (A + B)), mul_nonneg (mul_nonneg hC hC) (sq_nonneg (A + B))]
  have hcau : CauchySeq fun n => potential V k ⟨_, hs n⟩ := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have t1 := cauchySeq_iff_tendsto_dist_atTop_0.1 h1.cauchySeq
    have t2 := cauchySeq_iff_tendsto_dist_atTop_0.1 h2.cauchySeq
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => hb p.1 p.2) ?_
    simpa using (t1.add t2).const_mul (C + 1)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have hcl : (potential V k).IsClosed := by
    rw [← LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_potential k)]
    exact LinearPMap.adjoint_isClosed (isSelfAdjoint_potential k).dense_domain
  have hmem : ((f : Lp ℂ 2 (volume : Measure V)), y) ∈ (potential V k).graph :=
    IsClosed.mem_of_tendsto hcl (h1.prodMk_nhds hy) (.of_forall fun n =>
      (potential V k).mem_graph ⟨_, hs n⟩)
  obtain ⟨w, e1, e2⟩ := (LinearPMap.mem_graph_iff _).1 hmem
  have hf : (f : Lp ℂ 2 (volume : Measure V)) ∈ (potential V k).domain := by
    have h := w.2; rwa [e1] at h
  refine ⟨hf, s, hs, h1, h2, ?_⟩
  have : potential V k ⟨f, hf⟩ = y := (congrArg (potential V k) (Subtype.ext e1.symm)).trans e2
  rwa [this]

/-- The potential is bounded relative to `-c Δ`: `‖(k/‖x‖) f‖² ≤ (4k²/c) ‖f‖ ‖c Δ f‖`. -/
theorem norm_sq_potential_le (hd : 3 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c) (k : ℝ)
    (f : (negLaplacian V c).domain)
    (hf : (f : Lp ℂ 2 (volume : Measure V)) ∈ (potential V k).domain) :
    ‖potential V k ⟨f, hf⟩‖ ^ 2 ≤
      4 * k ^ 2 / c * (‖(f : Lp ℂ 2 (volume : Measure V))‖ * ‖negLaplacian V c f‖) := by
  obtain ⟨_, s, hs, h1, h2, h3⟩ := exists_schwartz_tendsto hd hc k f
  refine le_of_tendsto_of_tendsto' (h3.norm.pow 2) ((h1.norm.mul h2.norm).const_mul _) fun n => ?_
  refine (potential_toLp hd k (s n)).2.trans ?_
  have h3 : c * -∫ x, ⟪s n x, Δ (s n) x⟫_ℝ ≤ _ :=
    (re_inner_toLp_neg_smul_laplacian c (s n)).symm.le.trans
      ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  calc _ = 4 * k ^ 2 / c * (c * -∫ x, ⟪s n x, Δ (s n) x⟫_ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The Hamiltonian `-c Δ - k/‖x‖`. -/
def hamiltonian (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (c k : ℝ) :
    Lp ℂ 2 (volume : Measure V) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure V) :=
  negLaplacian V c + potential V k

lemma domain_hamiltonian_le {c k : ℝ} : (hamiltonian V c k).domain ≤ (negLaplacian V c).domain :=
  inf_le_left

/-- The domain of the Hamiltonian is that of the Laplacian. -/
theorem domain_hamiltonian (hd : 3 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    (hamiltonian V c k).domain = (negLaplacian V c).domain :=
  inf_eq_left.2 fun x hx => (exists_schwartz_tendsto hd hc k ⟨x, hx⟩).1

/-- **Kato's theorem for the Coulomb potential**, in every dimension `d ≥ 3`: `-c Δ - k/‖x‖` is
self-adjoint on the domain of the Laplacian. -/
theorem isSelfAdjoint_hamiltonian (hd : 3 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    IsSelfAdjoint (hamiltonian V c k) := by
  refine (isSelfAdjoint_negLaplacian c).add_of_relativeBound
    (isSelfAdjoint_potential k).isFormalAdjoint
    (a := 4 * k ^ 2 / c) (b := 1 / 2) (fun x hx => (exists_schwartz_tendsto hd hc k ⟨x, hx⟩).1)
    (fun x => ?_) (by norm_num)
  refine le_of_sq_le_sq ((norm_sq_potential_le hd hc k x _).trans ?_) (by positivity)
  have : 0 ≤ 4 * k ^ 2 / c := by positivity
  nlinarith [sq_nonneg (4 * k ^ 2 / c * ‖(x : Lp ℂ 2 (volume : Measure V))‖),
    sq_nonneg ‖negLaplacian V c x‖]

/-- The Schwartz functions are a core of the Hamiltonian. -/
theorem exists_schwartz_tendsto_hamiltonian (hd : 3 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c)
    (k : ℝ) (f : (hamiltonian V c k).domain) :
    ∃ s : ℕ → 𝓢(V, ℂ), ∃ hs : ∀ n, (s n).toLp 2 volume ∈ (hamiltonian V c k).domain,
      Tendsto (fun n => (s n).toLp 2 volume) atTop (𝓝 (f : Lp ℂ 2 (volume : Measure V))) ∧
      Tendsto (fun n => (-c • Δ (s n)).toLp 2 volume) atTop
        (𝓝 (negLaplacian V c ⟨f, domain_hamiltonian_le f.2⟩)) ∧
      Tendsto (fun n => hamiltonian V c k ⟨_, hs n⟩) atTop (𝓝 (hamiltonian V c k f)) := by
  have hf : (f : Lp ℂ 2 (volume : Measure V)) ∈ (negLaplacian V c).domain :=
    domain_hamiltonian_le f.2
  obtain ⟨_, s, hs, h1, h2, h3⟩ := exists_schwartz_tendsto hd hc k ⟨f, hf⟩
  refine ⟨s, fun n => ⟨(negLaplacian_toLp c (s n)).1, hs n⟩, h1, h2, ?_⟩
  have := h2.add h3
  refine this.congr fun n => ?_
  rw [← (negLaplacian_toLp c (s n)).2]
  rfl

private lemma form_bounds (hd : Module.finrank ℝ V = 3) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (f : (hamiltonian V c k).domain) :
    -(k ^ 2 / (4 * c)) * ‖(f : Lp ℂ 2 (volume : Measure V))‖ ^ 2 ≤
      RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)), hamiltonian V c k f⟫_ℂ ∧
    RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)),
        negLaplacian V c ⟨f, domain_hamiltonian_le f.2⟩⟫_ℂ ≤
      2 * (RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)), hamiltonian V c k f⟫_ℂ +
        k ^ 2 / (2 * c) * ‖(f : Lp ℂ 2 (volume : Measure V))‖ ^ 2) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := exists_schwartz_tendsto_hamiltonian hd.ge hc k f
  -- the energy of a Schwartz function
  have hen (n) : RCLike.re ⟪(s n).toLp 2 volume, hamiltonian V c k ⟨_, hs n⟩⟫_ℂ =
      c * (-∫ x, ⟪s n x, Δ (s n) x⟫_ℝ) - k * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2 := by
    have e : hamiltonian V c k ⟨_, hs n⟩ =
        (-c • Δ (s n)).toLp 2 volume + potential V k ⟨_, (hs n).2⟩ := by
      rw [← (negLaplacian_toLp c (s n)).2]; rfl
    rw [e, inner_add_right, map_add, re_inner_toLp_neg_smul_laplacian, sub_eq_add_neg, ← neg_mul,
      ← integral_const_mul, inner_def, ← integral_re (integrable_inner _ _)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp (fun x : V => -k * ‖x‖⁻¹) ⟨_, (hs n).2⟩,
      coeFn_toLp (s n) two_ne_zero volume] with x a1 a2
    have a1' : potential V k ⟨_, (hs n).2⟩ x = ((-k * ‖x‖⁻¹ : ℝ) : ℂ) * (s n) x := by
      rw [← a2]; exact a1
    rw [a1', a2, ← smul_eq_mul, inner_smul_right]
    refine (Complex.re_ofReal_mul _ _).trans ?_
    rw [mul_assoc]
    congr 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hform (n) {a : ℝ} (ha : 0 ≤ a) : 2 * a * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2 ≤
      (-∫ x, ⟪s n x, Δ (s n) x⟫_ℝ) + a ^ 2 * ‖(s n).toLp 2 volume‖ ^ 2 := by
    have h := (integral_inv_norm_mul_norm_sq_le (by omega) (s n) ha).2
    rw [norm_sq_toLp]
    refine le_trans (le_of_eq ?_) h
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hd]; push_cast; ring
  have t1 := h1.norm.pow 2
  have t3 := (RCLike.continuous_re.tendsto _).comp (h1.inner h3 (𝕜 := ℂ))
  have t2 := (RCLike.continuous_re.tendsto _).comp (h1.inner h2 (𝕜 := ℂ))
  constructor
  · refine le_of_tendsto_of_tendsto' (t1.const_mul _) t3 fun n => ?_
    rw [Function.comp_apply, hen]
    have h := mul_le_mul_of_nonneg_left (hform n (a := k / (2 * c)) (by positivity)) hc.le
    have e1 : c * (2 * (k / (2 * c)) * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2) =
      k * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2 := by field_simp
    have e2 (y : ℝ) : c * ((k / (2 * c)) ^ 2 * y) = k ^ 2 / (4 * c) * y := by field_simp; ring
    rw [e1, mul_add, e2] at h
    linarith
  · refine le_of_tendsto_of_tendsto' t2 ((t3.add (t1.const_mul _)).const_mul 2) fun n => ?_
    rw [Function.comp_apply, Function.comp_apply, hen, re_inner_toLp_neg_smul_laplacian]
    have h := mul_le_mul_of_nonneg_left (hform n (a := k / c) (by positivity)) hc.le
    have e1 : c * (2 * (k / c) * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2) =
      2 * (k * ∫ x : V, ‖x‖⁻¹ * ‖s n x‖ ^ 2) := by field_simp
    have e2 (y : ℝ) : c * ((k / c) ^ 2 * y) = 2 * (k ^ 2 / (2 * c) * y) := by field_simp
    rw [e1, mul_add, e2] at h
    linarith

/-- **The energy is bounded below**, `d = 3`: `-c Δ - k/‖x‖ ≥ -k²/(4c)` on the whole domain. For
`c = ħ²/2m` the bound is the energy `-m k²/(2ħ²)` of the ground state. -/
theorem le_re_inner_hamiltonian (hd : Module.finrank ℝ V = 3) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (f : (hamiltonian V c k).domain) :
    -(k ^ 2 / (4 * c)) * ‖(f : Lp ℂ 2 (volume : Measure V))‖ ^ 2 ≤
      RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)), hamiltonian V c k f⟫_ℂ :=
  (form_bounds hd hc hk f).1

/-- **The energy bounds the kinetic energy**, `d = 3`: `-c Δ ≤ 2 (H + k²/(2c))` on the whole domain
of `H = -c Δ - k/‖x‖`. For `c = ħ²/2m` and `E = m k²/ħ²` this is `p² ≤ 4m (H + E)`. -/
theorem re_inner_negLaplacian_le (hd : Module.finrank ℝ V = 3) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (f : (hamiltonian V c k).domain) :
    RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)),
        negLaplacian V c ⟨f, domain_hamiltonian_le f.2⟩⟫_ℂ ≤
      2 * (RCLike.re ⟪(f : Lp ℂ 2 (volume : Measure V)), hamiltonian V c k f⟫_ℂ +
        k ^ 2 / (2 * c) * ‖(f : Lp ℂ 2 (volume : Measure V))‖ ^ 2) :=
  (form_bounds hd hc hk f).2

end QuantumMechanics.Coulomb
