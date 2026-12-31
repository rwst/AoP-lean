/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

/-
Unitary evolution as infinitesimal projective processes: limits over subdivisions.
Technical brief by G. Carcassi for the Assumptions of Physics collaboration,
https://assumptionsofphysics.org/resources/briefs

DR-PROJ defines `Φ t` as `lim (Ψ (t / n))ⁿ`. With that reading, composition for durations of
irrational ratio does not follow: a common step `τ` gives blocks `Ψ τ ^ k` that are not of the form
`(Ψ (t / k))ᵏ`. The brief says that the limiting evolution "depends only on elapsed time" and that
composition follows "by taking common refinements". Here the limit is taken over every subdivision
of `[0, t]` whose longest step tends to zero, not only over the equal ones; `Φ 0 = 1` is the empty
product. Setting as in `InfiniteDimensional`.

* `subdivProd`  the ordered product `Ψ τₖ ∘ ⋯ ∘ Ψ τ₁` over a subdivision `[τ₁, …, τₖ]`;
* `IsSubdivisionLimit`  `Φ t ρ` is the trace-norm limit of these products as the mesh tends to
  zero, for every `t ≥ 0`;
* `IsSubdivisionLimit.map_zero`, `IsSubdivisionLimit.tendsto_iterate`  `Φ 0 = 1`, and the equal
  subdivisions give the limit of DR-PROJ;
* `IsSubdivisionLimit.map_add`  **composition from subdivisions**: `Φ (s + t) = Φ s ∘ Φ t` for
  all `s, t ≥ 0`, since a subdivision of `[0, t]` followed by one of `[0, s]` is one of
  `[0, s + t]`, and the steps contract the trace norm;
* `traceENorm_subdivProd_laplaceResolvent_sub_le`  for a bounded generator `K`, the product of
  resolvents over a subdivision is within `80 ‖K‖² ∑ τᵢ²` of the unitary evolution (eq. (14) and
  telescoping);
* `isSubdivisionLimit_cutoffResolvent`  **subdivisions of the cutoff resolvents**: the products
  of the cutoff resolvents (23) over subdivisions converge to `V t ρ V t†`. On a density operator
  supported in `P_m` every step of length at most `δ` is the resolvent of the fixed bounded group
  `W_m` and keeps the support, so the error is at most `80 ‖H_m‖² t δ`; contraction extends the
  limit to every density operator;
* `IsSubdivisionProjectiveLimit`, `DrProjSub`  DR-PROJ with the limit over subdivisions, for both
  prediction and reconstruction;
* `DrProjSub.isEvolution`  DR-PROJ in this form gives the whole evolution structure
  `IsEvolution`, with no extra clause;
* `drUnit_iff_drProjSub`  **Theorem 18** in any dimension, possibly unbounded generator, with no
  assumption beyond QST:H: DR-UNIT ⇔ DR-PROJ.
-/

public import UnitaryProjectiveEvolution.UnboundedResolvent

@[expose] public noncomputable section

namespace UnitaryProjectiveEvolution.InfiniteDimensional

open Filter Set QuantumMechanics QuantumMechanics.Wigner SchroedingerEvolution.InfiniteDimensional
  PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
      PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure
open scoped Topology ENNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## Products over subdivisions -/

/-- The ordered product `Ψ τₖ ∘ ⋯ ∘ Ψ τ₁` over a subdivision `[τ₁, …, τₖ]`; `τ₁` acts first. -/
def subdivProd (Ψ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E) (l : List ℝ) (ρ : E →L[ℂ] E) : E →L[ℂ] E :=
  l.foldl (fun σ τ => Ψ τ σ) ρ

variable {Ψ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E}

omit [CompleteSpace E] in
@[simp] lemma subdivProd_nil (ρ : E →L[ℂ] E) : subdivProd Ψ [] ρ = ρ := rfl

omit [CompleteSpace E] in
@[simp] lemma subdivProd_cons (τ : ℝ) (l : List ℝ) (ρ : E →L[ℂ] E) :
    subdivProd Ψ (τ :: l) ρ = subdivProd Ψ l (Ψ τ ρ) := rfl

omit [CompleteSpace E] in
lemma subdivProd_append (l₁ l₂ : List ℝ) (ρ : E →L[ℂ] E) :
    subdivProd Ψ (l₁ ++ l₂) ρ = subdivProd Ψ l₂ (subdivProd Ψ l₁ ρ) :=
  List.foldl_append ..

omit [CompleteSpace E] in
lemma subdivProd_replicate (n : ℕ) (τ : ℝ) (ρ : E →L[ℂ] E) :
    subdivProd Ψ (List.replicate n τ) ρ = (Ψ τ)^[n] ρ := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, subdivProd_cons, ih, Function.iterate_succ_apply]

/-- `l` is a subdivision of `[0, t]` with steps in `(0, δ]`. -/
def IsSubdivision (t δ : ℝ) (l : List ℝ) : Prop :=
  (∀ τ ∈ l, 0 < τ ∧ τ ≤ δ) ∧ l.sum = t

lemma IsSubdivision.append {s t δ : ℝ} {l₁ l₂ : List ℝ} (h₁ : IsSubdivision t δ l₁)
    (h₂ : IsSubdivision s δ l₂) : IsSubdivision (s + t) δ (l₁ ++ l₂) :=
  ⟨fun τ hτ => (List.mem_append.mp hτ).elim (h₁.1 τ) (h₂.1 τ), by
    rw [List.sum_append, h₁.2, h₂.2, add_comm]⟩

lemma IsSubdivision.mono {t δ δ' : ℝ} {l : List ℝ} (h : IsSubdivision t δ l) (hδ : δ ≤ δ') :
    IsSubdivision t δ' l :=
  ⟨fun τ hτ => ⟨(h.1 τ hτ).1, (h.1 τ hτ).2.trans hδ⟩, h.2⟩

/-- For large `n`, the equal subdivision into `n` steps has mesh at most `δ`. -/
lemma eventually_isSubdivision_replicate {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, IsSubdivision t δ (List.replicate n (t / n)) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat t)).2 δ hδ] with n hn hlt
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hτ]
    exact ⟨div_pos ht (Nat.cast_pos.mpr hn), hlt.le⟩
  · rw [List.sum_replicate, nsmul_eq_mul]
    field_simp

/-- Every `t ≥ 0` has subdivisions of every mesh. -/
lemma exists_isSubdivision {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) : ∃ l, IsSubdivision t δ l := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
  · obtain ⟨n, hn⟩ := (eventually_isSubdivision_replicate ht hδ).exists
    exact ⟨_, hn⟩

/-- The sum of the squared steps is at most the mesh times the length. -/
lemma sum_sq_le_mul_sum {δ : ℝ} {l : List ℝ} (hl : ∀ τ ∈ l, 0 < τ ∧ τ ≤ δ) :
    (l.map (· ^ 2)).sum ≤ δ * l.sum := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    have hτ := hl τ List.mem_cons_self
    have h := ih fun σ hσ => hl σ (List.mem_cons_of_mem τ hσ)
    simp only [List.map_cons, List.sum_cons]
    nlinarith [hτ.1, hτ.2]

section Steps

variable (hD : ∀ τ > 0, ∀ ρ, IsDensityOperator ρ → IsDensityOperator (Ψ τ ρ))
include hD

lemma isDensityOperator_subdivProd {l : List ℝ} (hl : ∀ τ ∈ l, 0 < τ) {ρ : E →L[ℂ] E}
    (hρ : IsDensityOperator ρ) : IsDensityOperator (subdivProd Ψ l ρ) := by
  induction l generalizing ρ with
  | nil => exact hρ
  | cons τ l ih =>
    exact ih (fun σ hσ => hl σ (List.mem_cons_of_mem τ hσ)) (hD τ (hl τ List.mem_cons_self) ρ hρ)

/-- A product of affine steps that keep density operators contracts the trace norm. -/
lemma traceENorm_subdivProd_sub_le (hA : ∀ τ > 0, AffineOnDensityOperators (Ψ τ)) {l : List ℝ}
    (hl : ∀ τ ∈ l, 0 < τ) {ρ σ : E →L[ℂ] E} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) :
    traceENorm (subdivProd Ψ l ρ - subdivProd Ψ l σ) ≤ traceENorm (ρ - σ) := by
  induction l generalizing ρ σ with
  | nil => exact le_rfl
  | cons τ l ih =>
    have hτ := hl τ List.mem_cons_self
    exact (ih (fun σ hσ => hl σ (List.mem_cons_of_mem τ hσ)) (hD τ hτ ρ hρ) (hD τ hτ σ hσ)).trans
      ((hA τ hτ).traceENorm_sub_le (hD τ hτ) hρ hσ)

end Steps

/-! ## Limits over subdivisions -/

/-- `Φ t ρ` is the trace-norm limit of the products of `Ψ` over the subdivisions of `[0, t]`, as
the longest step tends to zero, for every `t ≥ 0` and every density operator `ρ`. For `t = 0` the
only subdivision is empty, so `Φ 0 = 1`. -/
def IsSubdivisionLimit (Φ Ψ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∀ t ≥ 0, ∀ ρ, IsDensityOperator ρ → ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ l, IsSubdivision t δ l →
    traceENorm (subdivProd Ψ l ρ - Φ t ρ) < ENNReal.ofReal ε

/-- Operators closer than every `ε > 0` in trace norm are equal. -/
lemma eq_of_forall_traceENorm_lt {A B : E →L[ℂ] E}
    (h : ∀ ε : ℝ, 0 < ε → traceENorm (A - B) < ENNReal.ofReal ε) : A = B := by
  have h0 : traceENorm (A - B) = 0 := by
    by_contra hne
    have hfin : traceENorm (A - B) ≠ ⊤ := ne_top_of_lt (h 1 one_pos)
    have h1 := h _ (ENNReal.toReal_pos hne hfin)
    rw [ENNReal.ofReal_toReal hfin] at h1
    exact lt_irrefl _ h1
  refine eq_of_tendsto_traceENorm (l := (atTop : Filter ℕ)) (f := fun _ => A) ?_ ?_
  · simp
  · simp [h0]

variable {Φ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E}

/-- `Φ 0 = 1`: the empty subdivision. -/
theorem IsSubdivisionLimit.map_zero (h : IsSubdivisionLimit Φ Ψ) {ρ : E →L[ℂ] E}
    (hρ : IsDensityOperator ρ) : Φ 0 ρ = ρ := by
  refine (eq_of_forall_traceENorm_lt fun ε hε => ?_).symm
  obtain ⟨δ, -, hδ⟩ := h 0 le_rfl ρ hρ ε hε
  simpa using hδ [] ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩

/-- The equal subdivisions give the limit of DR-PROJ: `(Ψ (t / n))ⁿ ρ → Φ t ρ`. -/
theorem IsSubdivisionLimit.tendsto_iterate (h : IsSubdivisionLimit Φ Ψ) {t : ℝ} (ht : 0 < t)
    {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) :
    Tendsto (fun n : ℕ => traceENorm ((Ψ (t / n))^[n] ρ - Φ t ρ)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨δ, hδ, hl⟩ := h t ht.le ρ hρ r (ENNReal.ofReal_pos.mp hr)
  filter_upwards [eventually_isSubdivision_replicate ht hδ] with n hn
  rw [← subdivProd_replicate]
  exact (hl _ hn).le.trans hrε.le

section Contraction

variable (hD : ∀ τ > 0, ∀ ρ, IsDensityOperator ρ → IsDensityOperator (Ψ τ ρ))
include hD

/-- A limit over subdivisions keeps density operators. -/
theorem IsSubdivisionLimit.isDensityOperator (h : IsSubdivisionLimit Φ Ψ) {t : ℝ} (ht : 0 ≤ t)
    {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) : IsDensityOperator (Φ t ρ) := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [h.map_zero hρ]
  · exact isDensityOperator_of_tendsto_traceENorm ((eventually_gt_atTop 0).mono fun n hn =>
      isDensityOperator_iterate (hD _ (div_pos ht (Nat.cast_pos.mpr hn))) n hρ)
      (h.tendsto_iterate ht hρ)

/-- **Composition from subdivisions** (P1): `Φ (s + t) = Φ s ∘ Φ t` for all `s, t ≥ 0`. A
subdivision of `[0, t]` followed by one of `[0, s]` is a subdivision of `[0, s + t]`, and the
products over subdivisions of `[0, s]` contract the trace norm. -/
theorem IsSubdivisionLimit.map_add (hA : ∀ τ > 0, AffineOnDensityOperators (Ψ τ))
    (h : IsSubdivisionLimit Φ Ψ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {ρ : E →L[ℂ] E}
    (hρ : IsDensityOperator ρ) : Φ (s + t) ρ = Φ s (Φ t ρ) := by
  have hσ := h.isDensityOperator hD ht hρ
  refine eq_of_forall_traceENorm_lt fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := h (s + t) (add_nonneg hs ht) ρ hρ _ hε3
  obtain ⟨δ₂, hδ₂, h₂⟩ := h t ht ρ hρ _ hε3
  obtain ⟨δ₃, hδ₃, h₃⟩ := h s hs (Φ t ρ) hσ _ hε3
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  obtain ⟨lt, hlt⟩ := exists_isSubdivision ht hδ
  obtain ⟨ls, hls⟩ := exists_isSubdivision hs hδ
  have hpos : ∀ τ ∈ ls, 0 < τ := fun τ hτ => (hls.1 τ hτ).1
  have hlt' : traceENorm (subdivProd Ψ lt ρ - Φ t ρ) < ENNReal.ofReal (ε / 3) :=
    h₂ lt (hlt.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hls' : traceENorm (subdivProd Ψ ls (Φ t ρ) - Φ s (Φ t ρ)) < ENNReal.ofReal (ε / 3) :=
    h₃ ls (hls.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have hall : traceENorm (subdivProd Ψ (lt ++ ls) ρ - Φ (s + t) ρ) < ENNReal.ofReal (ε / 3) :=
    h₁ _ ((hlt.append hls).mono (min_le_left _ _))
  rw [subdivProd_append] at hall
  calc traceENorm (Φ (s + t) ρ - Φ s (Φ t ρ))
      ≤ traceENorm (Φ (s + t) ρ - subdivProd Ψ ls (subdivProd Ψ lt ρ)) +
        (traceENorm (subdivProd Ψ ls (subdivProd Ψ lt ρ) - subdivProd Ψ ls (Φ t ρ)) +
          traceENorm (subdivProd Ψ ls (Φ t ρ) - Φ s (Φ t ρ))) :=
        (traceENorm_sub_le _ _ _).trans (add_le_add le_rfl (traceENorm_sub_le _ _ _))
    _ < ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
        rw [traceENorm_sub_comm] at hall
        have hmid := (traceENorm_subdivProd_sub_le hD hA hpos
          (isDensityOperator_subdivProd hD (fun τ hτ => (hlt.1 τ hτ).1) hρ) hσ).trans hlt'.le
        exact ENNReal.add_lt_add hall (ENNReal.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmid) hmid hls')
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
        congr 1
        ring

end Contraction

/-! ## Subdivisions of the cutoff resolvents -/

/-- **Eq. (14) along a subdivision**: for a bounded generator `K`, the product of the resolvents
`(1 - τᵢ L)⁻¹` is within `80 ‖K‖² ∑ τᵢ²` of the unitary evolution over `∑ τᵢ`. -/
theorem traceENorm_subdivProd_laplaceResolvent_sub_le (W : UnitaryOneParameterGroup E)
    {l : List ℝ} (hl : ∀ τ ∈ l, 0 ≤ τ) {ρ : E →L[ℂ] E} (hρ : IsDensityOperator ρ) :
    traceENorm (subdivProd (fun τ => ⇑(laplaceResolvent W τ)) l ρ - unitaryChannel W l.sum ρ) ≤
      ENNReal.ofReal (80 * ‖W.generator‖ ^ 2 * (l.map (· ^ 2)).sum) := by
  induction l generalizing ρ with
  | nil => simp [unitaryChannel_zero]
  | cons τ l ih =>
    have hτ := hl τ List.mem_cons_self
    have hρ' := isDensityOperator_laplaceResolvent W τ hρ
    have ih' := ih (fun σ hσ => hl σ (List.mem_cons_of_mem τ hσ)) hρ'
    have hstep := traceENorm_laplaceResolvent_sub_unitaryChannel_le W hτ hρ
    have hsq : 0 ≤ (l.map (· ^ 2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        positivity
    simp only [subdivProd_cons, List.sum_cons, List.map_cons]
    rw [add_comm τ, unitaryChannel_add]
    calc traceENorm (subdivProd (fun τ => ⇑(laplaceResolvent W τ)) l (laplaceResolvent W τ ρ) -
          unitaryChannel W l.sum (unitaryChannel W τ ρ))
        ≤ traceENorm (subdivProd (fun τ => ⇑(laplaceResolvent W τ)) l (laplaceResolvent W τ ρ) -
            unitaryChannel W l.sum (laplaceResolvent W τ ρ)) +
          traceENorm (unitaryChannel W l.sum (laplaceResolvent W τ ρ) -
            unitaryChannel W l.sum (unitaryChannel W τ ρ)) := traceENorm_sub_le _ _ _
      _ ≤ ENNReal.ofReal (80 * ‖W.generator‖ ^ 2 * (l.map (· ^ 2)).sum) +
          ENNReal.ofReal (80 * ‖W.generator‖ ^ 2 * τ ^ 2) := by
          gcongr
          rw [← unitaryChannel_sub]
          exact (traceENorm_unitaryChannel_le W _ _).trans hstep
      _ = ENNReal.ofReal (80 * ‖W.generator‖ ^ 2 * (τ ^ 2 + (l.map (· ^ 2)).sum)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

variable (μS : WOTSpectralMeasure ℝ E) {M : ℝ → ℝ}

/-- On a density operator supported in `P_m`, every product of cutoff resolvents with steps at
levels `M τ ≥ m` is the product of the resolvents of the fixed bounded group `W_m`. -/
lemma subdivProd_cutoffResolvent_eq {m : ℝ} {l : List ℝ} (hl : ∀ τ ∈ l, m ≤ M τ)
    {ρ : E →L[ℂ] E} (hρ : IsSelfAdjoint ρ) (hP : spectralCutoffProj μS m * ρ = ρ) :
    subdivProd (cutoffResolvent μS M) l ρ =
      subdivProd (fun τ => ⇑(laplaceResolvent (cutoffGroup μS m) τ)) l ρ := by
  induction l generalizing ρ with
  | nil => rw [subdivProd_nil, subdivProd_nil]
  | cons τ l ih =>
    have hτ := hl τ List.mem_cons_self
    have heq : cutoffResolvent μS M τ ρ = laplaceResolvent (cutoffGroup μS m) τ ρ := by
      rw [cutoffResolvent, cutoffGroupAt]
      exact laplaceResolvent_cutoffGroup_eq μS hτ hρ hP τ
    simp only [subdivProd_cons]
    rw [heq]
    exact ih (fun σ hσ => hl σ (List.mem_cons_of_mem τ hσ))
      (isSelfAdjoint_laplaceResolvent _ τ hρ) (mul_laplaceResolvent_cutoffGroup μS hP τ)

/-- **Subdivisions of the cutoff resolvents** (P2): for every cutoff level of eq. (22), the
products of the cutoff resolvents over subdivisions of `[0, t]` converge in trace norm to
`V t ρ V t†` as the mesh tends to zero. -/
theorem isSubdivisionLimit_cutoffResolvent (hM : IsCutoffLevel M)
    {V : StronglyContinuousUnitaryGroup E} (hV : ∀ t, V t = expGroup μS t) :
    IsSubdivisionLimit (fun t ρ => V t * ρ * star (V t)) (cutoffResolvent μS M) := by
  intro t ht ρ hρ ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, σ, hσ, hPσ, hd⟩ := exists_isDensityOperator_mul_eq
    (isStarProjection_spectralCutoffProj μS) (tendsto_spectralCutoffProj_apply μS) hρ hε3
  -- steps short enough are at levels `M τ ≥ m`
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hM.tendsto_atTop.eventually (eventually_ge_atTop m))
  set K := ‖(cutoffGroup μS m).generator‖
  set δ := min (u / 2) (ε / 3 / (80 * (K ^ 2 + 1) * (t + 1)))
  have hδ : 0 < δ := lt_min (half_pos hu) (by positivity)
  refine ⟨δ, hδ, fun l hl => ?_⟩
  have hpos : ∀ τ ∈ l, 0 < τ := fun τ hτ => (hl.1 τ hτ).1
  have hD : ∀ τ > 0, ∀ ρ, IsDensityOperator ρ → IsDensityOperator (cutoffResolvent μS M τ ρ) :=
    fun τ _ ρ hρ => isDensityOperator_laplaceResolvent _ τ hρ
  have hA : ∀ τ > 0, AffineOnDensityOperators (cutoffResolvent μS M τ) := fun τ _ =>
    (isStateAdaptiveProjective_laplaceResolvent _ τ).affine
  -- on the core
  have hlev : ∀ τ ∈ l, m ≤ M τ := fun τ hτ =>
    hsub ⟨(hl.1 τ hτ).1, ((hl.1 τ hτ).2.trans (min_le_left _ _)).trans_lt (half_lt_self hu)⟩
  have hcore : traceENorm (subdivProd (cutoffResolvent μS M) l σ - V t * σ * star (V t)) ≤
      ENNReal.ofReal (ε / 3) := by
    rw [subdivProd_cutoffResolvent_eq μS hlev hσ.isSelfAdjoint hPσ,
      show V t * σ * star (V t) = V.conj t σ from rfl,
      conj_eq_unitaryChannel μS hV hσ.isSelfAdjoint hPσ, ← hl.2]
    refine (traceENorm_subdivProd_laplaceResolvent_sub_le _ (fun τ hτ => (hpos τ hτ).le)
      hσ).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := sum_sq_le_mul_sum hl.1
    have h2 : δ * t ≤ ε / 3 / (80 * (K ^ 2 + 1) * (t + 1)) * (t + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) ht (by positivity)
    have h3 : ε / 3 / (80 * (K ^ 2 + 1) * (t + 1)) * (t + 1) * (80 * K ^ 2) ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg K]
    rw [hl.2] at h1
    calc 80 * K ^ 2 * (l.map (· ^ 2)).sum ≤ 80 * K ^ 2 * (δ * t) := by gcongr
      _ ≤ 80 * K ^ 2 * (ε / 3 / (80 * (K ^ 2 + 1) * (t + 1)) * (t + 1)) := by gcongr
      _ ≤ ε / 3 := by linarith
  -- contraction extends the limit
  calc traceENorm (subdivProd (cutoffResolvent μS M) l ρ - V t * ρ * star (V t))
      ≤ traceENorm (subdivProd (cutoffResolvent μS M) l ρ - subdivProd (cutoffResolvent μS M) l σ) +
        (traceENorm (subdivProd (cutoffResolvent μS M) l σ - V t * σ * star (V t)) +
          traceENorm (V t * σ * star (V t) - V t * ρ * star (V t))) :=
        (traceENorm_sub_le _ _ _).trans (add_le_add le_rfl (traceENorm_sub_le _ _ _))
    _ < ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
        have hlast : traceENorm (V t * σ * star (V t) - V t * ρ * star (V t)) ≤
            ENNReal.ofReal (ε / 3) := by
          change traceENorm (V.conj t σ - V.conj t ρ) ≤ _
          rw [V.conj_sub]
          exact (V.traceENorm_conj_le t _).trans (by rw [traceENorm_sub_comm]; exact hd.le)
        have hc := add_le_add hcore hlast
        exact ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
            ENNReal.ofReal_ne_top⟩) hc)
          (lt_of_le_of_lt (traceENorm_subdivProd_sub_le hD hA hpos hρ hσ) hd) hc
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
        congr 1
        ring

/-! ## DR-PROJ with limits over subdivisions -/

/-- `Φ` is the limit of the infinitesimal state-adaptive projective process `Ψ` over subdivisions,
with perfect prediction: `IsProjectiveLimit` with the limit over every subdivision of `[0, t]`,
`t ≥ 0`, in place of the equal subdivisions of `[0, t]`, `t > 0`. -/
structure IsSubdivisionProjectiveLimit (Φ Ψ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop where
  stateAdaptive : ∀ τ > 0, IsStateAdaptiveProjective (Ψ τ)
  infinitesimal : ∃ D : Set (E →L[ℂ] E), (∀ ρ ∈ D, IsDensityOperator ρ) ∧
    (∀ ρ, IsDensityOperator ρ → ∀ ε : ℝ, 0 < ε → ∃ σ ∈ D, traceENorm (ρ - σ) < ENNReal.ofReal ε) ∧
    ∀ ρ ∈ D, ∃ Lρ : E →L[ℂ] E,
      Tendsto (fun τ : ℝ => traceENorm (τ⁻¹ • (Ψ τ ρ - ρ) - Lρ)) (𝓝[>] 0) (𝓝 0)
  subdivision : IsSubdivisionLimit Φ Ψ
  prediction : ∀ t > 0, PerfectPrediction Ψ t

/-- **DR-PROJ**, with the limits over subdivisions: prediction and reconstruction as in `DrProj`. -/
def DrProjSub (Φ : ℝ → (E →L[ℂ] E) → E →L[ℂ] E) : Prop :=
  ∃ Ψ, IsSubdivisionProjectiveLimit Φ Ψ ∧ ∃ Φ' Ψ', IsSubdivisionProjectiveLimit Φ' Ψ' ∧
    ∀ t > 0, ∀ P, IsPure P → Φ' t (Φ t P) = P ∧ Φ t (Φ' t P) = P

lemma IsSubdivisionProjectiveLimit.isProjectiveLimit (h : IsSubdivisionProjectiveLimit Φ Ψ) :
    IsProjectiveLimit Φ Ψ where
  stateAdaptive := h.stateAdaptive
  infinitesimal := h.infinitesimal
  tendsto _ ht _ hρ := h.subdivision.tendsto_iterate ht hρ
  prediction := h.prediction

lemma DrProjSub.drProj (h : DrProjSub Φ) : DrProj Φ :=
  let ⟨Ψ, hΨ, Φ', Ψ', hΨ', hinv⟩ := h
  ⟨Ψ, hΨ.isProjectiveLimit, Φ', Ψ', hΨ'.isProjectiveLimit, hinv⟩

/-- **The evolution structure from DR-PROJ**: with the limit over subdivisions, DR-PROJ gives all
of `IsEvolution`. `Φ 0 = 1` is the empty subdivision and composition is P1; the rest is as in
`IsProjectiveLimit.isEvolution`. -/
theorem IsSubdivisionProjectiveLimit.isEvolution (h : IsSubdivisionProjectiveLimit Φ Ψ) :
    IsEvolution Φ :=
  h.isProjectiveLimit.isEvolution (fun _ hρ => h.subdivision.map_zero hρ)
    fun _ hs _ ht _ _ hρ => h.subdivision.map_add
      (fun τ hτ => (h.stateAdaptive τ hτ).isDensityOperator)
      (fun τ hτ => (h.stateAdaptive τ hτ).affine) hs.le ht.le hρ

/-- **Theorem 18**, DR-PROJ ⇒ DR-UNIT, with no assumption beyond DR-PROJ. -/
theorem DrProjSub.drUnit (h : DrProjSub Φ) : DrUnit Φ :=
  let ⟨_, hΨ, _⟩ := h
  h.drProj.drUnit hΨ.isEvolution

/-- Every strongly continuous unitary group is the limit of its cutoff resolvents over
subdivisions. -/
theorem exists_isSubdivisionProjectiveLimit (V : StronglyContinuousUnitaryGroup E) :
    ∃ Ψ, IsSubdivisionProjectiveLimit (fun t ρ => V t * ρ * star (V t)) Ψ := by
  obtain ⟨μS, hμS⟩ := V.exists_expIntegral
  exact ⟨_, { stateAdaptive := fun τ _ => isStateAdaptiveProjective_laplaceResolvent _ τ
              infinitesimal := infinitesimal_cutoffResolvent μS isCutoffLevel_cutoffLevel
              subdivision := isSubdivisionLimit_cutoffResolvent μS isCutoffLevel_cutoffLevel hμS
              prediction := fun _ ht => perfectPrediction_cutoffResolvent μS
                isCutoffLevel_cutoffLevel ht }⟩

lemma IsSubdivisionProjectiveLimit.congr {Φ' : ℝ → (E →L[ℂ] E) → E →L[ℂ] E}
    (h : IsSubdivisionProjectiveLimit Φ Ψ)
    (hΦ : ∀ t ≥ 0, ∀ ρ, IsDensityOperator ρ → Φ t ρ = Φ' t ρ) :
    IsSubdivisionProjectiveLimit Φ' Ψ where
  stateAdaptive := h.stateAdaptive
  infinitesimal := h.infinitesimal
  subdivision t ht ρ hρ := by simpa only [hΦ t ht ρ hρ] using h.subdivision t ht ρ hρ
  prediction := h.prediction

/-- **Theorem 18**, DR-UNIT ⇒ DR-PROJ with limits over subdivisions: the cutoff resolvents of `V`
give prediction, and those of the reversed group `t ↦ V (-t)` give reconstruction. -/
theorem DrUnit.drProjSub (h : DrUnit Φ) : DrProjSub Φ := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨Ψ, hΨ⟩ := exists_isSubdivisionProjectiveLimit V
  obtain ⟨Ψ', hΨ'⟩ := exists_isSubdivisionProjectiveLimit (timeReversal V)
  have hrev : ∀ t > 0, ∀ P, IsPure P →
      (fun t ρ => timeReversal V t * ρ * star (timeReversal V t)) t (Φ t P) = P ∧
      Φ t ((fun t ρ => timeReversal V t * ρ * star (timeReversal V t)) t P) = P := by
    intro t ht P hP
    have hinv' : ∀ t, V (-t) * V t = 1 ∧ V t * V (-t) = 1 := fun t => by
      have h1 := V.map_add (-t) t
      have h2 := V.map_add t (-t)
      rw [neg_add_cancel, V.map_zero] at h1
      rw [add_neg_cancel, V.map_zero] at h2
      exact ⟨h1.symm, h2.symm⟩
    have hstar : ∀ t, star (V t) = V (-t) := fun t => by
      have hu := Unitary.mem_iff.mp (V.mem_unitary t)
      calc star (V t) = star (V t) * (V t * V (-t)) := by rw [(hinv' t).2, mul_one]
        _ = V (-t) := by rw [← mul_assoc, hu.1, one_mul]
    have hPd : IsDensityOperator P := isDensityOperator_of_isPure hP
    refine ⟨?_, ?_⟩
    · change V (-t) * Φ t P * star (V (-t)) = P
      rw [hV t ht.le P hPd, hstar, hstar, neg_neg]
      calc V (-t) * (V t * P * V (-t)) * V t = (V (-t) * V t) * P * (V (-t) * V t) := by
            simp only [mul_assoc]
        _ = P := by rw [(hinv' t).1, one_mul, mul_one]
    · have hd : IsDensityOperator (V (-t) * P * star (V (-t))) :=
        hPd.conj (Unitary.mem_iff.mp (V.mem_unitary (-t))).1
      change Φ t (V (-t) * P * star (V (-t))) = P
      rw [hV t ht.le _ hd, hstar, hstar, neg_neg]
      calc V t * (V (-t) * P * V t) * V (-t) = (V t * V (-t)) * P * (V t * V (-t)) := by
            simp only [mul_assoc]
        _ = P := by rw [(hinv' t).2, one_mul, mul_one]
  exact ⟨Ψ, hΨ.congr fun t ht ρ hρ => (hV t ht ρ hρ).symm, _, Ψ', hΨ', hrev⟩

/-- **Theorem 18** in any dimension, possibly unbounded generator: with the limit of DR-PROJ
taken over subdivisions, DR-UNIT ⇔ DR-PROJ, with no further assumption. -/
theorem drUnit_iff_drProjSub : DrUnit Φ ↔ DrProjSub Φ :=
  ⟨DrUnit.drProjSub, DrProjSub.drUnit⟩

end UnitaryProjectiveEvolution.InfiniteDimensional
