/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import ForMathlib.Dynamics.Flow.Planar.FlowBox
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Dynamics.Flow.ClosedOrbit
import TauCeti.Dynamics.Flow.Periodic.Limit
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar flows without rest points have no bounded orbits

Let `ϕ` be a flow on `ℂ` without rest points which has a flow box at every point, for instance
the flow of a nowhere vanishing globally Lipschitz `C¹` vector field. Then no forward orbit and no
backward orbit of `ϕ` is bounded.

This is the part of the Poincaré–Bendixson theory used in Smale's theorem on diffeomorphisms of the
plane. The proof needs neither ω-limit sets nor index theory:

* A Jordan curve whose filled hull is forward invariant gives a rest point: by Brouwer's theorem
  on the filled hull, a closed disc, each `ϕ (1 / (n + 1))` has a fixed point there, and a limit of
  these fixed points is a rest point.
* The filled hull of a Jordan curve is forward invariant as soon as each point of the curve stays
  in it for a short time, because the inside is open and the filled hull is closed.
* A periodic orbit is such a Jordan curve.
* A bounded forward orbit which is not periodic accumulates at some point `q`, so it crosses the
  transversal of a flow box at `q` infinitely often. Two consecutive crossings, joined by the
  piece of transversal between them, form a Jordan curve (Bendixson's sack). The two half-boxes on
  either side of that piece of transversal miss the curve, and the inside of the curve meets one
  of them, so contains it. Points of the transversal flow into one half-box in forward time and
  into the other in backward time; so the filled hull is forward invariant for `ϕ` or for its
  reverse.

## Main results

* `TauCeti.exists_forall_eq_of_isJordanCurve`: a Jordan curve whose points stay in its filled hull
  for a short positive time encloses a rest point.
* `TauCeti.not_isBounded_image_Ici`, `TauCeti.not_isBounded_image_Iic`: forward and backward orbits
  of planar flows without rest points that have flow boxes everywhere are unbounded.
* `TauCeti.not_isBounded_image_Ici_flowOfLipschitz`,
  `TauCeti.not_isBounded_image_Iic_flowOfLipschitz`: the same for the flow of a nowhere vanishing
  globally Lipschitz `C¹` vector field on `ℂ`.

## References

* I. Bendixson, *Sur les courbes définies par des équations différentielles*, Acta Math. 24 (1901).
* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

open Set Function Filter Metric Bornology
open scoped Topology NNReal

namespace TauCeti

section Invariance

variable {X : Type*} [TopologicalSpace X]

/-- **Local forward invariance implies forward invariance.** If every point of a closed set `D`
stays in `D` for a short positive time, then the flow maps `D` into itself at nonnegative times. -/
theorem mapsTo_flow_of_locally (ϕ : Flow ℝ X) {D : Set X} (hD : IsClosed D)
    (hloc : ∀ x ∈ D, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ϕ r x ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (ϕ t) D D := by
  intro x hx
  have hcont : Continuous fun r ↦ ϕ r x := ϕ.continuous continuous_id continuous_const
  refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := t) (s := {r | ϕ r x ∈ D})
    ((hD.preimage hcont).inter isClosed_Icc) (by simpa using hx) fun r hr ↦ ?_)
    (right_mem_Icc.2 ht)
  obtain ⟨δ, hδ, hδD⟩ := hloc _ hr.1
  refine mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right r hδ)) fun r' hr' ↦ ?_
  have := hδD (r' - r) ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  rwa [← Flow.map_add, sub_add_cancel] at this

end Invariance

/-- **An invariant filled Jordan curve contains a rest point.** If the flow maps the filled hull
of a Jordan curve into itself at nonnegative times, some point of it is fixed at all times. Each
`ϕ (1 / (n + 1))` has a fixed point in the filled hull, a closed disc, by Brouwer's theorem, and a
limit of these is a rest point. -/
theorem exists_forall_eq_of_mapsTo_filledHull (ϕ : Flow ℝ ℂ) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hmaps : ∀ t ≥ 0, MapsTo (ϕ t) (filledHull J) (filledHull J)) : ∃ x, ∀ t, ϕ t x = x := by
  obtain ⟨p, hp⟩ := hJ.nonempty_filledHull_sdiff
  obtain ⟨-, -, -, -, -, -, e, -⟩ := hJ.exists_homeomorph_closedBall_filledHull hp
  have hfix (n : ℕ) : ∃ x ∈ filledHull J, ϕ (1 / ((n : ℝ) + 1)) x = x := by
    have ht : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    let f : C(filledHull J, filledHull J) :=
      ⟨fun x ↦ ⟨ϕ (1 / ((n : ℝ) + 1)) x, hmaps _ ht x.2⟩,
        (ϕ.continuous continuous_const continuous_subtypeVal).subtype_mk _⟩
    obtain ⟨y, hy⟩ := brouwerFixedPoint_closedBall (0 : ℂ) zero_le_one
      (e.symm.toContinuousMap.comp (f.comp e.toContinuousMap))
    refine ⟨e y, (e y).2, ?_⟩
    have := congrArg (fun w ↦ ((e w : filledHull J) : ℂ)) hy
    simpa [f, IsFixedPt] using this
  choose x hxJ hx using hfix
  have hK : IsCompact (filledHull J) :=
    Metric.isCompact_of_isClosed_isBounded hJ.isClosed.isClosed_filledHull
      (isBounded_filledHull.2 hJ.isCompact.isBounded)
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hxJ
  exact ⟨x₀, ϕ.apply_eq_self_of_tendsto_zero hlim (T := fun n ↦ 1 / ((φ n : ℝ) + 1))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun n ↦ by positivity) (Eventually.of_forall fun n ↦ hx (φ n))⟩

/-- **A locally invariant filled Jordan curve contains a rest point.** If each point of a Jordan
curve stays in the filled hull of the curve for a short positive time, the filled hull contains a
rest point of the flow. -/
theorem exists_forall_eq_of_isJordanCurve (ϕ : Flow ℝ ℂ) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hloc : ∀ x ∈ J, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ϕ r x ∈ filledHull J) : ∃ x, ∀ t, ϕ t x = x := by
  refine exists_forall_eq_of_mapsTo_filledHull ϕ hJ fun t ht ↦
    mapsTo_flow_of_locally ϕ hJ.isClosed.isClosed_filledHull (fun x hx ↦ ?_) ht
  by_cases hxJ : x ∈ J
  · exact hloc x hxJ
  -- Points of the inside stay in the open inside for a short time.
  have hpre : (fun r ↦ ϕ r x) ⁻¹' (filledHull J \ J) ∈ 𝓝 (0 : ℝ) := by
    refine (ϕ.continuous continuous_id continuous_const).continuousAt.preimage_mem_nhds
      (hJ.isClosed.isOpen_filledHull_sdiff.mem_nhds ?_)
    simpa using (⟨hx, hxJ⟩ : x ∈ filledHull J \ J)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ, hδ, fun r hr ↦ (hball ?_).1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
  exact hr.2

/-- **A periodic orbit encloses a rest point.** If `ϕ T z = z` for some `T > 0`, the flow has a
rest point: either `z` itself, or one inside the Jordan curve traced by the orbit of `z`. -/
theorem exists_forall_eq_of_apply_eq (ϕ : Flow ℝ ℂ) {z : ℂ} {T : ℝ} (hT : 0 < T)
    (hz : ϕ T z = z) : ∃ x, ∀ t, ϕ t x = x := by
  by_cases hrest : ∀ t, ϕ t z = z
  · exact ⟨z, hrest⟩
  push Not at hrest
  set τ := ϕ.minimalPeriod z
  have hτ : 0 < τ := ϕ.minimalPeriod_pos_iff.2 ⟨hrest, T, hT.ne', hz⟩
  have hτz : ϕ τ z = z := ϕ.apply_minimalPeriod z
  -- Every point of the orbit is reached at a time in `[0, τ)`.
  have horbit (t : ℝ) : ϕ t z ∈ (fun s ↦ ϕ s z) '' Icc 0 τ := by
    have hmem : toIcoDiv hτ 0 t • τ ∈ ϕ.periods z := zsmul_mem (ϕ.mem_periods.2 hτz) _
    refine ⟨toIcoMod hτ 0 t, Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hτ 0 t), ?_⟩
    dsimp only
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hτ 0 t, Flow.map_add, ϕ.mem_periods.1 hmem]
  have hinj : InjOn (fun s ↦ ϕ s z) (Ico 0 τ) := by
    intro s hs s' hs' hss'
    by_contra hne
    wlog hlt : s < s' generalizing s s'
    · exact this hs' hs hss'.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    -- `ϕ s z` would return to itself at the time `s' - s ∈ (0, τ)`.
    dsimp only at hss'
    have hret : ϕ (s' - s) (ϕ s z) = ϕ s z := by
      rw [← Flow.map_add, sub_add_cancel]
      exact hss'.symm
    have := ϕ.minimalPeriod_le hret (sub_pos.2 hlt)
    rw [ϕ.minimalPeriod_apply] at this
    linarith [hs.1, hs'.2]
  have hJ : IsJordanCurve ((fun s ↦ ϕ s z) '' Icc 0 τ) :=
    isJordanCurve_image_Icc hτ (ϕ.continuous continuous_id continuous_const).continuousOn
      (by simp [hτz]) hinj
  refine exists_forall_eq_of_isJordanCurve ϕ hJ fun x hx ↦ ⟨1, one_pos, fun r _ ↦ ?_⟩
  obtain ⟨s, -, rfl⟩ := hx
  rw [← Flow.map_add]
  exact subset_filledHull (horbit _)

section Arcs

variable {X : Type*} [TopologicalSpace X]

/-- A map continuous on `[a, b]` traces a path between its values at the ends; the path is
injective when the map is injective on `[a, b]`. -/
private theorem exists_path_range_eq {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ γ : Path (f a) (f b), range γ = f '' Icc a b ∧ (InjOn f (Icc a b) → Injective γ) := by
  have hmem (s : unitInterval) : a + (s : ℝ) * (b - a) ∈ Icc a b := by
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> nlinarith
  refine ⟨⟨⟨fun s ↦ f (a + s * (b - a)), hf.comp_continuous (by fun_prop) hmem⟩,
    by simp, by simp⟩, ?_, fun hinj s s' hss' ↦ ?_⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, hmem s, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨(t - a) / (b - a), div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
      change f (a + (t - a) / (b - a) * (b - a)) = f t
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel]
  · have h := hinj (hmem s) (hmem s') hss'
    have : ((s : ℝ) - s') * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact Subtype.ext (by linarith)
    · exact absurd h' (sub_ne_zero.2 hab.ne')

variable [T2Space X]

/-- **Two arcs with common ends glue to a Jordan curve.** If `f` and `g` are continuous and
injective on `[a, b]` and `[c, d]`, their values at the ends agree in one of the two possible
orders, and their images meet only in those ends, then the union of their images is a Jordan
curve. -/
theorem isJordanCurve_image_union_image {f g : ℝ → X} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d)) (hfi : InjOn f (Icc a b))
    (hgi : InjOn g (Icc c d))
    (hends : (f a = g c ∧ f b = g d) ∨ (f a = g d ∧ f b = g c))
    (hmeet : f '' Icc a b ∩ g '' Icc c d ⊆ {f a, f b}) :
    IsJordanCurve (f '' Icc a b ∪ g '' Icc c d) := by
  obtain ⟨γ, hγr, hγi⟩ := exists_path_range_eq hab hf
  obtain ⟨δ, hδr, hδi⟩ := exists_path_range_eq hcd hg
  obtain ⟨δ', hδ'r, hδ'i⟩ : ∃ δ' : Path (f a) (f b), range δ' = g '' Icc c d ∧ Injective δ' := by
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨δ.cast h₁ h₂, hδr, hδi hgi⟩
    · refine ⟨δ.symm.cast h₁ h₂, (Path.symm_range δ).trans hδr, fun s t hst ↦ ?_⟩
      exact unitInterval.symm_involutive.injective (hδi hgi hst)
  rw [← hγr, ← hδ'r]
  refine isJordanCurve_range_union_range_of_inter_eq_pair (hγi hfi) hδ'i
    (Subset.antisymm (hγr ▸ hδ'r ▸ hmeet) ?_)
  rintro x (rfl | rfl)
  · exact ⟨⟨0, γ.source⟩, ⟨0, δ'.source⟩⟩
  · exact ⟨⟨1, γ.target⟩, ⟨1, δ'.target⟩⟩

end Arcs

/-- **Bendixson's sack.** A planar flow without rest points which has a flow box at every point
has no bounded forward orbit. -/
theorem not_isBounded_image_Ici (ϕ : Flow ℝ ℂ) (hrest : ∀ x, ∃ t, ϕ t x ≠ x)
    (hbox : ∀ q, ∃ F : ℝ × ℝ → ℂ, ∃ ε > 0, ∃ δ > 0, F (0, 0) = q ∧ IsFlowBox ϕ F ε δ) (z : ℂ) :
    ¬ IsBounded ((fun t ↦ ϕ t z) '' Ici 0) := by
  intro hb
  have hnorest (x : ℂ) (hx : ∀ t, ϕ t x = x) : False := by
    obtain ⟨t, ht⟩ := hrest x
    exact ht (hx t)
  -- Periodic orbits enclose rest points.
  by_cases hper : ∃ T > 0, ϕ T z = z
  · obtain ⟨T, hT, hz⟩ := hper
    obtain ⟨x, hx⟩ := exists_forall_eq_of_apply_eq ϕ hT hz
    exact hnorest x hx
  push Not at hper
  have hinj : Injective fun t ↦ ϕ t z := by
    intro s s' hss'
    by_contra hne
    wlog hlt : s < s' generalizing s s'
    · exact this hss'.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    dsimp only at hss'
    apply hper (s' - s) (sub_pos.2 hlt)
    calc ϕ (s' - s) z = ϕ (-s) (ϕ s' z) := by rw [← Flow.map_add]; congr 1; ring
      _ = ϕ (-s) (ϕ s z) := by rw [hss']
      _ = z := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  -- A limit point `q` of the forward orbit and a flow box at `q`.
  obtain ⟨q, -, φ, hφ, hq⟩ := hb.isCompact_closure.tendsto_subseq (x := fun n : ℕ ↦ ϕ n z)
    fun n ↦ subset_closure ⟨n, Nat.cast_nonneg n, rfl⟩
  obtain ⟨F, ε, hε, δ, hδ, hFq, hF⟩ := hbox q
  have hboxmem {t v : ℝ} (ht : t ∈ Ioo (-ε) ε) (hv : v ∈ Icc (-(δ / 2)) (δ / 2)) :
      (t, v) ∈ Ioo (-ε) ε ×ˢ Ioo (-δ) δ :=
    ⟨ht, by constructor <;> linarith [hv.1, hv.2]⟩
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  -- The crossing times of the transversal `F ({0} × [-δ/2, δ/2])`.
  set Kc : Set ℝ := {t | ϕ t z ∈ F '' ({0} ×ˢ Icc (-(δ / 2)) (δ / 2))}
  have hTr {t : ℝ} (ht : t ∈ Kc) : ∃ v ∈ Icc (-(δ / 2)) (δ / 2), F (0, v) = ϕ t z := by
    obtain ⟨⟨t₀, v⟩, ⟨ht₀, hv⟩, hFv⟩ := ht
    rw [mem_singleton_iff] at ht₀
    subst ht₀
    exact ⟨v, hv, hFv⟩
  have hTr' {t v : ℝ} (hv : v ∈ Icc (-(δ / 2)) (δ / 2)) (hFv : F (0, v) = ϕ t z) : t ∈ Kc :=
    ⟨(0, v), ⟨rfl, hv⟩, hFv⟩
  -- Crossings are `ε`-separated.
  have hsep : ∀ a ∈ Kc, ∀ b ∈ Kc, |b - a| < ε → a = b := by
    intro a ha b hb' hab
    obtain ⟨v, hv, hav⟩ := hTr ha
    obtain ⟨v', hv', hbv⟩ := hTr hb'
    have hF' : F (b - a, v) = F (0, v') := by
      rw [hF.apply_eq, hav, ← Flow.map_add, sub_add_cancel, hbv]
    have := congrArg Prod.fst (hF.injOn (hboxmem ⟨by linarith [(abs_lt.1 hab).1],
      (abs_lt.1 hab).2⟩ hv) (hboxmem h0ε hv') hF')
    simp only at this
    linarith
  -- The orbit crosses at arbitrarily late times.
  have hlate (T : ℝ) : ∃ t ∈ Kc, T ≤ t := by
    have hN : F '' (Ioo (-ε) ε ×ˢ Ioo (-(δ / 2)) (δ / 2)) ∈ 𝓝 q := by
      refine (hF.isOpen_image _ ?_ (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        ⟨(0, 0), ⟨h0ε, ⟨by linarith, by linarith⟩⟩, hFq⟩
      rintro ⟨t, v⟩ ⟨ht, hv⟩
      exact ⟨ht, by constructor <;> linarith [hv.1, hv.2]⟩
    obtain ⟨n, hnN, hn⟩ :=
      ((hq.eventually hN).and (hφ.tendsto_atTop.eventually_ge_atTop ⌈T + ε⌉₊)).exists
    obtain ⟨⟨s, v⟩, ⟨hs, hv⟩, hsv⟩ := hnN
    simp only [comp_apply] at hsv
    refine ⟨φ n - s, hTr' (Ioo_subset_Icc_self hv) ?_, ?_⟩
    · rw [hF.apply_zero_eq s, hsv, ← Flow.map_add]
      congr 1
      ring
    · have h1 : (⌈T + ε⌉₊ : ℝ) ≤ φ n := by exact_mod_cast hn
      linarith [Nat.le_ceil (T + ε), hs.2]
  -- Two consecutive crossings `c < c'`.
  have hKc : IsClosed Kc :=
    ((isCompact_singleton.prod isCompact_Icc).image hF.continuous).isClosed.preimage
      (ϕ.continuous continuous_id continuous_const)
  obtain ⟨c, hc, -⟩ := hlate 0
  have hbdd : BddBelow (Kc ∩ Ici (c + ε)) := ⟨c + ε, fun t ht ↦ ht.2⟩
  set c' := sInf (Kc ∩ Ici (c + ε))
  have hc'mem : c' ∈ Kc ∩ Ici (c + ε) := by
    obtain ⟨t, ht, htc⟩ := hlate (c + ε)
    exact (hKc.inter isClosed_Ici).csInf_mem ⟨t, ht, htc⟩ hbdd
  have hcc' : c < c' := by linarith [hc'mem.2.out]
  have hcons (t : ℝ) (ht : t ∈ Kc) (hct : c < t) : c' ≤ t := by
    by_cases htε : t < c + ε
    · exact absurd (hsep c hc t ht (by rw [abs_lt]; constructor <;> linarith)) hct.ne
    · exact csInf_le hbdd ⟨ht, not_lt.1 htε⟩
  obtain ⟨u, hu, hFu⟩ := hTr hc
  obtain ⟨u', hu', hFu'⟩ := hTr hc'mem.1
  have huu : u ≠ u' := by
    rintro rfl
    exact hcc'.ne (hinj (hFu.symm.trans hFu'))
  set lo := min u u' with hlo
  set hi := max u u' with hhi
  have hlohi : lo < hi := min_lt_max.2 huu
  have hIcc : Icc lo hi ⊆ Icc (-(δ / 2)) (δ / 2) :=
    Icc_subset_Icc (le_min hu.1 hu'.1) (max_le hu.2 hu'.2)
  have hends : (ϕ c z = F (0, lo) ∧ ϕ c' z = F (0, hi)) ∨
      (ϕ c z = F (0, hi) ∧ ϕ c' z = F (0, lo)) := by
    rcases le_total u u' with h | h
    · left
      rw [hlo, hhi, min_eq_left h, max_eq_right h, hFu, hFu']
      exact ⟨rfl, rfl⟩
    · right
      rw [hlo, hhi, min_eq_right h, max_eq_left h, hFu, hFu']
      exact ⟨rfl, rfl⟩
  have hcSg : ∃ v ∈ Icc lo hi, ϕ c z = F (0, v) := by
    rcases hends with ⟨h, -⟩ | ⟨h, -⟩
    exacts [⟨lo, left_mem_Icc.2 hlohi.le, h⟩, ⟨hi, right_mem_Icc.2 hlohi.le, h⟩]
  have hc'Sg : ∃ v ∈ Icc lo hi, ϕ c' z = F (0, v) := by
    rcases hends with ⟨-, h⟩ | ⟨-, h⟩
    exacts [⟨hi, right_mem_Icc.2 hlohi.le, h⟩, ⟨lo, left_mem_Icc.2 hlohi.le, h⟩]
  -- The sack: the orbit arc from `c` to `c'` and the piece of transversal between its ends.
  have hFinj : InjOn (fun v ↦ F (0, v)) (Icc lo hi) := fun v hv v' hv' h ↦
    congrArg Prod.snd (hF.injOn (hboxmem h0ε (hIcc hv)) (hboxmem h0ε (hIcc hv')) h)
  set J := (fun t ↦ ϕ t z) '' Icc c c' ∪ (fun v ↦ F (0, v)) '' Icc lo hi
  have hJ : IsJordanCurve J := by
    refine isJordanCurve_image_union_image hcc' hlohi
      (ϕ.continuous continuous_id continuous_const).continuousOn
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hinj.injOn hFinj
      hends ?_
    rintro x ⟨⟨s, hs, rfl⟩, ⟨v, hv, hvx⟩⟩
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (mem_singleton_iff.2 (by rw [le_antisymm hs.2 (hcons s (hTr' (hIcc hv) hvx) h)]))
  -- Points of the open half-boxes over `(lo, hi)` are off the sack.
  have hoff (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (ht0 : t ≠ 0) (v : ℝ) (hv : v ∈ Ioo lo hi) :
      F (t, v) ∉ J := by
    have hv' : v ∈ Icc lo hi := Ioo_subset_Icc_self hv
    rintro (⟨s, hs, hsF⟩ | ⟨w, hw, hwF⟩)
    · dsimp only at hsF
      have hlo' : F (0, v) ≠ F (0, lo) := fun h ↦
        hv.1.ne' (hFinj hv' (left_mem_Icc.2 hlohi.le) h)
      have hhi' : F (0, v) ≠ F (0, hi) := fun h ↦
        hv.2.ne (hFinj hv' (right_mem_Icc.2 hlohi.le) h)
      have hFv : F (0, v) = ϕ (s - t) z := by
        rw [hF.apply_zero_eq t, ← hsF, ← Flow.map_add]
        congr 1
        ring
      have hK : s - t ∈ Kc := hTr' (hIcc hv') hFv
      have hnc : s - t ≠ c := fun h ↦ by
        rcases hends with ⟨h₁, -⟩ | ⟨h₁, -⟩
        · exact hlo' (hFv.trans (h ▸ h₁))
        · exact hhi' (hFv.trans (h ▸ h₁))
      have hnc' : s - t ≠ c' := fun h ↦ by
        rcases hends with ⟨-, h₁⟩ | ⟨-, h₁⟩
        · exact hhi' (hFv.trans (h ▸ h₁))
        · exact hlo' (hFv.trans (h ▸ h₁))
      rcases lt_trichotomy (s - t) c with h | h | h
      · exact hnc (hsep _ hK c hc (by rw [abs_lt]; constructor <;> linarith [hs.1, ht.2]))
      · exact hnc h
      · have := hcons _ hK h
        exact hnc' (hsep c' hc'mem.1 _ hK
          (by rw [abs_lt]; constructor <;> linarith [hs.2, ht.1])).symm
    · have := congrArg Prod.fst (hF.injOn (hboxmem h0ε (hIcc hw))
        (hboxmem ht (hIcc hv')) hwF)
      exact ht0 this.symm
  -- The inside of the sack meets a half-box, at a point `F (t, v)` with `t ≠ 0`.
  have hNopen : IsOpen (F '' (Ioo (-ε) ε ×ˢ Ioo lo hi)) := by
    refine hF.isOpen_image _ ?_ (isOpen_Ioo.prod isOpen_Ioo)
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact hboxmem ht (hIcc (Ioo_subset_Icc_self hv))
  have hmid : (lo + hi) / 2 ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have hcl : F (0, (lo + hi) / 2) ∈ closure (filledHull J \ J) := by
    have hmidJ : F (0, (lo + hi) / 2) ∈ J := Or.inr ⟨_, Ioo_subset_Icc_self hmid, rfl⟩
    rw [← hJ.frontier_filledHull_sdiff] at hmidJ
    exact frontier_subset_closure hmidJ
  obtain ⟨y, ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩, hyH, hyJ⟩ :=
    mem_closure_iff.1 hcl _ hNopen ⟨(0, _), ⟨h0ε, hmid⟩, rfl⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hyJ (Or.inr ⟨v, Ioo_subset_Icc_self hv, rfl⟩)
  -- The half-box containing that point lies in the filled hull.
  have hhalf (I : Set ℝ) (hI : I ⊆ Ioo (-ε) ε) (h0 : (0 : ℝ) ∉ I) (hIc : IsPreconnected I)
      (htI : t ∈ I) : F '' (I ×ˢ Ioo lo hi) ⊆ filledHull J := by
    refine ((hIc.prod isPreconnected_Ioo).image _ hF.continuous.continuousOn).subset_filledHull
      ?_ ⟨_, ⟨(t, v), ⟨htI, hv⟩, rfl⟩, hyH⟩
    rw [disjoint_left]
    rintro _ ⟨⟨t', v'⟩, ⟨ht', hv'⟩, rfl⟩
    exact hoff t' (hI ht') (fun h ↦ h0 (h ▸ ht')) v' hv'
  have hJH : J ⊆ filledHull J := subset_filledHull
  have hSgH (v : ℝ) (hv : v ∈ Icc lo hi) : F (0, v) ∈ filledHull J := hJH (Or.inr ⟨v, hv, rfl⟩)
  -- Points of the transversal flow into the half-box over positive times.
  have hseg (ψ : Flow ℝ ℂ) (G : ℝ × ℝ → ℂ) (hG : IsFlowBox ψ G ε δ)
      (hS : G '' (Ioo 0 ε ×ˢ Ioo lo hi) ⊆ filledHull J) (v : ℝ) (hv : v ∈ Icc lo hi)
      (hv0 : G (0, v) ∈ filledHull J) : ∃ r > 0, ∀ s ∈ Ico 0 r, ψ s (G (0, v)) ∈ filledHull J := by
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with h | hs0
    · rw [← h, Flow.map_zero_apply]
      exact hv0
    rw [← hG.apply_eq]
    refine hJ.isClosed.isClosed_filledHull.closure_subset_iff.2 hS
      (image_closure_subset_closure_image hG.continuous ⟨(s, v), ?_, rfl⟩)
    rw [closure_prod_eq, closure_Ioo hε.ne, closure_Ioo hlohi.ne]
    exact ⟨⟨hs0.le, hs.2.le⟩, hv⟩
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · -- The inside contains the backward half-box: the sack is invariant in backward time.
    have hS := hhalf (Ioo (-ε) 0) (Ioo_subset_Ioo_right hε.le) (fun h ↦ lt_irrefl _ h.2)
      isPreconnected_Ioo ⟨ht.1, htneg⟩
    have hS' : (fun p : ℝ × ℝ ↦ F (-p.1, p.2)) '' (Ioo 0 ε ×ˢ Ioo lo hi) ⊆ filledHull J := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact hS ⟨(-s, w), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hw⟩, rfl⟩
    have hseg' (v : ℝ) (hv : v ∈ Icc lo hi) :
        ∃ r > 0, ∀ s ∈ Ico 0 r, ϕ.reverse s (F (0, v)) ∈ filledHull J := by
      simpa using hseg ϕ.reverse _ hF.reverse hS' v hv (by simpa using hSgH v hv)
    have hloc (x : ℂ) (hx : x ∈ J) :
        ∃ δ > 0, ∀ r ∈ Ico 0 δ, ϕ.reverse r x ∈ filledHull J := by
      rcases hx with (⟨s, hs, rfl⟩ | ⟨v, hv, rfl⟩)
      · rcases hs.1.eq_or_lt with h | hcs
        · obtain ⟨v, hv, hcv⟩ := hcSg
          dsimp only
          rw [← h, hcv]
          exact hseg' v hv
        · refine ⟨s - c, sub_pos.2 hcs, fun r hr ↦
            hJH (Or.inl ⟨s - r, ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩, ?_⟩)⟩
          show ϕ (s - r) z = ϕ.reverse r (ϕ s z)
          rw [Flow.reverse_apply, ← Flow.map_add]
          congr 1
          ring
      · exact hseg' v hv
    obtain ⟨x, hx⟩ := exists_forall_eq_of_isJordanCurve ϕ.reverse hJ hloc
    exact hnorest x fun t ↦ by simpa [Flow.reverse_apply] using hx (-t)
  · -- The inside contains the forward half-box: the sack is invariant in forward time.
    have hS := hhalf (Ioo 0 ε) (Ioo_subset_Ioo_left (by linarith)) (fun h ↦ lt_irrefl _ h.1)
      isPreconnected_Ioo ⟨htpos, ht.2⟩
    have hloc (x : ℂ) (hx : x ∈ J) : ∃ δ > 0, ∀ r ∈ Ico 0 δ, ϕ r x ∈ filledHull J := by
      rcases hx with (⟨s, hs, rfl⟩ | ⟨v, hv, rfl⟩)
      · rcases hs.2.lt_or_eq with hsc | h
        · refine ⟨c' - s, sub_pos.2 hsc, fun r hr ↦
            hJH (Or.inl ⟨r + s, ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩, ?_⟩)⟩
          show ϕ (r + s) z = ϕ r (ϕ s z)
          rw [Flow.map_add]
        · obtain ⟨v, hv, hcv⟩ := hc'Sg
          dsimp only
          rw [h, hcv]
          exact hseg ϕ F hF hS v hv (hSgH v hv)
      · exact hseg ϕ F hF hS v hv (hSgH v hv)
    obtain ⟨x, hx⟩ := exists_forall_eq_of_isJordanCurve ϕ hJ hloc
    exact hnorest x hx

/-- A planar flow without rest points which has a flow box at every point has no bounded backward
orbit. -/
theorem not_isBounded_image_Iic (ϕ : Flow ℝ ℂ) (hrest : ∀ x, ∃ t, ϕ t x ≠ x)
    (hbox : ∀ q, ∃ F : ℝ × ℝ → ℂ, ∃ ε > 0, ∃ δ > 0, F (0, 0) = q ∧ IsFlowBox ϕ F ε δ) (z : ℂ) :
    ¬ IsBounded ((fun t ↦ ϕ t z) '' Iic 0) := by
  have h := not_isBounded_image_Ici ϕ.reverse (fun x ↦ ?_) (fun q ↦ ?_) z
  · refine fun hb ↦ h (hb.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, neg_nonpos.2 ht, rfl⟩
  · obtain ⟨t, ht⟩ := hrest x
    exact ⟨-t, by simpa [Flow.reverse_apply] using ht⟩
  · obtain ⟨F, ε, hε, δ, hδ, hFq, hF⟩ := hbox q
    exact ⟨_, ε, hε, δ, hδ, by simpa using hFq, hF.reverse⟩

section Lipschitz

variable {v : ℂ → ℂ} {K : ℝ≥0} (hv : LipschitzWith K v)

include hv in
private theorem flowOfLipschitz_hyps (hv1 : ContDiff ℝ 1 v) (h0 : ∀ z, v z ≠ 0) :
    (∀ x, ∃ t, flowOfLipschitz v hv t x ≠ x) ∧
      ∀ q, ∃ F : ℝ × ℝ → ℂ, ∃ ε > 0, ∃ δ > 0, F (0, 0) = q ∧
        IsFlowBox (flowOfLipschitz v hv) F ε δ := by
  refine ⟨fun x ↦ ?_, fun q ↦ ?_⟩
  · by_contra h
    push Not at h
    exact h0 x ((forall_flowOfLipschitz_eq_self_iff hv x).1 h)
  · obtain ⟨r, hr, hF⟩ := isFlowBox_flowOfLipschitz hv hv1 (h0 q)
    exact ⟨_, r, hr, r, hr, by simp, hF⟩

/-- **Orbits of nonvanishing planar fields escape in forward time.** The flow of a nowhere
vanishing globally Lipschitz `C¹` vector field on `ℂ` has no bounded forward orbit. -/
theorem not_isBounded_image_Ici_flowOfLipschitz (hv1 : ContDiff ℝ 1 v) (h0 : ∀ z, v z ≠ 0)
    (z : ℂ) : ¬ IsBounded ((fun t ↦ flowOfLipschitz v hv t z) '' Ici 0) :=
  not_isBounded_image_Ici _ (flowOfLipschitz_hyps hv hv1 h0).1
    (flowOfLipschitz_hyps hv hv1 h0).2 z

/-- **Orbits of nonvanishing planar fields escape in backward time.** The flow of a nowhere
vanishing globally Lipschitz `C¹` vector field on `ℂ` has no bounded backward orbit. -/
theorem not_isBounded_image_Iic_flowOfLipschitz (hv1 : ContDiff ℝ 1 v) (h0 : ∀ z, v z ≠ 0)
    (z : ℂ) : ¬ IsBounded ((fun t ↦ flowOfLipschitz v hv t z) '' Iic 0) :=
  not_isBounded_image_Iic _ (flowOfLipschitz_hyps hv hv1 h0).1
    (flowOfLipschitz_hyps hv hv1 h0).2 z

end Lipschitz

end TauCeti
