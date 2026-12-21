/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import EnsembleSpace.Hull
public import EnsembleSpace.Differences

import ForMathlib.Logic.Relation

/-!
# The `σ`-hull is the set of the infinite mixtures

The book (chapter *Ensemble spaces*, section *Convex subsets and hulls*) describes the `σ`-hull of
`A` in two ways: as the smallest `σ`-convex set that contains `A`, and as the set of all infinite
mixtures of elements of `A`. This file shows that both agree, in every ensemble space
(`EnsembleSpace.sigmaHull_eq`). It has to be shown that an infinite mixture `m = ∑ᵢ pᵢ mᵢ` of
infinite mixtures `mᵢ = ∑ⱼ qᵢⱼ aᵢⱼ` is an infinite mixture of the `aᵢⱼ`.

**Proof.** The sum `∑ᵢⱼ pᵢ qᵢⱼ aᵢⱼ` need not converge, in whatever order it is taken: a term of
small weight can still lead away from the limit. So the weights have to be divided too. A *pool*
`(s, u)` is an ensemble `u` that has been prepared on the amount `s` of the trials; adding the
amount `r` of `v` gives `(s + r, (s u + r v) / (s + r))`.

1. Let `v` be in the convex hull of `A`, and let `O` be an open set that contains all ensembles
   passed when `v` is added continuously to the pool. Then the same pool is reached in finitely many
   steps that add an element of `A` each and stay in `O`
   (`EnsembleSpace.transGen_step_of_mem_convexHull`). For `v = p a + p̄ b` one adds small amounts of
   `a` and `b` in turn. The ensembles for which the claim holds form a convex set that
   contains `A`, so it holds on the hull.
2. The partial mixtures of the `mᵢ`, cut off at a suitable `Jₙ`, give pools `xₙ` that converge
   to `(1, m)`, and `xₙ₊₁` is `xₙ` with the addition of an element of the hull.
3. If two ensembles are close to `m`, then so is the segment between them, because mixing is
   continuous and `[0, 1]` is compact. So the finite chains of step 1 can be chosen in smaller and
   smaller neighborhoods of `m`, and joined they give one infinite mixture that converges to `m`.

## Main results

* `EnsembleSpace.isSigmaConvex_setOf_hasMixture`: infinite mixtures of infinite mixtures of elements
  of `A` are infinite mixtures of elements of `A`;
* `EnsembleSpace.sigmaHull_eq`: the `σ`-hull is the set of the infinite mixtures.
-/

@[expose] public noncomputable section

open Convexity Filter Relation Set Topology unitInterval

namespace EnsembleSpace

section Pool

variable {X : Type*} [ConvexSpace ℝ X]

local notation "j" => LinearExtension.of ℝ

/-- A pool `(s, u)`, the ensemble `u` prepared on the amount `s` of the trials, after adding the
amount `r` of `v`. -/
def addPool (s : ℝ × X) (r : ℝ) (v : X) : ℝ × X := (s.1 + r, mix (toI (s.1 / (s.1 + r))) s.2 v)

/-- A step from one pool to another: some amount of an element of `A` is added, and the new ensemble
is in `O`. -/
def PoolStep (A O : Set X) (s t : ℝ × X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ a ∈ A, t = addPool s r a ∧ t.2 ∈ O

private lemma smul_of_addPool {s : ℝ × X} {r : ℝ} (hs : 0 < s.1) (hr : 0 ≤ r) (v : X) :
    (s.1 + r) • j (addPool s r v).2 = s.1 • j s.2 + r • j v := by
  have h : 0 < s.1 + r := by linarith
  rw [addPool, of_mix, coe_symm_eq, coe_toI (by positivity) ((div_le_one h).2 (by linarith))]
  match_scalars <;> field_simp
  ring

variable [IsCancellativeConvexSpace ℝ X]

private lemma pool_ext {s t : ℝ × X} (hs : 0 < s.1) (h₁ : s.1 = t.1)
    (h : s.1 • j s.2 = t.1 • j t.2) : s = t := by
  rw [← h₁] at h
  exact Prod.ext h₁ (LinearExtension.of_injective (R := ℝ) (smul_right_injective _ hs.ne' h))

private lemma addPool_zero {s : ℝ × X} (hs : 0 < s.1) (v : X) : addPool s 0 v = s := by
  refine (pool_ext hs (by simp [addPool]) ?_).symm
  have := smul_of_addPool hs le_rfl v
  simp only [addPool] at this ⊢
  rw [this, zero_smul, add_zero]

private lemma addPool_addPool {s : ℝ × X} (hs : 0 < s.1) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : 0 < r + r') (v w : X) :
    addPool (addPool s r v) r' w = addPool s (r + r') (mix (toI (r / (r + r'))) v w) := by
  have h1 : 0 < (addPool s r v).1 := by simp only [addPool]; linarith
  refine pool_ext (by simp only [addPool]; linarith) (by simp only [addPool]; ring) ?_
  have e1 := smul_of_addPool h1 hr' w
  have e2 := smul_of_addPool hs hr v
  have e3 := smul_of_addPool hs h.le (mix (toI (r / (r + r'))) v w)
  rw [of_mix, coe_symm_eq, coe_toI (by positivity) ((div_le_one h).2 (by linarith))] at e3
  refine e1.trans (Eq.trans ?_ e3.symm)
  rw [show (addPool s r v).1 = s.1 + r from rfl, e2]
  match_scalars <;> field_simp
  ring

private lemma addPool_addPool_self {s : ℝ × X} (hs : 0 < s.1) {r r' : ℝ} (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (v : X) : addPool (addPool s r v) r' v = addPool s (r + r') v := by
  rcases (add_nonneg hr hr').eq_or_lt with h | h
  · obtain rfl : r = 0 := by linarith
    obtain rfl : r' = 0 := by linarith
    rw [addPool_zero hs, add_zero]
  · rw [addPool_addPool hs hr hr' h, mix_self]

/-- A pool `(w, u)` to which `r'` of `v'` has been added is itself added to `s`. -/
private lemma addPool_comm {s : ℝ × X} (hs : 0 < s.1) {w r r' : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hr' : 0 < r') (u v v' : X) :
    addPool (addPool s r v) (addPool (w, u) r' v').1 (addPool (w, u) r' v').2 =
      addPool (addPool (addPool s w u) r v) r' v' := by
  have p1 : 0 < (addPool s r v).1 := add_pos hs hr
  have p2 : 0 < (addPool s w u).1 := add_pos hs hw
  have p3 : 0 < (addPool (addPool s w u) r v).1 := add_pos p2 hr
  have p4 : 0 < (addPool (w, u) r' v').1 := add_pos hw hr'
  refine pool_ext (add_pos p1 p4) (by simp only [addPool]; ring) ?_
  refine (smul_of_addPool p1 p4.le _).trans (Eq.trans ?_ (smul_of_addPool p3 hr'.le v').symm)
  rw [show (addPool s r v).1 = s.1 + r from rfl, smul_of_addPool hs hr.le,
    show (addPool (w, u) r' v').1 = (w, u).1 + r' from rfl, smul_of_addPool hw hr'.le,
    show (addPool (addPool s w u) r v).1 = (addPool s w u).1 + r from rfl,
    smul_of_addPool p2 hr.le, show (addPool s w u).1 = s.1 + w from rfl, smul_of_addPool hs hw.le]
  abel

/-- While `v` is added, the ensemble moves on the segment between the first and the last one. -/
private lemma exists_addPool_eq_mix {s : ℝ × X} (hs : 0 < s.1) {r ρ : ℝ} (hr : 0 < r) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ r) (v : X) : ∃ t : I, (addPool s ρ v).2 = mix t s.2 (addPool s r v).2 := by
  have hsr : 0 < s.1 + r := by linarith
  have hsρ : 0 < s.1 + ρ := by linarith
  have h2 : 0 ≤ 1 - ρ / r := sub_nonneg.2 ((div_le_one hr).2 h₁)
  have h3 : s.1 * (1 - ρ / r) / (s.1 + ρ) ≤ 1 := by
    rw [div_le_one hsρ]
    nlinarith [div_nonneg h₀ hr.le]
  refine ⟨toI (s.1 * (1 - ρ / r) / (s.1 + ρ)), LinearExtension.of_injective (R := ℝ) ?_⟩
  refine smul_right_injective _ hsρ.ne' ?_
  have e1 := smul_of_addPool hs h₀ v
  have e2 := smul_of_addPool hs hr.le v
  dsimp only
  rw [e1, of_mix, coe_symm_eq, coe_toI (by positivity) h3]
  have e3 : j (addPool s r v).2 = (s.1 + r)⁻¹ • (s.1 • j s.2 + r • j v) := by
    rw [← e2, inv_smul_smul₀ hsr.ne']
  rw [e3]
  match_scalars <;> field_simp <;> ring

end Pool

variable {X : Type*} [ConvexSpace ℝ X] [TopologicalSpace X] [EnsembleSpace X] {A O : Set X}

private lemma continuous_toI : Continuous toI := continuous_projIcc (h := zero_le_one)

private lemma tendsto_mix {ι : Type*} {l : Filter ι} {f : ι → I} {g w : ι → X} {t : I} {u v : X}
    (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 u)) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun i ↦ mix (f i) (g i) (w i)) l (𝓝 (mix t u v)) :=
  Tendsto.comp (g := fun q : I × X × X ↦ mix q.1 q.2.1 q.2.2) (f := fun i ↦ (f i, g i, w i))
    (continuous_mix.tendsto (t, u, v)) (hf.prodMk_nhds (hg.prodMk_nhds hw))

private lemma tendsto_addPool {ι : Type*} {l : Filter ι} {f : ι → ℝ × X} {g : ι → ℝ} {w : ι → X}
    {s : ℝ × X} {r : ℝ} {v : X} (hf : Tendsto f l (𝓝 s)) (hg : Tendsto g l (𝓝 r))
    (hw : Tendsto w l (𝓝 v)) (h : 0 < s.1 + r) :
    Tendsto (fun i ↦ addPool (f i) (g i) (w i)) l (𝓝 (addPool s r v)) := by
  have h₁ : Tendsto (fun i ↦ (f i).1) l (𝓝 s.1) := hf.fst_nhds
  have h₂ : Tendsto (fun i ↦ (f i).2) l (𝓝 s.2) := hf.snd_nhds
  have h₃ : Tendsto (fun i ↦ (f i).1 + g i) l (𝓝 (s.1 + r)) := h₁.add hg
  have h₄ : Tendsto (fun i ↦ (f i).1 / ((f i).1 + g i)) l (𝓝 (s.1 / (s.1 + r))) :=
    h₁.div h₃ (ne_of_gt h)
  exact h₃.prodMk_nhds (tendsto_mix ((continuous_toI.tendsto _).comp h₄) h₂ hw)

/-- If the ensembles that are passed when `mix p a b` is added continuously are in the open set `O`,
then the addition of small amounts of `a` and `b` in between does not lead out of `O`. -/
private lemma exists_addPool_mem (hO : IsOpen O) {v a b : X} {s : ℝ × X} (hs : 0 < s.1) {r : ℝ}
    (h : ∀ ρ ∈ Icc 0 r, (addPool s ρ v).2 ∈ O) :
    ∃ δ > 0, ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, ∀ ρ ∈ Icc 0 r,
      (addPool (addPool (addPool s ρ v) x a) y b).2 ∈ O := by
  have hsmall : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ∀ ρ ∈ Icc 0 r,
      (addPool (addPool (addPool s ρ v) z.1 a) z.2 b).2 ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun ρ hρ ↦ ?_
    have hsρ : 0 < s.1 + ρ := by linarith [hρ.1]
    have e1 : addPool (addPool s ρ v) 0 a = addPool s ρ v := addPool_zero hsρ a
    have c0 : Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ q) (𝓝 ((0, 0), ρ)) (𝓝 ((0, 0), ρ)) := tendsto_id
    have c1 := tendsto_addPool (tendsto_const_nhds (x := s)) c0.snd_nhds
      (tendsto_const_nhds (x := v)) hsρ
    have c2 := tendsto_addPool c1 c0.fst_nhds.fst_nhds (tendsto_const_nhds (x := a))
      (by simpa [addPool] using hsρ)
    have c3 := tendsto_addPool c2 c0.fst_nhds.snd_nhds (tendsto_const_nhds (x := b))
      (by simpa [addPool] using hsρ)
    refine c3.snd_nhds.eventually (hO.mem_nhds ?_)
    simp only
    rw [e1, addPool_zero hsρ]
    exact h ρ hρ
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨ε / 2, by positivity, fun x hx y hy ↦ hεO (y := (x, y)) ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  exact ⟨by linarith [hx.2], by linarith [hy.2]⟩

variable (A O) in
/-- The addition of `v` to a pool can be replaced by finitely many steps that add elements of `A`
and stay in `O`, if `O` contains the ensembles that are passed when `v` is added continuously. -/
private def Refinable (v : X) : Prop := ∀ s : ℝ × X, 0 < s.1 → ∀ r : ℝ, 0 < r →
  (∀ ρ ∈ Icc 0 r, (addPool s ρ v).2 ∈ O) → TransGen (PoolStep A O) s (addPool s r v)

private lemma refinable_mix (hO : IsOpen O) {a b : X} (ha : Refinable A O a)
    (hb : Refinable A O b) {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    Refinable A O (mix p a b) := by
  intro s hs r hr h
  obtain ⟨δ, hδ, hδO⟩ := exists_addPool_mem (a := a) (b := b) hO hs h
  -- `N` rounds, each with the amount `η = r / N` of `v`
  obtain ⟨N, hN⟩ := exists_nat_gt (r / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < r / δ).trans hN
  obtain ⟨η, hηr⟩ : ∃ η : ℝ, N * η = r := ⟨r / N, by field_simp⟩
  have hη : 0 < η := pos_of_mul_pos_right (hηr ▸ hr) hN0.le
  have hηδ : η ≤ δ := by
    rw [div_lt_iff₀ hδ, ← hηr] at hN
    exact (lt_of_mul_lt_mul_left hN hN0.le).le
  have hx : 0 < p * η := by positivity
  have hy : 0 < (1 - p) * η := mul_pos (by linarith) hη
  have hxδ : p * η ≤ δ := (mul_le_of_le_one_left hη.le hp₁.le).trans hηδ
  have hyδ : (1 - p) * η ≤ δ := (mul_le_of_le_one_left hη.le (by linarith)).trans hηδ
  have hround (c : ℕ) (hc : c < N) : TransGen (PoolStep A O) (addPool s (c * η) (mix p a b))
      (addPool s ((c + 1 : ℕ) * η) (mix p a b)) := by
    have hc0 : 0 ≤ c * η := by positivity
    have hcr : c * η ≤ r := by
      have : (c : ℝ) ≤ N := by exact_mod_cast hc.le
      rw [← hηr]
      gcongr
    have hpos : 0 < (addPool s (c * η) (mix p a b)).1 := add_pos_of_pos_of_nonneg hs hc0
    have t1 := ha _ hpos _ hx fun ρ hρ ↦ by
      have := hδO ρ ⟨hρ.1, hρ.2.trans hxδ⟩ 0 ⟨le_rfl, hδ.le⟩ _ ⟨hc0, hcr⟩
      rwa [addPool_zero (add_pos_of_pos_of_nonneg hpos hρ.1)] at this
    have t2 := hb _ (add_pos hpos hx) _ hy fun ρ hρ ↦
      hδO _ ⟨hx.le, hxδ⟩ ρ ⟨hρ.1, hρ.2.trans hyδ⟩ _ ⟨hc0, hcr⟩
    have e : addPool (addPool (addPool s (c * η) (mix p a b)) (p * η) a) ((1 - p) * η) b =
        addPool s ((c + 1 : ℕ) * η) (mix p a b) := by
      have hsum : p * η + (1 - p) * η = η := by ring
      have hp : toI (p * η / η) = p :=
        Subtype.ext (by rw [mul_div_cancel_right₀ _ hη.ne', coe_toI p.2.1 p.2.2])
      rw [addPool_addPool hpos hx.le hy.le (by linarith), hsum, hp,
        addPool_addPool_self hs hc0 hη.le]
      congr 1
      push_cast
      ring
    exact e ▸ t1.trans t2
  have hall (c : ℕ) (hc : c < N) :
      TransGen (PoolStep A O) s (addPool s ((c + 1 : ℕ) * η) (mix p a b)) := by
    induction c with
    | zero => simpa [addPool_zero hs] using hround 0 hc
    | succ c ih => exact (ih (by omega)).trans (hround _ hc)
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by exact_mod_cast hN0)
  have := hall (N - 1) (by omega)
  rwa [hN1, hηr] at this

/-- Step 1: the addition of an element `v` of the hull of `A` to a pool can be replaced by finitely
many steps that add elements of `A` and stay in the open set `O`, if `O` contains the ensembles that
are passed when `v` is added continuously. -/
theorem transGen_step_of_mem_convexHull {v : X} (hv : v ∈ convexHull ℝ A) (hO : IsOpen O)
    {s : ℝ × X} (hs : 0 < s.1) {r : ℝ} (hr : 0 < r)
    (h : ∀ ρ ∈ Icc 0 r, (addPool s ρ v).2 ∈ O) : TransGen (PoolStep A O) s (addPool s r v) := by
  suffices H : convexHull ℝ A ⊆ {v | Refinable A O v} from H hv s hs r hr h
  refine convexHull_min (fun a ha s hs r hr h ↦ .single ⟨r, hr, a, ha, rfl, h r ⟨hr.le, le_rfl⟩⟩)
    (isConvexSet_iff_mix_mem.2 fun p a ha b hb ↦ ?_)
  rcases p.2.1.eq_or_lt with hp₀ | hp₀
  · obtain rfl : p = 0 := Subtype.ext hp₀.symm
    rwa [mix_zero]
  rcases p.2.2.eq_or_lt with hp₁ | hp₁
  · obtain rfl : p = 1 := Subtype.ext hp₁
    rwa [mix_one]
  exact refinable_mix hO ha hb hp₀ hp₁

/-- A diagonal sequence: if `f n i → g n` for `i → ∞` and `g n → y`, then `f n (φ n) → y` for a
suitable `φ`. For each `n` a further condition on `φ n` can be imposed that holds eventually. -/
private lemma exists_strictMono_tendsto {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {f : ℕ → ℕ → Y} {g : ℕ → Y} {y : Y} (hf : ∀ n, Tendsto (f n) atTop (𝓝 (g n)))
    (hg : Tendsto g atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, 0 < φ n) ∧ Tendsto (fun n ↦ f n (φ n)) atTop (𝓝 y) := by
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens y).exists_antitone_subbasis
  have hev : ∀ n, ∃ N, ∀ i ≥ N, 0 < i ∧ ∀ k ≤ n, g n ∈ U k → f n i ∈ U k := fun n ↦ by
    refine eventually_atTop.1 ((eventually_gt_atTop 0).and ?_)
    refine (eventually_all_finite (finite_Iic n)).2 fun k _ ↦ ?_
    by_cases hk : g n ∈ U k
    · filter_upwards [(hf n).eventually ((hU k).2.mem_nhds hk)] with i hi _ using hi
    · exact Eventually.of_forall fun _ h ↦ absurd h hk
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually' hev
  refine ⟨φ, hφ, fun n ↦ (h n).1, hb.toHasBasis.tendsto_right_iff.2 fun k _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop k, hg.eventually (hb.toHasBasis.mem_of_mem trivial)]
    with n hn hgn using (h n).2 k hn hgn

/-- Steps 1 and 3: if the pools `xₙ` converge to `(1, m)`, start with an element of `A`, and arise
from each other by the addition of elements of the hull of `A`, then `m` is an infinite mixture of
elements of `A`. -/
private lemma exists_hasMixture_of_pools {m : X} {x : ℕ → ℝ × X} (h₀ : 0 < (x 0).1)
    (hA : (x 0).2 ∈ A) (hx : ∀ n, ∃ r : ℝ, 0 < r ∧
      ∃ v ∈ convexHull ℝ A, x (n + 1) = addPool (x n) r v)
    (hm : Tendsto x atTop (𝓝 (1, m))) :
    ∃ (p : Weights) (e : ℕ → X), (∀ i, e i ∈ A) ∧ p.HasMixture e m := by
  choose r hr v hv hx using hx
  have hx0 (n : ℕ) : 0 < (x n).1 := by
    induction n with
    | zero => exact h₀
    | succ n ih => rw [hx]; exact add_pos ih (hr n)
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens m).exists_antitone_subbasis
  -- the smallest of the first neighborhoods that contain the segment from `xₙ` to `xₙ₊₁`
  let I' (n : ℕ) : Set ℕ := {k | k ≤ n ∧ ∀ ρ ∈ Icc 0 (r n), (addPool (x n) ρ (v n)).2 ∈ U k}
  let O (n : ℕ) : Set X := ⋂ k ∈ I' n, U k
  have hO (n : ℕ) : IsOpen (O n) :=
    ((finite_Iic n).subset fun k (hk : k ∈ I' n) ↦ hk.1).isOpen_biInter fun k _ ↦ (hU k).2
  have hchain (n : ℕ) : TransGen (PoolStep A (O n)) (x n) (x (n + 1)) := by
    rw [hx]
    exact transGen_step_of_mem_convexHull (hv n) (hO n) (hx0 n) (hr n) fun ρ hρ ↦
      mem_iInter₂.2 fun k hk ↦ hk.2 ρ hρ
  obtain ⟨y, φ, hy0, hφ, hyx, hy⟩ := exists_seq_of_transGen hchain
  choose r' hr' a ha hya hyO using hy
  have hy1 (k : ℕ) : (y (k + 1)).1 = (y k).1 + r' k := by rw [hya]; rfl
  have hypos (k : ℕ) : 0 < (y k).1 := by
    induction k with
    | zero => rwa [hy0]
    | succ k ih => rw [hy1]; exact add_pos ih (hr' k)
  have hφt : Tendsto φ atTop atTop := tendsto_atTop_atTop_of_monotone hφ fun n ↦
    (hyx n).imp fun k hk ↦ hk.1.ge
  -- the amounts tend to one
  have hlim : Tendsto (fun k ↦ (y k).1) atTop (𝓝 1) := by
    choose κ hκ hκx using hyx
    have hκm : StrictMono κ := fun n n' h ↦ by
      by_contra hle
      have := hφ (not_lt.1 hle)
      rw [hκ, hκ] at this
      omega
    refine (tendsto_iff_tendsto_subseq_of_monotone (monotone_nat_of_le_succ fun k ↦ ?_)
      hκm.tendsto_atTop).2 ?_
    · rw [hy1]; linarith [hr' k]
    · simpa only [Function.comp_def, hκx] using hm.fst_nhds
  let q : ℕ → ℝ := fun k ↦ k.casesOn (y 0).1 r'
  have hq (k : ℕ) : ∑ i ∈ Finset.range (k + 1), q i = (y k).1 := by
    induction k with
    | zero => simp [q]
    | succ k ih => rw [Finset.sum_range_succ, ih, hy1]
  have hqpos (k : ℕ) : 0 < q k := by cases k; exacts [hypos 0, hr' _]
  let p : Weights :=
    { toFun := q
      pos := hqpos
      hasSum := (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hqpos k).le) 1).2 <|
        (tendsto_add_atTop_iff_nat 1).1 (hlim.congr fun k ↦ (hq k).symm) }
  let e : ℕ → X := fun k ↦ k.casesOn (y 0).2 a
  have hP (k : ℕ) : p.P k = (y k).1 := hq k
  have hpart (k : ℕ) : p.partialMix e k = (y k).2 := by
    induction k with
    | zero =>
      exact finMix_congr _ (t := {0}) (by simp) _ _ (by simp [p.nonneg]) (by simp [p.pos])
        |>.trans (finMix_singleton ..)
    | succ k ih =>
      rw [Weights.partialMix_succ, ih, hP, hP, hya]
      rfl
  refine ⟨p, e, fun k ↦ ?_, ?_⟩
  · cases k
    exacts [by simpa [e, hy0] using hA, ha _]
  -- the segments from `xₙ` to `xₙ₊₁` converge to `m`
  have hseg (k : ℕ) : ∀ᶠ n in atTop, k ∈ I' n := by
    have h1 : ∀ᶠ z : X × X in 𝓝 (m, m), ∀ t ∈ (univ : Set I), mix t z.1 z.2 ∈ U k := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦ ?_
      have c0 : Tendsto (fun q : (X × X) × I ↦ (q.2, q.1)) (𝓝 ((m, m), t)) (𝓝 (t, m, m)) :=
        tendsto_id.snd_nhds.prodMk_nhds tendsto_id.fst_nhds
      refine ((continuous_mix.tendsto (t, m, m)).comp c0).eventually ((hU k).2.mem_nhds ?_)
      simpa using (hU k).1
    have h2 : Tendsto (fun n ↦ ((x n).2, (x (n + 1)).2)) atTop (𝓝 (m, m)) :=
      hm.snd_nhds.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).2 hm).snd_nhds
    filter_upwards [eventually_ge_atTop k, h2.eventually h1] with n hn hs
    refine ⟨hn, fun ρ hρ ↦ ?_⟩
    obtain ⟨t, ht⟩ := exists_addPool_eq_mix (hx0 n) (hr n) hρ.1 hρ.2 (v n)
    rw [ht, ← hx]
    exact hs t trivial
  refine (tendsto_add_atTop_iff_nat 1).1 (hb.toHasBasis.tendsto_right_iff.2 fun k _ ↦ ?_)
  filter_upwards [hφt.eventually (hseg k)] with n hn
  rw [hpart]
  exact mem_iInter₂.1 (hyO n) k hn

/-- **Infinite mixtures of infinite mixtures** of elements of `A` are infinite mixtures of elements
of `A`. -/
theorem isSigmaConvex_setOf_hasMixture (A : Set X) : IsSigmaConvex
    {m | ∃ (p : Weights) (e : ℕ → X), (∀ i, e i ∈ A) ∧ p.HasMixture e m} := by
  intro p μ m hμ hm
  choose q a ha hq using hμ
  -- the pool of the partial mixtures of `μ₀, …, μₙ` up to the index `i`
  let S (n i : ℕ) : ℝ × X := n.rec (p 0 * (q 0).P i, (q 0).partialMix (a 0) i)
    fun n s ↦ addPool s (p (n + 1) * (q (n + 1)).P i) ((q (n + 1)).partialMix (a (n + 1)) i)
  have hSs (n i : ℕ) : S (n + 1) i =
    addPool (S n i) (p (n + 1) * (q (n + 1)).P i) ((q (n + 1)).partialMix (a (n + 1)) i) := rfl
  have hpq (n i : ℕ) : 0 < p n * (q n).P i := mul_pos (p.pos n) ((q n).P_pos i)
  have hS0 (n i : ℕ) : 0 < (S n i).1 := by
    induction n with
    | zero => exact hpq 0 i
    | succ n ih => exact add_pos ih (hpq (n + 1) i)
  have hmem (n i : ℕ) : (q n).partialMix (a n) i ∈ convexHull ℝ A :=
    finMix_mem .convexHull _ _ fun l _ _ ↦ subset_convexHull_self (ha n l)
  have hS (n : ℕ) : Tendsto (S n) atTop (𝓝 (p.P n, p.partialMix μ n)) := by
    induction n with
    | zero =>
      have h1 : p.partialMix μ 0 = μ 0 :=
        finMix_congr _ (t := {0}) (by simp) _ _ (by simp [p.nonneg]) (by simp [p.pos])
          |>.trans (finMix_singleton ..)
      rw [h1]
      refine Tendsto.prodMk_nhds ?_ (hq 0)
      simpa [Weights.P] using (q 0).tendsto_P.const_mul (p 0)
    | succ n ih =>
      have h1 : (p.P (n + 1), p.partialMix μ (n + 1)) =
          addPool (p.P n, p.partialMix μ n) (p (n + 1)) (μ (n + 1)) := by
        rw [Weights.partialMix_succ, addPool, ← p.P_succ]
      rw [h1]
      exact tendsto_addPool ih (by simpa using (q (n + 1)).tendsto_P.const_mul (p (n + 1)))
        (hq (n + 1)) (add_pos (p.P_pos n) (p.pos _))
  -- passing to a larger index is the addition of an element of the hull
  have hgrow (n i k : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ v ∈ convexHull ℝ A,
      S n (k + (i + 1)) = addPool (S n i) r v := by
    have hone (l : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ v ∈ convexHull ℝ A,
        (p l * (q l).P (k + (i + 1)), (q l).partialMix (a l) (k + (i + 1))) =
          addPool (p l * (q l).P i, (q l).partialMix (a l) i) r v := by
      have hlt : (q l).P i < (q l).P (k + (i + 1)) :=
        Finset.sum_lt_sum_of_subset (i := i + 1) (Finset.range_subset_range.2 (by omega))
          (by simp) (by simp) ((q l).pos _) fun _ _ _ ↦ (q l).nonneg _
      refine ⟨p l * ((q l).P (k + (i + 1)) - (q l).P i), mul_pos (p.pos l) (sub_pos.2 hlt),
        ((q l).rest i).partialMix (Weights.restEns (a l) i) k, finMix_mem .convexHull _ _
          fun u _ _ ↦ subset_convexHull_self (ha l (u + (i + 1))), ?_⟩
      rw [Weights.partialMix_add_eq_mix, addPool]
      have : p l * (q l).P i + p l * ((q l).P (k + (i + 1)) - (q l).P i) =
        p l * (q l).P (k + (i + 1)) := by ring
      simp only [this, mul_div_mul_left _ _ (p.pos l).ne']
    induction n with
    | zero => exact hone 0
    | succ n ih =>
      obtain ⟨r, hr, v, hv, h1⟩ := ih
      obtain ⟨r', hr', v', hv', h2⟩ := hone (n + 1)
      refine ⟨r + r', add_pos hr hr', _, isConvexSet_iff_mix_mem.1 .convexHull
        (toI (r / (r + r'))) v hv v' hv', ?_⟩
      have h3 := addPool_comm (hS0 n i) (hpq (n + 1) i) hr hr'
        ((q (n + 1)).partialMix (a (n + 1)) i) v v'
      rw [← h2] at h3
      rw [hSs, hSs, h1, h3]
      exact addPool_addPool (hS0 (n + 1) i) hr.le hr'.le (add_pos hr hr') v v'
  obtain ⟨φ, hφ, hφ0, hlim⟩ := exists_strictMono_tendsto hS
    (p.tendsto_P.prodMk_nhds hm)
  refine exists_hasMixture_of_pools (x := fun n ↦ n.casesOn (S 0 0) fun n ↦ S n (φ n)) (hS0 0 0)
    ?_ (fun n ↦ ?_) ((tendsto_add_atTop_iff_nat 1).1 hlim)
  · have : (q 0).partialMix (a 0) 0 = a 0 0 :=
      finMix_congr _ (t := {0}) (by simp) _ _ (by simp [(q 0).nonneg]) (by simp [(q 0).pos])
        |>.trans (finMix_singleton ..)
    change (q 0).partialMix (a 0) 0 ∈ A
    rw [this]
    exact ha 0 0
  · cases n with
    | zero =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hφ0 0)
      have := hgrow 0 0 k
      rwa [show k + (0 + 1) = φ 0 by omega] at this
    | succ n =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_add_one n))
      obtain ⟨r, hr, v, hv, h1⟩ := hgrow n (φ n) k
      rw [show k + (φ n + 1) = φ (n + 1) by omega] at h1
      refine ⟨r + p (n + 1) * (q (n + 1)).P (φ (n + 1)), add_pos hr (hpq _ _), _,
        isConvexSet_iff_mix_mem.1 .convexHull (toI (r / (r + p (n + 1) *
          (q (n + 1)).P (φ (n + 1))))) v hv _ (hmem (n + 1) (φ (n + 1))), ?_⟩
      change S (n + 1) (φ (n + 1)) = addPool (S n (φ n)) _ _
      rw [hSs, h1]
      exact addPool_addPool (hS0 _ _) hr.le (hpq _ _).le (add_pos hr (hpq _ _)) _ _

/-- **The `σ`-hull of `A` is the set of the infinite mixtures of elements of `A`.** An element can
occur in a mixture more than once, so the finite mixtures are included. -/
theorem sigmaHull_eq (A : Set X) :
    sigmaHull A = {m | ∃ (p : Weights) (e : ℕ → X), (∀ i, e i ∈ A) ∧ p.HasMixture e m} := by
  refine Subset.antisymm (sigmaHull_min (fun a ha ↦ ?_) (isSigmaConvex_setOf_hasMixture A)) ?_
  · refine ⟨.halving, fun _ ↦ a, fun _ ↦ ha, tendsto_const_nhds.congr fun n ↦ Eq.symm ?_⟩
    exact finMix_mem (A := {a}) .singleton _ _ fun _ _ _ ↦ mem_singleton a
  · rintro m ⟨p, e, he, hm⟩
    exact isSigmaConvex_sigmaHull A p e m (fun i ↦ subset_sigmaHull A (he i)) hm

end EnsembleSpace
