/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Bounded approximations of a closed operator

Let `T` be a closed operator between Hilbert spaces, with domain `D(T)`, and `c > 0`. The orthogonal
projection of `(z, 0)` onto the closed subspace `{(x, c T x)}` of `E × F` is a pair `(x, c T x)`
with

`⟨z - x, y⟩ = c² ⟨T x, T y⟩` for all `y ∈ D(T)`.

So `x = (1 + c² T†T)⁻¹ z` if `T` is densely defined. This file studies the bounded operators
`T.regularization c : z ↦ x` and `T.approx c : z ↦ T x` without using `T†T` or its spectral theorem.
For `c → 0` they approximate the identity and `T`:

* `‖approx c z‖ ≤ ‖T z‖` and `‖z - regularization c z‖ ≤ c ‖T z‖` for `z ∈ D(T)`;
* `c ↦ ‖approx c z‖` is antitone, and bounded if and only if `z ∈ D(T)`; then `approx c z → T z`.

## Main results

* `LinearPMap.IsClosed.norm_approx_le`, `LinearPMap.IsClosed.norm_sub_regularization_le`;
* `LinearPMap.IsClosed.norm_map_sub_regularization_le`: if `⟨T z, T y⟩ = ⟨w, y⟩` on `D(T)`, then
  `‖T (z - regularization c z)‖ ≤ c ‖w‖`;
* `LinearPMap.IsClosed.norm_approx_anti`: monotonicity;
* `LinearPMap.IsClosed.exists_mem_domain_of_norm_approx_le`: `z ∈ D(T)` if `‖approx c z‖` is
  bounded;
* `LinearPMap.IsClosed.iSup_enorm_approx`: `sup_c ‖approx c z‖² = ‖T z‖²`, which is `∞` for
  `z ∉ D(T)`.
-/

open scoped InnerProductSpace ENNReal
open Filter Topology

@[expose] public noncomputable section

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The subspace `{(x, c T x)}` of the Hilbert sum of `E` and `F`. -/
def scaledGraph (T : E →ₗ.[𝕜] F) (c : ℝ) : Submodule 𝕜 (WithLp 2 (E × F)) where
  carrier := {z | ∃ x : T.domain, (x : E) = z.fst ∧ (c : 𝕜) • T x = z.snd}
  add_mem' := by
    rintro a b ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    exact ⟨x + y, by simp [hx, hy], by simp [← hx', ← hy', map_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r a ⟨x, hx, hx'⟩
    exact ⟨r • x, by simp [hx], by simp [← hx', map_smul, smul_comm r]⟩

lemma mem_scaledGraph {T : E →ₗ.[𝕜] F} {c : ℝ} {z : WithLp 2 (E × F)} :
    z ∈ T.scaledGraph c ↔ ∃ x : T.domain, (x : E) = z.fst ∧ (c : 𝕜) • T x = z.snd := Iff.rfl

lemma IsClosed.isClosed_scaledGraph {T : E →ₗ.[𝕜] F} (hT : T.IsClosed) {c : ℝ} (hc : 0 < c) :
    _root_.IsClosed (T.scaledGraph c : Set (WithLp 2 (E × F))) := by
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  have h : (T.scaledGraph c : Set (WithLp 2 (E × F))) =
      (fun z => (z.fst, (c : 𝕜)⁻¹ • z.snd)) ⁻¹' (T.graph : Set (E × F)) := by
    ext z
    simp only [SetLike.mem_coe, mem_scaledGraph, Set.mem_preimage, mem_graph_iff]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [eq_inv_smul_iff₀ hc']
  rw [h]
  exact IsClosed.preimage (by fun_prop) hT

private lemma re_sq_mul (c : ℝ) (w : 𝕜) : RCLike.re ((c : 𝕜) ^ 2 * w) = c ^ 2 * RCLike.re w := by
  rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

variable [CompleteSpace E] [CompleteSpace F]

open Classical in
/-- The bounded operator `z ↦ (x, c T x)`, the projection of `(z, 0)` onto `{(x, c T x)}`. It is
zero if this subspace is not closed. -/
def scaledProj (T : E →ₗ.[𝕜] F) (c : ℝ) : E →L[𝕜] WithLp 2 (E × F) :=
  if _h : (T.scaledGraph c).HasOrthogonalProjection then
    (T.scaledGraph c).starProjection ∘L
      (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl 𝕜 E F
  else 0

/-- `z ↦ x`, where `(x, c T x)` is the projection of `(z, 0)`; that is `(1 + c² T†T)⁻¹`. -/
def regularization (T : E →ₗ.[𝕜] F) (c : ℝ) : E →L[𝕜] E := WithLp.fstL 2 𝕜 E F ∘L T.scaledProj c

/-- `z ↦ T x`, where `(x, c T x)` is the projection of `(z, 0)`; that is `T (1 + c² T†T)⁻¹`. -/
def approx (T : E →ₗ.[𝕜] F) (c : ℝ) : E →L[𝕜] F :=
  (c : 𝕜)⁻¹ • WithLp.sndL 2 𝕜 E F ∘L T.scaledProj c

namespace IsClosed

variable {T : E →ₗ.[𝕜] F} {c : ℝ}

/-- `x = regularization c z` is in the domain of `T`, and `T x = approx c z`. -/
theorem exists_mem_domain (hT : T.IsClosed) (hc : 0 < c) (z : E) :
    ∃ h : T.regularization c z ∈ T.domain, T ⟨_, h⟩ = T.approx c z := by
  have := (hT.isClosed_scaledGraph hc).completeSpace_coe
  have hP : (T.scaledGraph c).HasOrthogonalProjection := inferInstance
  have hmem : T.scaledProj c z ∈ T.scaledGraph c := by
    rw [scaledProj, dite_eq_left hP]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨x, hx, hx'⟩ := hmem
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨show (T.scaledProj c z).fst ∈ _ from hx ▸ x.2, ?_⟩
  change T ⟨(T.scaledProj c z).fst, _⟩ = (c : 𝕜)⁻¹ • (T.scaledProj c z).snd
  rw [← hx', inv_smul_smul₀ hc']
  congr 1
  exact Subtype.ext hx.symm

/-- The defining equation `⟨z - x, y⟩ = c² ⟨T x, T y⟩`. -/
theorem inner_sub_regularization (hT : T.IsClosed) (hc : 0 < c) (z : E) (y : T.domain) :
    ⟪z - T.regularization c z, y⟫_𝕜 = (c : 𝕜) ^ 2 * ⟪T.approx c z, T y⟫_𝕜 := by
  have := (hT.isClosed_scaledGraph hc).completeSpace_coe
  have hP : (T.scaledGraph c).HasOrthogonalProjection := inferInstance
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  have h := Submodule.starProjection_inner_eq_zero (K := T.scaledGraph c)
    (WithLp.toLp 2 (z, (0 : F))) (WithLp.toLp 2 ((y : E), (c : 𝕜) • T y)) ⟨y, rfl, rfl⟩
  have hp : T.scaledProj c z = (T.scaledGraph c).starProjection (WithLp.toLp 2 (z, (0 : F))) := by
    rw [scaledProj, dite_eq_left hP]
    rfl
  rw [← hp, WithLp.prod_inner_apply] at h
  have h1 : ⟪z - T.regularization c z, (y : E)⟫_𝕜 +
      ⟪(0 : F) - (T.scaledProj c z).snd, (c : 𝕜) • T y⟫_𝕜 = 0 := h
  have h2 : (T.scaledProj c z).snd = (c : 𝕜) • T.approx c z :=
    (smul_inv_smul₀ hc' _).symm
  rw [h2, zero_sub, inner_neg_left, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
  linear_combination h1

/-- `‖z - x‖² + c² ‖T x‖² = c² Re ⟨T x, T z⟩` for `z ∈ D(T)`. -/
theorem norm_sub_sq_add (hT : T.IsClosed) (hc : 0 < c) (z : T.domain) :
    ‖(z : E) - T.regularization c z‖ ^ 2 + c ^ 2 * ‖T.approx c z‖ ^ 2 =
      c ^ 2 * RCLike.re ⟪T.approx c z, T z⟫_𝕜 := by
  obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc (z : E)
  have h := hT.inner_sub_regularization hc z (z - ⟨_, hx⟩)
  have h' := congrArg RCLike.re h
  rw [map_sub, hTx, inner_sub_right (T.approx c z), re_sq_mul, _root_.map_sub,
    inner_self_eq_norm_sq,
    show ((z - ⟨_, hx⟩ : T.domain) : E) = (z : E) - T.regularization c z from rfl,
    inner_self_eq_norm_sq] at h'
  linarith

/-- `‖approx c z‖ ≤ ‖T z‖` for `z ∈ D(T)`. -/
theorem norm_approx_le (hT : T.IsClosed) (hc : 0 < c) (z : T.domain) :
    ‖T.approx c z‖ ≤ ‖T z‖ := by
  have h := hT.norm_sub_sq_add hc z
  have h1 := RCLike.re_le_norm ⟪T.approx c z, T z⟫_𝕜
  have h2 := norm_inner_le_norm (𝕜 := 𝕜) (T.approx c z) (T z)
  have hc2 : 0 < c ^ 2 := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have h0 : 0 < ‖T.approx c z‖ := (norm_nonneg _).trans_lt hlt
  have h3 : ‖T.approx c z‖ ^ 2 ≤ ‖T.approx c z‖ * ‖T z‖ := by
    have : c ^ 2 * ‖T.approx c z‖ ^ 2 ≤ c ^ 2 * (‖T.approx c z‖ * ‖T z‖) := by
      nlinarith [sq_nonneg ‖(z : E) - T.regularization c z‖, h1.trans h2]
    exact le_of_mul_le_mul_left this hc2
  nlinarith

/-- `‖z - regularization c z‖ ≤ c ‖T z‖` for `z ∈ D(T)`. -/
theorem norm_sub_regularization_le (hT : T.IsClosed) (hc : 0 < c) (z : T.domain) :
    ‖(z : E) - T.regularization c z‖ ≤ c * ‖T z‖ := by
  have h := hT.norm_sub_sq_add hc z
  have h1 := (RCLike.re_le_norm ⟪T.approx c z, T z⟫_𝕜).trans (norm_inner_le_norm _ _)
  have h2 := hT.norm_approx_le hc z
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 : ‖T.approx c z‖ * ‖T z‖ ≤ ‖T z‖ ^ 2 := by nlinarith [norm_nonneg (T z)]
  nlinarith [sq_nonneg (c * ‖T.approx c z‖), sq_nonneg c]

/-- If `z ∈ D(T)` and `⟨T z, T y⟩ = ⟨w, y⟩` for all `y ∈ D(T)`, that is `w = T†T z`, then
`‖T (z - regularization c z)‖ ≤ c ‖w‖`. -/
theorem norm_map_sub_regularization_le (hT : T.IsClosed) (hc : 0 < c) (z : T.domain) {w : E}
    (hw : ∀ y : T.domain, ⟪T z, T y⟫_𝕜 = ⟪w, y⟫_𝕜) : ‖T z - T.approx c z‖ ≤ c * ‖w‖ := by
  obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hc (z : E)
  set d : T.domain := z - ⟨_, hx⟩
  have hd : T d = T z - T.approx c z := by rw [map_sub, hTx]
  have hd' : (d : E) = (z : E) - T.regularization c z := rfl
  have h := hT.inner_sub_regularization hc z d
  rw [← hd'] at h
  have h0 : (c : 𝕜) ^ 2 * ⟪T d, T d⟫_𝕜 = (c : 𝕜) ^ 2 * ⟪w, d⟫_𝕜 - ⟪(d : E), d⟫_𝕜 := by
    rw [← hw, h, ← mul_sub, ← inner_sub_left, ← hd]
  have h1 := congrArg RCLike.re h0
  rw [_root_.map_sub, re_sq_mul, re_sq_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
  have h2 := (RCLike.re_le_norm ⟪w, (d : E)⟫_𝕜).trans (norm_inner_le_norm _ _)
  rw [← hd]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hc2 : 0 < c ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hc2
  nlinarith [sq_nonneg (c ^ 2 * ‖w‖ - ‖(d : E)‖), mul_le_mul_of_nonneg_left h2 hc2.le,
    sq_nonneg (c ^ 2 * ‖w‖), sq_nonneg ‖(d : E)‖]

/-- `‖regularization c z‖ ≤ ‖z‖`. -/
theorem norm_regularization_apply_le (hT : T.IsClosed) (hc : 0 < c) (z : E) :
    ‖T.regularization c z‖ ≤ ‖z‖ := by
  have := (hT.isClosed_scaledGraph hc).completeSpace_coe
  have hP : (T.scaledGraph c).HasOrthogonalProjection := inferInstance
  have h1 : ‖T.scaledProj c z‖ ≤ ‖z‖ := by
    rw [scaledProj, dite_eq_left hP]
    refine ((T.scaledGraph c).starProjection.le_opNorm _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _)).trans ?_
    exact (WithLp.norm_toLp_fst 2 E F z).le
  exact (WithLp.norm_fst_le _ _).trans h1

/-- If `T` is densely defined, `regularization c z → z` for `c → 0`. -/
theorem tendsto_regularization (hT : T.IsClosed) (hd : Dense (T.domain : Set E)) (z : E) :
    Tendsto (fun c : ℝ => T.regularization c z) (𝓝[>] 0) (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hyz⟩ := hd.exists_dist_lt z (show 0 < ε / 4 by positivity)
  have h1 : Tendsto (fun c : ℝ => c * ‖T ⟨y, hy⟩‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => c * ‖T ⟨y, hy⟩‖) (𝓝 0) (𝓝 (0 * ‖T ⟨y, hy⟩‖)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    self_mem_nhdsWithin] with c hc hc0
  have h2 := (hT.norm_sub_regularization_le hc0 ⟨y, hy⟩).trans_lt hc
  have h3 := hT.norm_regularization_apply_le hc0 (z - y)
  rw [_root_.map_sub] at h3
  rw [dist_eq_norm] at hyz ⊢
  calc ‖T.regularization c z - z‖
      = ‖(T.regularization c z - T.regularization c y) - (y - T.regularization c y) - (z - y)‖ := by
        congr 1; abel
    _ ≤ ‖z - y‖ + ‖y - T.regularization c y‖ + ‖z - y‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left h3 _)) _)
    _ < ε := by linarith

/-- For `0 < b ≤ c`: `‖approx b z - approx c z‖² ≤ ‖approx b z‖² - ‖approx c z‖²`. -/
theorem norm_approx_sub_approx_sq_le (hT : T.IsClosed) {b : ℝ} (hb : 0 < b) (hbc : b ≤ c) (z : E) :
    ‖T.approx b z - T.approx c z‖ ^ 2 ≤ ‖T.approx b z‖ ^ 2 - ‖T.approx c z‖ ^ 2 := by
  have hc := hb.trans_le hbc
  obtain ⟨hx, hTx⟩ := hT.exists_mem_domain hb z
  obtain ⟨hy, hTy⟩ := hT.exists_mem_domain hc z
  set t := T.approx b z
  set s := T.approx c z
  set u := z - T.regularization b z
  set v := z - T.regularization c z
  set d : T.domain := ⟨_, hx⟩ - ⟨_, hy⟩
  have hd : T d = t - s := by rw [map_sub, hTx, hTy]
  have hd' : (d : E) = v - u := by simp only [d, u, v, Submodule.coe_sub]; abel
  have h1 := congrArg RCLike.re (hT.inner_sub_regularization hb z d)
  have h2 := congrArg RCLike.re (hT.inner_sub_regularization hc z d)
  change RCLike.re ⟪u, (d : E)⟫_𝕜 = RCLike.re ((b : 𝕜) ^ 2 * ⟪t, T d⟫_𝕜) at h1
  change RCLike.re ⟪v, (d : E)⟫_𝕜 = RCLike.re ((c : 𝕜) ^ 2 * ⟪s, T d⟫_𝕜) at h2
  rw [hd, hd', re_sq_mul, inner_sub_right u, inner_sub_right t, _root_.map_sub, _root_.map_sub,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
  rw [hd, hd', re_sq_mul, inner_sub_right v, inner_sub_right s, _root_.map_sub, _root_.map_sub,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
  have e1 := norm_sub_sq (𝕜 := 𝕜) t s
  have e2 := norm_sub_sq (𝕜 := 𝕜) v u
  have s1 := inner_re_symm (𝕜 := 𝕜) s t
  have s2 := inner_re_symm (𝕜 := 𝕜) v u
  rw [s1] at h2
  rw [s2] at h2 e2
  set p := RCLike.re ⟪t, s⟫_𝕜
  set q := RCLike.re ⟪u, v⟫_𝕜
  -- `h1 : q - ‖u‖² = b² (‖t‖² - p)`, `h2 : ‖v‖² - q = c² (p - ‖s‖²)`
  suffices h : ‖s‖ ^ 2 ≤ p by rw [e1]; linarith
  by_contra hlt
  rw [not_le] at hlt
  rcases hbc.eq_or_lt with rfl | hlt'
  · exact hlt.ne (inner_self_eq_norm_sq (𝕜 := 𝕜) s)
  have hbc2 : 0 < (c ^ 2 - b ^ 2) * (‖s‖ ^ 2 - p) :=
    mul_pos (sub_pos.2 (by gcongr)) (sub_pos.2 hlt)
  have h3 : 0 ≤ b ^ 2 * (‖t‖ ^ 2 - 2 * p + ‖s‖ ^ 2) := e1 ▸ by positivity
  nlinarith [sq_nonneg ‖v - u‖]

/-- `c ↦ ‖approx c z‖` is antitone on `c > 0`. -/
theorem norm_approx_anti (hT : T.IsClosed) {b : ℝ} (hb : 0 < b) (hbc : b ≤ c) (z : E) :
    ‖T.approx c z‖ ≤ ‖T.approx b z‖ :=
  le_of_sq_le_sq (sub_nonneg.1 ((sq_nonneg _).trans (hT.norm_approx_sub_approx_sq_le hb hbc z)))
    (norm_nonneg _)

/-- For `z ∈ D(T)`, `approx c z → T z` for `c → 0`. If only `‖approx c z‖` is bounded for a
sequence `c = cₙ → 0`, then already `z ∈ D(T)`, and `approx cₙ z → T z`. -/
theorem exists_mem_domain_of_norm_approx_le (hT : T.IsClosed) (hd : Dense (T.domain : Set E))
    {z : E} {M : ℝ} {b : ℕ → ℝ} (hb0 : ∀ n, 0 < b n) (hb : Antitone b)
    (hlim : Tendsto b atTop (𝓝 0)) (hM : ∀ n, ‖T.approx (b n) z‖ ≤ M) :
    ∃ h : z ∈ T.domain, Tendsto (fun n => T.approx (b n) z) atTop (𝓝 (T ⟨z, h⟩)) := by
  -- the bounded monotone sequence `‖approx (b n) z‖²` converges, so `approx (b n) z` is Cauchy
  have hmono : Monotone fun n => ‖T.approx (b n) z‖ ^ 2 := fun m n hmn =>
    pow_le_pow_left₀ (norm_nonneg _) (hT.norm_approx_anti (hb0 n) (hb hmn) z) 2
  have hbdd : BddAbove (Set.range fun n => ‖T.approx (b n) z‖ ^ 2) := by
    refine ⟨M ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hM n) 2
  have hconv := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, ‖T.approx (b n) z‖ ^ 2
  have hle : ∀ n, ‖T.approx (b n) z‖ ^ 2 ≤ L := le_ciSup hbdd
  have hcau : CauchySeq fun n => T.approx (b n) z := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(L - ‖T.approx (b N) z‖ ^ 2))
      (fun n m N hn hm => ?_) ?_
    · have key : ∀ n, N ≤ n → ‖T.approx (b n) z - T.approx (b N) z‖ ≤
          √(L - ‖T.approx (b N) z‖ ^ 2) := fun n hn => Real.le_sqrt_of_sq_le
        ((hT.norm_approx_sub_approx_sq_le (hb0 n) (hb hn) z).trans (by linarith [hle n]))
      rw [dist_eq_norm]
      calc _ = ‖(T.approx (b n) z - T.approx (b N) z) -
            (T.approx (b m) z - T.approx (b N) z)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [key n hn, key m hm])
    · have h1 := ((tendsto_const_nhds (x := L)).sub hconv).sqrt.const_mul 2
      simpa using h1
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hb' : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => hb0 n⟩
  have hx := (hT.tendsto_regularization hd z).comp hb'
  have hmem : (z, w) ∈ T.graph := by
    refine _root_.IsClosed.mem_of_tendsto hT (hx.prodMk_nhds hw) (.of_forall fun n => ?_)
    obtain ⟨h, h'⟩ := hT.exists_mem_domain (hb0 n) z
    exact (mem_graph_iff T).2 ⟨⟨_, h⟩, rfl, h'⟩
  obtain ⟨⟨y, hy⟩, h1, h2⟩ := (mem_graph_iff T).1 hmem
  obtain rfl : y = z := h1
  exact ⟨hy, h2 ▸ hw⟩

end IsClosed

open Classical in
/-- `‖T z‖²` in `[0, ∞]`, with the value `∞` for `z ∉ D(T)`. -/
def enormSq (T : E →ₗ.[𝕜] F) (z : E) : ℝ≥0∞ := if h : z ∈ T.domain then ‖T ⟨z, h⟩‖ₑ ^ 2 else ⊤

omit [CompleteSpace E] [CompleteSpace F] in
lemma enormSq_of_mem {T : E →ₗ.[𝕜] F} {z : E} (h : z ∈ T.domain) :
    T.enormSq z = ‖T ⟨z, h⟩‖ₑ ^ 2 := dite_eq_left h

omit [CompleteSpace E] [CompleteSpace F] in
lemma enormSq_ne_top_iff {T : E →ₗ.[𝕜] F} {z : E} : T.enormSq z ≠ ⊤ ↔ z ∈ T.domain := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h'
    exact h (dite_eq_right h')
  · rw [enormSq_of_mem h]
    exact ENNReal.pow_ne_top eNorm_ne_top

/-- `‖approx c z‖² ≤ ‖T z‖²` in `[0, ∞]`. -/
lemma IsClosed.enorm_approx_sq_le {T : E →ₗ.[𝕜] F} (hT : T.IsClosed) {c : ℝ} (hc : 0 < c) (z : E) :
    ‖T.approx c z‖ₑ ^ 2 ≤ T.enormSq z := by
  by_cases h : z ∈ T.domain
  · rw [enormSq_of_mem h]
    gcongr
    exact eNorm_le_iff_norm_le.2 (hT.norm_approx_le hc ⟨z, h⟩)
  · rw [enormSq, dite_eq_right h]
    exact le_top

/-- **Approximation from below.** For a closed densely defined `T` and `cₙ ↓ 0`,
`sup_n ‖approx cₙ z‖² = ‖T z‖²` in `[0, ∞]`. -/
theorem IsClosed.iSup_enorm_approx {T : E →ₗ.[𝕜] F} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) {b : ℕ → ℝ} (hb0 : ∀ n, 0 < b n) (hb : Antitone b)
    (hlim : Tendsto b atTop (𝓝 0)) (z : E) : ⨆ n, ‖T.approx (b n) z‖ₑ ^ 2 = T.enormSq z := by
  refine le_antisymm (iSup_le fun n => hT.enorm_approx_sq_le (hb0 n) z) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hfin := hlt.ne_top
  set S := ⨆ n, ‖T.approx (b n) z‖ₑ ^ 2
  have hle : ∀ n, ‖T.approx (b n) z‖ₑ ^ 2 ≤ S := fun n =>
    le_iSup (fun n => ‖T.approx (b n) z‖ₑ ^ 2) n
  obtain ⟨h, hl⟩ := hT.exists_mem_domain_of_norm_approx_le hd hb0 hb hlim (z := z)
    (M := √S.toReal) fun n => Real.le_sqrt_of_sq_le (by
      have := ENNReal.toReal_mono hfin (hle n)
      rwa [ENNReal.toReal_pow, toReal_eNorm] at this)
  rw [enormSq_of_mem h] at hlt
  exact absurd (le_of_tendsto'
    ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hl.eNorm) hle) (not_le.2 hlt)

end LinearPMap
